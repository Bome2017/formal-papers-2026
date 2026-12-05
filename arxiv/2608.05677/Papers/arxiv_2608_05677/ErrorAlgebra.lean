module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_05677.ApproxSolutions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error-Equation Algebra, Forcing Antiderivatives, and ODE Order Reduction

Algebraic and calculus preliminaries for Section 3 of Jiu and Cao,
*Periodic Solutions to the Steady Viscous Burgers Equation: A Constructive Example*
(`arXiv:2608.05677`):

1. **Truncated approximate sum and uniform bounds**: `approxSum` (`∑_{k=0}^n ε^k u_k`),
   `ContDiff ℝ ∞` regularity, `2π`-periodicity, and uniform `O(λ^2)` approximation to `u₀`.
2. **Error forcing and normalized antiderivative**: `errorRemainderForcing` (`F(x)` in `\eqref{a}`
   and `\eqref{6.1}`), `scaledErrorForcing` (`F(x) / λ^2`), and `scaledErrorAntideriv`
   (`(1 / λ^2) ∫_0^x F(t) dt`), proved `C^∞`, `2π`-periodic, uniformly bounded for `|λ| ≤ 1`,
   and vanishing at `0` and `2π`.
3. **Exact Burgers error identity and ODE order reduction**: `uTrial`, `trial_burgers_eq`
   (`\eqref{a}` / `\eqref{b}` / `\eqref{6.1}`), `errorFirstOrderRHS` (`\eqref{4.4}` /
   `\eqref{6.4}`), `errorSecondOrderLHS` (`\eqref{4.2}` / `\eqref{6.2}`),
   `firstOrder_implies_secondOrder`, and `secondOrder_implies_firstOrder`.

## Main declarations

* `Papers.arxiv_2608_05677.approxSum`, `Papers.arxiv_2608_05677.errorRemainderForcing`,
  `Papers.arxiv_2608_05677.scaledErrorForcing`, `Papers.arxiv_2608_05677.scaledErrorAntideriv`,
  `Papers.arxiv_2608_05677.uTrial`
* `Papers.arxiv_2608_05677.trial_burgers_eq`,
  `Papers.arxiv_2608_05677.errorFirstOrderRHS`,
  `Papers.arxiv_2608_05677.errorSecondOrderLHS`,
  `Papers.arxiv_2608_05677.firstOrder_implies_secondOrder`,
  `Papers.arxiv_2608_05677.secondOrder_implies_firstOrder`

## Source correspondence

* Section 3 (`\eqref{4.1}`–`\eqref{4.4}`, `\eqref{6.1}`–`\eqref{6.4}`).

## Formalization Notes

* Equation `\eqref{6.4}` (line 1101) omits the `1 / λ^2` scaling factor in `F_1(λ^2 y)` when
  integrating `F(λ^2 y)` in `\eqref{6.2}`; `scaledErrorAntideriv n lam (lam^2 * y)` includes the
  exact `1 / λ^2` chain-rule normalization, matching `-sin (λ^2 y)` in `\eqref{4.4}` at `n = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff Interval Real

/-! ### Periodic boundedness helper and `approxSum` -/

section ApproxSumSection

private lemma periodic_abs_bound {f : ℝ → ℝ} (hf_c : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) :
    ∃ B > 0, ∀ x : ℝ, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hf_c.continuousOn
  refine ⟨max B 1, by positivity, fun x ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := hf_per.exists_mem_Ico₀ Real.two_pi_pos x
  rw [hxx']
  exact (hB x' (Ico_subset_Icc_self hx')).trans (le_max_left _ _)

private lemma periodic_deriv_approxSol (m : ℕ) :
    Function.Periodic (deriv (approxSol m)) (2 * π) := fun x ↦ by
  have hshift : (fun y ↦ approxSol m (y + 2 * π)) = approxSol m :=
    funext (periodic_approxSol m)
  simpa [hshift] using (deriv_comp_add_const (approxSol m) (2 * π) x).symm

private lemma periodic_deriv_deriv_approxSol (m : ℕ) :
    Function.Periodic (deriv (deriv (approxSol m))) (2 * π) := fun x ↦ by
  have hshift : (fun y ↦ deriv (approxSol m) (y + 2 * π)) = deriv (approxSol m) :=
    funext (periodic_deriv_approxSol m)
  simpa [hshift] using (deriv_comp_add_const (deriv (approxSol m)) (2 * π) x).symm

/-- Truncated expansion `U_n(ε, x) = ∑ k ∈ range (n + 1), ε ^ k * approxSol k x`. -/
def approxSum (n : ℕ) (ε x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x

theorem approxSum_def (n : ℕ) (ε : ℝ) :
    approxSum n ε = fun x ↦ ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x := by
  ext x; rw [approxSum]

theorem approxSum_apply (n : ℕ) (ε x : ℝ) :
    approxSum n ε x = ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k x := by
  rw [approxSum]

theorem approxSum_zero (ε x : ℝ) : approxSum 0 ε x = approxBase x := by
  rw [approxSum_apply, Finset.sum_range_one, pow_zero, one_mul, approxSol_zero_apply]

theorem contDiff_approxSum (n : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (approxSum n ε) := by
  rw [approxSum_def]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_approxSol k)

theorem periodic_approxSum (n : ℕ) (ε : ℝ) : Function.Periodic (approxSum n ε) (2 * π) := by
  intro x
  rw [approxSum_apply, approxSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [periodic_approxSol k x]

theorem hasDerivAt_approxSum (n : ℕ) (ε x : ℝ) :
    HasDerivAt (approxSum n ε) (∑ k ∈ Finset.range (n + 1), ε ^ k * deriv (approxSol k) x) x := by
  have heq : approxSum n ε = fun y ↦ ∑ k ∈ Finset.range (n + 1), ε ^ k * approxSol k y :=
    approxSum_def n ε
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  exact (((contDiff_approxSol k).differentiable (by simp) x).hasDerivAt).const_mul (ε ^ k)

theorem deriv_approxSum (n : ℕ) (ε x : ℝ) :
    deriv (approxSum n ε) x = ∑ k ∈ Finset.range (n + 1), ε ^ k * deriv (approxSol k) x :=
  (hasDerivAt_approxSum n ε x).deriv

theorem hasDerivAt_deriv_approxSum (n : ℕ) (ε x : ℝ) :
    HasDerivAt (deriv (approxSum n ε))
      (∑ k ∈ Finset.range (n + 1), ε ^ k * deriv (deriv (approxSol k)) x) x := by
  have heq : deriv (approxSum n ε) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1), ε ^ k * deriv (approxSol k) y :=
    funext (deriv_approxSum n ε)
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hd : Differentiable ℝ (deriv (approxSol k)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_approxSol k)).2.differentiable (by simp)
  exact ((hd x).hasDerivAt).const_mul (ε ^ k)

theorem deriv_deriv_approxSum (n : ℕ) (ε x : ℝ) :
    deriv (deriv (approxSum n ε)) x =
      ∑ k ∈ Finset.range (n + 1), ε ^ k * deriv (deriv (approxSol k)) x :=
  (hasDerivAt_deriv_approxSum n ε x).deriv

theorem approxSum_sub_base_bound (n : ℕ) :
    ∃ C > 0, ∀ {lam x : ℝ}, |lam| ≤ 1 → |approxSum n (lam ^ 2) x - approxBase x| ≤ C * lam ^ 2 := by
  have hbdd : ∀ k : ℕ, ∃ B > 0, ∀ x : ℝ, |approxSol k x| ≤ B := fun k ↦
    periodic_abs_bound (contDiff_approxSol k).continuous (periodic_approxSol k)
  choose B hBp hB using hbdd
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, B k :=
    Finset.sum_nonneg fun k _ ↦ (hBp k).le
  refine ⟨∑ k ∈ Finset.Icc 1 n, B k + 1, by linarith, fun {lam x} hlam ↦ ?_⟩
  rw [approxSum_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n),
    pow_zero, one_mul, approxSol_zero_apply, add_sub_cancel_left]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hterm : ∀ k ∈ Finset.Icc 1 n, |(lam ^ 2) ^ k * approxSol k x| ≤ B k * lam ^ 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
    rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg lam), pow_succ']
    calc lam ^ 2 * (lam ^ 2) ^ m * |approxSol (m + 1) x|
        ≤ lam ^ 2 * 1 * B (m + 1) := by
          gcongr
          · exact pow_le_one₀ (sq_nonneg lam) hlam2
          · exact hB (m + 1) x
      _ = B (m + 1) * lam ^ 2 := by ring
  calc |∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ k * approxSol k x|
      ≤ ∑ k ∈ Finset.Icc 1 n, |(lam ^ 2) ^ k * approxSol k x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, B k * lam ^ 2 := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Icc 1 n, B k) * lam ^ 2 := by rw [← Finset.sum_mul]
    _ ≤ (∑ k ∈ Finset.Icc 1 n, B k + 1) * lam ^ 2 := by
        gcongr; linarith

theorem approxSum_uniform_bound (n : ℕ) :
    ∃ B > 0, ∀ {lam x : ℝ}, |lam| ≤ 1 →
      |approxSum n (lam ^ 2) x| ≤ B ∧ |deriv (approxSum n (lam ^ 2)) x| ≤ B := by
  have hbdd : ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, |approxSol k x| ≤ C ∧ |deriv (approxSol k) x| ≤ C := by
    intro k
    obtain ⟨C0, hC0p, hC0⟩ :=
      periodic_abs_bound (contDiff_approxSol k).continuous (periodic_approxSol k)
    obtain ⟨C1, _, hC1⟩ := periodic_abs_bound
      (contDiff_infty_iff_deriv.mp (contDiff_approxSol k)).2.continuous (periodic_deriv_approxSol k)
    exact ⟨max C0 C1, lt_max_of_lt_left hC0p,
      fun x ↦ ⟨(hC0 x).trans (le_max_left _ _), (hC1 x).trans (le_max_right _ _)⟩⟩
  choose C hCp hC using hbdd
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), C k :=
    Finset.sum_nonneg fun k _ ↦ (hCp k).le
  refine ⟨∑ k ∈ Finset.range (n + 1), C k + 1, by linarith, fun {lam x} hlam ↦ ?_⟩
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hpow : ∀ k : ℕ, |(lam ^ 2) ^ k| ≤ 1 := fun k ↦ by
    rw [abs_pow, abs_of_nonneg (sq_nonneg lam)]
    exact pow_le_one₀ (sq_nonneg lam) hlam2
  constructor
  · rw [approxSum_apply]
    calc |∑ k ∈ Finset.range (n + 1), (lam ^ 2) ^ k * approxSol k x|
        ≤ ∑ k ∈ Finset.range (n + 1), |(lam ^ 2) ^ k * approxSol k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), C k := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          calc |(lam ^ 2) ^ k| * |approxSol k x| ≤ 1 * C k := by
                gcongr
                · exact hpow k
                · exact (hC k x).1
            _ = C k := one_mul _
      _ ≤ ∑ k ∈ Finset.range (n + 1), C k + 1 := by linarith
  · rw [deriv_approxSum]
    calc |∑ k ∈ Finset.range (n + 1), (lam ^ 2) ^ k * deriv (approxSol k) x|
        ≤ ∑ k ∈ Finset.range (n + 1), |(lam ^ 2) ^ k * deriv (approxSol k) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), C k := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          calc |(lam ^ 2) ^ k| * |deriv (approxSol k) x| ≤ 1 * C k := by
                gcongr
                · exact hpow k
                · exact (hC k x).2
            _ = C k := one_mul _
      _ ≤ ∑ k ∈ Finset.range (n + 1), C k + 1 := by linarith

end ApproxSumSection

/-! ### Remainder forcing `F(x)`, normalized `F(x)/λ²`, and periodic antiderivative -/

section ErrorForcingSection

/-- Scaled error-equation forcing `F(x)` in `\eqref{a}` and `\eqref{6.1}`:
`F(x) = ∑ k ∈ Icc 1 n, ε^k * (∑ i ∈ Icc k n, u_i(x) u'_{n+k-i}(x)) - ε u_n''(x)`. -/
def errorRemainderForcing (n : ℕ) (ε x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, ε ^ k *
      ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
    ε * deriv (deriv (approxSol n)) x

theorem errorRemainderForcing_def (n : ℕ) (ε : ℝ) :
    errorRemainderForcing n ε = fun x ↦
      (∑ k ∈ Finset.Icc 1 n, ε ^ k *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
        ε * deriv (deriv (approxSol n)) x := by
  ext x; rw [errorRemainderForcing]

theorem errorRemainderForcing_apply (n : ℕ) (ε x : ℝ) :
    errorRemainderForcing n ε x =
      (∑ k ∈ Finset.Icc 1 n, ε ^ k *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
        ε * deriv (deriv (approxSol n)) x := by
  rw [errorRemainderForcing]

theorem errorRemainderForcing_zero (ε x : ℝ) :
    errorRemainderForcing 0 ε x = -ε * Real.cos x := by
  rw [errorRemainderForcing_apply]
  have h0 : Finset.Icc 1 0 = ∅ := by simp
  have hd : deriv (deriv (approxSol 0)) x = Real.cos x := by
    have hd1 : deriv (approxSol 0) = Real.sin := by
      rw [approxSol_zero, deriv_approxBase_eq]
    rw [hd1]
    exact (Real.hasDerivAt_sin x).deriv
  rw [h0, Finset.sum_empty, zero_sub, hd]
  ring

/-- Viscosity-normalized forcing `F(x) / λ^2`, uniformly bounded as `λ → 0` and satisfying
`errorRemainderForcing n (lam^2) x = lam^2 * scaledErrorForcing n lam x`. -/
def scaledErrorForcing (n : ℕ) (lam x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
      ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
    deriv (deriv (approxSol n)) x

theorem scaledErrorForcing_def (n : ℕ) (lam : ℝ) :
    scaledErrorForcing n lam = fun x ↦
      (∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
        deriv (deriv (approxSol n)) x := by
  ext x; rw [scaledErrorForcing]

theorem scaledErrorForcing_apply (n : ℕ) (lam x : ℝ) :
    scaledErrorForcing n lam x =
      (∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
        deriv (deriv (approxSol n)) x := by
  rw [scaledErrorForcing]

theorem errorRemainderForcing_eq_sq_mul_scaled (n : ℕ) (lam x : ℝ) :
    errorRemainderForcing n (lam ^ 2) x = lam ^ 2 * scaledErrorForcing n lam x := by
  rw [errorRemainderForcing_apply, scaledErrorForcing_apply, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
  rw [Nat.add_sub_cancel, pow_succ']
  ring

theorem scaledErrorForcing_zero (lam x : ℝ) :
    scaledErrorForcing 0 lam x = -Real.cos x := by
  rw [scaledErrorForcing_apply]
  have h0 : Finset.Icc 1 0 = ∅ := by simp
  have hd : deriv (deriv (approxSol 0)) x = Real.cos x := by
    have hd1 : deriv (approxSol 0) = Real.sin := by
      rw [approxSol_zero, deriv_approxBase_eq]
    rw [hd1]
    exact (Real.hasDerivAt_sin x).deriv
  rw [h0, Finset.sum_empty, zero_sub, hd]

theorem contDiff_scaledErrorForcing (n : ℕ) (lam : ℝ) :
    ContDiff ℝ ∞ (scaledErrorForcing n lam) := by
  rw [scaledErrorForcing_def]
  have h1 : ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
      ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) := by
    refine ContDiff.sum fun k _ ↦ contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
    have hd : ContDiff ℝ ∞ (deriv (approxSol (n + k - i))) :=
      (contDiff_infty_iff_deriv.mp (contDiff_approxSol (n + k - i))).2
    exact (contDiff_approxSol i).mul hd
  have h2 : ContDiff ℝ ∞ (fun x ↦ deriv (deriv (approxSol n)) x) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (contDiff_approxSol n)).2).2
  exact h1.sub h2

theorem periodic_scaledErrorForcing (n : ℕ) (lam : ℝ) :
    Function.Periodic (scaledErrorForcing n lam) (2 * π) := by
  intro x
  rw [scaledErrorForcing_apply, scaledErrorForcing_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [periodic_approxSol i x, periodic_deriv_approxSol (n + k - i) x]
  · rw [periodic_deriv_deriv_approxSol n x]

private lemma errorRemainderForcing_symm_deriv (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) *
        ∑ i ∈ Finset.Icc k n, approxSol i y * approxSol (n + k - i) y)
      (∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) x := by
  have hd : ∀ m : ℕ, Differentiable ℝ (approxSol m) := fun m ↦
    (contDiff_approxSol m).differentiable (by simp)
  have hraw : HasDerivAt (fun y ↦ ∑ i ∈ Finset.Icc k n, approxSol i y * approxSol (n + k - i) y)
      (∑ i ∈ Finset.Icc k n, (deriv (approxSol i) x * approxSol (n + k - i) x +
        approxSol i x * deriv (approxSol (n + k - i)) x)) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact ((hd i x).hasDerivAt).mul ((hd (n + k - i) x).hasDerivAt)
  have hsym : (∑ i ∈ Finset.Icc k n, deriv (approxSol i) x * approxSol (n + k - i) x) =
      ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x := by
    refine Finset.sum_bij (fun i _ ↦ n + k - i)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢; omega
    · rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · rw [Finset.mem_Icc] at hj
      exact ⟨n + k - j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · rw [Finset.mem_Icc] at hi
      rw [show n + k - (n + k - i) = i by omega, mul_comm]
  rw [Finset.sum_add_distrib, hsym, ← two_mul] at hraw
  exact (hraw.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

theorem integral_scaledErrorForcing_two_pi (n : ℕ) (lam : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), scaledErrorForcing n lam x = 0 := by
  let G : ℝ → ℝ := fun x ↦
    (∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) * ((1 / 2 : ℝ) *
        ∑ i ∈ Finset.Icc k n, approxSol i x * approxSol (n + k - i) x)) -
      deriv (approxSol n) x
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (scaledErrorForcing n lam x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ ∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) * ((1 / 2 : ℝ) *
          ∑ i ∈ Finset.Icc k n, approxSol i y * approxSol (n + k - i) y))
        (∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) x := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (errorRemainderForcing_symm_deriv n k x).const_mul ((lam ^ 2) ^ (k - 1))
    have hdn : Differentiable ℝ (deriv (approxSol n)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_approxSol n)).2.differentiable (by simp)
    simpa only [scaledErrorForcing_apply] using h1.fun_sub (hdn x).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
    ((contDiff_scaledErrorForcing n lam).continuous.intervalIntegrable 0 (2 * π))]
  have hper : G (2 * π) = G 0 := by
    dsimp only [G]
    rw [show deriv (approxSol n) (2 * π) = deriv (approxSol n) 0 by
      simpa using periodic_deriv_approxSol n 0]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show approxSol i (2 * π) = approxSol i 0 by simpa using periodic_approxSol i 0,
      show approxSol (n + k - i) (2 * π) = approxSol (n + k - i) 0 by
        simpa using periodic_approxSol (n + k - i) 0]
  rw [hper, sub_self]

theorem scaledErrorForcing_uniform_bound (n : ℕ) :
    ∃ B > 0, ∀ {lam x : ℝ}, |lam| ≤ 1 → |scaledErrorForcing n lam x| ≤ B := by
  have hbdd : ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ,
      |approxSol k x| ≤ C ∧ |deriv (approxSol k) x| ≤ C ∧
        |deriv (deriv (approxSol k)) x| ≤ C := by
    intro k
    obtain ⟨C0, hC0p, hC0⟩ :=
      periodic_abs_bound (contDiff_approxSol k).continuous (periodic_approxSol k)
    obtain ⟨C1, _, hC1⟩ := periodic_abs_bound
      (contDiff_infty_iff_deriv.mp (contDiff_approxSol k)).2.continuous (periodic_deriv_approxSol k)
    obtain ⟨C2, _, hC2⟩ := periodic_abs_bound
      (contDiff_infty_iff_deriv.mp
        (contDiff_infty_iff_deriv.mp (contDiff_approxSol k)).2).2.continuous
      (periodic_deriv_deriv_approxSol k)
    exact ⟨max C0 (max C1 C2), lt_max_of_lt_left hC0p, fun x ↦
      ⟨(hC0 x).trans (le_max_left _ _),
       (hC1 x).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hC2 x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  choose C hCp hC using hbdd
  let M : ℝ := ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k n, C i * C (n + k - i)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hCp i).le (hCp (n + k - i)).le
  have hCn_pos : 0 < C n := hCp n
  refine ⟨M + C n + 1, by linarith, fun {lam x} hlam ↦ ?_⟩
  have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hsum_le : |∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
        ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x| ≤ M := by
    calc |∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
            ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x|
        ≤ ∑ k ∈ Finset.Icc 1 n, |(lam ^ 2) ^ (k - 1) *
            ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k n, C i * C (n + k - i) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg lam)]
          calc (lam ^ 2) ^ (k - 1) *
                |∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x|
              ≤ 1 * ∑ i ∈ Finset.Icc k n, |approxSol i x * deriv (approxSol (n + k - i)) x| := by
                gcongr
                · exact pow_le_one₀ (sq_nonneg lam) hlam2
                · exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.Icc k n, C i * C (n + k - i) := by
                rw [one_mul]
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul (hC i x).1 (hC (n + k - i) x).2.1 (abs_nonneg _) (hCp i).le
  rw [scaledErrorForcing_apply]
  calc |(∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x) -
        deriv (deriv (approxSol n)) x|
      ≤ |∑ k ∈ Finset.Icc 1 n, (lam ^ 2) ^ (k - 1) *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x| +
        |deriv (deriv (approxSol n)) x| := abs_sub _ _
    _ ≤ M + C n := add_le_add hsum_le (hC n x).2.2
    _ ≤ M + C n + 1 := by linarith

/-- Normalized antiderivative `∫ t in 0..x, scaledErrorForcing n lam t` (`= (1/λ²) ∫_0^x F(t) dt`),
which equals `-sin x` at `n = 0` and has `d/dy [scaledErrorAntideriv n lam (λ² y)] = F(λ² y)`. -/
def scaledErrorAntideriv (n : ℕ) (lam x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, scaledErrorForcing n lam t

theorem scaledErrorAntideriv_def (n : ℕ) (lam : ℝ) :
    scaledErrorAntideriv n lam = fun x ↦ ∫ t in (0 : ℝ)..x, scaledErrorForcing n lam t := by
  ext x; rw [scaledErrorAntideriv]

theorem scaledErrorAntideriv_apply (n : ℕ) (lam x : ℝ) :
    scaledErrorAntideriv n lam x = ∫ t in (0 : ℝ)..x, scaledErrorForcing n lam t := by
  rw [scaledErrorAntideriv]

@[simp]
theorem scaledErrorAntideriv_zero_arg (n : ℕ) (lam : ℝ) :
    scaledErrorAntideriv n lam 0 = 0 := by
  rw [scaledErrorAntideriv_apply, intervalIntegral.integral_same]

theorem scaledErrorAntideriv_two_pi (n : ℕ) (lam : ℝ) :
    scaledErrorAntideriv n lam (2 * π) = 0 := by
  rw [scaledErrorAntideriv_apply, integral_scaledErrorForcing_two_pi]

theorem scaledErrorAntideriv_zero_order (lam x : ℝ) :
    scaledErrorAntideriv 0 lam x = -Real.sin x := by
  rw [scaledErrorAntideriv_apply]
  have hfn : (fun t ↦ scaledErrorForcing 0 lam t) = fun t ↦ -Real.cos t :=
    funext (scaledErrorForcing_zero lam)
  rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -Real.sin t) (fun t _ ↦ (Real.hasDerivAt_sin t).neg)
    (Real.continuous_cos.neg.intervalIntegrable 0 x)]
  simp

theorem hasDerivAt_scaledErrorAntideriv (n : ℕ) (lam x : ℝ) :
    HasDerivAt (scaledErrorAntideriv n lam) (scaledErrorForcing n lam x) x := by
  rw [scaledErrorAntideriv_def]
  exact ((contDiff_scaledErrorForcing n lam).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_scaledErrorAntideriv (n : ℕ) (lam : ℝ) :
    ContDiff ℝ ∞ (scaledErrorAntideriv n lam) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_scaledErrorAntideriv n lam x).differentiableAt, ?_⟩
  have hder : deriv (scaledErrorAntideriv n lam) = scaledErrorForcing n lam :=
    funext fun x ↦ (hasDerivAt_scaledErrorAntideriv n lam x).deriv
  rw [hder]
  exact contDiff_scaledErrorForcing n lam

theorem periodic_scaledErrorAntideriv (n : ℕ) (lam : ℝ) :
    Function.Periodic (scaledErrorAntideriv n lam) (2 * π) := by
  intro x
  rw [scaledErrorAntideriv_apply, scaledErrorAntideriv_apply]
  have hc := (contDiff_scaledErrorForcing n lam).continuous
  have hsplit : ∫ t in (0 : ℝ)..(x + 2 * π), scaledErrorForcing n lam t =
      (∫ t in (0 : ℝ)..(2 * π), scaledErrorForcing n lam t) +
        ∫ t in (2 * π)..(x + 2 * π), scaledErrorForcing n lam t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (2 * π)) (hc.intervalIntegrable (2 * π) (x + 2 * π))).symm
  have hshift : ∫ t in (2 * π)..(x + 2 * π), scaledErrorForcing n lam t =
      ∫ t in (0 : ℝ)..x, scaledErrorForcing n lam t := by
    have hs := intervalIntegral.integral_comp_add_right
      (scaledErrorForcing n lam) (2 * π) (a := (0 : ℝ)) (b := x)
    simp only [zero_add] at hs
    rw [← hs]
    exact intervalIntegral.integral_congr fun t _ ↦ periodic_scaledErrorForcing n lam t
  rw [hsplit, integral_scaledErrorForcing_two_pi, zero_add, hshift]

theorem scaledErrorAntideriv_uniform_bound (n : ℕ) :
    ∃ B > 0, ∀ {lam x : ℝ}, |lam| ≤ 1 → |scaledErrorAntideriv n lam x| ≤ B := by
  obtain ⟨B₀, hB₀, hB⟩ := scaledErrorForcing_uniform_bound n
  refine ⟨B₀ * (2 * π) + 1, by positivity, fun {lam x} hlam ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := (periodic_scaledErrorAntideriv n lam).exists_mem_Ico₀ Real.two_pi_pos x
  rw [hxx', scaledErrorAntideriv_apply]
  have h1 : |∫ t in (0 : ℝ)..x', scaledErrorForcing n lam t| ≤
      ∫ t in (0 : ℝ)..x', |scaledErrorForcing n lam t| :=
    intervalIntegral.abs_integral_le_integral_abs hx'.1
  have h2 : ∫ t in (0 : ℝ)..x', |scaledErrorForcing n lam t| ≤ ∫ _ in (0 : ℝ)..x', B₀ :=
    intervalIntegral.integral_mono_on hx'.1
      ((contDiff_scaledErrorForcing n lam).continuous.abs.intervalIntegrable 0 x')
      intervalIntegrable_const fun _ _ ↦ hB hlam
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have h3 : x' * B₀ ≤ B₀ * (2 * π) := by nlinarith [hx'.2.le]
  linarith

theorem scaledErrorAntideriv_dist_two_pi_le (n : ℕ) :
    ∃ B > 0, ∀ {lam x : ℝ}, |lam| ≤ 1 → x ∈ Icc (0 : ℝ) (2 * π) →
      |scaledErrorAntideriv n lam x| ≤ B * (2 * π - x) := by
  obtain ⟨B₀, hB₀, hB⟩ := scaledErrorForcing_uniform_bound n
  refine ⟨B₀, hB₀, fun {lam x} hlam hx ↦ ?_⟩
  have hsub : scaledErrorAntideriv n lam x =
      -∫ t in x..(2 * π), scaledErrorForcing n lam t := by
    rw [scaledErrorAntideriv_apply]
    have hc := (contDiff_scaledErrorForcing n lam).continuous
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (2 * π))
    rw [integral_scaledErrorForcing_two_pi] at hadd
    linarith
  rw [hsub, abs_neg]
  have h1 : |∫ t in x..(2 * π), scaledErrorForcing n lam t| ≤
      ∫ t in x..(2 * π), |scaledErrorForcing n lam t| :=
    intervalIntegral.abs_integral_le_integral_abs hx.2
  have h2 : ∫ t in x..(2 * π), |scaledErrorForcing n lam t| ≤ ∫ _ in x..(2 * π), B₀ :=
    intervalIntegral.integral_mono_on hx.2
      ((contDiff_scaledErrorForcing n lam).continuous.abs.intervalIntegrable x (2 * π))
      intervalIntegrable_const fun _ _ ↦ hB hlam
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith [h1, h2]

end ErrorForcingSection

/-! ### Trial Burgers identity and first-order / second-order ODE reductions -/

section BurgersAndOrderReduction

/-- Trial expansion `u^ε(x) = approxSum n ε x + ε^{n+1} * v(x / ε)` in Section 1 and Section 3. -/
def uTrial (n : ℕ) (ε : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  approxSum n ε x + ε ^ (n + 1) * v (x / ε)

theorem uTrial_def (n : ℕ) (ε : ℝ) (v : ℝ → ℝ) :
    uTrial n ε v = fun x ↦ approxSum n ε x + ε ^ (n + 1) * v (x / ε) := by
  ext x; rw [uTrial]

theorem uTrial_apply (n : ℕ) (ε : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    uTrial n ε v x = approxSum n ε x + ε ^ (n + 1) * v (x / ε) := by
  rw [uTrial]

theorem contDiff_uTrial {n : ℕ} {ε : ℝ} (v : ℝ → ℝ) {m : ℕ∞} (hv : ContDiff ℝ m v) :
    ContDiff ℝ m (uTrial n ε v) := by
  rw [uTrial_def]
  exact ((contDiff_approxSum n ε).of_le (by exact_mod_cast (le_top : m ≤ ⊤))).add
    (contDiff_const.mul (hv.comp (contDiff_id.div_const ε)))

theorem periodic_uTrial {n : ℕ} {ε : ℝ} (_hε : ε ≠ 0) {v : ℝ → ℝ}
    (hv : Function.Periodic v (2 * π / ε)) :
    Function.Periodic (uTrial n ε v) (2 * π) := by
  intro x
  rw [uTrial_apply, uTrial_apply, periodic_approxSum n ε x]
  have hdiv : (x + 2 * π) / ε = x / ε + 2 * π / ε := by ring
  rw [hdiv, hv (x / ε)]

private lemma approxSum_mul_deriv_decomp (n : ℕ) (ε x : ℝ) :
    approxSum n ε x * deriv (approxSum n ε) x =
      (∑ k ∈ Finset.range (n + 1), ε ^ k *
          ∑ i ∈ Finset.range (k + 1), approxSol i x * deriv (approxSol (k - i)) x) +
        ε ^ n * ∑ k ∈ Finset.Icc 1 n, ε ^ k *
          ∑ i ∈ Finset.Icc k n, approxSol i x * deriv (approxSol (n + k - i)) x := by
  rw [approxSum_apply, deriv_approxSum, Finset.sum_mul]
  have hleft : (∑ i ∈ Finset.range (n + 1), ε ^ i * approxSol i x *
        ∑ j ∈ Finset.range (n + 1), ε ^ j * deriv (approxSol j) x) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        ε ^ (p.1 + p.2) * (approxSol p.1 x * deriv (approxSol p.2) x) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  let term : ℕ × ℕ → ℝ := fun p ↦ ε ^ (p.1 + p.2) * (approxSol p.1 x * deriv (approxSol p.2) x)
  have hsplit : (∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), term p) =
      (∑ k ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 = k),
            term p) +
        ∑ k ∈ Finset.Icc 1 n,
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p ↦ p.1 + p.2 = n + k), term p := by
    have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Icc (n + 1) (2 * n)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Icc] at hb
      omega
    have hunion : Finset.range (n + 1) ∪ Finset.Icc (n + 1) (2 * n) = Finset.range (2 * n + 1) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    have hfib : (∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), term p) =
        ∑ m ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 = m),
            term p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
        (t := Finset.range (2 * n + 1))]
      intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]
      omega
    rw [hfib, ← hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_bij (fun m _ ↦ m - n) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun m hm ↦ ?_)
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · rw [Finset.mem_Icc] at hk
      exact ⟨n + k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · rw [Finset.mem_Icc] at hm
      rw [show n + (m - n) = m by omega]
  have hlow : ∀ k ∈ Finset.range (n + 1),
      (∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 = k),
          term p) =
        ε ^ k * ∑ i ∈ Finset.range (k + 1), approxSol i x * deriv (approxSol (k - i)) x := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_range]; omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      ext <;> omega
    · rw [Finset.mem_range] at hi
      refine ⟨(i, k - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      dsimp only [term]
      rw [hp.2, show p.2 = k - p.1 by omega]
  have hhi : ∀ k ∈ Finset.Icc 1 n,
      (∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 + p.2 = n + k),
          term p) =
        ε ^ n * (ε ^ k * ∑ i ∈ Finset.Icc k n,
          approxSol i x * deriv (approxSol (n + k - i)) x) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      ext <;> omega
    · rw [Finset.mem_Icc] at hi
      refine ⟨(i, n + k - i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      dsimp only [term]
      rw [hp.2, show p.2 = n + k - p.1 by omega, pow_add]
      ring
  rw [hleft, hsplit, Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhi, ← Finset.mul_sum]

private lemma approxSum_burgers_residual (n : ℕ) (ε x : ℝ) :
    approxSum n ε x * deriv (approxSum n ε) x - ε * deriv (deriv (approxSum n ε)) x -
        approxForcing x =
      ε ^ n * errorRemainderForcing n ε x := by
  rw [approxSum_mul_deriv_decomp n ε x, deriv_deriv_approxSum n ε x]
  have hlow : (∑ k ∈ Finset.range (n + 1), ε ^ k *
        ∑ i ∈ Finset.range (k + 1), approxSol i x * deriv (approxSol (k - i)) x) =
      approxForcing x + ∑ k ∈ Finset.range n, ε ^ (k + 1) * deriv (deriv (approxSol k)) x := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have h0 : ε ^ 0 * ∑ i ∈ Finset.range (0 + 1), approxSol i x * deriv (approxSol (0 - i)) x =
        approxForcing x := by
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, pow_zero, one_mul,
        approxSol_zero_apply, approxSol_zero, approxForcing_apply]
    rw [h0]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · rw [Finset.mem_Ico] at hk
      rw [approxSol_deriv_rec hk.1 x, show k - 1 + 1 = k by omega]
  have heps : ε * ∑ k ∈ Finset.range (n + 1), ε ^ k * deriv (deriv (approxSol k)) x =
      (∑ k ∈ Finset.range n, ε ^ (k + 1) * deriv (deriv (approxSol k)) x) +
        ε ^ n * (ε * deriv (deriv (approxSol n)) x) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']; ring
    · ring
  rw [hlow, heps, errorRemainderForcing_apply]
  ring

/-- Second-order error differential expression (`\eqref{4.2}` / `\eqref{6.2}`). -/
def errorSecondOrderLHS (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  -deriv (deriv v) y + lam ^ (2 * n + 2) * v y * deriv v y +
    approxSum n (lam ^ 2) (lam ^ 2 * y) * deriv v y +
    lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * v y +
    errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y)

theorem errorSecondOrderLHS_def (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) :
    errorSecondOrderLHS n lam v = fun y ↦
      -deriv (deriv v) y + lam ^ (2 * n + 2) * v y * deriv v y +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * deriv v y +
        lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * v y +
        errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y) := by
  ext y; rw [errorSecondOrderLHS]

theorem errorSecondOrderLHS_apply (n : ℕ) (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) :
    errorSecondOrderLHS n lam v y =
      -deriv (deriv v) y + lam ^ (2 * n + 2) * v y * deriv v y +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * deriv v y +
        lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * v y +
        errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y) := by
  rw [errorSecondOrderLHS]

theorem errorSecondOrderLHS_zero (lam : ℝ) (v : ℝ → ℝ) (y : ℝ) :
    errorSecondOrderLHS 0 lam v y =
      -deriv (deriv v) y + lam ^ 2 * v y * deriv v y -
        (2 + Real.cos (lam ^ 2 * y)) * deriv v y +
        lam ^ 2 * Real.sin (lam ^ 2 * y) * v y -
        lam ^ 2 * Real.cos (lam ^ 2 * y) := by
  rw [errorSecondOrderLHS_apply, Nat.mul_zero, zero_add, approxSum_zero, approxBase_apply,
    deriv_approxSum, Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, approxSol_zero,
    deriv_approxBase_eq, errorRemainderForcing_zero]
  ring

/-- Exact error-equation identity (`\eqref{a}`, `\eqref{b}`, `\eqref{4.1}`, `\eqref{6.1}`):
when `v` is differentiable in a neighborhood of `x / λ²` and `deriv v` is differentiable at
`x / λ²` (`λ ≠ 0`), `uTrial u'_Trial - λ² u''_Trial - f = (λ²)^n * errorSecondOrderLHS`. -/
theorem trial_burgers_eq {n : ℕ} {lam x : ℝ} (hlam : lam ≠ 0) {v : ℝ → ℝ}
    (hv : ∀ᶠ y in 𝓝 (x / lam ^ 2), DifferentiableAt ℝ v y)
    (hv' : DifferentiableAt ℝ (deriv v) (x / lam ^ 2)) :
    uTrial n (lam ^ 2) v x * deriv (uTrial n (lam ^ 2) v) x -
        lam ^ 2 * deriv (deriv (uTrial n (lam ^ 2) v)) x - approxForcing x =
      (lam ^ 2) ^ n * errorSecondOrderLHS n lam v (x / lam ^ 2) := by
  set ε : ℝ := lam ^ 2
  have hε : ε ≠ 0 := pow_ne_zero 2 hlam
  have hlin : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ y / ε) ε⁻¹ z := fun z ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const ε
  have hU_d : ∀ z : ℝ, DifferentiableAt ℝ (approxSum n ε) z := fun z ↦
    (hasDerivAt_approxSum n ε z).differentiableAt
  have hv_near : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ v (z / ε) :=
    (continuous_id.div_const ε).continuousAt.tendsto.eventually hv
  have hderiv_near : deriv (uTrial n ε v) =ᶠ[𝓝 x]
      fun z ↦ deriv (approxSum n ε) z + ε ^ n * deriv v (z / ε) := by
    filter_upwards [hv_near] with z hz
    have hv_c : HasDerivAt (v ∘ fun y : ℝ ↦ y / ε) (deriv v (z / ε) * ε⁻¹) z :=
      hz.hasDerivAt.comp z (hlin z)
    have hcomp : HasDerivAt (fun y : ℝ ↦ v (y / ε)) (deriv v (z / ε) * ε⁻¹) z := hv_c
    have heq : uTrial n ε v = fun y ↦ approxSum n ε y + ε ^ (n + 1) * v (y / ε) :=
      uTrial_def n ε v
    rw [heq]
    refine (((hU_d z).hasDerivAt.add (hcomp.const_mul (ε ^ (n + 1)))).congr_deriv ?_).deriv
    rw [pow_succ]
    field_simp [hε]
  have hderiv_x : deriv (uTrial n ε v) x = deriv (approxSum n ε) x + ε ^ n * deriv v (x / ε) :=
    hderiv_near.eq_of_nhds
  have hdv_c : HasDerivAt (deriv v ∘ fun y : ℝ ↦ y / ε) (deriv (deriv v) (x / ε) * ε⁻¹) x :=
    hv'.hasDerivAt.comp x (hlin x)
  have hU'_d : HasDerivAt (deriv (approxSum n ε)) (deriv (deriv (approxSum n ε)) x) x :=
    (hasDerivAt_deriv_approxSum n ε x).differentiableAt.hasDerivAt
  have hderiv2_base : HasDerivAt (fun z ↦ deriv (approxSum n ε) z + ε ^ n * deriv v (z / ε))
      (deriv (deriv (approxSum n ε)) x + ε ^ n * (deriv (deriv v) (x / ε) * ε⁻¹)) x :=
    hU'_d.fun_add (hdv_c.const_mul (ε ^ n))
  have hderiv2_x : deriv (deriv (uTrial n ε v)) x =
      deriv (deriv (approxSum n ε)) x + ε ^ n * (deriv (deriv v) (x / ε) * ε⁻¹) := by
    rw [hderiv_near.deriv_eq]
    exact hderiv2_base.deriv
  have heps_mul : ε * (ε ^ n * (deriv (deriv v) (x / ε) * ε⁻¹)) =
      ε ^ n * deriv (deriv v) (x / ε) := by
    field_simp [hε]
  have harg : lam ^ 2 * (x / lam ^ 2) = x := mul_div_cancel₀ x hε
  have hpow1 : ε ^ (n + 1) * ε ^ n = ε ^ n * lam ^ (2 * n + 2) := by
    have hp : lam ^ (2 * n + 2) = ε ^ (n + 1) := by
      dsimp only [ε]; rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring]
    rw [hp, mul_comm]
  have hres := approxSum_burgers_residual n ε x
  rw [uTrial_apply, hderiv_x, hderiv2_x, errorSecondOrderLHS_apply, harg]
  have heps_left : ε * (deriv (deriv (approxSum n ε)) x +
        ε ^ n * (deriv (deriv v) (x / ε) * ε⁻¹)) =
      ε * deriv (deriv (approxSum n ε)) x + ε ^ n * deriv (deriv v) (x / ε) := by
    rw [mul_add, heps_mul]
  rw [heps_left]
  calc (approxSum n ε x + ε ^ (n + 1) * v (x / ε)) *
          (deriv (approxSum n ε) x + ε ^ n * deriv v (x / ε)) -
        (ε * deriv (deriv (approxSum n ε)) x + ε ^ n * deriv (deriv v) (x / ε)) -
        approxForcing x
      = (approxSum n ε x * deriv (approxSum n ε) x -
            ε * deriv (deriv (approxSum n ε)) x - approxForcing x) +
          ε ^ n * (-deriv (deriv v) (x / ε)) +
          (ε ^ (n + 1) * ε ^ n) * (v (x / ε) * deriv v (x / ε)) +
          ε ^ n * (approxSum n ε x * deriv v (x / ε)) +
          ε ^ n * (ε * deriv (approxSum n ε) x * v (x / ε)) := by ring
    _ = ε ^ n * errorRemainderForcing n ε x + ε ^ n * (-deriv (deriv v) (x / ε)) +
          (ε ^ n * lam ^ (2 * n + 2)) * (v (x / ε) * deriv v (x / ε)) +
          ε ^ n * (approxSum n ε x * deriv v (x / ε)) +
          ε ^ n * (ε * deriv (approxSum n ε) x * v (x / ε)) := by rw [hres, hpow1]
    _ = ε ^ n * (-deriv (deriv v) (x / ε) + lam ^ (2 * n + 2) * v (x / ε) * deriv v (x / ε) +
          approxSum n ε x * deriv v (x / ε) + ε * deriv (approxSum n ε) x * v (x / ε) +
          errorRemainderForcing n ε x) := by ring

/-- First-order ODE right-hand side (`\eqref{4.4}` / `\eqref{6.4}`):
`v'(y) = errorFirstOrderRHS n lam x₀ y₀ y (v y)`. -/
def errorFirstOrderRHS (n : ℕ) (lam x₀ y₀ y w : ℝ) : ℝ :=
  (lam ^ (2 * n + 2) / 2) * w ^ 2 +
    approxSum n (lam ^ 2) (lam ^ 2 * y) * w +
    scaledErrorAntideriv n lam (lam ^ 2 * y) +
    y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀

theorem errorFirstOrderRHS_def (n : ℕ) (lam x₀ y₀ y : ℝ) :
    errorFirstOrderRHS n lam x₀ y₀ y = fun w ↦
      (lam ^ (2 * n + 2) / 2) * w ^ 2 +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * w +
        scaledErrorAntideriv n lam (lam ^ 2 * y) +
        y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀ := by
  ext w; rw [errorFirstOrderRHS]

theorem errorFirstOrderRHS_apply (n : ℕ) (lam x₀ y₀ y w : ℝ) :
    errorFirstOrderRHS n lam x₀ y₀ y w =
      (lam ^ (2 * n + 2) / 2) * w ^ 2 +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * w +
        scaledErrorAntideriv n lam (lam ^ 2 * y) +
        y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀ := by
  rw [errorFirstOrderRHS]

theorem errorFirstOrderRHS_zero (lam x₀ y₀ y w : ℝ) :
    errorFirstOrderRHS 0 lam x₀ y₀ y w =
      (lam ^ 2 / 2) * w ^ 2 - (2 + Real.cos (lam ^ 2 * y)) * w - Real.sin (lam ^ 2 * y) +
        y₀ - (lam ^ 2 / 2) * x₀ ^ 2 + 3 * x₀ := by
  rw [errorFirstOrderRHS_apply, Nat.mul_zero, zero_add, approxSum_zero, approxSum_zero,
    approxBase_apply, approxBase_apply, Real.cos_zero, scaledErrorAntideriv_zero_order]
  ring

@[simp]
theorem errorFirstOrderRHS_init (n : ℕ) (lam x₀ y₀ : ℝ) :
    errorFirstOrderRHS n lam x₀ y₀ 0 x₀ = y₀ := by
  rw [errorFirstOrderRHS_apply, mul_zero, scaledErrorAntideriv_zero_arg]
  ring

theorem periodic_errorFirstOrderRHS (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (x₀ y₀ y w : ℝ) :
    errorFirstOrderRHS n lam x₀ y₀ (y + 2 * π / lam ^ 2) w =
      errorFirstOrderRHS n lam x₀ y₀ y w := by
  have hmul : lam ^ 2 * (y + 2 * π / lam ^ 2) = lam ^ 2 * y + 2 * π := by
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    field_simp [hlam2]
  rw [errorFirstOrderRHS_apply, errorFirstOrderRHS_apply, hmul,
    periodic_approxSum n (lam ^ 2) (lam ^ 2 * y),
    periodic_scaledErrorAntideriv n lam (lam ^ 2 * y)]

theorem hasDerivAt_errorFirstOrderRHS_comp {n : ℕ} {lam x₀ y₀ y v' : ℝ} {v : ℝ → ℝ}
    (hv : HasDerivAt v v' y) :
    HasDerivAt (fun t ↦ errorFirstOrderRHS n lam x₀ y₀ t (v t))
      (lam ^ (2 * n + 2) * v y * v' +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * v' +
        lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * v y +
        errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y)) y := by
  have heq : (fun t ↦ errorFirstOrderRHS n lam x₀ y₀ t (v t)) =
      fun t ↦ (lam ^ (2 * n + 2) / 2) * (v t * v t) +
        approxSum n (lam ^ 2) (lam ^ 2 * t) * v t +
        scaledErrorAntideriv n lam (lam ^ 2 * t) +
        (y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
    ext t; rw [errorFirstOrderRHS_apply]; ring
  rw [heq]
  have hlin : HasDerivAt (fun t : ℝ ↦ lam ^ 2 * t) (lam ^ 2) y := by
    simpa using (hasDerivAt_id y).const_mul (lam ^ 2)
  have h1 : HasDerivAt (fun t ↦ (lam ^ (2 * n + 2) / 2) * (v t * v t))
      (lam ^ (2 * n + 2) * v y * v') y :=
    ((hv.mul hv).const_mul (lam ^ (2 * n + 2) / 2)).congr_deriv (by ring)
  have hU_c : HasDerivAt (approxSum n (lam ^ 2) ∘ fun t : ℝ ↦ lam ^ 2 * t)
      (deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * lam ^ 2) y :=
    ((hasDerivAt_approxSum n (lam ^ 2) (lam ^ 2 * y)).differentiableAt.hasDerivAt.comp y hlin)
  have h2 : HasDerivAt (fun t ↦ approxSum n (lam ^ 2) (lam ^ 2 * t) * v t)
      (deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * lam ^ 2 * v y +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * v') y :=
    hU_c.mul hv
  have hF_c : HasDerivAt (scaledErrorAntideriv n lam ∘ fun t : ℝ ↦ lam ^ 2 * t)
      (scaledErrorForcing n lam (lam ^ 2 * y) * lam ^ 2) y :=
    (hasDerivAt_scaledErrorAntideriv n lam (lam ^ 2 * y)).comp y hlin
  have hF_r : scaledErrorForcing n lam (lam ^ 2 * y) * lam ^ 2 =
      errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y) := by
    rw [errorRemainderForcing_eq_sq_mul_scaled]; ring
  refine (((h1.add h2).add hF_c).add_const _).congr_deriv ?_
  rw [hF_r]; ring

/-- Differentiating the first-order ODE `\eqref{4.4}` / `\eqref{6.4}` in a neighborhood of `y`
yields second-order differentiability and `\eqref{4.2}` / `\eqref{6.2}` at `y`. -/
theorem firstOrder_implies_secondOrder_at {n : ℕ} {lam x₀ y₀ y : ℝ} {v : ℝ → ℝ}
    (hv : ∀ᶠ t in 𝓝 y, HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ t (v t)) t) :
    HasDerivAt (deriv v)
        (lam ^ (2 * n + 2) * v y * deriv v y +
          approxSum n (lam ^ 2) (lam ^ 2 * y) * deriv v y +
          lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * v y +
          errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y)) y ∧
      errorSecondOrderLHS n lam v y = 0 := by
  have hvy : HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y := hv.self_of_nhds
  have hderiv_eq : deriv v =ᶠ[𝓝 y] fun t ↦ errorFirstOrderRHS n lam x₀ y₀ t (v t) :=
    hv.mono fun _ ht ↦ ht.deriv
  have hcomp := (hasDerivAt_errorFirstOrderRHS_comp hvy).congr_of_eventuallyEq hderiv_eq
  rw [← hvy.deriv] at hcomp
  refine ⟨hcomp, ?_⟩
  rw [errorSecondOrderLHS_apply, hcomp.deriv]
  ring

/-- Global first-order to second-order ODE equivalence (`\eqref{4.4}` -> `\eqref{4.2}` and
`\eqref{6.4}` -> `\eqref{6.2}`). -/
theorem firstOrder_implies_secondOrder_global {n : ℕ} {lam x₀ y₀ : ℝ} {v : ℝ → ℝ}
    (hv : ∀ y : ℝ, HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y) :
    ContDiff ℝ 2 v ∧ ∀ y : ℝ, errorSecondOrderLHS n lam v y = 0 := by
  have hcont_v : Continuous v := continuous_iff_continuousAt.mpr fun y ↦ (hv y).continuousAt
  have hderiv_v : deriv v = fun y ↦ errorFirstOrderRHS n lam x₀ y₀ y (v y) :=
    funext fun y ↦ (hv y).deriv
  have hcont_deriv : Continuous (deriv v) := by
    rw [hderiv_v]
    have hc1 : Continuous (approxSum n (lam ^ 2)) := (contDiff_approxSum n (lam ^ 2)).continuous
    have hc2 : Continuous (scaledErrorAntideriv n lam) :=
      (contDiff_scaledErrorAntideriv n lam).continuous
    unfold errorFirstOrderRHS
    fun_prop
  have hdiff_deriv : ∀ y : ℝ, DifferentiableAt ℝ (deriv v) y := fun y ↦
    (firstOrder_implies_secondOrder_at (Filter.Eventually.of_forall hv)).1.differentiableAt
  have hderiv2_eq : deriv (deriv v) = fun y ↦
      lam ^ (2 * n + 2) * v y * deriv v y +
        approxSum n (lam ^ 2) (lam ^ 2 * y) * deriv v y +
        lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) * v y +
        errorRemainderForcing n (lam ^ 2) (lam ^ 2 * y) :=
    funext fun y ↦ (firstOrder_implies_secondOrder_at (Filter.Eventually.of_forall hv)).1.deriv
  have hcont_deriv2 : Continuous (deriv (deriv v)) := by
    rw [hderiv2_eq]
    have hcU : Continuous (approxSum n (lam ^ 2)) := (contDiff_approxSum n (lam ^ 2)).continuous
    have hcU' : Continuous (deriv (approxSum n (lam ^ 2))) :=
      (contDiff_infty_iff_deriv.mp (contDiff_approxSum n (lam ^ 2))).2.continuous
    have hcF : Continuous (scaledErrorForcing n lam) :=
      (contDiff_scaledErrorForcing n lam).continuous
    simp_rw [errorRemainderForcing_eq_sq_mul_scaled]
    have hcont_Ucomp : Continuous fun y : ℝ ↦ approxSum n (lam ^ 2) (lam ^ 2 * y) :=
      hcU.comp (continuous_const.mul continuous_id)
    have hcont_U'comp : Continuous fun y : ℝ ↦ deriv (approxSum n (lam ^ 2)) (lam ^ 2 * y) :=
      hcU'.comp (continuous_const.mul continuous_id)
    have hcont_Fcomp : Continuous fun y : ℝ ↦ scaledErrorForcing n lam (lam ^ 2 * y) :=
      hcF.comp (continuous_const.mul continuous_id)
    exact ((((continuous_const.mul hcont_v).mul hcont_deriv).add (hcont_Ucomp.mul hcont_deriv)).add
      ((continuous_const.mul hcont_U'comp).mul hcont_v)).add (continuous_const.mul hcont_Fcomp)
  have hcd2 : ContDiff ℝ 2 v := by
    rw [show (2 : ℕ∞ω) = (1 + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hv y).differentiableAt, by simp, ?_⟩
    exact contDiff_one_iff_deriv.mpr ⟨hdiff_deriv, hcont_deriv2⟩
  exact ⟨hcd2, fun y ↦
    (firstOrder_implies_secondOrder_at (Filter.Eventually.of_forall hv)).2⟩

/-- Integrating `\eqref{4.3}` / `\eqref{6.3}` recovers `\eqref{4.4}` / `\eqref{6.4}` on `[0, T]`. -/
theorem secondOrder_implies_firstOrder {n : ℕ} {lam x₀ y₀ T : ℝ} (_hT : 0 ≤ T) {v : ℝ → ℝ}
    (hv0 : v 0 = x₀) (hdv0 : deriv v 0 = y₀)
    (hv_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ v t)
    (hdv_cont : ContinuousOn (deriv v) (Icc 0 T))
    (hdv_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv v) t)
    (hode : ∀ t ∈ Ioo 0 T, errorSecondOrderLHS n lam v t = 0) :
    ∀ t ∈ Icc 0 T, deriv v t = errorFirstOrderRHS n lam x₀ y₀ t (v t) := by
  let g : ℝ → ℝ := fun t ↦ errorFirstOrderRHS n lam x₀ y₀ t (v t) - deriv v t
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have hv_c : ContinuousOn v (Icc 0 T) := fun t ht ↦
      (hv_diff t ht).continuousAt.continuousWithinAt
    have hc1 : Continuous (approxSum n (lam ^ 2)) := (contDiff_approxSum n (lam ^ 2)).continuous
    have hc2 : Continuous (scaledErrorAntideriv n lam) :=
      (contDiff_scaledErrorAntideriv n lam).continuous
    have hrhs_c : ContinuousOn (fun t ↦ errorFirstOrderRHS n lam x₀ y₀ t (v t)) (Icc 0 T) := by
      rw [show (fun t ↦ errorFirstOrderRHS n lam x₀ y₀ t (v t)) =
          fun t ↦ (lam ^ (2 * n + 2) / 2) * (v t) ^ 2 +
            approxSum n (lam ^ 2) (lam ^ 2 * t) * v t +
            scaledErrorAntideriv n lam (lam ^ 2 * t) +
            (y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) by
          ext t; rw [errorFirstOrderRHS_apply]; ring]
      exact ((((continuousOn_const.mul (hv_c.pow 2)).add
        ((hc1.comp (continuous_const.mul continuous_id)).continuousOn.mul hv_c)).add
        (hc2.comp (continuous_const.mul continuous_id)).continuousOn).add continuousOn_const)
    exact hrhs_c.sub hdv_cont
  have hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g 0 t := fun t ht ↦ by
    have hcomp := hasDerivAt_errorFirstOrderRHS_comp (n := n) (lam := lam) (x₀ := x₀) (y₀ := y₀)
      (hv_diff t (Ioo_subset_Icc_self ht)).hasDerivAt
    have hsub := hcomp.fun_sub (hdv_diff t ht).hasDerivAt
    have heq0 : lam ^ (2 * n + 2) * v t * deriv v t +
          approxSum n (lam ^ 2) (lam ^ 2 * t) * deriv v t +
          lam ^ 2 * deriv (approxSum n (lam ^ 2)) (lam ^ 2 * t) * v t +
          errorRemainderForcing n (lam ^ 2) (lam ^ 2 * t) - deriv (deriv v) t = 0 := by
      have ho := hode t ht
      rw [errorSecondOrderLHS_apply] at ho
      linarith
    exact hsub.congr_deriv heq0
  have hg0 : g 0 = 0 := by
    simp only [g, hv0, hdv0, errorFirstOrderRHS_init, sub_self]
  have hg_zero : ∀ t ∈ Icc 0 T, g t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
    · simpa [← ht0] using hg0
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos
        (hg_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hg_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hdiv : (g t - g 0) / (t - 0) = 0 := hξ.symm
      rw [div_eq_zero_iff] at hdiv
      rcases hdiv with h | h <;> linarith
  intro t ht
  linarith [hg_zero t ht]

/-- Equivalence between `v(2π / λ²) = v(0) = x₀` and the shooting defect
`\eqref{4.6}` / `\eqref{6.6}`. -/
theorem periodic_boundary_defect {n : ℕ} {lam x₀ y₀ : ℝ} (hlam : lam ≠ 0) {v : ℝ → ℝ}
    (hvL : deriv v (2 * π / lam ^ 2) =
      errorFirstOrderRHS n lam x₀ y₀ (2 * π / lam ^ 2) (v (2 * π / lam ^ 2))) :
    -deriv v (2 * π / lam ^ 2) + (lam ^ (2 * n + 2) / 2) * v (2 * π / lam ^ 2) ^ 2 + y₀ -
        (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 =
      -approxSum n (lam ^ 2) 0 * (v (2 * π / lam ^ 2) - x₀) := by
  have hmul : lam ^ 2 * (2 * π / lam ^ 2) = 2 * π := mul_div_cancel₀ (2 * π) (pow_ne_zero 2 hlam)
  rw [hvL, errorFirstOrderRHS_apply, hmul, scaledErrorAntideriv_two_pi,
    show approxSum n (lam ^ 2) (2 * π) = approxSum n (lam ^ 2) 0 by
      simpa using periodic_approxSum n (lam ^ 2) 0]
  ring

end BurgersAndOrderReduction

end Papers.arxiv_2608_05677

end
