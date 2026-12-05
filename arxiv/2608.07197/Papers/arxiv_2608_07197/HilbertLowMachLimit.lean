module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.KineticEstimate1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Formal Low-Mach and Fluid Hilbert Limit in 1D-1V

Formalization of Proposition `prop2.3` (`\eqref{eq:hilbert_expansions}`, `\eqref{eq:M0:1}`--
`\eqref{eq:M0:5b}`) and the Boltzmann-relation and Lagrange-multiplier corollaries from Section
2.4.2 of `arXiv:2608.07197` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `hilbertSeries`: Hilbert power series `∑' k, (M^2)^k * c k` in powers of `M^2`.
- `hilbertSeries_eq_add_tail`, `tendsto_hilbertSeries_zero`, `tendsto_hilbertSeries_div_sq`,
  `hilbertSeries_deriv_eq`: series truncation, `O(M^4)` remainder bounds, and termwise
  differentiation.
- `prop2_3_hilbert_asymptotics`, `prop2_3_hilbert_hasSum`: rigorous derivation of
  `SolvesHilbertLimit1D` from `SolvesMicroMacro1D` and `lem_ge_estimate_1d` under `κ / M^2 → 0`.
- `hilbertLimit_boltzmann_iff`, `hilbertLimit_lagrange_poisson`, `hilbertLimit_lam_zero_iff`:
  equivalence between the leading-order force balance `\eqref{eq:M0:2}` and the exponential
  Boltzmann law, plus the `(n_1, φ_1)` Poisson Lagrange-multiplier and `λ = 0` specializations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open MeasureTheory Filter Real Topology

section HilbertSeries

/-- Power series in powers of `M^2`: `∑' k : ℕ, (M^2)^k * c k` (`\eqref{eq:hilbert_expansions}`).
-/
noncomputable def hilbertSeries (c : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑' k : ℕ, (M ^ 2) ^ k * c k

theorem hilbertSeries_def (c : ℕ → ℝ) :
    hilbertSeries c = fun M ↦ ∑' k : ℕ, (M ^ 2) ^ k * c k :=
  funext fun _ ↦ by rw [hilbertSeries]

@[simp, grind =]
theorem hilbertSeries_apply (c : ℕ → ℝ) (M : ℝ) :
    hilbertSeries c M = ∑' k : ℕ, (M ^ 2) ^ k * c k := by
  rw [hilbertSeries]

/-- Summability of a `hilbertSeries` for `|M| ≤ R` from absolute summability at radius `R`. -/
theorem summable_hilbertSeries_of_le {c : ℕ → ℝ} {R M : ℝ}
    (hsum : Summable (fun k : ℕ ↦ (R ^ 2) ^ k * |c k|)) (hM : |M| ≤ R) :
    Summable (fun k : ℕ ↦ (M ^ 2) ^ k * c k) := by
  have hM2 : M ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg M, sq_abs M, sq_abs R]
  refine hsum.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg M) hM2 k) (abs_nonneg _)

/-- Exact truncation `∑' k, (M^2)^k c_k = c_0 + M^2 c_1 + M^4 ∑' m, (M^2)^m c_{m+2}` together with
a uniform `M`-independent tail bound on `|M| ≤ R`. -/
theorem hilbertSeries_eq_add_tail {c : ℕ → ℝ} {R M : ℝ}
    (hsum : Summable (fun k : ℕ ↦ (R ^ 2) ^ k * |c k|)) (hM : |M| ≤ R) :
    hilbertSeries c M = c 0 + M ^ 2 * c 1 + M ^ 4 * ∑' m : ℕ, (M ^ 2) ^ m * c (m + 2) ∧
      |∑' m : ℕ, (M ^ 2) ^ m * c (m + 2)| ≤ ∑' m : ℕ, (R ^ 2) ^ m * |c (m + 2)| := by
  have hM_sum := summable_hilbertSeries_of_le hsum hM
  have h0 := hM_sum.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
    at h0
  have htail : (fun m : ℕ ↦ (M ^ 2) ^ (m + 2) * c (m + 2)) =
      fun m : ℕ ↦ M ^ 4 * ((M ^ 2) ^ m * c (m + 2)) := funext fun m ↦ by
    rw [pow_add]; ring
  rw [htail, tsum_mul_left] at h0
  refine ⟨by rw [hilbertSeries_apply, ← h0], ?_⟩
  have hR_tail : Summable (fun m : ℕ ↦ (R ^ 2) ^ m * |c (m + 2)|) := by
    have hR2 := (summable_nat_add_iff 2).mpr hsum
    have hR2pos : 0 ≤ R ^ 2 := sq_nonneg R
    have hR4_nn : 0 ≤ R ^ 4 := by positivity
    by_cases hR0 : R = 0
    · subst hR0
      exact (summable_nat_add_iff 1).mp
        ((summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))).congr fun m ↦ by simp)
    · have hmul : (fun m : ℕ ↦ (R ^ 2) ^ (m + 2) * |c (m + 2)|) =
          fun m : ℕ ↦ R ^ 4 * ((R ^ 2) ^ m * |c (m + 2)|) := funext fun m ↦ by
        rw [pow_add]; ring
      rw [hmul] at hR2
      exact (summable_mul_left_iff (pow_ne_zero 4 hR0)).mp hR2
  have hM_tail_abs : Summable (fun m : ℕ ↦ ‖(M ^ 2) ^ m * c (m + 2)‖) := by
    have hM2 : M ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg M, sq_abs M, sq_abs R]
    refine hR_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg M) hM2 m) (abs_nonneg _)
  calc |∑' m : ℕ, (M ^ 2) ^ m * c (m + 2)|
      = ‖∑' m : ℕ, (M ^ 2) ^ m * c (m + 2)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖(M ^ 2) ^ m * c (m + 2)‖ := norm_tsum_le_tsum_norm hM_tail_abs
    _ ≤ ∑' m : ℕ, (R ^ 2) ^ m * |c (m + 2)| := hM_tail_abs.tsum_le_tsum (fun m ↦ by
        have hM2 : M ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg M, sq_abs M, sq_abs R]
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg M) hM2 m) (abs_nonneg _))
        hR_tail

/-- Leading-order convergence `hilbertSeries c (M k) → c 0` as `M k → 0`. -/
theorem tendsto_hilbertSeries_zero {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ (R ^ 2) ^ k * |c k|))
    {M : ℕ → ℝ} (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun k ↦ hilbertSeries c (M k)) atTop (𝓝 (c 0)) := by
  let C : ℝ := |c 1| + R ^ 2 * ∑' m : ℕ, (R ^ 2) ^ m * |c (m + 2)|
  have hsmall : ∀ᶠ k in atTop, |M k| ≤ R := by
    have hlt := hM0.eventually (Metric.ball_mem_nhds 0 hR)
    filter_upwards [hlt] with k hk
    simpa [Real.dist_eq] using hk.le
  have hbd : ∀ᶠ k in atTop, |hilbertSeries c (M k) - c 0| ≤ (M k) ^ 2 * C := by
    filter_upwards [hsmall] with k hk
    obtain ⟨heq, htail⟩ := hilbertSeries_eq_add_tail hsum hk
    have hM2_le : (M k) ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg (M k), sq_abs (M k), sq_abs R]
    calc |hilbertSeries c (M k) - c 0|
        = |(M k) ^ 2 * (c 1 + (M k) ^ 2 * ∑' m : ℕ, ((M k) ^ 2) ^ m * c (m + 2))| := by
          congr 1; rw [heq]; ring
      _ = (M k) ^ 2 * |c 1 + (M k) ^ 2 * ∑' m : ℕ, ((M k) ^ 2) ^ m * c (m + 2)| := by
          rw [abs_mul, abs_pow, sq_abs]
      _ ≤ (M k) ^ 2 * (|c 1| + (M k) ^ 2 * |∑' m : ℕ, ((M k) ^ 2) ^ m * c (m + 2)|) := by
          gcongr; refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_pow, sq_abs]
      _ ≤ (M k) ^ 2 * C := by
          dsimp only [C]; gcongr
  have hlim0 : Tendsto (fun k ↦ (M k) ^ 2 * C) atTop (𝓝 0) := by
    simpa using ((hM0.pow 2).mul tendsto_const_nhds : Tendsto (fun k ↦ (M k) ^ 2 * C) atTop
      (𝓝 (0 ^ 2 * C)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hbd.mono fun k hk ↦ by simpa only [Real.norm_eq_abs] using hk)

/-- First-order Hilbert quotient `(hilbertSeries c (M k) - c 0) / (M k)^2 → c 1` as `M k → 0`. -/
theorem tendsto_hilbertSeries_div_sq {c : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable (fun k : ℕ ↦ (R ^ 2) ^ k * |c k|))
    {M : ℕ → ℝ} (hM_ne : ∀ k, M k ≠ 0) (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun k ↦ (hilbertSeries c (M k) - c 0) / (M k) ^ 2) atTop (𝓝 (c 1)) := by
  let C : ℝ := ∑' m : ℕ, (R ^ 2) ^ m * |c (m + 2)|
  have hsmall : ∀ᶠ k in atTop, |M k| ≤ R := by
    have hlt := hM0.eventually (Metric.ball_mem_nhds 0 hR)
    filter_upwards [hlt] with k hk
    simpa [Real.dist_eq] using hk.le
  have hbd : ∀ᶠ k in atTop,
      |(hilbertSeries c (M k) - c 0) / (M k) ^ 2 - c 1| ≤ (M k) ^ 2 * C := by
    filter_upwards [hsmall] with k hk
    obtain ⟨heq, htail⟩ := hilbertSeries_eq_add_tail hsum hk
    have hq : (hilbertSeries c (M k) - c 0) / (M k) ^ 2 - c 1 =
        (M k) ^ 2 * ∑' m : ℕ, ((M k) ^ 2) ^ m * c (m + 2) := by
      rw [heq]; field_simp [hM_ne k]; ring
    rw [hq, abs_mul, abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left htail (sq_nonneg _)
  have hlim0 : Tendsto (fun k ↦ (M k) ^ 2 * C) atTop (𝓝 0) := by
    simpa using ((hM0.pow 2).mul tendsto_const_nhds : Tendsto (fun k ↦ (M k) ^ 2 * C) atTop
      (𝓝 (0 ^ 2 * C)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hbd.mono fun k hk ↦ by simpa only [Real.norm_eq_abs] using hk)

/-- Termwise differentiation `∂_y (∑' j, (M^2)^j c_j(y)) = ∑' j, (M^2)^j ∂_y c_j(y)` under
uniform summable derivative bounds `(R^2)^j B_j` on `|M| ≤ R`. -/
theorem hilbertSeries_deriv_eq {c : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {R M y₀ : ℝ}
    (hsum0 : Summable (fun j : ℕ ↦ (R ^ 2) ^ j * |c j y₀|))
    (hsum1 : Summable (fun j : ℕ ↦ (R ^ 2) ^ j * B j))
    (hdiff : ∀ j : ℕ, Differentiable ℝ (c j))
    (hbd : ∀ j : ℕ, ∀ y : ℝ, |deriv (c j) y| ≤ B j) (hM : |M| ≤ R) (x : ℝ) :
    deriv (fun y ↦ hilbertSeries (fun j ↦ c j y) M) x =
      hilbertSeries (fun j ↦ deriv (c j) x) M := by
  have hM2 : M ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg M, sq_abs M, sq_abs R]
  have h_pt0 : Summable (fun j : ℕ ↦ (M ^ 2) ^ j * c j y₀) :=
    summable_hilbertSeries_of_le hsum0 hM
  have h_deriv : ∀ j : ℕ, ∀ y : ℝ, ‖deriv (fun z ↦ (M ^ 2) ^ j * c j z) y‖ ≤ (R ^ 2) ^ j * B j :=
    fun j y ↦ by
      rw [deriv_const_mul _ (hdiff j y), Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg M) hM2 j) (hbd j y) (abs_nonneg _)
        (pow_nonneg (sq_nonneg _) j)
  have hdiffM : ∀ j : ℕ, Differentiable ℝ (fun z ↦ (M ^ 2) ^ j * c j z) :=
    fun j ↦ (hdiff j).const_mul _
  simp only [hilbertSeries_apply]
  rw [deriv_tsum_apply hsum1 hdiffM h_deriv h_pt0 x]
  exact tsum_congr fun j ↦ deriv_const_mul _ (hdiff j x)

end HilbertSeries

section AsymptoticsProp23

private lemma tendsto_mul_div_sq {A B M : ℕ → ℝ} {a0 a1 b0 b1 : ℝ}
    (hA1 : Tendsto (fun k ↦ (A k - a0) / (M k) ^ 2) atTop (𝓝 a1))
    (hB0 : Tendsto B atTop (𝓝 b0)) (hB1 : Tendsto (fun k ↦ (B k - b0) / (M k) ^ 2) atTop (𝓝 b1)) :
    Tendsto (fun k ↦ (A k * B k - a0 * b0) / (M k) ^ 2) atTop (𝓝 (a1 * b0 + a0 * b1)) := by
  have heq : (fun k ↦ (A k * B k - a0 * b0) / (M k) ^ 2) =
      fun k ↦ ((A k - a0) / (M k) ^ 2) * B k + a0 * ((B k - b0) / (M k) ^ 2) := by
    funext k; ring
  rw [heq]
  exact (hA1.mul hB0).add (tendsto_const_nhds.mul hB1)

/-- Proposition 2.3 (`prop2.3`, `\eqref{eq:M0:1}`--`\eqref{eq:M0:5b}`): combining
`SolvesMicroMacro1D` with the rigorous kinetic estimate `lem_ge_estimate_1d` under `κ / M^2 → 0`
and asymptotic Hilbert expansion matching up to order `M^2` yields a solution to
`SolvesHilbertLimit1D` with `g_e → 0` and `∂_x ⟨v^2 g_e⟩ = o(M^2)`. -/
theorem prop2_3_hilbert_asymptotics {lam eta T0 nStar nuStar Mmax Bn Bu Bphi Bnu Bg : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hnuStar : 0 < nuStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn)
    (hBu : 0 ≤ Bu) (hBphi : 0 ≤ Bphi) (hBnu : 0 ≤ Bnu) (hBg : 0 ≤ Bg)
    {M kappa : ℕ → ℝ} {nE uE phi : ℕ → ℝ → ℝ → ℝ} {gE : ℕ → ℝ → ℝ → ℝ → ℝ}
    {nuEE : ℕ → ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    {n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ}
    (hM_ne : ∀ k, M k ≠ 0) (hM_le : ∀ k, |M k| ≤ Mmax) (hM_zero : Tendsto M atTop (𝓝 0))
    (hkm : Tendsto (fun k ↦ kappa k / (M k) ^ 2) atTop (𝓝 0))
    (hsol : ∀ k, SolvesMicroMacro1D (M k) lam eta (kappa k) T0
      (nE k) (uE k) (phi k) (gE k) (nuEE k) nI)
    (hzm : ∀ k, HasZeroMoments1D (gE k))
    (hn_cd : ∀ k t, ContDiff ℝ 2 (nE k t)) (hn_lo : ∀ k t x, nStar ≤ nE k t x)
    (hn_bd : ∀ k t x, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (nE k t) x‖ ≤ Bn)
    (hu_cd : ∀ k t, ContDiff ℝ 3 (uE k t))
    (hu_bd : ∀ k t x, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (uE k t) x‖ ≤ Bu)
    (hphi_cd : ∀ k t, ContDiff ℝ 3 (phi k t))
    (hphi_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m (phi k t) x‖ ≤ Bphi)
    (hnu_cd : ∀ k t, ContDiff ℝ 2 (nuEE k t)) (hnu_lo : ∀ k t x, nuStar ≤ nuEE k t x)
    (hnu_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m (nuEE k t) x‖ ≤ Bnu)
    (hG_cd : ∀ k t, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gE k t p.1 p.2))
    (hdt_cd : ∀ k t, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t))
    (hG_bd : ∀ k t x v, ∀ m ≤ 3,
      (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ gE k t p.1 p.2) (x, v)‖ ≤ Bg)
    (hdt_bd : ∀ k t x v, ∀ m ≤ 2, (1 + v ^ 2) ^ 4 *
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t) (x, v)‖ ≤ Bg)
    (hdt_n : ∀ t x, Tendsto (fun k ↦ deriv (fun τ ↦ nE k τ x) t) atTop
      (𝓝 (deriv (fun τ ↦ n0 τ x) t)))
    (hdx_nu : ∀ t x, Tendsto (fun k ↦ deriv (fun y ↦ nE k t y * uE k t y) x) atTop
      (𝓝 (deriv (fun y ↦ n0 t y * u0 t y) x)))
    (hmom_lim : ∀ t x, Tendsto
      (fun k ↦ deriv (fun τ ↦ nE k τ x * uE k τ x) t + deriv (fun y ↦ nE k t y * uE k t y ^ 2) x)
      atTop (𝓝 (deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x)))
    (hn_0 : ∀ t x, Tendsto (fun k ↦ nE k t x) atTop (𝓝 (n0 t x)))
    (hn_1 : ∀ t x, Tendsto (fun k ↦ (nE k t x - n0 t x) / (M k) ^ 2) atTop (𝓝 (n1 t x)))
    (hdn_0 : ∀ t x, Tendsto (fun k ↦ deriv (nE k t) x) atTop (𝓝 (deriv (n0 t) x)))
    (hdn_1 : ∀ t x, Tendsto (fun k ↦ (deriv (nE k t) x - deriv (n0 t) x) / (M k) ^ 2) atTop
      (𝓝 (deriv (n1 t) x)))
    (hdphi_0 : ∀ t x, Tendsto (fun k ↦ deriv (phi k t) x) atTop (𝓝 (deriv (phi0 t) x)))
    (hdphi_1 : ∀ t x, Tendsto (fun k ↦ (deriv (phi k t) x - deriv (phi0 t) x) / (M k) ^ 2) atTop
      (𝓝 (deriv (phi1 t) x)))
    (hd2phi_0 : ∀ t x, Tendsto (fun k ↦ deriv (deriv (phi k t)) x) atTop
      (𝓝 (deriv (deriv (phi0 t)) x)))
    (hd2phi_1 : ∀ t x, Tendsto
      (fun k ↦ (deriv (deriv (phi k t)) x - deriv (deriv (phi0 t)) x) / (M k) ^ 2) atTop
      (𝓝 (deriv (deriv (phi1 t)) x))) :
    SolvesHilbertLimit1D lam eta T0 nI n0 u0 phi0 n1 phi1 (fun _ _ _ ↦ 0) ∧
      (∀ t x v, Tendsto (fun k ↦ gE k t x v) atTop (𝓝 0)) ∧
      (∀ t x, Tendsto (fun k ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2)
        atTop (𝓝 0)) := by
  have hge := lem_ge_estimate_1d (lam := fun _ ↦ lam) (nI := fun _ ↦ nI) (Vmax := 0)
    hT hnStar hnuStar hMmax hBn hBu hBphi hBnu hBg le_rfl hM_ne hM_le hkm hsol hzm hn_cd hn_lo
    hn_bd hu_cd hu_bd hphi_cd hphi_bd hnu_cd hnu_lo hnu_bd hG_cd hdt_cd hG_bd hdt_bd
  rcases hge with ⟨_, _, _, _, _, hg_M, _, _, hpx_M, _, _⟩
  have hgLim : ∀ t x v, Tendsto (fun k ↦ gE k t x v) atTop (𝓝 0) := fun t x v ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hg_M 1 one_pos)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hM_zero.pow 2) ε hε
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 : |gE k t x v| ≤ 1 * (M k) ^ 2 := hN₁ k (le_trans (le_max_left _ _) hk) t x v
    have h2 : (M k) ^ 2 < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg (M k))] using
        hN₂ k (le_trans (le_max_right _ _) hk)
    simpa [Real.dist_eq] using h1.trans_lt (by simpa using h2)
  have hpxLim : ∀ t x, Tendsto
      (fun k ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2) atTop (𝓝 0) :=
    fun t x ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hpx_M (ε / 2) (half_pos hε))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hM2pos : 0 < (M k) ^ 2 := sq_pos_of_ne_zero (hM_ne k)
      have h1 := hN k hk t x
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hM2pos, div_lt_iff₀ hM2pos]
      exact h1.trans_lt (by nlinarith)
  have hpxZero : ∀ t x,
      Tendsto (fun k ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x) atTop (𝓝 0) :=
    fun t x ↦ by
      have hm := (hpxLim t x).mul (hM_zero.pow 2)
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hm
      exact hm.congr fun k ↦ div_mul_cancel₀ _ (pow_ne_zero 2 (hM_ne k))
  have hM2_zero : Tendsto (fun k ↦ (M k) ^ 2) atTop (𝓝 0) := by
    simpa using hM_zero.pow 2
  refine ⟨?_, hgLim, hpxLim⟩
  rw [solvesHilbertLimit1D_iff]
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun _ _ _ ↦ rfl, fun t x ↦ ?_,
    fun t x ↦ ?_⟩
  · have hcont := (hdt_n t x).add (hdx_nu t x)
    have hzero : Tendsto (fun k ↦ deriv (fun τ ↦ nE k τ x) t +
        deriv (fun y ↦ nE k t y * uE k t y) x) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun k ↦
        (((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).1 t x).symm
    exact tendsto_nhds_unique hcont hzero
  · have hm0 : Tendsto (fun k ↦ (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
        deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) + T0 * deriv (nE k t) x -
        eta * nE k t x * deriv (phi k t) x + deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x)
        atTop (𝓝 (T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x)) := by
      have hinert : Tendsto (fun k ↦ (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
          deriv (fun y ↦ nE k t y * uE k t y ^ 2) x)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hM2_zero.mul (hmom_lim t x)
      have hrest := (((tendsto_const_nhds (x := T0)).mul (hdn_0 t x)).sub
        (((tendsto_const_nhds (x := eta)).mul (hn_0 t x)).mul (hdphi_0 t x)))
      have htot := (hinert.add hrest).add (hpxZero t x)
      simp only [zero_add, add_zero] at htot
      exact htot.congr fun _ ↦ by ring
    have hz : ∀ k, (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
        deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) + T0 * deriv (nE k t) x -
        eta * nE k t x * deriv (phi k t) x + deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x =
        0 := fun k ↦ by
      linarith [((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).2.1 t x]
    have hzero : Tendsto (fun k ↦ (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
        deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) + T0 * deriv (nE k t) x -
        eta * nE k t x * deriv (phi k t) x + deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x)
        atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun k ↦ (hz k).symm
    exact tendsto_nhds_unique hm0 hzero
  · have hbolt : T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x = 0 := by
      have hm0 : Tendsto (fun k ↦ (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
          deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) + T0 * deriv (nE k t) x -
          eta * nE k t x * deriv (phi k t) x + deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x)
          atTop (𝓝 (T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x)) := by
        have hinert : Tendsto (fun k ↦ (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
            deriv (fun y ↦ nE k t y * uE k t y ^ 2) x)) atTop (𝓝 0) := by
          simpa only [zero_mul] using hM2_zero.mul (hmom_lim t x)
        have hrest := (((tendsto_const_nhds (x := T0)).mul (hdn_0 t x)).sub
          (((tendsto_const_nhds (x := eta)).mul (hn_0 t x)).mul (hdphi_0 t x)))
        have htot := (hinert.add hrest).add (hpxZero t x)
        simp only [zero_add, add_zero] at htot
        exact htot.congr fun _ ↦ by ring
      have hz : ∀ k, (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
          deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) + T0 * deriv (nE k t) x -
          eta * nE k t x * deriv (phi k t) x + deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x =
          0 := fun k ↦ by
        linarith [((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).2.1 t x]
      have hzero : Tendsto (fun k ↦ (M k) ^ 2 * (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
          deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) + T0 * deriv (nE k t) x -
          eta * nE k t x * deriv (phi k t) x + deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x)
          atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun k ↦ (hz k).symm
      exact tendsto_nhds_unique hm0 hzero
    have hprod := tendsto_mul_div_sq (hn_1 t x) (hdphi_0 t x) (hdphi_1 t x)
    have hlim : Tendsto (fun k ↦
        (deriv (fun τ ↦ nE k τ x * uE k τ x) t + deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) +
        (T0 * ((deriv (nE k t) x - deriv (n0 t) x) / (M k) ^ 2) -
          eta * ((nE k t x * deriv (phi k t) x - n0 t x * deriv (phi0 t) x) / (M k) ^ 2) +
          deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2)) atTop
        (𝓝 ((deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x) +
          (T0 * deriv (n1 t) x - eta * (deriv (n1 t) x * 0 + (n1 t x * deriv (phi0 t) x +
            n0 t x * deriv (phi1 t) x)) + 0))) := by
      have h1 := (((tendsto_const_nhds (x := T0)).mul (hdn_1 t x)).sub
        ((tendsto_const_nhds (x := eta)).mul hprod)).add (hpxLim t x)
      simpa [mul_zero, zero_add] using (hmom_lim t x).add h1
    have hz1 : ∀ k, (deriv (fun τ ↦ nE k τ x * uE k τ x) t +
        deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) +
        (T0 * ((deriv (nE k t) x - deriv (n0 t) x) / (M k) ^ 2) -
          eta * ((nE k t x * deriv (phi k t) x - n0 t x * deriv (phi0 t) x) / (M k) ^ 2) +
          deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2) = 0 := fun k ↦ by
      have hm := ((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).2.1 t x
      field_simp [hM_ne k]
      linear_combination hm - hbolt
    have hzero : Tendsto (fun k ↦
        (deriv (fun τ ↦ nE k τ x * uE k τ x) t + deriv (fun y ↦ nE k t y * uE k t y ^ 2) x) +
        (T0 * ((deriv (nE k t) x - deriv (n0 t) x) / (M k) ^ 2) -
          eta * ((nE k t x * deriv (phi k t) x - n0 t x * deriv (phi0 t) x) / (M k) ^ 2) +
          deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)).congr fun k ↦ (hz1 k).symm
    have heq0 := tendsto_nhds_unique hzero hlim
    linarith
  · have hL : Tendsto (fun k ↦ nI x - nE k t x) atTop
        (𝓝 (-(lam ^ 2 * eta * deriv (deriv (phi0 t)) x))) :=
      ((hd2phi_0 t x).const_mul (lam ^ 2 * eta)).neg.congr fun k ↦
        ((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).2.2.2 t x
    exact tendsto_nhds_unique hL ((tendsto_const_nhds (x := nI x)).sub (hn_0 t x))
  · have hp0 : -(lam ^ 2 * eta * deriv (deriv (phi0 t)) x) = nI x - n0 t x := by
      have hL : Tendsto (fun k ↦ nI x - nE k t x) atTop
          (𝓝 (-(lam ^ 2 * eta * deriv (deriv (phi0 t)) x))) :=
        ((hd2phi_0 t x).const_mul (lam ^ 2 * eta)).neg.congr fun k ↦
          ((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).2.2.2 t x
      exact tendsto_nhds_unique hL ((tendsto_const_nhds (x := nI x)).sub (hn_0 t x))
    have hL : Tendsto (fun k ↦ -((nE k t x - n0 t x) / (M k) ^ 2)) atTop
        (𝓝 (-(lam ^ 2 * eta * deriv (deriv (phi1 t)) x))) :=
      ((hd2phi_1 t x).const_mul (lam ^ 2 * eta)).neg.congr fun k ↦ by
        have hk := ((solvesMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _).mp (hsol k)).2.2.2 t x
        field_simp [hM_ne k]; linarith [hk, hp0]
    exact tendsto_nhds_unique hL (hn_1 t x).neg

/-- Power-series version of Proposition 2.3 (`prop2.3`): when `(n_e, u_e, φ)` are given by
convergent Hilbert power series `\eqref{eq:hilbert_expansions}` with summable derivative bounds
and `κ / M^2 → 0`, their leading and first-order coefficients solve `SolvesHilbertLimit1D`. -/
theorem prop2_3_hilbert_hasSum {lam eta T0 nStar nuStar Mmax Bn Bu Bphi Bnu Bg R : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hnuStar : 0 < nuStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn)
    (hBu : 0 ≤ Bu) (hBphi : 0 ≤ Bphi) (hBnu : 0 ≤ Bnu) (hBg : 0 ≤ Bg) (hR : 0 < R)
    {M kappa : ℕ → ℝ} {gE : ℕ → ℝ → ℝ → ℝ → ℝ} {nuEE : ℕ → ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    {nC uC phiC : ℕ → ℝ → ℝ → ℝ}
    (hM_ne : ∀ k, M k ≠ 0) (hM_le : ∀ k, |M k| ≤ Mmax) (hM_zero : Tendsto M atTop (𝓝 0))
    (hkm : Tendsto (fun k ↦ kappa k / (M k) ^ 2) atTop (𝓝 0))
    (hsol : ∀ k, SolvesMicroMacro1D (M k) lam eta (kappa k) T0
      (fun t x ↦ hilbertSeries (fun j ↦ nC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ uC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ phiC j t x) (M k)) (gE k) (nuEE k) nI)
    (hzm : ∀ k, HasZeroMoments1D (gE k))
    (hn_cd : ∀ k t, ContDiff ℝ 2 (fun x ↦ hilbertSeries (fun j ↦ nC j t x) (M k)))
    (hn_lo : ∀ k t x, nStar ≤ hilbertSeries (fun j ↦ nC j t x) (M k))
    (hn_bd : ∀ k t x, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x‖ ≤ Bn)
    (hu_cd : ∀ k t, ContDiff ℝ 3 (fun x ↦ hilbertSeries (fun j ↦ uC j t x) (M k)))
    (hu_bd : ∀ k t x, ∀ m ≤ 3,
      ‖iteratedFDeriv ℝ m (fun y ↦ hilbertSeries (fun j ↦ uC j t y) (M k)) x‖ ≤ Bu)
    (hphi_cd : ∀ k t, ContDiff ℝ 3 (fun x ↦ hilbertSeries (fun j ↦ phiC j t x) (M k)))
    (hphi_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x‖ ≤ Bphi)
    (hnu_cd : ∀ k t, ContDiff ℝ 2 (nuEE k t)) (hnu_lo : ∀ k t x, nuStar ≤ nuEE k t x)
    (hnu_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m (nuEE k t) x‖ ≤ Bnu)
    (hG_cd : ∀ k t, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gE k t p.1 p.2))
    (hdt_cd : ∀ k t, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t))
    (hG_bd : ∀ k t x v, ∀ m ≤ 3,
      (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ gE k t p.1 p.2) (x, v)‖ ≤ Bg)
    (hdt_bd : ∀ k t x v, ∀ m ≤ 2, (1 + v ^ 2) ^ 4 *
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t) (x, v)‖ ≤ Bg)
    (hnt_diff : ∀ j x, Differentiable ℝ (fun τ ↦ nC j τ x))
    (hut_diff : ∀ j x, Differentiable ℝ (fun τ ↦ uC j τ x))
    (hnx_diff : ∀ j t, Differentiable ℝ (nC j t))
    (hux_diff : ∀ j t, Differentiable ℝ (uC j t))
    (hphix_diff : ∀ j t, Differentiable ℝ (phiC j t))
    (hphi2_diff : ∀ j t, Differentiable ℝ (deriv (phiC j t)))
    (hn_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |nC j t x|))
    (hu_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |uC j t x|))
    (hphi_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |phiC j t x|))
    (hnt_bd : ∀ x, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j τ, |deriv (fun s ↦ nC j s x) τ| ≤ B j)
    (hut_bd : ∀ x, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j τ, |deriv (fun s ↦ uC j s x) τ| ≤ B j)
    (hnx_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (nC j t) y| ≤ B j)
    (hux_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (uC j t) y| ≤ B j)
    (hphix_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (phiC j t) y| ≤ B j)
    (hphi2_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (deriv (phiC j t)) y| ≤ B j)
    (ht_ser_diff : ∀ k t x, DifferentiableAt ℝ (fun τ ↦ hilbertSeries (fun j ↦ nC j τ x) (M k)) t ∧
      DifferentiableAt ℝ (fun τ ↦ hilbertSeries (fun j ↦ uC j τ x) (M k)) t)
    (hx_ser_diff : ∀ k t x, DifferentiableAt ℝ (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x ∧
      DifferentiableAt ℝ (fun y ↦ hilbertSeries (fun j ↦ uC j t y) (M k)) x) :
    SolvesHilbertLimit1D lam eta T0 nI (nC 0) (uC 0) (phiC 0) (nC 1) (phiC 1) (fun _ _ _ ↦ 0) ∧
      (∀ t x v, Tendsto (fun k ↦ gE k t x v) atTop (𝓝 0)) ∧
      (∀ t x, Tendsto (fun k ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2)
        atTop (𝓝 0)) := by
  have hsmall : ∀ᶠ k in atTop, |M k| ≤ R := by
    filter_upwards [hM_zero.eventually (Metric.ball_mem_nhds 0 hR)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hdt_n_ev : ∀ t x, ∀ᶠ k in atTop,
      deriv (fun τ ↦ hilbertSeries (fun j ↦ nC j τ x) (M k)) t =
        hilbertSeries (fun j ↦ deriv (fun τ ↦ nC j τ x) t) (M k) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hnt_bd x
    filter_upwards [hsmall] with k hk
    exact hilbertSeries_deriv_eq (c := fun j τ ↦ nC j τ x) (y₀ := t)
      (hn_sum t x) hBsum (fun j ↦ hnt_diff j x) hB hk t
  have hdt_u_ev : ∀ t x, ∀ᶠ k in atTop,
      deriv (fun τ ↦ hilbertSeries (fun j ↦ uC j τ x) (M k)) t =
        hilbertSeries (fun j ↦ deriv (fun τ ↦ uC j τ x) t) (M k) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hut_bd x
    filter_upwards [hsmall] with k hk
    exact hilbertSeries_deriv_eq (c := fun j τ ↦ uC j τ x) (y₀ := t)
      (hu_sum t x) hBsum (fun j ↦ hut_diff j x) hB hk t
  have hdx_n_ev : ∀ t x, ∀ᶠ k in atTop,
      deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x =
        hilbertSeries (fun j ↦ deriv (nC j t) x) (M k) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hnx_bd t
    filter_upwards [hsmall] with k hk
    exact hilbertSeries_deriv_eq (hn_sum t x) hBsum (fun j ↦ hnx_diff j t) hB hk x
  have hdx_u_ev : ∀ t x, ∀ᶠ k in atTop,
      deriv (fun y ↦ hilbertSeries (fun j ↦ uC j t y) (M k)) x =
        hilbertSeries (fun j ↦ deriv (uC j t) x) (M k) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hux_bd t
    filter_upwards [hsmall] with k hk
    exact hilbertSeries_deriv_eq (hu_sum t x) hBsum (fun j ↦ hux_diff j t) hB hk x
  have hdx_phi_ev : ∀ t x, ∀ᶠ k in atTop,
      deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x =
        hilbertSeries (fun j ↦ deriv (phiC j t) x) (M k) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hphix_bd t
    filter_upwards [hsmall] with k hk
    exact hilbertSeries_deriv_eq (hphi_sum t x) hBsum (fun j ↦ hphix_diff j t) hB hk x
  have hdt_n_lim : ∀ t x, Tendsto
      (fun k ↦ deriv (fun τ ↦ hilbertSeries (fun j ↦ nC j τ x) (M k)) t) atTop
      (𝓝 (deriv (fun τ ↦ nC 0 τ x) t)) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hnt_bd x
    refine (tendsto_hilbertSeries_zero hR ?_ hM_zero).congr'
      ((hdt_n_ev t x).mono fun k hk ↦ hk.symm)
    exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_left (hB j t) (pow_nonneg (sq_nonneg _) j)
  have hdt_u_lim : ∀ t x, Tendsto
      (fun k ↦ deriv (fun τ ↦ hilbertSeries (fun j ↦ uC j τ x) (M k)) t) atTop
      (𝓝 (deriv (fun τ ↦ uC 0 τ x) t)) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hut_bd x
    refine (tendsto_hilbertSeries_zero hR ?_ hM_zero).congr'
      ((hdt_u_ev t x).mono fun k hk ↦ hk.symm)
    exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_left (hB j t) (pow_nonneg (sq_nonneg _) j)
  have hdx_u_lim : ∀ t x, Tendsto
      (fun k ↦ deriv (fun y ↦ hilbertSeries (fun j ↦ uC j t y) (M k)) x) atTop
      (𝓝 (deriv (uC 0 t) x)) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hux_bd t
    refine (tendsto_hilbertSeries_zero hR ?_ hM_zero).congr'
      ((hdx_u_ev t x).mono fun k hk ↦ hk.symm)
    exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
  have hdn_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |deriv (nC j t) x|) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hnx_bd t
    exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
  have hdphi_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |deriv (phiC j t) x|) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hphix_bd t
    exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
  have hd2phi_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |deriv (deriv (phiC j t)) x|) :=
    fun t x ↦ by
      obtain ⟨B, hBsum, hB⟩ := hphi2_bd t
      exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
        mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
  have hd2phi_ev : ∀ t x, ∀ᶠ k in atTop,
      deriv (deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k))) x =
        hilbertSeries (fun j ↦ deriv (deriv (phiC j t)) x) (M k) := fun t x ↦ by
    obtain ⟨B1, hB1sum, hB1⟩ := hphix_bd t
    obtain ⟨B2, hB2sum, hB2⟩ := hphi2_bd t
    have hd1_eq : ∀ k, |M k| ≤ R →
        deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) =
          fun y ↦ hilbertSeries (fun j ↦ deriv (phiC j t) y) (M k) := fun k hk ↦
      funext fun y ↦ hilbertSeries_deriv_eq (hphi_sum t y) hB1sum (fun j ↦ hphix_diff j t) hB1 hk y
    filter_upwards [hsmall] with k hk
    rw [hd1_eq k hk]
    exact hilbertSeries_deriv_eq (hdphi_sum t x) hB2sum (fun j ↦ hphi2_diff j t) hB2 hk x
  refine prop2_3_hilbert_asymptotics hT hnStar hnuStar hMmax hBn hBu hBphi hBnu hBg
    hM_ne hM_le hM_zero hkm hsol hzm hn_cd hn_lo hn_bd hu_cd hu_bd hphi_cd hphi_bd
    hnu_cd hnu_lo hnu_bd hG_cd hdt_cd hG_bd hdt_bd hdt_n_lim ?_ ?_
    (fun t x ↦ tendsto_hilbertSeries_zero hR (hn_sum t x) hM_zero)
    (fun t x ↦ tendsto_hilbertSeries_div_sq hR (hn_sum t x) hM_ne hM_zero)
    (fun t x ↦ (tendsto_hilbertSeries_zero hR (hdn_sum t x) hM_zero).congr'
      ((hdx_n_ev t x).mono fun k hk ↦ hk.symm))
    (fun t x ↦ (tendsto_hilbertSeries_div_sq hR (hdn_sum t x) hM_ne hM_zero).congr'
      ((hdx_n_ev t x).mono fun k hk ↦ by dsimp only; rw [hk]))
    (fun t x ↦ (tendsto_hilbertSeries_zero hR (hdphi_sum t x) hM_zero).congr'
      ((hdx_phi_ev t x).mono fun k hk ↦ hk.symm))
    (fun t x ↦ (tendsto_hilbertSeries_div_sq hR (hdphi_sum t x) hM_ne hM_zero).congr'
      ((hdx_phi_ev t x).mono fun k hk ↦ by dsimp only; rw [hk]))
    (fun t x ↦ (tendsto_hilbertSeries_zero hR (hd2phi_sum t x) hM_zero).congr'
      ((hd2phi_ev t x).mono fun k hk ↦ hk.symm))
    (fun t x ↦ (tendsto_hilbertSeries_div_sq hR (hd2phi_sum t x) hM_ne hM_zero).congr'
      ((hd2phi_ev t x).mono fun k hk ↦ by dsimp only; rw [hk]))
  · intro t x
    have hn_l := tendsto_hilbertSeries_zero hR (hn_sum t x) hM_zero
    have hu_l := tendsto_hilbertSeries_zero hR (hu_sum t x) hM_zero
    have hdx_n_l : Tendsto (fun k ↦ deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x)
        atTop (𝓝 (deriv (nC 0 t) x)) :=
      (tendsto_hilbertSeries_zero hR (hdn_sum t x) hM_zero).congr'
        ((hdx_n_ev t x).mono fun k hk ↦ hk.symm)
    have hprod := (hdx_n_l.mul hu_l).add (hn_l.mul (hdx_u_lim t x))
    rw [← deriv_fun_mul (hnx_diff 0 t x) (hux_diff 0 t x)] at hprod
    exact hprod.congr fun k ↦ (deriv_fun_mul (hx_ser_diff k t x).1 (hx_ser_diff k t x).2).symm
  · intro t x
    have hn_l := tendsto_hilbertSeries_zero hR (hn_sum t x) hM_zero
    have hu_l := tendsto_hilbertSeries_zero hR (hu_sum t x) hM_zero
    have hdx_n_l : Tendsto (fun k ↦ deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x)
        atTop (𝓝 (deriv (nC 0 t) x)) :=
      (tendsto_hilbertSeries_zero hR (hdn_sum t x) hM_zero).congr'
        ((hdx_n_ev t x).mono fun k hk ↦ hk.symm)
    have hdt_nu : Tendsto
        (fun k ↦ deriv (fun τ ↦ hilbertSeries (fun j ↦ nC j τ x) (M k) *
          hilbertSeries (fun j ↦ uC j τ x) (M k)) t)
        atTop (𝓝 (deriv (fun τ ↦ nC 0 τ x * uC 0 τ x) t)) := by
      have hp := ((hdt_n_lim t x).mul hu_l).add (hn_l.mul (hdt_u_lim t x))
      rw [← deriv_fun_mul (hnt_diff 0 x t) (hut_diff 0 x t)] at hp
      exact hp.congr fun k ↦ (deriv_fun_mul (ht_ser_diff k t x).1 (ht_ser_diff k t x).2).symm
    have hdx_nu2 : Tendsto
        (fun k ↦ deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k) *
          hilbertSeries (fun j ↦ uC j t y) (M k) ^ 2) x)
        atTop (𝓝 (deriv (fun y ↦ nC 0 t y * uC 0 t y ^ 2) x)) := by
      have hp := (hdx_n_l.mul (hu_l.pow 2)).add
        (hn_l.mul (((tendsto_const_nhds (x := (2 : ℝ))).mul hu_l).mul (hdx_u_lim t x)))
      have hdr : deriv (fun y ↦ nC 0 t y * uC 0 t y ^ 2) x =
          deriv (nC 0 t) x * uC 0 t x ^ 2 + nC 0 t x * (2 * uC 0 t x * deriv (uC 0 t) x) := by
        have h1 := ((hnx_diff 0 t x).hasDerivAt).fun_mul
          (by simpa [pow_one] using ((hux_diff 0 t x).hasDerivAt).fun_pow 2)
        simpa [mul_assoc] using h1.deriv
      rw [← hdr] at hp
      refine hp.congr fun k ↦ ?_
      have h1 := ((hx_ser_diff k t x).1.hasDerivAt).fun_mul
        (by simpa [pow_one] using ((hx_ser_diff k t x).2.hasDerivAt).fun_pow 2)
      simpa [mul_assoc] using h1.deriv.symm
    exact hdt_nu.add hdx_nu2

end AsymptoticsProp23

section BoltzmannAndLagrange

/-- Boltzmann equilibrium equivalence (`\eqref{eq:M0:2}`, Section 2.4.2): for positive `C^1`
density `n_0 > 0`, `C^1` potential `φ_0`, and `T0 ≠ 0`,
`T0 ∂_x n_0 - η n_0 ∂_x φ_0 = 0` holds everywhere iff `n_0(x) = C exp(η φ_0(x) / T0)` for
some constant `C > 0`. -/
theorem hilbertLimit_boltzmann_iff {eta T0 : ℝ} (hT : T0 ≠ 0) {n0 phi0 : ℝ → ℝ}
    (hn0 : ∀ x, 0 < n0 x) (hnDiff : Differentiable ℝ n0) (hphiDiff : Differentiable ℝ phi0) :
    (∀ x : ℝ, T0 * deriv n0 x - eta * n0 x * deriv phi0 x = 0) ↔
      ∃ C > 0, ∀ x : ℝ, n0 x = C * Real.exp (eta * phi0 x / T0) := by
  constructor
  · intro hbal
    let F : ℝ → ℝ := fun x ↦ n0 x * Real.exp (-(eta * phi0 x / T0))
    have hFDiff : Differentiable ℝ F :=
      hnDiff.fun_mul ((((hphiDiff.const_mul eta).div_const T0).neg).exp)
    have hF0 : ∀ x : ℝ, deriv F x = 0 := fun x ↦ by
      have he : HasDerivAt (fun y ↦ Real.exp (-(eta * phi0 y / T0)))
          (Real.exp (-(eta * phi0 x / T0)) * (-(eta * deriv phi0 x / T0))) x :=
        (((hphiDiff x).hasDerivAt.const_mul eta).div_const T0).neg.exp
      have hd := (hnDiff x).hasDerivAt.fun_mul he
      rw [hd.deriv]
      have hbx := hbal x
      have heq : deriv n0 x * Real.exp (-(eta * phi0 x / T0)) +
          n0 x * (Real.exp (-(eta * phi0 x / T0)) * -(eta * deriv phi0 x / T0)) =
          ((T0 * deriv n0 x - eta * n0 x * deriv phi0 x) / T0) *
            Real.exp (-(eta * phi0 x / T0)) := by
        field_simp [hT]; ring
      rw [heq, hbx, zero_div, zero_mul]
    refine ⟨F 0, mul_pos (hn0 0) (Real.exp_pos _), fun x ↦ ?_⟩
    have hFx := is_const_of_deriv_eq_zero hFDiff hF0 x 0
    have hexp : Real.exp (-(eta * phi0 x / T0)) * Real.exp (eta * phi0 x / T0) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc n0 x = F x * Real.exp (eta * phi0 x / T0) := by
          dsimp only [F]; rw [mul_assoc, hexp, mul_one]
      _ = F 0 * Real.exp (eta * phi0 x / T0) := by rw [hFx]
  · rintro ⟨C, _, hC⟩ x
    have hfn : n0 = fun y ↦ C * Real.exp (eta * phi0 y / T0) := funext hC
    rw [hfn]
    have hd : HasDerivAt (fun y ↦ C * Real.exp (eta * phi0 y / T0))
        (C * (Real.exp (eta * phi0 x / T0) * (eta * deriv phi0 x / T0))) x :=
      ((((hphiDiff x).hasDerivAt.const_mul eta).div_const T0).exp).const_mul C
    rw [hd.deriv]; field_simp [hT]; ring

/-- Lagrange-multiplier Poisson relation (Section 2.4.2): in `SolvesHilbertLimit1D`,
`n_{e,1} = λ^2 η ∂_{xx} φ_1`, and for `λ = 0` we have `n_{e,0} = n_i` and `n_{e,1} = 0`. -/
theorem hilbertLimit_lagrange_poisson {lam eta T0 : ℝ} {nI : ℝ → ℝ}
    {n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ}
    (hLim : SolvesHilbertLimit1D lam eta T0 nI n0 u0 phi0 n1 phi1 gE) :
    (∀ t x, n1 t x = lam ^ 2 * eta * deriv (deriv (phi1 t)) x) ∧
      (lam = 0 → ∀ t x, n0 t x = nI x ∧ n1 t x = 0) := by
  rcases (solvesHilbertLimit1D_iff _ _ _ _ _ _ _ _ _ _).mp hLim with
    ⟨_, _, _, _, hP0, hP1⟩
  refine ⟨fun t x ↦ by linarith [hP1 t x], fun hlam t x ↦ ?_⟩
  subst hlam
  have h0 := hP0 t x; have h1 := hP1 t x
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, neg_zero] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- Quasi-neutral specialization (`λ = 0`) of `SolvesHilbertLimit1D`: `n_{e,0} = n_i`,
`n_{e,1} = 0`, and `\eqref{eq:momentum:Hilbert}` reduces to
`∂_t(n_i u_{e,0}) + ∂_x(n_i u_{e,0}^2) = η n_i ∂_x φ_1`. -/
theorem hilbertLimit_lam_zero_iff (eta T0 : ℝ) (nI : ℝ → ℝ)
    (n0 u0 phi0 n1 phi1 : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) :
    SolvesHilbertLimit1D 0 eta T0 nI n0 u0 phi0 n1 phi1 gE ↔
      (∀ t x, n0 t x = nI x) ∧
      (∀ t x, n1 t x = 0) ∧
      (∀ t x, deriv (fun y ↦ nI y * u0 t y) x = 0) ∧
      (∀ t x, T0 * deriv nI x - eta * nI x * deriv (phi0 t) x = 0) ∧
      (∀ t x, deriv (fun τ ↦ nI x * u0 τ x) t + deriv (fun y ↦ nI y * u0 t y ^ 2) x =
        eta * nI x * deriv (phi1 t) x) ∧
      (∀ t x v, gE t x v = 0) := by
  rw [solvesHilbertLimit1D_iff]
  constructor
  · rintro ⟨hc, hb, hm, hg, hp0, hp1⟩
    have hn0eq : n0 = fun _ ↦ nI := funext fun t ↦ funext fun x ↦ by
      have h := hp0 t x
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, neg_zero] at h
      linarith
    have hn1eq : n1 = fun _ _ ↦ 0 := funext fun t ↦ funext fun x ↦ by
      have h := hp1 t x
      simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, neg_zero] at h
      linarith
    subst hn0eq; subst hn1eq
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun t x ↦ ?_, hb, fun t x ↦ ?_, hg⟩
    · simpa [deriv_const] using hc t x
    · simpa [deriv_const, mul_assoc] using hm t x
  · rintro ⟨hn0eq, hn1eq, hc, hb, hm, hg⟩
    have h0 : n0 = fun _ ↦ nI := funext fun t ↦ funext (hn0eq t)
    have h1 : n1 = fun _ _ ↦ 0 := funext fun t ↦ funext (hn1eq t)
    subst h0; subst h1
    exact ⟨fun t x ↦ by simpa [deriv_const] using hc t x, hb,
      fun t x ↦ by simpa [deriv_const, mul_assoc] using hm t x, hg,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

end BoltzmannAndLagrange

end Papers.arxiv_2608_07197
