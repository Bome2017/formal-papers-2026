module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiyu Yang, Shengbo Zhao, "An Omega result
   for partial sums of the Riemann zeta function", arXiv:2609.18938,
   https://arxiv.org/abs/2609.18938. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.SmoothNumbers.Rankin

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Dirichlet Partial Sums of the Riemann Zeta Function and the Long Resonator

This module formalizes the truncated Dirichlet series $\zeta_N(s) = \sum_{n \le N} n^{-s}$ of the
Riemann zeta function, the long-resonance cutoff $X = \frac{1 - \theta}{4} \log T \log \log T$,
the completely multiplicative resonator coefficients $r_X(n)$, the resonator $R_X(t)$, its finite
Euler product and Prime Number Theorem upper bounds, and the smooth weighted sum
$\mathcal{A}(x, y) = \sum_{n \le x,\, P^+(n) \le y} r_y(n)$ together with prime-valuation bounds
for $\Psi(t, X) - \mathcal{A}(t, X)$ from Yang and Zhao (`arXiv:2609.18938`).

## Main declarations

* `zetaPartialSum`, `zetaPartialSum_def`, `zetaPartialSum_of_lt_one`, `zetaPartialSum_one`,
  `zetaPartialSum_natCast`, `zetaPartialSum_two`, `zetaPartialSum_conj`,
  `zetaPartialSum_sub_mul_I`, `continuous_zetaPartialSum_vertical`,
  `continuous_norm_zetaPartialSum_vertical`, `norm_zetaPartialSum_le_sum_rpow`,
  `norm_zetaPartialSum_one_add_mul_I_le`, `norm_zetaPartialSum_sigma_add_mul_I_le`: partial sums
  $\zeta_N(s)$, conjugate symmetry, vertical-line continuity, and logarithmic / power upper bounds.
* `resonatorCutoff`, `resonatorCutoff_def`, `tendsto_resonatorCutoff_atTop`, `resonatorCoeff`,
  `resonatorCoeff_def`, `resonatorCoeff_apply`, `resonatorCoeff_one`,
  `isCompletelyMultiplicative_resonatorCoeff`, `resonatorCoeff_mul`, `resonatorCoeff_prime`,
  `resonatorCoeff_nonneg`, `resonatorCoeff_le_one`,
  `resonatorCoeff_eq_zero_of_exists_prime_gt`, `resonatorCoeff_of_le_two`,
  `resonatorCoeff_eq_prod_primesLE`, `summable_resonatorCoeff`, `hasSum_resonatorCoeff_eq_prod`:
  long-resonator cutoff and weights $r_X(n)$.
* `resonator`, `resonator_def`, `summable_norm_resonator_term`, `resonator_eq_prod`,
  `resonator_neg`, `norm_resonator_neg`, `resonator_ne_zero`, `norm_resonator_pos`,
  `continuous_resonator`, `norm_resonator_le_prod`, `log_norm_resonator_le`,
  `tendsto_sum_primesLE_log_sub_div`, `exists_norm_resonator_sq_le_rpow`: the resonator $R_X(t)$,
  finite Euler product, reflection symmetry, non-vanishing, continuity, and Prime Number Theorem
  upper bound.
* `resonatorSmoothSum`, `resonatorSmoothSum_def`, `resonatorSmoothSum_eq_sum_Icc`,
  `resonatorSmoothSum_nonneg`, `resonatorSmoothSum_le_card_smoothUpToReal`,
  `one_sub_prod_one_sub_le_sum`, `one_sub_one_sub_pow_le_mul`, `one_sub_resonatorCoeff_le`,
  `card_smoothUpToReal_sub_resonatorSmoothSum_le_sum`,
  `card_smoothUpToReal_sub_resonatorSmoothSum_le_div_log`: smooth weighted sum $\mathcal{A}(x, y)$
  and prime-valuation bounds on $\Psi(t, X) - \mathcal{A}(t, X)$.

## Source correspondence

* Section 1 (`main.tex`, line 186) and Section 3 (`\eqref{partialupper}`, line 287; Section 4,
  line 491): `zetaPartialSum`, `norm_zetaPartialSum_le_sum_rpow`,
  `norm_zetaPartialSum_one_add_mul_I_le`, `norm_zetaPartialSum_sigma_add_mul_I_le`.
* Section 2 (, lines 245--265, `\eqref{Rupper}`): `resonatorCutoff`,
  `resonatorCoeff`, `isCompletelyMultiplicative_resonatorCoeff`, `resonator`, `resonator_eq_prod`,
  `log_norm_resonator_le`, `tendsto_sum_primesLE_log_sub_div`,
  `exists_norm_resonator_sq_le_rpow`.
* Section 3 (, lines 348, 372--428, `\eqref{PminusA}`,
  `\eqref{classical1}`, `\eqref{classical2}`, `\eqref{PminusA2}`, `\eqref{PminusA3}`):
  `resonatorSmoothSum`, `resonatorCoeff_eq_prod_primesLE`, `one_sub_prod_one_sub_le_sum`,
  `one_sub_one_sub_pow_le_mul`, `one_sub_resonatorCoeff_le`,
  `card_smoothUpToReal_sub_resonatorSmoothSum_le_sum`,
  `card_smoothUpToReal_sub_resonatorSmoothSum_le_div_log`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2609_18938

/-! ### 1. Partial Sums of the Riemann Zeta Function -/

/-- The partial sum $\zeta_N(s) = \sum_{1 \le n \le \lfloor N \rfloor_+} n^{-s}$ of the Riemann
zeta function up to a real threshold $N$. -/
noncomputable def zetaPartialSum (N : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, 1 / (n : ℂ) ^ s
/-- Definitional unfolding of `zetaPartialSum`. -/
theorem zetaPartialSum_def (N : ℝ) (s : ℂ) :
    zetaPartialSum N s = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, 1 / (n : ℂ) ^ s := by rfl
/-- For $N < 1$, `zetaPartialSum N s = 0` since $[1, \lfloor N \rfloor_+]$ is empty. -/
@[simp, grind =]
theorem zetaPartialSum_of_lt_one {N : ℝ} (hN : N < 1) (s : ℂ) : zetaPartialSum N s = 0 := by
  simp [zetaPartialSum, Nat.floor_eq_zero.mpr hN]
/-- At $N = 1$, `zetaPartialSum 1 s = 1` for every $s \in \mathbb{C}$. -/
@[simp, grind =]
theorem zetaPartialSum_one (s : ℂ) : zetaPartialSum 1 s = 1 := by simp [zetaPartialSum]
/-- At an integer threshold $N : \mathbb{N}$, `zetaPartialSum (N : ℝ) s` sums $1 / n^s$ over
`Finset.Icc 1 N`. -/
@[simp, grind =]
theorem zetaPartialSum_natCast (N : ℕ) (s : ℂ) :
    zetaPartialSum (N : ℝ) s = ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℂ) ^ s := by simp [zetaPartialSum]
/-- Explicit two-term evaluation `zetaPartialSum 2 s = 1 + 1 / 2^s`. -/
theorem zetaPartialSum_two (s : ℂ) : zetaPartialSum 2 s = 1 + 1 / (2 : ℂ) ^ s := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [zetaPartialSum_def, hfl, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp

private lemma natCast_cpow_conj {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (starRingEnd ℂ s) = starRingEnd ℂ ((n : ℂ) ^ s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne, hlog,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
/-- Schwarz reflection symmetry `zetaPartialSum N (conj s) = conj (zetaPartialSum N s)`. -/
theorem zetaPartialSum_conj (N : ℝ) (s : ℂ) :
    zetaPartialSum N (starRingEnd ℂ s) = starRingEnd ℂ (zetaPartialSum N s) := by
  rw [zetaPartialSum_def, zetaPartialSum_def, map_sum]
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [natCast_cpow_conj (Finset.mem_Icc.mp hn).1 s, map_div₀, map_one]
/-- Conjugate symmetry of `zetaPartialSum` along vertical lines:
$\zeta_N(\sigma - i t) = \overline{\zeta_N(\sigma + i t)}$. -/
theorem zetaPartialSum_sub_mul_I (N σ t : ℝ) :
    zetaPartialSum N ((σ : ℂ) - Complex.I * (t : ℂ)) =
      starRingEnd ℂ (zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))) := by
  rw [← zetaPartialSum_conj]; congr 1; simp [sub_eq_add_neg]

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuous_prod_finset {ι α β : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
/-- Continuity of $t \mapsto \zeta_N(s_0 + i t)$ on $\mathbb{R}$ for every $N \in \mathbb{R}$ and
$s_0 \in \mathbb{C}$. -/
theorem continuous_zetaPartialSum_vertical (N : ℝ) (s₀ : ℂ) :
    Continuous (fun t : ℝ ↦ zetaPartialSum N (s₀ + Complex.I * (t : ℂ))) := by
  simp only [zetaPartialSum_def]
  refine continuous_sum_finset _ fun n hn ↦ ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
  have heq : (fun t : ℝ ↦ 1 / (n : ℂ) ^ (s₀ + Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(Complex.log (n : ℂ) * (s₀ + Complex.I * (t : ℂ)))) := by
    ext t; rw [Complex.cpow_def_of_ne_zero hn_ne, one_div, Complex.exp_neg]
  rw [heq]; fun_prop
/-- Continuity of $t \mapsto \lVert \zeta_N(s_0 + i t) \rVert$ on $\mathbb{R}$. -/
theorem continuous_norm_zetaPartialSum_vertical (N : ℝ) (s₀ : ℂ) :
    Continuous (fun t : ℝ ↦ ‖zetaPartialSum N (s₀ + Complex.I * (t : ℂ))‖) :=
  (continuous_zetaPartialSum_vertical N s₀).norm
/-- Triangle-inequality bound $\lVert \zeta_N(\sigma + i t) \rVert \le \sum_{1 \le n \le \lfloor N
\rfloor_+} n^{-\sigma}$ for all $N, \sigma, t \in \mathbb{R}$. -/
theorem norm_zetaPartialSum_le_sum_rpow (N σ t : ℝ) :
    ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (n : ℝ) ^ (-σ) := by
  rw [zetaPartialSum_def]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n hn ↦ ?_))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
  rw [norm_div, norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
    show ((σ : ℂ) + Complex.I * (t : ℂ)).re = σ by simp, one_div, Real.rpow_neg hn_pos.le]
private lemma sum_Icc_one_inv_le_one_add_log {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 k, (n : ℝ)⁻¹ ≤ 1 + Real.log (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ r ih =>
    set q := 1 + r
    have hq_pos : (0 : ℝ) < q := by positivity
    have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hq_pos hq1_pos)
    rw [Real.log_div hq_pos.ne' hq1_pos.ne'] at h
    have hsub : 1 - (q : ℝ) / ((q + 1 : ℕ) : ℝ) = (((q + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp [hq1_pos.ne']; ring
    rw [show 1 + (r + 1) = q + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    linarith [ih (by omega : 1 ≤ q)]
/-- Harmonic upper bound on the $1$-line: for $N \ge 1$ and $t \in \mathbb{R}$,
$\lVert \zeta_N(1 + i t) \rVert \le 1 + \log N$. -/
theorem norm_zetaPartialSum_one_add_mul_I_le {N : ℝ} (hN : 1 ≤ N) (t : ℝ) :
    ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖ ≤ 1 + Real.log N := by
  have h1 : ‖zetaPartialSum N (1 + Complex.I * (t : ℂ))‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (n : ℝ)⁻¹ := by
    simpa [Real.rpow_neg_one] using norm_zetaPartialSum_le_sum_rpow N 1 t
  have hfl1 : 1 ≤ ⌊N⌋₊ := (Nat.one_le_floor_iff N).mpr hN
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hfl1) (Nat.floor_le (by linarith))
  exact h1.trans ((sum_Icc_one_inv_le_one_add_log hfl1).trans (by linarith))
private lemma sum_Icc_one_rpow_neg_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-σ) ≤ ((k : ℝ) ^ (1 - σ) - 1) / (1 - σ) + 1 := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ r ih =>
    set q := 1 + r; have hq_pos : (0 : ℝ) < q := by positivity
    let F : ℝ → ℝ := fun x ↦ x ^ (1 - σ) / (1 - σ)
    have hderiv : ∀ x ∈ Set.Icc (q : ℝ) ((q + 1 : ℕ) : ℝ), HasDerivAt F (x ^ (-σ)) x :=
      fun x hx ↦ ((Real.hasDerivAt_rpow_const (p := 1 - σ)
        (Or.inl (lt_of_lt_of_le hq_pos hx.1).ne')).div_const (1 - σ)).congr_deriv
        (by rw [show 1 - σ - 1 = -σ by ring, mul_div_cancel_left₀ _ h1σ.ne'])
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ (-σ))
      (by exact_mod_cast Nat.lt_succ_self q)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
    rw [show ((q + 1 : ℕ) : ℝ) - (q : ℝ) = 1 by push_cast; ring, div_one] at hc_eq
    have hc_le := Real.rpow_le_rpow_of_nonpos (lt_trans hq_pos hc.1) hc.2.le (neg_nonpos.mpr hσ0.le)
    have hstep : (((q + 1 : ℕ) : ℝ)) ^ (-σ) ≤
        (((q + 1 : ℕ) : ℝ) ^ (1 - σ) - (q : ℝ) ^ (1 - σ)) / (1 - σ) := by
      dsimp [F] at hc_eq
      linarith [sub_div (((q + 1 : ℕ) : ℝ) ^ (1 - σ)) ((q : ℝ) ^ (1 - σ)) (1 - σ)]
    rw [show 1 + (r + 1) = q + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
    have hadd : ((q : ℝ) ^ (1 - σ) - 1) / (1 - σ) + 1 +
        (((q + 1 : ℕ) : ℝ) ^ (1 - σ) - (q : ℝ) ^ (1 - σ)) / (1 - σ) =
        ((((q + 1 : ℕ) : ℝ) ^ (1 - σ) - 1) / (1 - σ) + 1) := by ring
    linarith [ih (by omega : 1 ≤ q)]
/-- Critical-strip upper bound: for $0 < \sigma < 1$, $N \ge 1$, and $t \in \mathbb{R}$,
$\lVert \zeta_N(\sigma + i t) \rVert \le \frac{N^{1 - \sigma}}{1 - \sigma} + 1$. -/
theorem norm_zetaPartialSum_sigma_add_mul_I_le {σ N : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hN : 1 ≤ N) (t : ℝ) :
    ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ N ^ (1 - σ) / (1 - σ) + 1 := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hfl1 : 1 ≤ ⌊N⌋₊ := (Nat.one_le_floor_iff N).mpr hN
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith : 0 ≤ N)) h1σ.le
  calc ‖zetaPartialSum N ((σ : ℂ) + Complex.I * (t : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (n : ℝ) ^ (-σ) := norm_zetaPartialSum_le_sum_rpow N σ t
    _ ≤ ((⌊N⌋₊ : ℝ) ^ (1 - σ) - 1) / (1 - σ) + 1 := sum_Icc_one_rpow_neg_le hσ0 hσ1 hfl1
    _ ≤ (⌊N⌋₊ : ℝ) ^ (1 - σ) / (1 - σ) + 1 := by
        linarith [one_div_pos.mpr h1σ, sub_div ((⌊N⌋₊ : ℝ) ^ (1 - σ)) 1 (1 - σ)]
    _ ≤ N ^ (1 - σ) / (1 - σ) + 1 := by gcongr

/-! ### 2. Long-Resonator Cutoff and Completely Multiplicative Coefficients -/

/-- The long-resonator prime cutoff $X(\theta, T) = \frac{1 - \theta}{4} \log T \log \log T$. -/
noncomputable def resonatorCutoff (θ T : ℝ) : ℝ :=
  ((1 - θ) / 4) * Real.log T * Real.log (Real.log T)
/-- Definitional unfolding of `resonatorCutoff`. -/
theorem resonatorCutoff_def (θ T : ℝ) :
    resonatorCutoff θ T = ((1 - θ) / 4) * Real.log T * Real.log (Real.log T) := by rfl
/-- For any $\theta < 1$, `resonatorCutoff θ T → ∞` as $T \to \infty$. -/
theorem tendsto_resonatorCutoff_atTop {θ : ℝ} (hθ : θ < 1) :
    Tendsto (resonatorCutoff θ) atTop atTop :=
  (Tendsto.const_mul_atTop (by linarith : 0 < (1 - θ) / 4) Real.tendsto_log_atTop).atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

/-- The completely multiplicative resonator coefficient $r_X : \mathbb{N} \to \mathbb{R}$, given
for $n \ge 1$ by $\prod_{p \mid n} (1 - p / X)^{\nu_p(n)}$ when all prime factors of $n$ satisfy
$p \le X$, and $0$ otherwise. -/
noncomputable def resonatorCoeff (X : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ n.factorization p,
    by simp⟩
/-- Definitional unfolding of `resonatorCoeff`. -/
theorem resonatorCoeff_def (X : ℝ) :
    resonatorCoeff X =
      ⟨fun n ↦ if n = 0 then 0 else
        ∏ p ∈ n.primeFactors, (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ n.factorization p,
        by simp⟩ := by rfl
/-- Pointwise evaluation formula for `resonatorCoeff`. -/
theorem resonatorCoeff_apply (X : ℝ) (n : ℕ) :
    resonatorCoeff X n = if n = 0 then 0 else
      ∏ p ∈ n.primeFactors, (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ n.factorization p := by
  rfl
/-- At $n = 1$, `resonatorCoeff X 1 = 1` for every $X \in \mathbb{R}$. -/
@[simp, grind =]
theorem resonatorCoeff_one (X : ℝ) : resonatorCoeff X 1 = 1 := by simp [resonatorCoeff]
/-- For every $X \in \mathbb{R}$, `resonatorCoeff X` is completely multiplicative. -/
theorem isCompletelyMultiplicative_resonatorCoeff (X : ℝ) :
    (resonatorCoeff X).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr
    ⟨resonatorCoeff_one X, fun {m n} hm hn ↦ ?_⟩
  let g : ℕ → ℝ := fun p ↦ if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0
  have hfac : ∀ {k : ℕ}, k ≠ 0 → resonatorCoeff X k = k.factorization.prod (fun p e ↦ g p ^ e) := by
    intro k hk; rw [resonatorCoeff_apply, ite_eq_right hk, Finsupp.prod, Nat.support_factorization]
  rw [hfac (mul_ne_zero hm hn), hfac hm, hfac hn, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
/-- Product rule `resonatorCoeff X (m * n) = resonatorCoeff X m * resonatorCoeff X n`. -/
theorem resonatorCoeff_mul (X : ℝ) (m n : ℕ) :
    resonatorCoeff X (m * n) = resonatorCoeff X m * resonatorCoeff X n :=
  (isCompletelyMultiplicative_resonatorCoeff X).map_mul m n
/-- At any prime $p$, `resonatorCoeff X p` equals $1 - p / X$ if $p \le X$ and $0$ otherwise. -/
theorem resonatorCoeff_prime {X : ℝ} {p : ℕ} (hp : p.Prime) :
    resonatorCoeff X p = if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0 := by
  rw [resonatorCoeff_apply, ite_eq_right hp.ne_zero, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]

private lemma prime_factor_weight_bounds (X : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ∧
      (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ≤ 1 := by
  split_ifs with hpX
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hX_pos : 0 < X := lt_of_lt_of_le hp_pos hpX
    exact ⟨sub_nonneg.mpr ((div_le_one hX_pos).mpr hpX),
      sub_le_self 1 (div_nonneg hp_pos.le hX_pos.le)⟩
  · exact ⟨le_rfl, zero_le_one⟩
/-- Every resonator coefficient `resonatorCoeff X n` is nonnegative. -/
theorem resonatorCoeff_nonneg (X : ℝ) (n : ℕ) : 0 ≤ resonatorCoeff X n := by
  rw [resonatorCoeff_apply]; split_ifs with hn
  · exact le_rfl
  · exact Finset.prod_nonneg fun p hp ↦
      pow_nonneg (prime_factor_weight_bounds X (Nat.prime_of_mem_primeFactors hp)).1 _
/-- Every resonator coefficient satisfies `resonatorCoeff X n ≤ 1`. -/
theorem resonatorCoeff_le_one (X : ℝ) (n : ℕ) : resonatorCoeff X n ≤ 1 := by
  rw [resonatorCoeff_apply]; split_ifs with hn
  · exact zero_le_one
  · refine Finset.prod_le_one₀ (fun p hp ↦ pow_nonneg
      (prime_factor_weight_bounds X (Nat.prime_of_mem_primeFactors hp)).1 _) fun p hp ↦ ?_
    have hb := prime_factor_weight_bounds X (Nat.prime_of_mem_primeFactors hp)
    exact pow_le_one₀ hb.1 hb.2
/-- If $n$ has a prime factor $p > X$, then `resonatorCoeff X n = 0`. -/
theorem resonatorCoeff_eq_zero_of_exists_prime_gt {X : ℝ} {n : ℕ}
    (h : ∃ p ∈ n.primeFactors, X < (p : ℝ)) : resonatorCoeff X n = 0 := by
  rcases h with ⟨p, hp, hXp⟩
  have hfac : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [resonatorCoeff_apply, ite_eq_right (Nat.mem_primeFactors.mp hp).2.2]
  exact Finset.prod_eq_zero hp (by rw [ite_eq_right (not_le.mpr hXp), zero_pow hfac])
/-- Whenever $X \le 2$, `resonatorCoeff X n = 0` for all integers $n \ge 2$. -/
theorem resonatorCoeff_of_le_two {X : ℝ} (hX : X ≤ 2) {n : ℕ} (hn : 2 ≤ n) :
    resonatorCoeff X n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, Nat.minFac_dvd n, hn0⟩
  rcases lt_or_ge X (n.minFac : ℝ) with hlt | hge
  · exact resonatorCoeff_eq_zero_of_exists_prime_gt ⟨n.minFac, hp_mem, hlt⟩
  · have hp2 : (2 : ℝ) ≤ (n.minFac : ℝ) := Nat.cast_le.mpr hp_prime.two_le
    have hfac : n.factorization n.minFac ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem)
    rw [resonatorCoeff_apply, ite_eq_right hn0]
    refine Finset.prod_eq_zero hp_mem ?_
    rw [ite_eq_left hge, le_antisymm hX (hp2.trans hge), le_antisymm (hge.trans hX) hp2,
      div_self two_ne_zero, sub_self, zero_pow hfac]
/-- For $X \ge 0$ and any $X$-smooth positive integer $n \ge 1$, `resonatorCoeff X n` expands over
`Nat.primesLE ⌊X⌋₊` as $\prod_{p \le \lfloor X \rfloor_+} (1 - p / X)^{\nu_p(n)}$. -/
theorem resonatorCoeff_eq_prod_primesLE {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : 1 ≤ n)
    (hs : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ X) :
    resonatorCoeff X n = ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (p : ℝ) / X) ^ n.factorization p := by
  rw [resonatorCoeff_apply, ite_eq_right (by omega : n ≠ 0)]
  have hcongr : ∏ p ∈ n.primeFactors,
        (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ n.factorization p =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ) / X) ^ n.factorization p :=
    Finset.prod_congr rfl fun p hp ↦ by rw [ite_eq_left (hs p hp)]
  rw [hcongr]
  refine Finset.prod_subset (fun p hp ↦ Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff hX).mpr (hs p hp), Nat.prime_of_mem_primeFactors hp⟩) fun p _ hp_not ↦ ?_
  have hfac0 : n.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  rw [hfac0, pow_zero]

private lemma resonatorCoeff_prime_lt_one (X : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖resonatorCoeff X p‖ < 1 := by
  rw [Real.norm_of_nonneg (resonatorCoeff_nonneg X p), resonatorCoeff_prime hp]
  split_ifs with hpX
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    linarith [div_pos hp_pos (lt_of_lt_of_le hp_pos hpX)]
  · exact zero_lt_one
private lemma support_resonatorCoeff_subset_of_pos {X : ℝ} (hX : 0 < X) :
    Function.support (resonatorCoeff X) ⊆ Nat.smoothNumbers (⌊X⌋₊ + 1) := by
  intro n hn; rw [Function.mem_support] at hn
  have hn0 : n ≠ 0 := fun h0 ↦ hn (by simp [h0])
  refine Nat.mem_smoothNumbers_succ_iff.mpr ⟨Nat.pos_of_ne_zero hn0, fun p hp hpn ↦ ?_⟩
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hpX : (p : ℝ) ≤ X := by
    by_contra hgt; exact hn (resonatorCoeff_eq_zero_of_exists_prime_gt ⟨p, hp_mem, not_le.mp hgt⟩)
  exact (Nat.le_floor_iff hX.le).mpr hpX
/-- For $X > 0$, the series $\sum_{n=0}^\infty r_X(n)$ converges to the finite Euler product
$\prod_{p \le \lfloor X \rfloor_+} (1 - r_X(p))^{-1}$. -/
theorem hasSum_resonatorCoeff_eq_prod {X : ℝ} (hX : 0 < X) :
    HasSum (resonatorCoeff X) (∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - resonatorCoeff X p)⁻¹) := by
  let f : ℕ →* ℝ := ⟨⟨resonatorCoeff X, resonatorCoeff_one X⟩, resonatorCoeff_mul X⟩
  have hgeom := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} hp ↦ resonatorCoeff_prime_lt_one X hp) (⌊X⌋₊ + 1)).2
  rw [Nat.primesBelow_add_one] at hgeom
  exact (hasSum_subtype_iff_of_support_subset (support_resonatorCoeff_subset_of_pos hX)).mp hgeom
/-- Summability of `resonatorCoeff X` on $\mathbb{N}$ for every $X \in \mathbb{R}$. -/
theorem summable_resonatorCoeff (X : ℝ) : Summable (resonatorCoeff X) := by
  rcases le_or_gt X 0 with hX | hX
  · refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact resonatorCoeff_of_le_two (hX.trans (by norm_num))
        (by have := Finset.notMem_singleton.mp hn; omega)
  · exact (hasSum_resonatorCoeff_eq_prod hX).summable

/-! ### 3. The Resonator $R_X(t)$, Finite Euler Product, and PNT Upper Bounds -/

/-- The resonator Dirichlet series $R_X(t) = \sum_{n=0}^\infty r_X(n) n^{i t}$ (with $r_X(0) = 0$).
-/
noncomputable def resonator (X t : ℝ) : ℂ :=
  ∑' n : ℕ, (resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ))
/-- Definitional unfolding of `resonator`. -/
theorem resonator_def (X t : ℝ) :
    resonator X t = ∑' n : ℕ, (resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ)) := by
  rfl
private lemma norm_resonator_term_eq (X t : ℝ) (n : ℕ) :
    ‖(resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ))‖ = resonatorCoeff X n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (resonatorCoeff_nonneg X n),
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hre, Real.rpow_zero,
      mul_one]
/-- Absolute convergence of the resonator Dirichlet series for all $X, t \in \mathbb{R}$. -/
theorem summable_norm_resonator_term (X t : ℝ) :
    Summable (fun n : ℕ ↦ ‖(resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ))‖) :=
  (summable_resonatorCoeff X).congr fun n ↦ (norm_resonator_term_eq X t n).symm

/-- Finite Euler product representation of the resonator: for $X > 0$ and $t \in \mathbb{R}$,
$R_X(t) = \prod_{p \le \lfloor X \rfloor_+} (1 - r_X(p) p^{i t})^{-1}$. -/
theorem resonator_eq_prod {X : ℝ} (hX : 0 < X) (t : ℝ) :
    resonator X t = ∏ p ∈ Nat.primesLE ⌊X⌋₊,
      (1 - (resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ)))⁻¹ := by
  let f : ℕ →* ℂ :=
    { toFun := fun n ↦ (resonatorCoeff X n : ℂ) * (n : ℂ) ^ (Complex.I * (t : ℂ))
      map_one' := by simp
      map_mul' := fun m n ↦ by
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        have hcpow : ((m * n : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) =
            (m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)) := by
          simpa [Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_mul] using
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)
              (Complex.I * (t : ℂ))
        rw [resonatorCoeff_mul, Complex.ofReal_mul, hcpow]; ring }
  have hsupp : Function.support f ⊆ Nat.smoothNumbers (⌊X⌋₊ + 1) := fun n hn ↦
    support_resonatorCoeff_subset_of_pos hX (fun h0 ↦ hn (by simp [f, h0]))
  have hlt : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := fun {p} hp ↦ by
    change ‖(resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ))‖ < 1
    rw [norm_resonator_term_eq, ← Real.norm_of_nonneg (resonatorCoeff_nonneg X p)]
    exact resonatorCoeff_prime_lt_one X hp
  have hgeom := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hlt (⌊X⌋₊ + 1)).2
  rw [Nat.primesBelow_add_one] at hgeom
  exact ((hasSum_subtype_iff_of_support_subset hsupp).mp hgeom).tsum_eq

private lemma resonator_of_le_two {X : ℝ} (hX : X ≤ 2) (t : ℝ) : resonator X t = 1 := by
  rw [resonator_def, tsum_eq_single 1]
  · simp
  · intro n hn1; rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [resonatorCoeff_of_le_two hX (by omega : 2 ≤ n), Complex.ofReal_zero, zero_mul]
private lemma one_sub_resonator_prime_ne_zero (X : ℝ) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    1 - (resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ)) ≠ 0 := by
  intro h0
  have hnorm := congrArg (‖·‖) (sub_eq_zero.mp h0).symm
  rw [norm_one, norm_resonator_term_eq] at hnorm
  exact (lt_of_eq_of_lt (Real.norm_of_nonneg (resonatorCoeff_nonneg X p)).symm
    (resonatorCoeff_prime_lt_one X hp)).ne hnorm
/-- Conjugate reflection symmetry $R_X(-t) = \overline{R_X(t)}$ for all $X, t \in \mathbb{R}$. -/
theorem resonator_neg (X t : ℝ) : resonator X (-t) = starRingEnd ℂ (resonator X t) := by
  rw [resonator_def, resonator_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hexp : Complex.I * ((-t : ℝ) : ℂ) = starRingEnd ℂ (Complex.I * (t : ℂ)) := by simp
    rw [hexp, natCast_cpow_conj (Nat.one_le_iff_ne_zero.mpr hn0), map_mul, Complex.conj_ofReal]
/-- Evenness of the resonator norm: $\lVert R_X(-t) \rVert = \lVert R_X(t) \rVert$. -/
@[simp]
theorem norm_resonator_neg (X t : ℝ) : ‖resonator X (-t)‖ = ‖resonator X t‖ := by
  rw [resonator_neg, RCLike.norm_conj]
/-- Non-vanishing of the resonator $R_X(t) \ne 0$ for all $X, t \in \mathbb{R}$. -/
theorem resonator_ne_zero (X t : ℝ) : resonator X t ≠ 0 := by
  rcases le_or_gt X 0 with hX | hX
  · rw [resonator_of_le_two (hX.trans (by norm_num))]; exact one_ne_zero
  · rw [resonator_eq_prod hX t]
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
      inv_ne_zero (one_sub_resonator_prime_ne_zero X (Nat.prime_of_mem_primesLE hp) t)
/-- Strict positivity of the resonator norm $\lVert R_X(t) \rVert > 0$. -/
theorem norm_resonator_pos (X t : ℝ) : 0 < ‖resonator X t‖ :=
  norm_pos_iff.mpr (resonator_ne_zero X t)
/-- Continuity of $t \mapsto R_X(t)$ on $\mathbb{R}$ for every cutoff $X \in \mathbb{R}$. -/
theorem continuous_resonator (X : ℝ) : Continuous (resonator X) := by
  rcases le_or_gt X 0 with hX | hX
  · rw [show resonator X = fun _ : ℝ ↦ (1 : ℂ) from
      funext (resonator_of_le_two (hX.trans (by norm_num)))]; exact continuous_const
  · rw [show resonator X = fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊X⌋₊,
        (1 - (resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ)))⁻¹ from
      funext (resonator_eq_prod hX)]
    refine continuous_prod_finset _ fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hcont_sub : Continuous (fun t : ℝ ↦
        1 - (resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ))) := by
      rw [show (fun t : ℝ ↦ 1 - (resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ 1 - (resonatorCoeff X p : ℂ) *
          Complex.exp (Complex.log (p : ℂ) * (Complex.I * (t : ℂ))) by
          ext t; rw [Complex.cpow_def_of_ne_zero hp_ne]]; fun_prop
    exact hcont_sub.inv₀ (one_sub_resonator_prime_ne_zero X hp_prime)
/-- Pointwise Euler-product norm upper bound: for $X > 0$ and $t \in \mathbb{R}$,
$\lVert R_X(t) \rVert \le \prod_{p \le \lfloor X \rfloor_+} \frac{X}{p}$. -/
theorem norm_resonator_le_prod {X : ℝ} (hX : 0 < X) (t : ℝ) :
    ‖resonator X t‖ ≤ ∏ p ∈ Nat.primesLE ⌊X⌋₊, (X / (p : ℝ)) := by
  rw [resonator_eq_prod hX t, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hpX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp (Nat.le_of_mem_primesLE hp)
  set z : ℂ := (resonatorCoeff X p : ℂ) * (p : ℂ) ^ (Complex.I * (t : ℂ))
  have hz_norm : ‖z‖ = 1 - (p : ℝ) / X := by
    rw [norm_resonator_term_eq, resonatorCoeff_prime hp_prime, ite_eq_left hpX]
  have hrev : (p : ℝ) / X ≤ ‖1 - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, hz_norm] at h; linarith
  rw [norm_inv]; exact (inv_anti₀ (div_pos hp_pos hX) hrev).trans_eq (inv_div (p : ℝ) X)
/-- Logarithmic upper bound on the resonator norm: for $X > 0$ and $t \in \mathbb{R}$,
$\log \lVert R_X(t) \rVert \le \sum_{p \le \lfloor X \rfloor_+} (\log X - \log p)$. -/
theorem log_norm_resonator_le {X : ℝ} (hX : 0 < X) (t : ℝ) :
    Real.log ‖resonator X t‖ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ)) := by
  calc Real.log ‖resonator X t‖
      ≤ Real.log (∏ p ∈ Nat.primesLE ⌊X⌋₊, (X / (p : ℝ))) :=
        Real.log_le_log (norm_resonator_pos X t) (norm_resonator_le_prod hX t)
    _ = ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log (X / (p : ℝ)) := Real.log_prod fun p hp ↦
        (div_pos hX (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos)).ne'
    _ = ∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ)) := Finset.sum_congr rfl fun p hp ↦
        Real.log_div hX.ne' (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos).ne'
private lemma sum_primesLE_log_sub_eq_log_mul_integral {X : ℝ} (hX : 2 ≤ X) :
    (∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ))) =
      Real.log X * ∫ t in (2 : ℝ)..X, Chebyshev.theta t / (t * Real.log t ^ 2) := by
  have hlogX_ne : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
  have habel := Chebyshev.primeCounting_eq_theta_div_log_add_integral hX
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
    ← Chebyshev.theta_eq_sum_primesLE, habel, add_mul, div_mul_cancel₀ _ hlogX_ne,
    add_sub_cancel_left, mul_comm]

private lemma sum_primesLE_log_sub_div_bounds {X δ T₀ : ℝ} (hX_ge2 : 2 ≤ X) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hT₀ : 2 ≤ T₀)
    (hth : ∀ t : ℝ, T₀ ≤ t → (1 - δ) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + δ) * t)
    (hY_T₀ : T₀ ≤ X ^ (1 - δ)) (hX_neg : X ^ (-δ) ≤ δ)
    (hlow : (2 / Real.log 2 ^ 2) * ((Real.log X) ^ (2 : ℝ) / X ^ δ) ≤ δ) :
    1 - 2 * δ ≤ (∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ))) / (X / Real.log X) ∧
      (∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ))) / (X / Real.log X) ≤
        1 + 5 * δ := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Y : ℝ := X ^ (1 - δ)
  have hY_ge2 : 2 ≤ Y := hT₀.trans hY_T₀
  have hY_le_X : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one X)
  have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ X →
      IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b :=
    fun a b ha hab hbX ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq X).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbX)))
  have hsplit : ∫ t in (2 : ℝ)..X, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..Y, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in Y..X, Chebyshev.theta t / (t * Real.log t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint 2 Y le_rfl hY_ge2 hY_le_X) (hint Y X hY_ge2 hY_le_X le_rfl)).symm
  have hI_low_nn : 0 ≤ ∫ t in (2 : ℝ)..Y, Chebyshev.theta t / (t * Real.log t ^ 2) :=
    intervalIntegral.integral_nonneg hY_ge2 fun t ht ↦ div_nonneg (Chebyshev.theta_nonneg t)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg (Real.log t)))
  have hI_low_ub : ∫ t in (2 : ℝ)..Y, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      Y * (2 / Real.log 2 ^ 2) := by
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := intervalIntegral.integral_mono_on hY_ge2 (hint 2 Y le_rfl hY_ge2 hY_le_X)
      intervalIntegrable_const (g := fun _ ↦ 2 / Real.log 2 ^ 2) fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hth_le := (Chebyshev.theta_le_log_three_mul ht_pos.le).trans
          (mul_le_mul_of_nonneg_right hlog3_le2 ht_pos.le)
        calc Chebyshev.theta t / (t * Real.log t ^ 2)
            ≤ (2 * t) / (t * Real.log t ^ 2) := div_le_div_of_nonneg_right hth_le (by positivity)
          _ = 2 / Real.log t ^ 2 := by field_simp [ht_pos.ne']
          _ ≤ 2 / Real.log 2 ^ 2 := div_le_div_of_nonneg_left (by norm_num)
              (sq_pos_of_pos hlog2_pos) (pow_le_pow_left₀ hlog2_pos.le
                (Real.log_le_log two_pos ht.1) 2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hI_high_lb : (X - Y) * ((1 - δ) / Real.log X ^ 2) ≤
      ∫ t in Y..X, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    have h1 := intervalIntegral.integral_mono_on hY_le_X
      (intervalIntegrable_const (c := (1 - δ) / Real.log X ^ 2))
      (hint Y X hY_ge2 hY_le_X le_rfl) fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [hY_ge2, ht.1]
        have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [hY_ge2, ht.1])
        calc (1 - δ) / Real.log X ^ 2
            ≤ (1 - δ) / Real.log t ^ 2 := div_le_div_of_nonneg_left h1δ_pos.le
              (sq_pos_of_pos hlogt_pos)
              (pow_le_pow_left₀ hlogt_pos.le (Real.log_le_log ht_pos ht.2) 2)
          _ = ((1 - δ) * t) / (t * Real.log t ^ 2) := by field_simp [ht_pos.ne']
          _ ≤ Chebyshev.theta t / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hth t (hY_T₀.trans ht.1)).1 (by positivity)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hI_high_ub : ∫ t in Y..X, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      X * ((1 + δ) / ((1 - δ) ^ 2 * Real.log X ^ 2)) := by
    have hlogY : Real.log Y = (1 - δ) * Real.log X := Real.log_rpow hX_pos (1 - δ)
    have hlogY_pos : 0 < (1 - δ) * Real.log X := mul_pos h1δ_pos hlogX_pos
    have h1 := intervalIntegral.integral_mono_on hY_le_X (hint Y X hY_ge2 hY_le_X le_rfl)
      (intervalIntegrable_const (c := (1 + δ) / ((1 - δ) ^ 2 * Real.log X ^ 2))) fun t ht ↦ by
        have ht_pos : 0 < t := by linarith [hY_ge2, ht.1]
        have hlogt_ge : (1 - δ) * Real.log X ≤ Real.log t :=
          hlogY ▸ Real.log_le_log (by positivity) ht.1
        calc Chebyshev.theta t / (t * Real.log t ^ 2)
            ≤ ((1 + δ) * t) / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hth t (hY_T₀.trans ht.1)).2 (by positivity)
          _ = (1 + δ) / Real.log t ^ 2 := by field_simp [ht_pos.ne']
          _ ≤ (1 + δ) / (((1 - δ) * Real.log X) ^ 2) := div_le_div_of_nonneg_left (by positivity)
              (sq_pos_of_pos hlogY_pos) (pow_le_pow_left₀ hlogY_pos.le hlogt_ge 2)
          _ = (1 + δ) / ((1 - δ) ^ 2 * Real.log X ^ 2) := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hX_pos (1 - δ)])
      (by positivity))
  set Q : ℝ := (∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ))) / (X / Real.log X)
  have hQ_eq : Q = (Real.log X ^ 2 / X) *
      ∫ t in (2 : ℝ)..X, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    dsimp [Q]; rw [sum_primesLE_log_sub_eq_log_mul_integral hX_ge2]
    field_simp [hX_pos.ne', hlogX_pos.ne']
  have hY_div_X : Y / X = X ^ (-δ) := by
    dsimp [Y]; rw [← Real.rpow_sub_one hX_pos.ne']; congr 1; ring
  have hlow_term : (Real.log X ^ 2 / X) * (Y * (2 / Real.log 2 ^ 2)) ≤ δ := by
    have hYX : Y / X = (X ^ δ)⁻¹ := by rw [hY_div_X, Real.rpow_neg hX_pos.le]
    have heq : (Real.log X ^ 2 / X) * (Y * (2 / Real.log 2 ^ 2)) =
        (2 / Real.log 2 ^ 2) * ((Real.log X) ^ (2 : ℝ) / X ^ δ) := by
      rw [Real.rpow_two]; calc (Real.log X ^ 2 / X) * (Y * (2 / Real.log 2 ^ 2))
          = (2 / Real.log 2 ^ 2) * Real.log X ^ 2 * (Y / X) := by ring
        _ = (2 / Real.log 2 ^ 2) * (Real.log X ^ 2 / X ^ δ) := by rw [hYX]; ring
    exact heq.trans_le hlow
  refine ⟨?_, ?_⟩
  · have h1 : (Real.log X ^ 2 / X) * ((X - Y) * ((1 - δ) / Real.log X ^ 2)) ≤ Q := by
      rw [hQ_eq, hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : (Real.log X ^ 2 / X) * ((X - Y) * ((1 - δ) / Real.log X ^ 2)) =
        (1 - X ^ (-δ)) * (1 - δ) := by rw [← hY_div_X]; field_simp [hX_pos.ne', hlogX_pos.ne']
    rw [hsimp] at h1
    nlinarith [sq_nonneg δ, mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1 - X ^ (-δ))
      h1δ_pos.le]
  · have h1 : Q ≤ (Real.log X ^ 2 / X) * (Y * (2 / Real.log 2 ^ 2)) +
        (Real.log X ^ 2 / X) * (X * ((1 + δ) / ((1 - δ) ^ 2 * Real.log X ^ 2))) := by
      rw [hQ_eq, hsplit, mul_add]; exact add_le_add
        (mul_le_mul_of_nonneg_left hI_low_ub (by positivity))
        (mul_le_mul_of_nonneg_left hI_high_ub (by positivity))
    have hsimp : (Real.log X ^ 2 / X) * (X * ((1 + δ) / ((1 - δ) ^ 2 * Real.log X ^ 2))) =
        (1 + δ) / (1 - δ) ^ 2 := by field_simp [hX_pos.ne', hlogX_pos.ne', h1δ_pos.ne']
    have hrat : (1 + δ) / (1 - δ) ^ 2 ≤ 1 + 4 * δ := by
      rw [div_le_iff₀ (sq_pos_of_pos h1δ_pos)]; nlinarith [sq_nonneg δ]
    rw [hsimp] at h1; linarith
/-- Prime Number Theorem asymptotic for $\sum_{p \le \lfloor X \rfloor_+} (\log X - \log p)$:
$\frac{\sum_{p \le \lfloor X \rfloor_+} (\log X - \log p)}{X / \log X} \to 1$ as $X \to \infty$. -/
theorem tendsto_sum_primesLE_log_sub_div :
    Tendsto (fun X : ℝ ↦
      (∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ))) / (X / Real.log X))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set η : ℝ := min (ε / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
  set δ : ℝ := η / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 16 := by have : η ≤ 1 / 2 := min_le_right _ _; dsimp [δ]; linarith
  obtain ⟨c_th, C_th, hc_th, _, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  have hexp_lim : Tendsto (fun t : ℝ ↦ C_th * Real.exp (-c_th * Real.sqrt (Real.log t)))
      atTop (𝓝 0) := by
    have hsq := Tendsto.const_mul_atTop hc_th (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    simpa [mul_zero, Function.comp_apply, neg_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul C_th
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim δ hδ_pos
  set T₀ : ℝ := max 2 T₁
  have hth : ∀ t : ℝ, T₀ ≤ t → (1 - δ) * t ≤ Chebyshev.theta t ∧
      Chebyshev.theta t ≤ (1 + δ) * t := fun t ht ↦ by
    have ht2 : 2 ≤ t := (le_max_left 2 T₁).trans ht
    have hd := hT₁ t ((le_max_right 2 T₁).trans ht); rw [Real.dist_eq, sub_zero] at hd
    have hsmall : C_th * Real.exp (-c_th * Real.sqrt (Real.log t)) ≤ δ :=
      (le_abs_self _).trans hd.le
    have herr : |Chebyshev.theta t - t| ≤ δ * t :=
      (htheta t ht2).trans (by nlinarith [mul_le_mul_of_nonneg_right hsmall (by linarith : 0 ≤ t)])
    exact ⟨by linarith [(abs_le.mp herr).1], by linarith [(abs_le.mp herr).2]⟩
  have hlow_lim : Tendsto
      (fun X : ℝ ↦ (2 / Real.log 2 ^ 2) * ((Real.log X) ^ (2 : ℝ) / X ^ δ)) atTop (𝓝 0) := by
    simpa [mul_zero] using (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hδ_pos).tendsto_div_nhds_zero
      |>.const_mul (2 / Real.log 2 ^ 2)
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hlow_lim δ hδ_pos
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp (tendsto_rpow_neg_atTop hδ_pos) δ hδ_pos
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_rpow_atTop (by linarith : 0 < 1 - δ)) T₀)
  refine ⟨max (max 2 X₁) (max X₂ X₃), fun X hX ↦ ?_⟩
  have hX_ge2 : 2 ≤ X := ((le_max_left 2 X₁).trans (le_max_left _ _)).trans hX
  have hd1 := hX₁ X (((le_max_right 2 X₁).trans (le_max_left _ _)).trans hX)
  have hd2 := hX₂ X (((le_max_left X₂ X₃).trans (le_max_right _ _)).trans hX)
  rw [Real.dist_eq, sub_zero] at hd1 hd2
  obtain ⟨hlo, hhi⟩ := sum_primesLE_log_sub_div_bounds hX_ge2 hδ_pos hδ_le (le_max_left 2 T₁) hth
    (hX₃ X (((le_max_right X₂ X₃).trans (le_max_right _ _)).trans hX))
    ((le_abs_self _).trans hd2.le) ((le_abs_self _).trans hd1.le)
  rw [Real.dist_eq, abs_lt]
  have hη_eps : η ≤ ε / 2 := min_le_left _ _
  exact ⟨by dsimp [δ] at hlo; linarith, by dsimp [δ] at hhi; linarith⟩
/-- Uniform Prime Number Theorem upper bound on the squared resonator norm: for $0 < \theta < 1$
and $\varepsilon > 0$, there exists $T_0 > 1$ such that for all $T \ge T_0$ and $t \in \mathbb{R}$,
$\lVert R_{X(\theta, T)}(t) \rVert^2 \le T^{2 \frac{1 - \theta}{4} + \varepsilon}$. -/
theorem exists_norm_resonator_sq_le_rpow {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ T₀ > 1, ∀ T ≥ T₀, ∀ t : ℝ,
      ‖resonator (resonatorCutoff θ T) t‖ ^ 2 ≤ T ^ (2 * ((1 - θ) / 4) + ε) := by
  set η : ℝ := (1 - θ) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h2η_le1 : 2 * η ≤ 1 := by dsimp [η]; linarith
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp tendsto_sum_primesLE_log_sub_div ε hε
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_resonatorCutoff_atTop hθ1) (max 2 X₁))
  set T₂ : ℝ := Real.exp (Real.exp (max 1 (1 / η)))
  have hT₂_gt1 : 1 < T₂ := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
  refine ⟨max T₁ T₂, lt_of_lt_of_le hT₂_gt1 (le_max_right T₁ T₂), fun T hT t ↦ ?_⟩
  have hT_ge2 : T₂ ≤ T := (le_max_right T₁ T₂).trans hT
  have hT_pos : 0 < T := zero_lt_one.trans (lt_of_lt_of_le hT₂_gt1 hT_ge2)
  have hlogT_ge : Real.exp (max 1 (1 / η)) ≤ Real.log T := by
    have h := Real.log_le_log (Real.exp_pos _) hT_ge2; rwa [Real.log_exp] at h
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans (lt_of_lt_of_le
    (Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hlogT_ge)
  have hllT_ge : max 1 (1 / η) ≤ Real.log (Real.log T) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogT_ge; rwa [Real.log_exp] at h
  set X : ℝ := resonatorCutoff θ T
  have hX_max : max 2 X₁ ≤ X := hT₁ T ((le_max_left T₁ T₂).trans hT)
  have hX_pos : 0 < X := lt_of_lt_of_le two_pos ((le_max_left 2 X₁).trans hX_max)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (lt_of_lt_of_le one_lt_two
    ((le_max_left 2 X₁).trans hX_max))
  have hη_ll : 1 ≤ η * Real.log (Real.log T) := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right 1 (1 / η)).trans hllT_ge) hη_pos.le
    rwa [mul_one_div_cancel hη_pos.ne'] at h
  have hlogT_le_X : Real.log T ≤ X := by
    calc Real.log T = 1 * Real.log T := (one_mul _).symm
      _ ≤ (η * Real.log (Real.log T)) * Real.log T :=
          mul_le_mul_of_nonneg_right hη_ll hlogT_pos.le
      _ = X := by dsimp [X, resonatorCutoff, η]; ring
  have hX_div_logX : X / Real.log X ≤ η * Real.log T := by
    rw [div_le_iff₀ hlogX_pos]
    calc X = (η * Real.log T) * Real.log (Real.log T) := by dsimp [X, resonatorCutoff, η]
      _ ≤ (η * Real.log T) * Real.log X :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hlogT_pos hlogT_le_X) (by positivity)
  have hsum_ub : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log X - Real.log (p : ℝ)) ≤
      (1 + ε) * (X / Real.log X) := by
    have hd := hX₁ X ((le_max_right 2 X₁).trans hX_max); rw [Real.dist_eq] at hd
    exact (div_le_iff₀ (div_pos hX_pos hlogX_pos)).mp (by linarith [(abs_lt.mp hd).2])
  have hlog_sq : Real.log (‖resonator X t‖ ^ 2) ≤ (2 * η + ε) * Real.log T := by
    rw [Real.log_pow, Nat.cast_ofNat]
    have h1 := log_norm_resonator_le hX_pos t
    have h2 := hsum_ub.trans (mul_le_mul_of_nonneg_left hX_div_logX (by linarith))
    have hcoef : 2 * (1 + ε) * η ≤ 2 * η + ε := by nlinarith
    calc 2 * Real.log ‖resonator X t‖ ≤ 2 * ((1 + ε) * (η * Real.log T)) := by linarith
      _ = (2 * (1 + ε) * η) * Real.log T := by ring
      _ ≤ (2 * η + ε) * Real.log T := mul_le_mul_of_nonneg_right hcoef hlogT_pos.le
  rw [← Real.exp_log (sq_pos_of_pos (norm_resonator_pos X t)), Real.rpow_def_of_pos hT_pos,
    mul_comm (Real.log T)]
  exact Real.exp_le_exp.mpr hlog_sq

/-! ### 4. Smooth Weighted Sum $\mathcal{A}(x, y)$ and Prime-Valuation Difference Bounds -/

/-- The smooth weighted sum $\mathcal{A}(x, y) = \sum_{n \in \mathcal{S}(x, y)} r_y(n)$ of
resonator coefficients over $y$-smooth positive integers up to $x$. -/
noncomputable def resonatorSmoothSum (x y : ℝ) : ℝ :=
  ∑ n ∈ Nat.smoothUpToReal x y, resonatorCoeff y n
/-- Definitional unfolding of `resonatorSmoothSum`. -/
theorem resonatorSmoothSum_def (x y : ℝ) :
    resonatorSmoothSum x y = ∑ n ∈ Nat.smoothUpToReal x y, resonatorCoeff y n := by rfl
/-- For $X \ge 0$, `resonatorSmoothSum x X` equals $\sum_{1 \le n \le \lfloor x \rfloor_+} r_X(n)$
since $r_X(n) = 0$ whenever $P^+(n) > X$. -/
theorem resonatorSmoothSum_eq_sum_Icc {x X : ℝ} (hX : 0 ≤ X) :
    resonatorSmoothSum x X = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, resonatorCoeff X n := by
  rw [resonatorSmoothSum_def, Nat.smoothUpToReal_eq_factoredNumbersIcc hX]
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_Icc.mpr (Nat.mem_factoredNumbersIcc.mp hn).1)
    fun n hn hnot ↦ ?_
  rw [Nat.mem_factoredNumbersIcc, not_and] at hnot
  rcases Finset.not_subset.mp (hnot (Finset.mem_Icc.mp hn)) with ⟨p, hp_fac, hp_not⟩
  have hp_gt_fl : ⌊X⌋₊ < p := by
    by_contra hle
    exact hp_not (Nat.mem_primesLE.mpr ⟨not_lt.mp hle, Nat.prime_of_mem_primeFactors hp_fac⟩)
  exact resonatorCoeff_eq_zero_of_exists_prime_gt ⟨p, hp_fac, Nat.lt_of_floor_lt hp_gt_fl⟩
/-- Nonnegativity of the smooth weighted sum `resonatorSmoothSum x y ≥ 0`. -/
theorem resonatorSmoothSum_nonneg (x y : ℝ) : 0 ≤ resonatorSmoothSum x y :=
  Finset.sum_nonneg fun n _ ↦ resonatorCoeff_nonneg y n
/-- Upper bound `resonatorSmoothSum x y ≤ (Nat.smoothUpToReal x y).card` from $r_y(n) \le 1$. -/
theorem resonatorSmoothSum_le_card_smoothUpToReal (x y : ℝ) :
    resonatorSmoothSum x y ≤ ((Nat.smoothUpToReal x y).card : ℝ) := by
  calc resonatorSmoothSum x y ≤ ∑ _n ∈ Nat.smoothUpToReal x y, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ resonatorCoeff_le_one y n
    _ = ((Nat.smoothUpToReal x y).card : ℝ) := by simp
/-- Classical product inequality $1 - \prod_{i \in s} (1 - x_i) \le \sum_{i \in s} x_i$ for
$0 \le x_i \le 1$. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, x i ≤ 1 := fun i hi ↦ hx1 i (Finset.mem_insert_of_mem hi)
    set P : ℝ := ∏ i ∈ s, (1 - x i)
    have hP_le1 : P ≤ 1 := Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hs1 i hi))
      (fun i hi ↦ sub_le_self 1 (hs0 i hi))
    have hih : 1 - P ≤ ∑ i ∈ s, x i := ih hs0 hs1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    change 1 - (1 - x a) * P ≤ x a + ∑ i ∈ s, x i; nlinarith
/-- Bernoulli-type bound $1 - (1 - x)^k \le k x$ for $0 \le x \le 1$ and $k \in \mathbb{N}$. -/
theorem one_sub_one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (1 - x) ^ k ≤ (k : ℝ) * x := by
  simpa using one_sub_prod_one_sub_le_sum (Finset.range k) (x := fun _ ↦ x)
    (fun _ _ ↦ hx0) (fun _ _ ↦ hx1)
/-- Pointwise prime-valuation bound on $1 - r_X(k)$ for $X > 0$ and $k \in \mathcal{S}(t, X)$:
$1 - r_X(k) \le \frac{1}{X} \sum_{p \le \lfloor X \rfloor_+} \nu_p(k) p$. -/
theorem one_sub_resonatorCoeff_le {t X : ℝ} (hX : 0 < X) {k : ℕ}
    (hk : k ∈ Nat.smoothUpToReal t X) :
    1 - resonatorCoeff X k ≤
      (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (k.factorization p : ℝ) * (p : ℝ) := by
  rcases Nat.mem_smoothUpToReal.mp hk with ⟨⟨hk1, _⟩, hks⟩
  rw [resonatorCoeff_eq_prod_primesLE hX.le hk1 hks]
  let y : ℕ → ℝ := fun p ↦ 1 - (1 - (p : ℝ) / X) ^ k.factorization p
  have hprod_eq : (∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (p : ℝ) / X) ^ k.factorization p) =
      ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - y p) :=
    Finset.prod_congr rfl fun p _ ↦ by dsimp [y]; ring
  have hy : ∀ p ∈ Nat.primesLE ⌊X⌋₊, 0 ≤ y p ∧ y p ≤ 1 := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
    have hpX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp (Nat.le_of_mem_primesLE hp)
    exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr ((div_le_one hX).mpr hpX))
      (sub_le_self 1 (div_nonneg hp_pos.le hX.le))),
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr ((div_le_one hX).mpr hpX)) _)⟩
  calc 1 - ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - (p : ℝ) / X) ^ k.factorization p
      = 1 - ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 - y p) := by rw [hprod_eq]
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, y p :=
        one_sub_prod_one_sub_le_sum _ (fun p hp ↦ (hy p hp).1) (fun p hp ↦ (hy p hp).2)
    _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (k.factorization p : ℝ) * ((p : ℝ) / X) :=
        Finset.sum_le_sum fun p hp ↦ one_sub_one_sub_pow_le_mul
          (div_nonneg (Nat.cast_nonneg p) hX.le)
          ((div_le_one hX).mpr ((Nat.le_floor_iff hX.le).mp (Nat.le_of_mem_primesLE hp))) _
    _ = (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (k.factorization p : ℝ) * (p : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_smoothUpToReal_factorization_le {t X : ℝ} (ht : 1 ≤ t) {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Nat.smoothUpToReal t X, k.factorization p ≤
      ∑ β ∈ Finset.Icc 1 (Nat.log 2 ⌊t⌋₊ + 1),
        (Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card := by
  set B : ℕ := Nat.log 2 ⌊t⌋₊ + 1
  have hflt1 : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
  have hp_posR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hfac_eq : ∀ k ∈ Nat.smoothUpToReal t X,
      k.factorization p = ∑ β ∈ Finset.Icc 1 B, if p ^ β ∣ k then 1 else 0 := fun k hk ↦ by
    rcases (Nat.mem_smoothUpToReal.mp hk).1 with ⟨hk1, hkt⟩
    set v : ℕ := k.factorization p
    have hv_le_B : v ≤ B := by
      have h2v : 2 ^ v ≤ ⌊t⌋₊ := (Nat.pow_le_pow_left hp.two_le v).trans
        ((Nat.le_of_dvd hk1 (Nat.ordProj_dvd k p)).trans hkt)
      exact (Nat.le_log_of_pow_le Nat.one_lt_two h2v).trans (Nat.le_succ _)
    have hfilter : (Finset.Icc 1 B).filter (fun β ↦ p ^ β ∣ k) = Finset.Icc 1 v := by
      ext β; simp only [Finset.mem_filter, Finset.mem_Icc,
        hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)]; omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
  calc ∑ k ∈ Nat.smoothUpToReal t X, k.factorization p
      = ∑ k ∈ Nat.smoothUpToReal t X, ∑ β ∈ Finset.Icc 1 B, if p ^ β ∣ k then 1 else 0 :=
        Finset.sum_congr rfl hfac_eq
    _ = ∑ β ∈ Finset.Icc 1 B, ((Nat.smoothUpToReal t X).filter (fun k ↦ p ^ β ∣ k)).card := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ β ∈ Finset.Icc 1 B, (Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card := by
        refine Finset.sum_le_sum fun β _ ↦ Finset.card_le_card_of_injOn (fun k ↦ k / p ^ β)
          (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hk) with ⟨hk_sm, ⟨ℓ, rfl⟩⟩
          rcases Nat.mem_smoothUpToReal_iff_prime_dvd.mp hk_sm with ⟨hk1, hkt, hkp⟩
          dsimp only; rw [Finset.mem_coe, Nat.mul_div_cancel_left ℓ (pow_pos hp.pos β),
            Nat.mem_smoothUpToReal_iff_prime_dvd]
          have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk1
          have hℓ_le : (ℓ : ℝ) ≤ t / (p : ℝ) ^ β := by
            rw [le_div_iff₀ (pow_pos hp_posR β), mul_comm]; exact_mod_cast hkt
          exact ⟨hℓ1, hℓ_le, fun q hq hqℓ ↦ hkp q hq (hqℓ.trans (dvd_mul_left ℓ (p ^ β)))⟩
        · dsimp only at heq
          have hd₁ : p ^ β ∣ k₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
          have hd₂ : p ^ β ∣ k₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
          rw [← Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
/-- Prime-power sum bound on $\Psi(t, X) - \mathcal{A}(t, X)$ for $t \ge 1$ and $X \ge 1$:
$\Psi(t, X) - \mathcal{A}(t, X) \le \frac{1}{X} \sum_{p \le \lfloor X \rfloor_+} p
  \sum_{\beta = 1}^{\lfloor \log_2 \lfloor t \rfloor_+ \rfloor + 1} \Psi(t / p^\beta, X)$. -/
theorem card_smoothUpToReal_sub_resonatorSmoothSum_le_sum {t X : ℝ} (ht : 1 ≤ t) (hX : 1 ≤ X) :
    ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X ≤
      (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) *
        ∑ β ∈ Finset.Icc 1 (Nat.log 2 ⌊t⌋₊ + 1),
          ((Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card : ℝ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hdiff : ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X =
      ∑ k ∈ Nat.smoothUpToReal t X, (1 - resonatorCoeff X k) := by
    rw [resonatorSmoothSum_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X
      = ∑ k ∈ Nat.smoothUpToReal t X, (1 - resonatorCoeff X k) := hdiff
    _ ≤ ∑ k ∈ Nat.smoothUpToReal t X,
          (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (k.factorization p : ℝ) * (p : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ one_sub_resonatorCoeff_le hX_pos hk
    _ = (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) *
          ∑ k ∈ Nat.smoothUpToReal t X, (k.factorization p : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) *
          ∑ β ∈ Finset.Icc 1 (Nat.log 2 ⌊t⌋₊ + 1),
            ((Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)
        exact_mod_cast sum_smoothUpToReal_factorization_le ht (Nat.prime_of_mem_primesLE hp)

private lemma card_smoothUpToReal_le_self {y X : ℝ} (hy : 0 ≤ y) :
    ((Nat.smoothUpToReal y X).card : ℝ) ≤ y := by
  have hsub : Nat.smoothUpToReal y X ⊆ Finset.Icc 1 ⌊y⌋₊ := fun n hn ↦
    Finset.mem_Icc.mpr (Nat.mem_smoothUpToReal.mp hn).1
  have hcard : (Nat.smoothUpToReal y X).card ≤ ⌊y⌋₊ := by
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hy)
private lemma sum_Icc_one_inv_pow_le {p B : ℕ} (hp : 2 ≤ p) :
    ∑ β ∈ Finset.Icc 1 B, (((p : ℝ) ^ β)⁻¹) ≤ 1 / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have himg : Finset.Icc 1 B = (Finset.range B).image (· + 1) := by
    ext β; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h ↦ ⟨β - 1, by omega, by omega⟩, by rintro ⟨j, hj, rfl⟩; omega⟩
  have hr_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  calc ∑ β ∈ Finset.Icc 1 B, (((p : ℝ) ^ β)⁻¹)
      = ∑ j ∈ Finset.range B, (((p : ℝ)⁻¹) ^ (j + 1)) := by
        rw [himg, Finset.sum_image fun _ _ _ _ h ↦ by omega]
        exact Finset.sum_congr rfl fun j _ ↦ (inv_pow (p : ℝ) (j + 1)).symm
    _ = (p : ℝ)⁻¹ * ∑ j ∈ Finset.range B, ((p : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    _ = (p : ℝ)⁻¹ * ((1 - ((p : ℝ)⁻¹) ^ B) / (1 - (p : ℝ)⁻¹)) := by
        rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ (p : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (sub_pos.mpr hr_lt1).le)
          (by positivity)
    _ = 1 / ((p : ℝ) - 1) := by field_simp [hp_pos.ne', hp1_pos.ne']
/-- Uniform explicit upper bound $\Psi(t, X) - \mathcal{A}(t, X) \le \frac{3 t}{\log X}$ for all
$t \ge 0$ and $X \ge 2$. -/
theorem card_smoothUpToReal_sub_resonatorSmoothSum_le_div_log {t X : ℝ} (ht : 0 ≤ t)
    (hX : 2 ≤ X) :
    ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X ≤ 3 * t / Real.log X := by
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  rcases lt_or_ge t 1 with ht1 | ht1
  · rw [resonatorSmoothSum_def, Nat.smoothUpToReal_of_lt_one ht1 X]
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty, sub_zero]; positivity
  · set B : ℕ := Nat.log 2 ⌊t⌋₊ + 1
    have hX_pos : 0 < X := by linarith
    have hterm : ∀ p ∈ Nat.primesLE ⌊X⌋₊,
        (p : ℝ) * ∑ β ∈ Finset.Icc 1 B,
          ((Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card : ℝ) ≤ 2 * t := fun p hp ↦ by
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_prime.two_le
      calc (p : ℝ) * ∑ β ∈ Finset.Icc 1 B,
              ((Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card : ℝ)
          ≤ (p : ℝ) * ∑ β ∈ Finset.Icc 1 B, (t / (p : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦
              card_smoothUpToReal_le_self (div_nonneg ht (by positivity))) (Nat.cast_nonneg p)
        _ = (t * (p : ℝ)) * ∑ β ∈ Finset.Icc 1 B, (((p : ℝ) ^ β)⁻¹) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun β _ ↦ by rw [div_eq_mul_inv]; ring
        _ ≤ (t * (p : ℝ)) * (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_inv_pow_le hp_prime.two_le) (by positivity)
        _ = t * ((p : ℝ) / ((p : ℝ) - 1)) := by ring
        _ ≤ t * 2 := mul_le_mul_of_nonneg_left
            ((div_le_iff₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)) ht
        _ = 2 * t := mul_comm t 2
    have hpi := Nat.primeCounting_floor_le_125506_mul_div_log (x := X) (by linarith)
    calc ((Nat.smoothUpToReal t X).card : ℝ) - resonatorSmoothSum t X
        ≤ (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) *
            ∑ β ∈ Finset.Icc 1 B, ((Nat.smoothUpToReal (t / (p : ℝ) ^ β) X).card : ℝ) :=
          card_smoothUpToReal_sub_resonatorSmoothSum_le_sum ht1 (by linarith)
      _ ≤ (1 / X) * ∑ _p ∈ Nat.primesLE ⌊X⌋₊, (2 * t) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (2 * t / X) * (Nat.primeCounting ⌊X⌋₊ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]; ring
      _ ≤ (2 * t / X) * ((125506 / 100000 : ℝ) * X / Real.log X) :=
          mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = (251012 / 100000 : ℝ) * (t / Real.log X) := by
          field_simp [hX_pos.ne', hlogX_pos.ne']; ring
      _ ≤ 3 * t / Real.log X := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg ht hlogX_pos.le)

end Papers.arxiv_2609_18938
