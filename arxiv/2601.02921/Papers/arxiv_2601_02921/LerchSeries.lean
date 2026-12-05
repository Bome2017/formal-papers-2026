module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, Biswajyoti Saha,
   "Ramaswami Type translation formulae for the polylogarithm functions", arXiv:2601.02921,
   https://arxiv.org/abs/2601.02921, DOI: https://doi.org/10.1007/s11139-026-01436-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02921.Defs
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.NumberTheory.LSeries.LerchZeta

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Lerch Zeta Series and Power-Series Expansions

This module formalizes the foundational Lerch zeta series identities, iterated parameter
derivatives, and Taylor expansion in the shift parameter under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_02921.summable_norm_lerchPhi_term`,
  `Papers.arxiv_2601_02921.summable_lerchPhi_term`,
  `Papers.arxiv_2601_02921.hasSum_lerchPhi`: absolute convergence and `HasSum` for `lerchPhi`.
- `Papers.arxiv_2601_02921.mul_lerchPhi_one`,
  `Papers.arxiv_2601_02921.lerchPhi_exp_two_pi_I`: bridges to `Complex.polylog` and `lerchZeta`.
- `Papers.arxiv_2601_02921.lerchPhi_sub_mul_add_one`,
  `Papers.arxiv_2601_02921.lerchPhi_nat_mul`: shift and multiplication identities for
  `lerchPhi`.
- `Papers.arxiv_2601_02921.iteratedDeriv_lerchPhi_add_one`: iterated derivatives of
  `a ↦ lerchPhi s (a + 1) z`.
- `Papers.arxiv_2601_02921.tendsto_polylog_add_nat`,
  `Papers.arxiv_2601_02921.tendsto_norm_pochhammerCoeff_ratio`,
  `Papers.arxiv_2601_02921.summable_taylor_lerchPhi_of_abs_lt_one`,
  `Papers.arxiv_2601_02921.not_summable_taylor_lerchPhi_of_one_lt_abs`,
  `Papers.arxiv_2601_02921.radius_taylor_lerchPhi`: ratio limits and radius of convergence `1`.
- `Papers.arxiv_2601_02921.hasSum_taylor_lerchPhi_add_one`,
  `Papers.arxiv_2601_02921.hasSum_mul_lerchPhi_add_one`,
  `Papers.arxiv_2601_02921.mul_lerchPhi_add_one_eq_tsum`: pointwise Taylor series on `(-1, 1)`.
- `Papers.arxiv_2601_02921.tendstoUniformlyOn_taylor_lerchPhi_Icc`,
  `Papers.arxiv_2601_02921.tendstoLocallyUniformlyOn_taylor_lerchPhi_Ioo`,
  `Papers.arxiv_2601_02921.not_tendstoUniformlyOn_taylor_lerchPhi_Ioo`: uniform convergence on
  compact subintervals `[-r, r]`, locally uniform convergence on `(-1, 1)`, and failure of global
  uniform convergence on `(-1, 1)`.

## Source correspondence

- `Ramaswami-type-submission.tex` (`arXiv:2601.02921`, lines
  298–391):
  - : `summable_norm_lerchPhi_term`, `summable_lerchPhi_term`, `hasSum_lerchPhi`,
    `mul_lerchPhi_one`, `lerchPhi_exp_two_pi_I`.
  - : `lerchPhi_sub_mul_add_one`.
  - : `lerchPhi_nat_mul`.
  - Iterated derivative formula (lines 323–328): `iteratedDeriv_lerchPhi_add_one`.
  - , `\eqref{pseries}`, `\eqref{power-series}`: `tendsto_polylog_add_nat`,
    `tendsto_norm_pochhammerCoeff_ratio`, `summable_taylor_lerchPhi_of_abs_lt_one`,
    `not_summable_taylor_lerchPhi_of_one_lt_abs`, `radius_taylor_lerchPhi`,
    `hasSum_taylor_lerchPhi_add_one`, `hasSum_mul_lerchPhi_add_one`,
    `mul_lerchPhi_add_one_eq_tsum`, `tendstoUniformlyOn_taylor_lerchPhi_Icc`,
    `tendstoLocallyUniformlyOn_taylor_lerchPhi_Ioo`, `not_tendstoUniformlyOn_taylor_lerchPhi_Ioo`.

## Formalization Notes

In `Ramaswami-type-submission.tex` (`arXiv:2601.02921`),
 (lines 338–341) states that the Taylor series `\eqref{pseries}` converges
uniformly to $\phi(s, a + 1, z)$ for $a \in (-1, 1)$. In fact, for every $s \in \mathbb{C}$ with
$\mathrm{Re}(s) > 1$ and $z \in \mathbb{C}$ with $|z| = 1$, convergence is locally uniform on
`(-1, 1)` (uniform on every compact subinterval `[-r, r]` with $r < 1$) rather than globally
uniform on `(-1, 1)`, since $|\phi(s, a + 1, z)| \to \infty$ as $a \to -1^+$ whereas each
partial sum is bounded on `(-1, 1)`. See `not_tendstoUniformlyOn_taylor_lerchPhi_Ioo` and
`README.md#formalization-notes`.
-/

public section

open Filter Finset
open scoped BigOperators Nat Topology NNReal ENNReal

namespace Papers.arxiv_2601_02921

/-! ### Convergence and Bridges for `lerchPhi` -/

private lemma summable_rpow_neg_add_const {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    Summable fun n : ℕ ↦ ((n : ℝ) + a) ^ (-p) := by
  have hzeta : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p) := by
    have h := (Real.summable_nat_rpow (p := -p)).mpr (by linarith)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h
  rw [← summable_nat_add_iff 1]
  refine hzeta.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : (n : ℝ) + 1 ≤ (((n + 1 : ℕ) : ℝ) + a) := by
    push_cast
    linarith
  exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)

private lemma norm_lerchPhi_term_eq {s z : ℂ} {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ‖z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s‖ = ‖z‖ ^ n * ((n : ℝ) + a) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (n : ℝ) + a := by positivity
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hpos, div_eq_mul_inv,
    ← Real.rpow_neg hpos.le]

private lemma norm_lerchPhi_term_le {s z : ℂ} {a : ℝ} (ha : 0 < a) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s‖ ≤ ((n : ℝ) + a) ^ (-s.re) := by
  rw [norm_lerchPhi_term_eq ha n]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg z) hz)

/-- Absolute summability of the Lerch zeta Dirichlet series for $\mathrm{Re}(s) > 1$, $a > 0$,
and $|z| \le 1$. -/
theorem summable_norm_lerchPhi_term {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : 0 < a)
    (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ ‖z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s‖ :=
  (summable_rpow_neg_add_const ha hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_lerchPhi_term_le ha hz)

/-- Summability of the Lerch zeta Dirichlet series for $\mathrm{Re}(s) > 1$, $a > 0$, and
$|z| \le 1$. -/
theorem summable_lerchPhi_term {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : 0 < a) (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s :=
  (summable_norm_lerchPhi_term hs ha hz).of_norm

/-- The defining series $\sum_{n=0}^{\infty} z^n / (n + a)^s$ converges to `lerchPhi s a z` for
$\mathrm{Re}(s) > 1$, $a > 0$, and $|z| \le 1$. -/
theorem hasSum_lerchPhi {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : 0 < a) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ z ^ n / (((n : ℝ) + a : ℝ) : ℂ) ^ s) (lerchPhi s a z) := by
  rw [lerchPhi_of_pos s ha z]
  exact (summable_lerchPhi_term hs ha hz).hasSum

private lemma summable_polylog_term_of_re_gt_one {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ s) := by
  refine ((summable_lerchPhi_term hs zero_lt_one hz).mul_left z).congr fun n ↦ ?_
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by
    push_cast
    rfl
  rw [hcast, pow_succ', mul_div_assoc']

/-- Multiplication by $z$ relates `lerchPhi s 1 z` to `Complex.polylog s z` unconditionally. -/
theorem mul_lerchPhi_one (s z : ℂ) : z * lerchPhi s 1 z = Complex.polylog s z := by
  rw [lerchPhi_of_pos s zero_lt_one z, Complex.polylog_def]
  have hterm : ∀ n : ℕ,
      z * (z ^ n / (((n : ℝ) + 1 : ℝ) : ℂ) ^ s) = z ^ (n + 1) / ((n + 1 : ℂ) ^ s) := by
    intro n
    have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by
      push_cast
      rfl
    rw [hcast, pow_succ', mul_div_assoc']
  by_cases hz : z = 0
  · subst hz
    simp
  · by_cases hs : Summable fun n : ℕ ↦ z ^ n / (((n : ℝ) + 1 : ℝ) : ℂ) ^ s
    · rw [← hs.tsum_mul_left z]
      exact tsum_congr hterm
    · have hs' : ¬ Summable fun n : ℕ ↦ z ^ (n + 1) / ((n + 1 : ℂ) ^ s) := by
        intro h
        apply hs
        refine (h.mul_left z⁻¹).congr fun n ↦ ?_
        rw [← hterm n, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
      rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', mul_zero]

/-- At $z = e^{2\pi i \alpha}$, `lerchPhi s a z` agrees with `lerchZeta α a s` for
$\mathrm{Re}(s) > 1$ and $a > 0$. -/
theorem lerchPhi_exp_two_pi_I {s : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : 0 < a) (α : ℝ) :
    lerchPhi s a (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))) = lerchZeta α a s := by
  rw [lerchPhi_of_pos s ha, lerchZeta_eq_tsum_of_one_lt_re α ha hs]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_nat_mul,
    show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ) by ring,
    show (((n : ℝ) + a : ℝ) : ℂ) = ((n + a : ℝ) : ℂ) by push_cast; rfl]

/-! ### Shift and Multiplication Identities for `lerchPhi` -/

/-- Shift identity $\phi(s, a, z) - z\phi(s, a + 1, z) = a^{-s}$ for $\mathrm{Re}(s) > 1$,
$a > 0$, and $|z| \le 1$. -/
theorem lerchPhi_sub_mul_add_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : 0 < a)
    (hz : ‖z‖ ≤ 1) : lerchPhi s a z - z * lerchPhi s (a + 1) z = ((a : ℝ) : ℂ) ^ (-s) := by
  have ha1 : 0 < a + 1 := by linarith
  rw [lerchPhi_of_pos s ha z, lerchPhi_of_pos s ha1 z,
    (summable_lerchPhi_term hs ha hz).tsum_eq_zero_add]
  have hshift :
      (∑' n : ℕ, z ^ (n + 1) / ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) ^ s) =
        z * ∑' n : ℕ, z ^ n / (((n : ℝ) + (a + 1) : ℝ) : ℂ) ^ s := by
    rw [← (summable_lerchPhi_term hs ha1 hz).tsum_mul_left z]
    refine tsum_congr fun n ↦ ?_
    have hcast : ((((n + 1 : ℕ) : ℝ) + a : ℝ) : ℂ) = (((n : ℝ) + (a + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, pow_succ', mul_div_assoc']
  rw [hshift]
  simp [Complex.cpow_neg, one_div]

/-- Multiplication identity for `lerchPhi`: for $k \ge 1$, $\mathrm{Re}(s) > 1$, $a > 0$, and
$|z| \le 1$, $\phi(s, ka, z) = k^{-s} \sum_{i=0}^{k-1} z^i \phi(s, i/k + a, z^k)$. -/
theorem lerchPhi_nat_mul {s z : ℂ} {a : ℝ} {k : ℕ} (hs : 1 < s.re) (ha : 0 < a) (hz : ‖z‖ ≤ 1)
    (hk : 1 ≤ k) :
    lerchPhi s ((k : ℝ) * a) z =
      (k : ℂ) ^ (-s) *
        ∑ i ∈ Finset.range k, z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + a) (z ^ k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let : NeZero k := ⟨by omega⟩
  have hka : 0 < (k : ℝ) * a := mul_pos hk_pos ha
  have hzk : ‖z ^ k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  let e : Fin k × ℕ ≃ ℕ := (Equiv.prodComm (Fin k) ℕ).trans (Nat.divModEquiv k).symm
  rw [lerchPhi_of_pos s hka z, ← e.tsum_eq]
  have hprod : Summable fun p : Fin k × ℕ ↦
      z ^ (e p) / (((e p : ℝ) + (k : ℝ) * a : ℝ) : ℂ) ^ s :=
    e.summable_iff.2 (summable_lerchPhi_term hs hka hz)
  rw [hprod.tsum_prod]
  have hinner : ∀ i : Fin k,
      (∑' m : ℕ, z ^ (e (i, m)) / (((e (i, m) : ℝ) + (k : ℝ) * a : ℝ) : ℂ) ^ s) =
        (k : ℂ) ^ (-s) * (z ^ (i : ℕ) * lerchPhi s ((i : ℝ) / (k : ℝ) + a) (z ^ k)) := by
    intro i
    have hai : 0 < (i : ℝ) / (k : ℝ) + a := by positivity
    rw [lerchPhi_of_pos s hai (z ^ k),
      ← (summable_lerchPhi_term hs hai hzk).tsum_mul_left (z ^ (i : ℕ)),
      ← ((summable_lerchPhi_term hs hai hzk).mul_left (z ^ (i : ℕ))).tsum_mul_left
        ((k : ℂ) ^ (-s))]
    refine tsum_congr fun m ↦ ?_
    have heval : e (i, m) = m * k + (i : ℕ) := rfl
    have hbase : ((e (i, m) : ℝ) + (k : ℝ) * a : ℝ) =
        (k : ℝ) * ((m : ℝ) + ((i : ℝ) / (k : ℝ) + a)) := by
      rw [heval]
      push_cast
      field_simp [hk_ne]
      ring
    have hpow : z ^ (e (i, m)) = z ^ (i : ℕ) * (z ^ k) ^ m := by
      rw [heval, pow_add, mul_comm m k, pow_mul, mul_comm ((z ^ k) ^ m)]
    have hcpow : (((e (i, m) : ℝ) + (k : ℝ) * a : ℝ) : ℂ) ^ s =
        (k : ℂ) ^ s * (((m : ℝ) + ((i : ℝ) / (k : ℝ) + a) : ℝ) : ℂ) ^ s := by
      rw [hbase, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hk_pos.le (by positivity),
        Complex.ofReal_natCast]
    rw [hpow, hcpow, Complex.cpow_neg]
    ring
  simp_rw [hinner, tsum_fintype, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ z ^ i * lerchPhi s ((i : ℝ) / (k : ℝ) + a) (z ^ k)) k]

/-! ### Iterated Derivatives of `a ↦ lerchPhi s (a + 1) z` -/

private lemma hasDerivAt_lerchPhi_add_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : -1 < a)
    (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fun x : ℝ ↦ lerchPhi s (x + 1) z) (-s * lerchPhi (s + 1) (a + 1) z) a := by
  let c : ℝ := (-1 + a) / 2
  have hc_lt : c < a := by
    dsimp only [c]
    linarith
  have hc1 : 0 < c + 1 := by
    dsimp only [c]
    linarith
  let t : Set ℝ := Set.Ioi c
  have ha_mem : a ∈ t := hc_lt
  let g : ℕ → ℝ → ℂ := fun n y ↦ z ^ n / (((n : ℝ) + (y + 1) : ℝ) : ℂ) ^ s
  let g' : ℕ → ℝ → ℂ := fun n y ↦ -s * (z ^ n / (((n : ℝ) + (y + 1) : ℝ) : ℂ) ^ (s + 1))
  let u : ℕ → ℝ := fun n ↦ ‖s‖ * ((n : ℝ) + (c + 1)) ^ (-(s.re + 1))
  have hu : Summable u :=
    (summable_rpow_neg_add_const hc1 (by linarith)).mul_left ‖s‖
  have hg : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have hy1 : 0 < y + 1 := by
      have hyc : c < y := hy
      linarith
    have hpos : 0 < (n : ℝ) + (y + 1) := by positivity
    have hslit : (((n : ℝ) + (y + 1) : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.2 hpos
    have hlin : HasDerivAt (fun w : ℂ ↦ w + ((n : ℂ) + 1)) 1 (y : ℂ) := by
      simpa using (hasDerivAt_id (y : ℂ)).add_const ((n : ℂ) + 1)
    have hcpow : HasDerivAt (fun w : ℂ ↦ (w + ((n : ℂ) + 1)) ^ (-s))
        (-s * ((((n : ℝ) + (y + 1) : ℝ) : ℂ)) ^ (-s - 1) * 1) (y : ℂ) := by
      have hsub : ((y : ℂ) + ((n : ℂ) + 1)) = (((n : ℝ) + (y + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [← hsub]
      exact hlin.cpow_const (hsub ▸ hslit)
    have hreal : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) + ((n : ℂ) + 1)) ^ (-s))
        (-s * ((((n : ℝ) + (y + 1) : ℝ) : ℂ)) ^ (-s - 1) * 1) y := by
      have hf := ((hcpow.hasFDerivAt.restrictScalars ℝ).comp y
        Complex.ofRealCLM.hasFDerivAt).hasDerivAt
      change HasDerivAt (fun x : ℝ ↦ ((x : ℂ) + ((n : ℂ) + 1)) ^ (-s)) _ y at hf
      refine hf.congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply]
    have hmul := hreal.const_mul (z ^ n)
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun x ↦ by
        dsimp only [g]
        have hsub : ((x : ℂ) + ((n : ℂ) + 1)) = (((n : ℝ) + (x + 1) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hsub, Complex.cpow_neg, div_eq_mul_inv]
    · dsimp only [g']
      rw [show (-s - 1 : ℂ) = -(s + 1) by ring, Complex.cpow_neg, div_eq_mul_inv]
      ring
  have hg' : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hyc : c < y := hy
    have hpos : 0 < (n : ℝ) + (y + 1) := by linarith
    dsimp only [g', u]
    rw [norm_mul, norm_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    have hs1 : (s + 1).re = s.re + 1 := by simp
    rw [norm_lerchPhi_term_eq (by linarith) n, hs1]
    refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg z) hz)).trans ?_
    have hbase_le : (n : ℝ) + (c + 1) ≤ (n : ℝ) + (y + 1) := by linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
  have hg0 : Summable fun n ↦ g n a := summable_lerchPhi_term hs (by linarith) hz
  have hsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg'
    ha_mem hg0 ha_mem
  have hcongr : (fun y : ℝ ↦ ∑' n : ℕ, g n y) =ᶠ[𝓝 a] fun y : ℝ ↦ lerchPhi s (y + 1) z := by
    filter_upwards [isOpen_Ioi.mem_nhds ha_mem] with y hy
    have hyc : c < y := hy
    rw [lerchPhi_of_pos s (by linarith) z]
  have hval : (∑' n : ℕ, g' n a) = -s * lerchPhi (s + 1) (a + 1) z := by
    have hs1 : 1 < (s + 1).re := by simp; linarith
    rw [lerchPhi_of_pos (s + 1) (by linarith) z,
      ← (summable_lerchPhi_term hs1 (by linarith) hz).tsum_mul_left (-s)]
  exact (hsum_deriv.congr_of_eventuallyEq hcongr.symm).congr_deriv hval

/-- Iterated derivative of $a \mapsto \phi(s, a + 1, z)$ on $a > -1$:
$\frac{d^m}{da^m}\phi(s, a + 1, z) = (-1)^m m! P_m(s)\,\phi(s + m, a + 1, z)$. -/
theorem iteratedDeriv_lerchPhi_add_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (ha : -1 < a)
    (hz : ‖z‖ ≤ 1) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ ↦ lerchPhi s (x + 1) z) a =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * pochhammerCoeff m s *
        lerchPhi (s + (m : ℂ)) (a + 1) z := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hsm : 1 < (s + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    let coeff : ℂ := (-1 : ℂ) ^ m * (m.factorial : ℂ) * pochhammerCoeff m s
    have heq : iteratedDeriv m (fun x : ℝ ↦ lerchPhi s (x + 1) z) =ᶠ[𝓝 a]
        fun x : ℝ ↦ coeff * lerchPhi (s + (m : ℂ)) (x + 1) z := by
      filter_upwards [isOpen_Ioi.mem_nhds (ha : a ∈ Set.Ioi (-1 : ℝ))] with x hx
      exact ih hx
    rw [heq.deriv_eq]
    have hd := (hasDerivAt_lerchPhi_add_one hsm ha hz).const_mul coeff
    rw [hd.deriv]
    have hpoch : pochhammerCoeff (m + 1) s =
        pochhammerCoeff m s * (s + (m : ℂ)) / ((m : ℂ) + 1) :=
      pochhammerCoeff_succ m s
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    dsimp only [coeff]
    rw [Nat.factorial_succ, pow_succ, hpoch]
    push_cast
    field_simp [hm1]
    ring

/-! ### Ratio Limits, Radius of Convergence, and Pointwise Taylor Expansion -/

/-- For $\mathrm{Re}(s) > 1$ and $|z| \le 1$, $\lim_{m \to \infty} \mathrm{Li}_z(s + m) = z$. -/
theorem tendsto_polylog_add_nat {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun m : ℕ ↦ Complex.polylog (s + (m : ℂ)) z) atTop (𝓝 z) := by
  let C : ℝ := ∑' n : ℕ, ((n : ℝ) + 2) ^ (-s.re)
  have hC_sum : Summable fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-s.re) :=
    summable_rpow_neg_add_const (by norm_num) hs
  have hsplit : ∀ m : ℕ,
      Complex.polylog (s + (m : ℂ)) z =
        z + ∑' n : ℕ, z ^ (n + 2) / ((n + 2 : ℂ) ^ (s + (m : ℂ))) := by
    intro m
    have hsm : 1 < (s + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    rw [Complex.polylog_def, (summable_polylog_term_of_re_gt_one hsm hz).tsum_eq_zero_add]
    simp only [zero_add, pow_one, Nat.cast_zero, Complex.one_cpow, div_one]
    refine congrArg (z + ·) (tsum_congr fun n ↦ ?_)
    push_cast
    rw [show n + 1 + 1 = n + 2 from rfl, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  have htail_bound : ∀ m : ℕ,
      ‖∑' n : ℕ, z ^ (n + 2) / ((n + 2 : ℂ) ^ (s + (m : ℂ)))‖ ≤ C * (1 / 2 : ℝ) ^ m := by
    intro m
    have hterm : ∀ n : ℕ,
        ‖z ^ (n + 2) / ((n + 2 : ℂ) ^ (s + (m : ℂ)))‖ ≤
          ((n : ℝ) + 2) ^ (-s.re) * (1 / 2 : ℝ) ^ m := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hre : (s + (m : ℂ)).re = s.re + (m : ℝ) := by simp
      rw [norm_div, norm_pow,
        show (n + 2 : ℂ) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre, div_eq_mul_inv,
        ← Real.rpow_neg hpos.le, neg_add, Real.rpow_add hpos]
      have hzpow : ‖z‖ ^ (n + 2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      have hpow2 : ((n : ℝ) + 2) ^ (-(m : ℝ)) ≤ (1 / 2 : ℝ) ^ m := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) m, one_div, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by simp)
      calc
        ‖z‖ ^ (n + 2) * (((n : ℝ) + 2) ^ (-s.re) * ((n : ℝ) + 2) ^ (-(m : ℝ)))
            ≤ 1 * (((n : ℝ) + 2) ^ (-s.re) * (1 / 2 : ℝ) ^ m) := by
              gcongr
        _ = ((n : ℝ) + 2) ^ (-s.re) * (1 / 2 : ℝ) ^ m := one_mul _
    have hbound : Summable fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-s.re) * (1 / 2 : ℝ) ^ m :=
      hC_sum.mul_right _
    refine (norm_tsum_le_tsum_norm (hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
      ?_
    rw [← hC_sum.tsum_mul_right ((1 / 2 : ℝ) ^ m)]
    exact (hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hbound
  have hzero : Tendsto (fun m : ℕ ↦ ∑' n : ℕ, z ^ (n + 2) / ((n + 2 : ℂ) ^ (s + (m : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun m : ℕ ↦ C * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _) htail_bound hlim
  simp_rw [hsplit]
  simpa using tendsto_const_nhds.add hzero

private lemma pochhammerCoeff_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (m : ℕ) :
    pochhammerCoeff m s ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pochhammerCoeff_succ]
    have hsm : s + (m : ℂ) ≠ 0 := by
      intro h
      exact hs m (eq_neg_of_add_eq_zero_left h)
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact div_ne_zero (mul_ne_zero ih hsm) hm1

/-- Ratio limit $\lim_{m \to \infty} |P_{m+1}(s) / P_m(s)| = 1$ whenever
$s \notin -\mathbb{N}$. -/
theorem tendsto_norm_pochhammerCoeff_ratio {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Tendsto (fun m : ℕ ↦ ‖pochhammerCoeff (m + 1) s / pochhammerCoeff m s‖) atTop (𝓝 1) := by
  have hdiv : ∀ m : ℕ,
      pochhammerCoeff (m + 1) s / pochhammerCoeff m s = (s - 1) / ((m : ℂ) + 1) + 1 := by
    intro m
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hne : pochhammerCoeff m s ≠ 0 := pochhammerCoeff_ne_zero hs m
    rw [pochhammerCoeff_succ]
    field_simp [hm1, hne]
    ring
  simp_rw [hdiv]
  have hinv : Tendsto (fun m : ℕ ↦ ‖(s - 1) / ((m : ℂ) + 1)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ‖s - 1‖ / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine h1.congr fun m ↦ ?_
    rw [norm_div, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hto : Tendsto (fun m : ℕ ↦ (s - 1) / ((m : ℂ) + 1) + 1) atTop (𝓝 1) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hinv).add tendsto_const_nhds
  simpa [Function.comp_def] using (continuous_norm.tendsto 1).comp hto

private noncomputable def taylorLerchPhiCoeff (s z : ℂ) (m : ℕ) : ℂ :=
  z⁻¹ * ((-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)

private lemma taylorLerchPhiCoeff_mul_pow (s z : ℂ) (a : ℝ) (m : ℕ) :
    taylorLerchPhiCoeff s z m * (a : ℂ) ^ m =
      z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z) := by
  dsimp only [taylorLerchPhiCoeff]
  have hneg : (-a : ℂ) ^ m = (-1 : ℂ) ^ m * (a : ℂ) ^ m := by
    rw [show (-a : ℂ) = (-1 : ℂ) * (a : ℂ) by ring, mul_pow]
  rw [hneg]
  ring

private lemma tendsto_norm_taylorLerchPhiCoeff_ratio {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ = 1) :
    Tendsto (fun m : ℕ ↦ ‖taylorLerchPhiCoeff s z (m + 1)‖ / ‖taylorLerchPhiCoeff s z m‖)
      atTop (𝓝 1) := by
  have hs_ne : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm_c : ∀ m : ℕ,
      ‖taylorLerchPhiCoeff s z m‖ =
        ‖pochhammerCoeff m s‖ * ‖Complex.polylog (s + (m : ℂ)) z‖ := by
    intro m
    dsimp only [taylorLerchPhiCoeff]
    simp only [norm_mul, norm_inv, hz, inv_one, one_mul, norm_pow, norm_neg, norm_one, one_pow]
  have hratio : ∀ m : ℕ,
      ‖taylorLerchPhiCoeff s z (m + 1)‖ / ‖taylorLerchPhiCoeff s z m‖ =
        ‖pochhammerCoeff (m + 1) s / pochhammerCoeff m s‖ *
          (‖Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z‖ /
            ‖Complex.polylog (s + (m : ℂ)) z‖) := by
    intro m
    rw [hnorm_c (m + 1), hnorm_c m, norm_div, div_mul_div_comm]
  simp_rw [hratio]
  have hpoly : Tendsto (fun m : ℕ ↦ ‖Complex.polylog (s + (m : ℂ)) z‖) atTop (𝓝 1) := by
    simpa [hz, Function.comp_def] using
      (continuous_norm.tendsto z).comp (tendsto_polylog_add_nat hs hz.le)
  have hpoly_succ :
      Tendsto (fun m : ℕ ↦ ‖Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z‖) atTop (𝓝 1) :=
    hpoly.comp (tendsto_add_atTop_nat 1)
  have hpoly_ratio :
      Tendsto (fun m : ℕ ↦
        ‖Complex.polylog (s + ((m + 1 : ℕ) : ℂ)) z‖ / ‖Complex.polylog (s + (m : ℂ)) z‖)
        atTop (𝓝 1) := by
    simpa [Pi.div_def] using hpoly_succ.div hpoly one_ne_zero
  simpa using (tendsto_norm_pochhammerCoeff_ratio hs_ne).mul hpoly_ratio

/-- Radius of convergence of the Taylor series of $\phi(s, a + 1, z)$ around $a = 0$ equals `1`
for $\mathrm{Re}(s) > 1$ and $|z| = 1$. -/
theorem radius_taylor_lerchPhi {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ = 1) :
    FormalMultilinearSeries.radius
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦
        z⁻¹ * ((-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)) = 1 := by
  have hfun :
      (fun m : ℕ ↦ z⁻¹ * ((-1 : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)) =
        taylorLerchPhiCoeff s z := rfl
  rw [hfun]
  have hr : (FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z)).radius =
      ENNReal.ofNNReal (1 : ℝ≥0)⁻¹ :=
    FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ (taylorLerchPhiCoeff s z)
      one_ne_zero (tendsto_norm_taylorLerchPhiCoeff_ratio hs hz)
  simpa using hr

private lemma summable_norm_taylor_lerchPhi_of_abs_lt_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re)
    (hz : ‖z‖ = 1) (ha : |a| < 1) :
    Summable fun m : ℕ ↦
      ‖z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)‖ := by
  have hrad : (FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z)).radius = 1 :=
    radius_taylor_lerchPhi hs hz
  have hball : (a : ℂ) ∈
      Metric.eball (0 : ℂ)
        (FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z)).radius := by
    rw [hrad, Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real,
      ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]
    exact ha
  have hsum := (FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z)).summable_norm_apply
    hball
  refine hsum.congr fun m ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, taylorLerchPhiCoeff_mul_pow]

/-- Absolute convergence of the Taylor series of $\phi(s, a + 1, z)$ around $a = 0$ for
$|a| < 1$, $\mathrm{Re}(s) > 1$, and $|z| = 1$. -/
theorem summable_taylor_lerchPhi_of_abs_lt_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re)
    (hz : ‖z‖ = 1) (ha : |a| < 1) :
    Summable fun m : ℕ ↦
      z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z) :=
  (summable_norm_taylor_lerchPhi_of_abs_lt_one hs hz ha).of_norm

/-- Divergence of the Taylor series of $\phi(s, a + 1, z)$ around $a = 0$ for $|a| > 1$,
$\mathrm{Re}(s) > 1$, and $|z| = 1$. -/
theorem not_summable_taylor_lerchPhi_of_one_lt_abs {s z : ℂ} {a : ℝ} (hs : 1 < s.re)
    (hz : ‖z‖ = 1) (ha : 1 < |a|) :
    ¬ Summable fun m : ℕ ↦
      z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z) := by
  intro hsum
  have hlim : Tendsto (fun m : ℕ ↦ ‖taylorLerchPhiCoeff s z m * (a : ℂ) ^ m‖) atTop (𝓝 0) := by
    have h0 := (hsum.congr fun m ↦ (taylorLerchPhiCoeff_mul_pow s z a m).symm).tendsto_atTop_zero
    exact tendsto_zero_iff_norm_tendsto_zero.1 h0
  have hev : ∀ᶠ m : ℕ in atTop,
      ‖FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z) m‖ *
        (‖(a : ℂ)‖₊ : ℝ) ^ m ≤ 1 := by
    filter_upwards [hlim (Iio_mem_nhds zero_lt_one)] with m hm
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hnorm : ‖taylorLerchPhiCoeff s z m‖ * (‖(a : ℂ)‖₊ : ℝ) ^ m =
        ‖taylorLerchPhiCoeff s z m * (a : ℂ) ^ m‖ := by
      simp [norm_pow]
    rw [hnorm]
    exact le_of_lt hm
  have hle : (‖(a : ℂ)‖₊ : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z)).radius :=
    FormalMultilinearSeries.le_radius_of_eventually_le _ 1 hev
  have hrad : (FormalMultilinearSeries.ofScalars ℂ (taylorLerchPhiCoeff s z)).radius = 1 :=
    radius_taylor_lerchPhi hs hz
  rw [hrad] at hle
  have h1 : |a| ≤ 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm,
      Complex.norm_real, Real.norm_eq_abs] at hle
    exact hle
  linarith

private lemma ring_choose_neg (m : ℕ) (s : ℂ) :
    Ring.choose (-s) m = (-1 : ℂ) ^ m * pochhammerCoeff m s := by
  rw [Ring.choose_neg', pochhammerCoeff_def, Units.smul_def, Int.negOnePow_def]
  have hmul : (m.factorial : ℂ) * Ring.multichoose s m = (ascPochhammer ℂ m).eval s := by
    rw [← Polynomial.ascPochhammer_smeval_eq_eval,
      ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [← hmul, mul_div_cancel_left₀ _ hm]
  simp [Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma summable_pochhammerCoeff_mul_pow (s : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ‖pochhammerCoeff m s‖ * r ^ m := by
  have hrad : (1 : ℝ≥0∞) ≤ (binomialSeries ℂ (-s)).radius := binomialSeries_radius_ge_one
  have hball : (r : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (-s)).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real]
    refine lt_of_lt_of_le ?_ hrad
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
      Real.norm_of_nonneg hr0]
    exact hr1
  have hsum := (binomialSeries ℂ (-s)).summable_norm_apply hball
  refine hsum.congr fun m ↦ ?_
  rw [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ring_choose_neg, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]

/-- Pointwise Taylor expansion of $\phi(s, a + 1, z)$ on $a \in (-1, 1)$ for $\mathrm{Re}(s) > 1$
and $|z| = 1$. -/
theorem hasSum_taylor_lerchPhi_add_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (hz : ‖z‖ = 1)
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum
      (fun m : ℕ ↦ z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z))
      (lerchPhi s (a + 1) z) := by
  have ha_abs : |a| < 1 := abs_lt.2 ha
  have ha1 : 0 < a + 1 := by linarith [ha.1]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  let F : ℕ → ℕ → ℂ :=
    fun n m ↦ z ^ n * ((-a : ℂ) ^ m * pochhammerCoeff m s / ((n + 1 : ℂ) ^ (s + (m : ℂ))))
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-s.re)
  let v : ℕ → ℝ := fun m ↦ ‖pochhammerCoeff m s‖ * |a| ^ m
  have hu : Summable u := summable_rpow_neg_add_const zero_lt_one hs
  have hv : Summable v := summable_pochhammerCoeff_mul_pow s (abs_nonneg a) ha_abs
  have huv : Summable fun p : ℕ × ℕ ↦ u p.1 * v p.2 :=
    hu.mul_of_nonneg hv (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hF_bound : ∀ p : ℕ × ℕ, ‖Function.uncurry F p‖ ≤ u p.1 * v p.2 := by
    rintro ⟨n, m⟩
    dsimp only [Function.uncurry, F, u, v]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hre : (s + (m : ℂ)).re = s.re + (m : ℝ) := by simp
    have hcast : ((n + 1 : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, norm_div, norm_mul, norm_pow,
      norm_neg, Complex.norm_real, Real.norm_eq_abs, hcast,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, hre, Real.rpow_add hpos]
    have hm1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (m : ℝ) := Real.one_le_rpow h1 (Nat.cast_nonneg m)
    have hpow_le : ((n : ℝ) + 1) ^ s.re ≤ ((n : ℝ) + 1) ^ s.re * ((n : ℝ) + 1) ^ (m : ℝ) :=
      le_mul_of_one_le_right (by positivity) hm1
    calc
      |a| ^ m * ‖pochhammerCoeff m s‖ / (((n : ℝ) + 1) ^ s.re * ((n : ℝ) + 1) ^ (m : ℝ))
          ≤ |a| ^ m * ‖pochhammerCoeff m s‖ / ((n : ℝ) + 1) ^ s.re := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = ((n : ℝ) + 1) ^ (-s.re) * (‖pochhammerCoeff m s‖ * |a| ^ m) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
            ring
  have hF_sum : Summable (Function.uncurry F) :=
    (huv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_bound).of_norm
  have hinner_n : ∀ n : ℕ,
      (∑' m : ℕ, F n m) = z ^ n / (((n : ℝ) + (a + 1) : ℝ) : ℂ) ^ s := by
    intro n
    let w : ℂ := (a : ℂ) / ((n : ℂ) + 1)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw : ‖w‖ < 1 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact (div_le_self (abs_nonneg a) h1).trans_lt ha_abs
    have hw_ball : w ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact_mod_cast hw
    have hbin := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hw_ball
    have hmul := hbin.mul_left (z ^ n * ((n + 1 : ℂ) ^ (-s)))
    have hterm : ∀ m : ℕ,
        z ^ n * ((n + 1 : ℂ) ^ (-s)) * (binomialSeries ℂ (-s) m fun _ ↦ w) = F n m := by
      intro m
      dsimp only [F, w]
      rw [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ring_choose_neg, div_pow, ← Complex.cpow_natCast ((n : ℂ) + 1) m]
      have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hneg : (-a : ℂ) ^ m = (-1 : ℂ) ^ m * (a : ℂ) ^ m := by
        rw [show (-a : ℂ) = (-1 : ℂ) * (a : ℂ) by ring, mul_pow]
      have hcp : (n + 1 : ℂ) ^ (-s) * ((n : ℂ) + 1) ^ (-(m : ℂ)) =
          ((n + 1 : ℂ) ^ (s + (m : ℂ)))⁻¹ := by
        rw [show (n + 1 : ℂ) = (n : ℂ) + 1 from rfl, ← Complex.cpow_add _ _ hn0,
          show -s + -(m : ℂ) = -(s + (m : ℂ)) by ring, Complex.cpow_neg]
      calc
        z ^ n * (n + 1 : ℂ) ^ (-s) * ((-1 : ℂ) ^ m * pochhammerCoeff m s *
            ((a : ℂ) ^ m / ((n : ℂ) + 1) ^ (m : ℂ)))
            = z ^ n * ((-1 : ℂ) ^ m * (a : ℂ) ^ m * pochhammerCoeff m s *
                ((n + 1 : ℂ) ^ (-s) * ((n : ℂ) + 1) ^ (-(m : ℂ)))) := by
              rw [Complex.cpow_neg, Complex.cpow_neg, div_eq_mul_inv]
              ring
        _ = z ^ n * ((-a : ℂ) ^ m * pochhammerCoeff m s / ((n + 1 : ℂ) ^ (s + (m : ℂ)))) := by
              rw [hneg, hcp, div_eq_mul_inv]
    have htarget :
        z ^ n * ((n + 1 : ℂ) ^ (-s)) * (1 + w) ^ (-s) =
          z ^ n / (((n : ℝ) + (a + 1) : ℝ) : ℂ) ^ s := by
      have hq : 0 ≤ 1 + a / ((n : ℝ) + 1) := by
        have : 1 + a / ((n : ℝ) + 1) = ((n : ℝ) + (a + 1)) / ((n : ℝ) + 1) := by
          field_simp [hpos.ne']
          ring
        rw [this]
        positivity
      have hw_cast : 1 + w = (((1 + a / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
        dsimp only [w]
        push_cast
        rfl
      have hmul_base : (((n : ℝ) + 1 : ℝ) * (1 + a / ((n : ℝ) + 1)) : ℝ) = (n : ℝ) + (a + 1) := by
        field_simp [hpos.ne']
        ring
      have hcp : (n + 1 : ℂ) ^ (-s) * (1 + w) ^ (-s) =
          (((n : ℝ) + (a + 1) : ℝ) : ℂ) ^ (-s) := by
        rw [hw_cast, show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.mul_cpow_ofReal_nonneg hpos.le hq, ← Complex.ofReal_mul, hmul_base]
      rw [mul_assoc, hcp, Complex.cpow_neg, div_eq_mul_inv]
    rw [zero_add] at hmul
    simpa only [hterm, htarget] using hmul.tsum_eq
  have hinner_m : ∀ m : ℕ,
      (∑' n : ℕ, F n m) =
        z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z) := by
    intro m
    have hsm : 1 < (s + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith
    rw [Complex.polylog_def, ← mul_assoc,
      ← (summable_polylog_term_of_re_gt_one hsm hz.le).tsum_mul_left
        (z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s))]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [pow_succ']
    field_simp [hz0]
  have hsum_eq :
      (∑' m : ℕ, z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)) =
        lerchPhi s (a + 1) z := by
    calc
      (∑' m : ℕ, z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z))
          = ∑' m : ℕ, ∑' n : ℕ, F n m := tsum_congr fun m ↦ (hinner_m m).symm
      _ = ∑' n : ℕ, ∑' m : ℕ, F n m := hF_sum.tsum_comm
      _ = ∑' n : ℕ, z ^ n / (((n : ℝ) + (a + 1) : ℝ) : ℂ) ^ s := tsum_congr hinner_n
      _ = lerchPhi s (a + 1) z := (lerchPhi_of_pos s ha1 z).symm
  rw [← hsum_eq]
  exact (summable_taylor_lerchPhi_of_abs_lt_one hs hz ha_abs).hasSum

/-- Multiplication by $z$ gives the `HasSum` identity
$\sum_{m=0}^{\infty} (-a)^m P_m(s)\,\mathrm{Li}_z(s + m) = z\,\phi(s, a + 1, z)$ on
$a \in (-1, 1)$. -/
theorem hasSum_mul_lerchPhi_add_one {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (hz : ‖z‖ = 1)
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ (-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)
      (z * lerchPhi s (a + 1) z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  refine ((hasSum_taylor_lerchPhi_add_one hs hz ha).mul_left z).congr_fun fun m ↦ ?_
  rw [mul_inv_cancel_left₀ hz0]

/-- Pointwise Taylor series $z\,\phi(s, a + 1, z) = \sum_{m=0}^{\infty} (-a)^m P_m(s)\,
\mathrm{Li}_z(s + m)$ for $a \in (-1, 1)$, $\mathrm{Re}(s) > 1$, and $|z| = 1$. -/
theorem mul_lerchPhi_add_one_eq_tsum {s z : ℂ} {a : ℝ} (hs : 1 < s.re) (hz : ‖z‖ = 1)
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) :
    z * lerchPhi s (a + 1) z =
      ∑' m : ℕ, (-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z :=
  (hasSum_mul_lerchPhi_add_one hs hz ha).tsum_eq.symm

/-! ### Compact-Interval Uniformity, Locally Uniformity, and Global Non-Uniformity -/

/-- Uniform convergence of the Taylor partial sums of $\phi(s, a + 1, z)$ on every compact
subinterval $[-r, r]$ with $r < 1$, for $\mathrm{Re}(s) > 1$ and $|z| = 1$. -/
theorem tendstoUniformlyOn_taylor_lerchPhi_Icc {s z : ℂ} {r : ℝ} (hs : 1 < s.re) (hz : ‖z‖ = 1)
    (hr : r < 1) :
    TendstoUniformlyOn
      (fun N (a : ℝ) ↦ ∑ m ∈ Finset.range N,
        z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z))
      (fun a : ℝ ↦ lerchPhi s (a + 1) z) atTop (Set.Icc (-r) r) := by
  by_cases hr0 : r < 0
  · have hempty : Set.Icc (-r) r = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hempty]
    exact tendstoUniformlyOn_empty
  · have hr_nonneg : 0 ≤ r := not_lt.1 hr0
    have hr_abs : |r| < 1 := by simpa [abs_of_nonneg hr_nonneg] using hr
    let f : ℕ → ℝ → ℂ := fun m a ↦
      z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)
    let u : ℕ → ℝ := fun m ↦ ‖f m r‖
    have hu : Summable u := summable_norm_taylor_lerchPhi_of_abs_lt_one hs hz hr_abs
    have hbound : ∀ m a, a ∈ Set.Icc (-r) r → ‖f m a‖ ≤ u m := by
      intro m a ha
      have ha_abs : |a| ≤ r := abs_le.2 ha
      dsimp only [u, f]
      simp only [norm_mul, norm_inv, hz, inv_one, one_mul, norm_pow, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
      gcongr
    have hlim := tendstoUniformlyOn_tsum_nat hu hbound
    refine hlim.congr_right fun a ha ↦ ?_
    have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    exact (hasSum_taylor_lerchPhi_add_one hs hz ha_Ioo).tsum_eq

/-- Locally uniform convergence of the Taylor partial sums of $\phi(s, a + 1, z)$ on $(-1, 1)$
for $\mathrm{Re}(s) > 1$ and $|z| = 1$. -/
theorem tendstoLocallyUniformlyOn_taylor_lerchPhi_Ioo {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ = 1) :
    TendstoLocallyUniformlyOn
      (fun N (a : ℝ) ↦ ∑ m ∈ Finset.range N,
        z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z))
      (fun a : ℝ ↦ lerchPhi s (a + 1) z) atTop (Set.Ioo (-1 : ℝ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioo]
  intro K hK_sub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  · let r : ℝ := max (-sInf K) (sSup K)
    have hinf_mem : sInf K ∈ Set.Ioo (-1 : ℝ) 1 := hK_sub (IsCompact.sInf_mem hK hKne)
    have hsup_mem : sSup K ∈ Set.Ioo (-1 : ℝ) 1 := hK_sub (IsCompact.sSup_mem hK hKne)
    have hr : r < 1 := max_lt (by linarith [hinf_mem.1]) hsup_mem.2
    have hK_Icc : K ⊆ Set.Icc (-r) r := by
      intro x hx
      refine ⟨?_, ?_⟩
      · have hle : sInf K ≤ x := csInf_le hK.bddBelow hx
        linarith [le_max_left (-sInf K) (sSup K)]
      · have hle : x ≤ sSup K := le_csSup hK.bddAbove hx
        linarith [le_max_right (-sInf K) (sSup K)]
    exact (tendstoUniformlyOn_taylor_lerchPhi_Icc hs hz hr).mono hK_Icc

/-- Failure of global uniform convergence of the Taylor partial sums of $\phi(s, a + 1, z)$ on
$(-1, 1)$ for every $\mathrm{Re}(s) > 1$ and $|z| = 1$. -/
theorem not_tendstoUniformlyOn_taylor_lerchPhi_Ioo {s z : ℂ} (hs : 1 < s.re) (hz : ‖z‖ = 1) :
    ¬ TendstoUniformlyOn
        (fun N (a : ℝ) ↦ ∑ m ∈ Finset.range N,
          z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z))
        (fun a : ℝ ↦ lerchPhi s (a + 1) z) atTop (Set.Ioo (-1 : ℝ) 1) := by
  intro hU
  rw [Metric.tendstoUniformlyOn_iff] at hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hU 1 zero_lt_one)
  let M : ℝ := ∑ m ∈ Finset.range N, ‖pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z‖
  let T : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hT : 0 ≤ T := tsum_nonneg fun _ ↦ by positivity
  have hpartial_le : ∀ a ∈ Set.Ioo (-1 : ℝ) 1,
      ‖∑ m ∈ Finset.range N,
        z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)‖ ≤ M := by
    intro a ha
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [mul_assoc, norm_mul, norm_inv, hz, inv_one, one_mul, norm_mul, norm_pow,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have ha_le : |a| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg a) (abs_lt.2 ha).le
    exact mul_le_of_le_one_left (norm_nonneg _) ha_le
  have hlerch_ge : ∀ a ∈ Set.Ioo (-1 : ℝ) 0,
      (a + 1) ^ (-s.re) - T ≤ ‖lerchPhi s (a + 1) z‖ := by
    intro a ha
    have ha1 : 0 < a + 1 := by linarith [ha.1]
    rw [lerchPhi_of_pos s ha1 z, (summable_lerchPhi_term hs ha1 hz.le).tsum_eq_zero_add]
    have hzero :
        z ^ 0 / ((((0 : ℕ) : ℝ) + (a + 1) : ℝ) : ℂ) ^ s = ((a + 1 : ℝ) : ℂ) ^ (-s) := by
      simp [Complex.cpow_neg, one_div]
    let tail : ℂ := ∑' n : ℕ, z ^ (n + 1) / ((((n + 1 : ℕ) : ℝ) + (a + 1) : ℝ) : ℂ) ^ s
    have htail_bound : ∀ n : ℕ,
        ‖z ^ (n + 1) / ((((n + 1 : ℕ) : ℝ) + (a + 1) : ℝ) : ℂ) ^ s‖ ≤
          ((n : ℝ) + 1) ^ (-s.re) := by
      intro n
      have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + (a + 1) := by
        push_cast
        linarith [ha.1]
      rw [norm_lerchPhi_term_eq ha1 (n + 1)]
      have hz1 : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
      refine (mul_le_of_le_one_left (by positivity) hz1).trans ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    have hzeta : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re) :=
      summable_rpow_neg_add_const zero_lt_one hs
    have htail_le : ‖tail‖ ≤ T := by
      have hsum_tail := hzeta.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bound
      exact (norm_tsum_le_tsum_norm hsum_tail).trans (hsum_tail.tsum_le_tsum htail_bound hzeta)
    have hnorm0 : ‖((a + 1 : ℝ) : ℂ) ^ (-s)‖ = (a + 1) ^ (-s.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ha1, Complex.neg_re]
    have htri : (a + 1) ^ (-s.re) ≤ ‖((a + 1 : ℝ) : ℂ) ^ (-s) + tail‖ + ‖tail‖ := by
      rw [← hnorm0]
      calc
        ‖((a + 1 : ℝ) : ℂ) ^ (-s)‖ = ‖(((a + 1 : ℝ) : ℂ) ^ (-s) + tail) - tail‖ := by
          congr 1
          ring
        _ ≤ ‖((a + 1 : ℝ) : ℂ) ^ (-s) + tail‖ + ‖tail‖ := norm_sub_le _ _
    rw [hzero]
    linarith
  let B : ℝ := max 2 (1 + M + T)
  have hB2 : (2 : ℝ) ≤ B := le_max_left _ _
  have hB_ge : 1 + M + T ≤ B := le_max_right _ _
  have hB1 : (1 : ℝ) < B := by linarith
  let δ : ℝ := B ^ (-1 / s.re)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hδ_lt : δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB1 (by
    rw [neg_div]
    exact neg_neg_iff_pos.2 (div_pos one_pos (by linarith)))
  let a : ℝ := δ - 1
  have ha_Ioo0 : a ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨ha_Ioo0.1, by linarith [ha_Ioo0.2]⟩
  have hdist : dist (lerchPhi s (a + 1) z)
      (∑ m ∈ Finset.range N,
        z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)) < 1 :=
    hN N le_rfl a ha_Ioo
  have hupper : ‖lerchPhi s (a + 1) z‖ < 1 + M := by
    have h1 : ‖lerchPhi s (a + 1) z‖ ≤ dist (lerchPhi s (a + 1) z)
        (∑ m ∈ Finset.range N,
          z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)) +
        ‖∑ m ∈ Finset.range N,
          z⁻¹ * ((-a : ℂ) ^ m * pochhammerCoeff m s * Complex.polylog (s + (m : ℂ)) z)‖ := by
      rw [dist_eq_norm]
      exact norm_le_norm_sub_add _ _
    linarith [hpartial_le a ha_Ioo]
  have hpow_B : (a + 1) ^ (-s.re) = B := by
    rw [show a + 1 = δ by dsimp only [a]; ring]
    dsimp only [δ]
    rw [← Real.rpow_mul (by linarith)]
    have hmul : (-1 / s.re) * (-s.re) = 1 := by
      field_simp [show s.re ≠ 0 by linarith]
    rw [hmul, Real.rpow_one]
  linarith [hlerch_ge a ha_Ioo0]

end Papers.arxiv_2601_02921
