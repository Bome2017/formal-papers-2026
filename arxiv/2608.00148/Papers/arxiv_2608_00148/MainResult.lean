module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert J. Kunsch, Marcin Wnuk, "Sharp
   bounds for non-adaptive randomized approximation of high-dimensional vectors",
   arXiv:2608.00148, https://arxiv.org/abs/2608.00148, DOI:
   https://doi.org/10.1016/j.jco.2026.102100. Original paper copyright (c) 2027 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_00148.AverageCase
public import Papers.arxiv_2608_00148.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2608_00148.UpperBound

/-!
# Main Asymptotic Error and Complexity Bounds for Randomized Non-Adaptive Approximation

This module formalizes under standard Lean axioms the sharp two-sided error and
$\varepsilon$-complexity bounds for randomized non-adaptive approximation of finite-dimensional
sequence-space embeddings $\ell_p^m \hookrightarrow \ell_q^m$ in the noisy-vector regime
$2 \le p < q \le \infty$.

Combining the truncated Gaussian mixture average-case lower bound and Bakhvalov's principle from
`Papers.arxiv_2608_00148.AverageCase` with the denoised Rademacher linear sketching upper bounds
from `Papers.arxiv_2608_00148.UpperBound`, we derive:
1. The non-asymptotic $\varepsilon$-complexity lower bound above `epsPrecisionMin` and below
   `complexityEpsZero`, together with its direct minimal-error counterpart.
2. Inversion of the complexity lower bound $\nu(\varepsilon)$ to establish matching lower bounds on
   $e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$ for
   $1 \le n \le m^\alpha$ ($0 < \alpha < 1$).
3. The main two-sided asymptotic error rate theorem `nthMinimalError_asymp`, the main two-sided
   asymptotic $\varepsilon$-complexity theorem `epsComplexity_asymp`, their combined statement
   `main_nonadaptive_randomized_bounds`, and concrete intended-domain joint non-vacuity witnesses
   at $p = 3$, $q = 6$ and $p = 3$, $q = \infty$.

## Main declarations

* `Papers.arxiv_2608_00148.epsPrecisionMin`: lower precision threshold for the average-case
  sparsity regime, accompanied by `epsPrecisionMin_def`, `epsPrecisionMin_pos`, and
  `rpow_mul_epsPrecisionMin_eq_avgLBCutoff`.
* `Papers.arxiv_2608_00148.complexityEpsZero`: explicit upper precision threshold
  $\varepsilon_0 \in (0, 1)$, accompanied by `complexityEpsZero_def`, `complexityEpsZero_pos`, and
  `complexityEpsZero_lt_one`.
* `Papers.arxiv_2608_00148.epsComplexity_gt_nu` and
  `Papers.arxiv_2608_00148.lt_nthMinimalError_of_le_nu`: non-asymptotic randomized complexity
  lower bound $n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon) > \nu(\varepsilon)$ and its direct
  minimal-error form.
* `Papers.arxiv_2608_00148.nthMinimalError_asymp`: sharp two-sided asymptotic error rates for
  $e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$ under
  $2 \le p < q \le \infty$ and $1 \le n \le m^\alpha$ ($0 < \alpha < 1$).
* `Papers.arxiv_2608_00148.epsComplexity_asymp`: sharp two-sided asymptotic
  $\varepsilon$-complexity bounds for
  $n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$ under
  $2 \le p < q \le \infty$ and $\varepsilon \in [m^{-\beta}, \varepsilon_0]$
  ($0 < \beta < 1/p - 1/q$).
* `Papers.arxiv_2608_00148.main_nonadaptive_randomized_bounds`: combined main theorem packaging
  both asymptotic error and $\varepsilon$-complexity rates.
* `Papers.arxiv_2608_00148.exists_intendedDomain_witness_finite_q` and
  `Papers.arxiv_2608_00148.exists_intendedDomain_witness_top_q`: concrete noisy-vector
  non-vacuity witnesses at $(p, q) = (3, 6)$ and $(p, q) = (3, \infty)$.

## Source correspondence

* `paper4.tex`, Section 1 and Section 3: `nthMinimalError_asymp`, `epsComplexity_asymp`, and
  `main_nonadaptive_randomized_bounds`.
* `paper4.tex`, Section 3: `epsPrecisionMin`, `complexityEpsZero`, `epsComplexity_gt_nu`, and
  `lt_nthMinimalError_of_le_nu`.
* `paper4.tex`, Section 3: inversion of $\nu(\varepsilon)$ inside the proof
  of `nthMinimalError_asymp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace Papers.arxiv_2608_00148

/-! ### 1. Exponent and real-power helper lemmas -/

private lemma p_toReal_ge_two {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) : 2 ≤ p.toReal := by
  simpa using ENNReal.toReal_mono hpq.ne_top hp

private lemma gamma_pos {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    0 < (p⁻¹).toReal - (q⁻¹).toReal := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp [ENNReal.toReal_inv, hp_pos]
  · have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ← one_div, ← one_div, sub_pos]
    exact one_div_lt_one_div_of_lt hp_pos hpq_real

private lemma theta_eq_half_p_mul_gamma {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    (1 - (p / q).toReal) / 2 = (p.toReal / 2) * ((p⁻¹).toReal - (q⁻¹).toReal) := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp only [ENNReal.div_top, ENNReal.toReal_zero, sub_zero, ENNReal.inv_top,
      ENNReal.toReal_inv]
    field_simp
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    rw [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_inv]
    field_simp

private lemma theta_pos {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    0 < (1 - (p / q).toReal) / 2 := by
  rw [theta_eq_half_p_mul_gamma hp hpq]
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  exact mul_pos (by positivity) (gamma_pos hp hpq)

private lemma rpow_le_rpow_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z := by
  have hy : 0 < y := hx.trans_le hxy
  have hpos : x ^ (-z) ≤ y ^ (-z) := Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hz)
  simpa [Real.rpow_neg hx.le, Real.rpow_neg hy.le] using
    inv_anti₀ (Real.rpow_pos_of_pos hx (-z)) hpos

private lemma inv_rpow_neg {a z : ℝ} (ha : 0 ≤ a) : (a⁻¹) ^ (-z) = a ^ z := by
  rw [Real.rpow_neg (inv_nonneg.mpr ha), Real.inv_rpow ha, inv_inv]

private lemma log_le_rpow_div_pos {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ x ^ r / r := by
  rw [le_div_iff₀ hr, mul_comm, ← Real.log_rpow hx r]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)]

private lemma sixteen_le_of_four_rpow_le {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m : ℕ}
    (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) : (16 : ℝ) ≤ (m : ℝ) := by
  calc
    (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
    _ ≤ (4 : ℝ) ^ p.toReal :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (p_toReal_ge_two hp hpq)
    _ ≤ (m : ℝ) := hm

private lemma four_thousand_ninety_six_mul_lt_of_le_cutoff {p q : ℝ≥0∞} (hp : 2 ≤ p)
    (hpq : p < q) {m : ℕ} (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) {x : ℝ}
    (hx : x ≤ avgLBCutoff p q m) : 4096 * x < (m : ℝ) := by
  have hp_real : 2 ≤ p.toReal := p_toReal_ge_two hp hpq
  have hp_pos : 0 < p.toReal := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith [sixteen_le_of_four_rpow_le hp hpq hm]
  rw [avgLBCutoff_def] at hx
  split_ifs at hx with hq_top
  · subst hq_top
    rw [avgLBConst_def, ite_eq_left rfl] at hx
    have hlog4 : 1 < Real.log 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      have h2 := Real.log_two_gt_d9
      push_cast
      linarith
    have hlog_m : p.toReal < Real.log (m : ℝ) := by
      nlinarith [(Real.log_rpow (by norm_num : (0 : ℝ) < 4) p.toReal).symm.le.trans
        (Real.log_le_log (by positivity) hm)]
    have hratio_lt1 :
        (Real.sqrt p.toReal) ^ p.toReal / (Real.log (m : ℝ)) ^ (p.toReal / 2) < 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp_pos.le,
        show (1 : ℝ) / 2 * p.toReal = p.toReal / 2 by ring,
        div_lt_one (Real.rpow_pos_of_pos (hp_pos.trans hlog_m) _)]
      exact Real.rpow_lt_rpow hp_pos.le hlog_m (by positivity)
    have hbase_le : (1 / (64 * Real.exp 1)) ^ p.toReal ≤ (1 / 4096 : ℝ) := by
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h1 : 1 / (64 * Real.exp 1) ≤ (1 / 64 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      exact (Real.rpow_le_rpow (by positivity) h1 hp_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_real).trans_eq
          (by norm_num))
    rw [show (Real.sqrt p.toReal / (64 * Real.exp 1)) ^ p.toReal *
        ((m : ℝ) / (Real.log (m : ℝ)) ^ (p.toReal / 2)) =
        (1 / (64 * Real.exp 1)) ^ p.toReal *
          ((Real.sqrt p.toReal) ^ p.toReal / (Real.log (m : ℝ)) ^ (p.toReal / 2)) * (m : ℝ) by
      rw [div_eq_mul_inv (Real.sqrt p.toReal),
        Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← one_div]
      ring] at hx
    have hprod_lt :
        (1 / (64 * Real.exp 1)) ^ p.toReal *
          ((Real.sqrt p.toReal) ^ p.toReal / (Real.log (m : ℝ)) ^ (p.toReal / 2)) <
        (1 / 4096 : ℝ) :=
      (mul_lt_mul_of_pos_left hratio_lt1 (by positivity)).trans_le (by linarith)
    linarith [hx.trans_lt (mul_lt_mul_of_pos_right hprod_lt hm_pos)]
  · rw [avgLBConst_def, ite_eq_right_iff.mpr fun h ↦ (hq_top h).elim] at hx
    have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    have hq_pos : 0 < q.toReal := hp_pos.trans hpq_real
    let γ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
    have hγ_eq : γ = 1 / p.toReal - 1 / q.toReal := by simp [γ, ENNReal.toReal_inv, one_div]
    have hγ_pos : 0 < γ := gamma_pos hp hpq
    have hexp_ge2 : 2 ≤ 1 / γ := by
      rw [le_div_iff₀ hγ_pos, hγ_eq]
      linarith [one_div_le_one_div_of_le two_pos hp_real, show 0 < 1 / q.toReal by positivity]
    have hsqrt_lt1 : Real.sqrt (p.toReal / q.toReal) < 1 :=
      (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow, div_lt_one hq_pos]; exact hpq_real)
    have hbase_lt : (1 / 64) * Real.sqrt (p.toReal / q.toReal) < (1 / 64 : ℝ) := by linarith
    have hc_lt : ((1 / 64) * Real.sqrt (p.toReal / q.toReal)) ^ (1 / γ) < 1 / 4096 :=
      (Real.rpow_lt_rpow (by positivity) hbase_lt (by positivity)).trans_le
        ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge2).trans_eq
          (by norm_num))
    linarith [hx.trans_lt (mul_lt_mul_of_pos_right hc_lt hm_pos)]

/-! ### 2. Precision thresholds and non-asymptotic $\varepsilon$-complexity lower bound -/

/-- Lower precision threshold above which the truncated Gaussian mixture sparsity parameter meets
the average-case lower-bound cutoff on $\ell_p^m \hookrightarrow \ell_q^m$. -/
def epsPrecisionMin (p q : ℝ≥0∞) (m : ℕ) : ℝ :=
  if q = ⊤ then
    (Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
      Real.sqrt (Real.log (m : ℝ))
  else
    (1 / 4) * Real.sqrt (q.toReal / p.toReal) *
      (m : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))

/-- Unfolding lemma for `epsPrecisionMin`. -/
theorem epsPrecisionMin_def (p q : ℝ≥0∞) (m : ℕ) :
    epsPrecisionMin p q m =
      if q = ⊤ then
        (Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
          Real.sqrt (Real.log (m : ℝ))
      else
        (1 / 4) * Real.sqrt (q.toReal / p.toReal) *
          (m : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) := by
  rfl

/-- Evaluation of `epsPrecisionMin` at $q = \infty$. -/
@[simp, grind =]
theorem epsPrecisionMin_top (p : ℝ≥0∞) (m : ℕ) :
    epsPrecisionMin p ⊤ m =
      (Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
        Real.sqrt (Real.log (m : ℝ)) := by
  rfl

/-- Positivity of `epsPrecisionMin p q m` for $2 \le p < q \le \infty$ and $m \ge 2$. -/
theorem epsPrecisionMin_pos {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m : ℕ} (hm : 2 ≤ m) :
    0 < epsPrecisionMin p q m := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [epsPrecisionMin_def]
  split_ifs with hq_top
  · positivity
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    positivity

/-- Exact algebraic duality between `epsPrecisionMin` and `avgLBCutoff`: for
$2 \le p < q \le \infty$ and $m \ge 2$,
$(256 \cdot \mathrm{epsPrecisionMin}(p, q, m))^{-1 / (1/p - 1/q)}$ equals `avgLBCutoff p q m`. -/
theorem rpow_mul_epsPrecisionMin_eq_avgLBCutoff {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m : ℕ}
    (hm : 2 ≤ m) :
    (256 * epsPrecisionMin p q m) ^ (-1 / ((p⁻¹).toReal - (q⁻¹).toReal)) =
      avgLBCutoff p q m := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  rw [epsPrecisionMin_def, avgLBCutoff_def]
  split_ifs with hq_top
  · subst hq_top
    rw [avgLBConst_def, ite_eq_left rfl]
    have hexp : -1 / ((p⁻¹).toReal - ((⊤ : ℝ≥0∞)⁻¹).toReal) = -p.toReal := by
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv]
      field_simp
    rw [hexp]
    have hprod :
        256 * ((Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
            Real.sqrt (Real.log (m : ℝ))) =
          (Real.sqrt p.toReal / (64 * Real.exp 1))⁻¹ *
            ((m : ℝ) ^ (-(1 / p.toReal)) * (Real.log (m : ℝ)) ^ ((1 : ℝ) / 2)) := by
      rw [Real.sqrt_eq_rpow (Real.log (m : ℝ)), inv_div]
      ring
    rw [hprod, Real.mul_rpow (by positivity) (by positivity),
      inv_rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hm_pos.le,
      show -(1 / p.toReal) * -p.toReal = 1 by field_simp,
      Real.rpow_one, ← Real.rpow_mul hlog_pos.le,
      show (1 : ℝ) / 2 * -p.toReal = -(p.toReal / 2) by ring,
      Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv]
  · rw [avgLBConst_def, ite_eq_right_iff.mpr fun h ↦ (hq_top h).elim]
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    let γ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
    have hγ_pos : 0 < γ := gamma_pos hp hpq
    have hbase :
        256 * ((1 / 4) * Real.sqrt (q.toReal / p.toReal) * (m : ℝ) ^ (-γ)) =
          ((1 / 64) * Real.sqrt (p.toReal / q.toReal))⁻¹ * (m : ℝ) ^ (-γ) := by
      have hsqrt_inv : (Real.sqrt (p.toReal / q.toReal))⁻¹ = Real.sqrt (q.toReal / p.toReal) := by
        rw [Real.sqrt_div hp_pos.le, Real.sqrt_div hq_pos.le, inv_div]
      rw [mul_inv, hsqrt_inv]
      ring
    change (256 * ((1 / 4) * Real.sqrt (q.toReal / p.toReal) * (m : ℝ) ^ (-γ))) ^ (-1 / γ) =
      ((1 / 64) * Real.sqrt (p.toReal / q.toReal)) ^ (1 / γ) * (m : ℝ)
    rw [hbase, show -1 / γ = -(1 / γ) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      inv_rpow_neg (by positivity), ← Real.rpow_mul hm_pos.le,
      show -γ * -(1 / γ) = 1 by field_simp, Real.rpow_one]

/-- Explicit upper precision threshold $\varepsilon_0 \in (0, 1)$ below which the average-case
sparsity and budget prerequisites are simultaneously met on $\ell_p^m \hookrightarrow \ell_q^m$. -/
def complexityEpsZero (p q : ℝ≥0∞) : ℝ :=
  let γ := (p⁻¹).toReal - (q⁻¹).toReal
  let k₀ : ℕ := ⌈(72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))⌉₊
  min ((1 / 256) * (10 : ℝ) ^ (-γ)) ((1 / 256) * (k₀ : ℝ) ^ (-γ))

/-- Unfolding lemma for `complexityEpsZero`. -/
theorem complexityEpsZero_def (p q : ℝ≥0∞) :
    complexityEpsZero p q =
      min ((1 / 256) * (10 : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)))
        ((1 / 256) *
          (⌈(72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))⌉₊ : ℝ) ^
            (-((p⁻¹).toReal - (q⁻¹).toReal))) := by
  rfl

/-- Positivity of `complexityEpsZero p q` for $2 \le p < q \le \infty$. -/
theorem complexityEpsZero_pos {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    0 < complexityEpsZero p q := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k₀ : ℕ := ⌈(72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))⌉₊
  have hk₀_pos : 0 < (k₀ : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  rw [complexityEpsZero_def]
  exact lt_min (by positivity) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hk₀_pos _))

/-- Upper bound `complexityEpsZero p q < 1` for $2 \le p < q \le \infty$. -/
theorem complexityEpsZero_lt_one {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    complexityEpsZero p q < 1 := by
  have hγ_pos : 0 < (p⁻¹).toReal - (q⁻¹).toReal := gamma_pos hp hpq
  have h10_le : (10 : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hγ_pos.le)
  rw [complexityEpsZero_def]
  calc
    min ((1 / 256) * (10 : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))) _
      ≤ (1 / 256) * (10 : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) := min_le_left _ _
    _ ≤ (1 / 256) * 1 := mul_le_mul_of_nonneg_left h10_le (by norm_num)
    _ < 1 := by norm_num

private def complexityNuConst (p q : ℝ≥0∞) : ℝ :=
  (1 / (54 * p.toReal)) * (1 / 2 : ℝ) ^ (2 / p.toReal) *
    (256 : ℝ) ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal)))

private lemma complexityNuConst_pos {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    0 < complexityNuConst p q := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  unfold complexityNuConst
  positivity

private def nuFunc (p q : ℝ≥0∞) (m : ℕ) (ε : ℝ) : ℝ :=
  complexityNuConst p q *
    ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
    (m : ℝ) ^ (1 - 2 / p.toReal) *
    Real.log ((m : ℝ) * ε ^ (1 / ((p⁻¹).toReal - (q⁻¹).toReal)))

private lemma avgLB_bridge_of_eps_bounds {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m : ℕ} {ε : ℝ}
    (hm : (4 : ℝ) ^ p.toReal ≤ (m : ℝ)) (hε_lo : epsPrecisionMin p q m ≤ ε)
    (hε_hi : ε ≤ complexityEpsZero p q) :
    let γ := (p⁻¹).toReal - (q⁻¹).toReal
    let k : ℕ := ⌊(256 * ε) ^ (-1 / γ)⌋₊
    let B_max : ℝ :=
      (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ))
    0 < ε ∧ 10 ≤ k ∧ (k : ℝ) ≤ avgLBCutoff p q m ∧ 16 ≤ B_max ∧
      nuFunc p q m ε ≤ B_max ∧ ε < nthMinimalError p q m ⌊B_max⌋₊ := by
  intro γ k B_max
  have hp_real : 2 ≤ p.toReal := p_toReal_ge_two hp hpq
  have hp_pos : 0 < p.toReal := by linarith
  have hγ_pos : 0 < γ := gamma_pos hp hpq
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := sixteen_le_of_four_rpow_le hp hpq hm
  have hm2 : 2 ≤ m := by
    have : 16 ≤ m := by exact_mod_cast hm_ge16
    omega
  have hm_pos : (0 : ℝ) < m := by linarith
  have hmin_pos : 0 < epsPrecisionMin p q m := epsPrecisionMin_pos hp hpq hm2
  have hε_pos : 0 < ε := hmin_pos.trans_le hε_lo
  let x : ℝ := (256 * ε) ^ (-1 / γ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hx_cutoff : x ≤ avgLBCutoff p q m := by
    rw [← rpow_mul_epsPrecisionMin_eq_avgLBCutoff hp hpq hm2]
    exact rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ_pos.le)
  have hk_le_x : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hk_cutoff : (k : ℝ) ≤ avgLBCutoff p q m := hk_le_x.trans hx_cutoff
  have hε1 : ε ≤ (1 / 256) * (10 : ℝ) ^ (-γ) := by
    rw [complexityEpsZero_def] at hε_hi
    exact hε_hi.trans (min_le_left _ _)
  have hx_ge10 : (10 : ℝ) ≤ x := by
    have hmul : 256 * ε ≤ (10 : ℝ) ^ (-γ) := by linarith
    have hr := rpow_le_rpow_of_nonpos (by positivity) hmul
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hγ_pos.le)
    rwa [← Real.rpow_mul (by norm_num),
      show -γ * (-1 / γ) = 1 by field_simp, Real.rpow_one] at hr
  have hk_ge10 : 10 ≤ k := Nat.le_floor hx_ge10
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let k₀ : ℕ := ⌈(72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))⌉₊
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk₀_pos : 0 < (k₀ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hε2 : ε ≤ (1 / 256) * (k₀ : ℝ) ^ (-γ) := by
    rw [complexityEpsZero_def] at hε_hi
    exact hε_hi.trans (min_le_right _ _)
  have hk_ge_k₀ : (k₀ : ℝ) ≤ (k : ℝ) := by
    have hmul : 256 * ε ≤ (k₀ : ℝ) ^ (-γ) := by linarith
    have hr := rpow_le_rpow_of_nonpos (by positivity) hmul
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hγ_pos.le)
    rw [← Real.rpow_mul hk₀_pos.le,
      show -γ * (-1 / γ) = 1 by field_simp, Real.rpow_one] at hr
    exact Nat.cast_le.mpr (Nat.le_floor hr)
  have h4096_x : 4096 * x < (m : ℝ) :=
    four_thousand_ninety_six_mul_lt_of_le_cutoff hp hpq hm hx_cutoff
  have h4096_k : (4096 : ℝ) < (m : ℝ) / (k : ℝ) :=
    (lt_div_iff₀ hk_pos).mpr (by linarith)
  have hexp_nn : 0 ≤ 1 - 2 / p.toReal := by
    have : 2 / p.toReal ≤ 1 := (div_le_one hp_pos).mpr hp_real
    linarith
  have hlog_mk_ge : 12 * Real.log 2 ≤ Real.log ((m : ℝ) / (k : ℝ)) := by
    have hlog4096 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← hlog4096]
    exact Real.log_le_log (by norm_num) h4096_k.le
  have hk_m_pow :
      (k : ℝ) * (4096 : ℝ) ^ (1 - 2 / p.toReal) ≤
        (k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal) := by
    have hsplit :
        (k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal) =
          (k : ℝ) * ((m : ℝ) / (k : ℝ)) ^ (1 - 2 / p.toReal) := by
      have hk_id : (k : ℝ) ^ (2 / p.toReal) = (k : ℝ) * ((k : ℝ) ^ (1 - 2 / p.toReal))⁻¹ := by
        calc
          (k : ℝ) ^ (2 / p.toReal) = (k : ℝ) ^ (1 + -(1 - 2 / p.toReal)) := by
            congr 1
            ring
          _ = (k : ℝ) * ((k : ℝ) ^ (1 - 2 / p.toReal))⁻¹ := by
            rw [Real.rpow_add hk_pos, Real.rpow_one, Real.rpow_neg hk_pos.le]
      rw [hk_id, Real.div_rpow hm_pos.le hk_pos.le]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) h4096_k.le hexp_nn) hk_pos.le
  have hB_ge16 : 16 ≤ B_max := by
    have hk_ceil :
        (72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal)) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans hk_ge_k₀
    have hcanc :
        (4096 : ℝ) ^ (1 - 2 / p.toReal) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal)) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc
      (16 : ℝ)
        = ((2 * Real.log 2) / (9 * p.toReal)) * (4096 : ℝ) ^ (1 - 2 / p.toReal) *
            ((72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))) := by
          have h1 :
              ((2 * Real.log 2) / (9 * p.toReal)) * (4096 : ℝ) ^ (1 - 2 / p.toReal) *
                  ((72 * p.toReal / Real.log 2) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))) =
                (((2 * Real.log 2) / (9 * p.toReal)) * (72 * p.toReal / Real.log 2)) *
                  ((4096 : ℝ) ^ (1 - 2 / p.toReal) * (4096 : ℝ) ^ (-(1 - 2 / p.toReal))) := by
            ring
          rw [h1, hcanc, mul_one]
          field_simp [hp_pos.ne', hlog2_pos.ne']
          ring
      _ ≤ ((2 * Real.log 2) / (9 * p.toReal)) * (4096 : ℝ) ^ (1 - 2 / p.toReal) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ceil (by positivity)
      _ = (1 / (54 * p.toReal)) * ((k : ℝ) * (4096 : ℝ) ^ (1 - 2 / p.toReal)) *
            (12 * Real.log 2) := by ring
      _ ≤ (1 / (54 * p.toReal)) * ((k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
            Real.log ((m : ℝ) / (k : ℝ)) := by
          refine mul_le_mul ?_ hlog_mk_ge (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hk_m_pow (by positivity)
      _ = B_max := by simp only [B_max]; ring
  have hx_half_lt_k : (1 / 2 : ℝ) * x < (k : ℝ) := by
    have hlt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hnu_le_B : nuFunc p q m ε ≤ B_max := by
    let u : ℝ := (m : ℝ) * ε ^ (1 / γ)
    have hu_pos : 0 < u := by positivity
    let A_ε : ℝ :=
      complexityNuConst p q * ε ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal)
    let A_k : ℝ :=
      (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal)
    have hAε_pos : 0 < A_ε := by
      simp only [A_ε]
      exact mul_pos (mul_pos (complexityNuConst_pos hp hpq) (by positivity)) (by positivity)
    have hAε_le_Ak : A_ε ≤ A_k := by
      have hx_pow :
          ((1 / 2 : ℝ) * x) ^ (2 / p.toReal) =
            (1 / 2 : ℝ) ^ (2 / p.toReal) * (256 : ℝ) ^ (-((2 / p.toReal) / γ)) *
              ε ^ (-((2 / p.toReal) / γ)) := by
        simp only [x]
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by norm_num) hε_pos.le,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hε_pos.le,
          show (-1 / γ) * (2 / p.toReal) = -((2 / p.toReal) / γ) by ring]
        ring
      have hk_pow : ((1 / 2 : ℝ) * x) ^ (2 / p.toReal) ≤ (k : ℝ) ^ (2 / p.toReal) :=
        Real.rpow_le_rpow (by positivity) hx_half_lt_k.le (by positivity)
      calc
        A_ε = (1 / (54 * p.toReal)) * ((1 / 2 : ℝ) * x) ^ (2 / p.toReal) *
              (m : ℝ) ^ (1 - 2 / p.toReal) := by
            simp only [A_ε, complexityNuConst, γ]
            rw [hx_pow]
            ring
        _ ≤ A_k := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hk_pow (by positivity)
    rcases lt_or_ge (Real.log u) 0 with hlog_neg | hlog_nn
    · have hneg : nuFunc p q m ε < 0 := by
        change A_ε * Real.log u < 0
        exact mul_neg_of_pos_of_neg hAε_pos hlog_neg
      linarith
    · have hu_lt_mk : u < (m : ℝ) / (k : ℝ) := by
        have h256_gt1 : 1 < (256 : ℝ) ^ (1 / γ) :=
          Real.one_lt_rpow (by norm_num) (by positivity)
        have hprod_eq : (256 : ℝ) ^ (1 / γ) * u = (m : ℝ) / x := by
          simp only [u, x]
          rw [show -1 / γ = -(1 / γ) by ring, Real.rpow_neg (by positivity),
            div_inv_eq_mul, Real.mul_rpow (by norm_num) hε_pos.le]
          ring
        calc
          u < (256 : ℝ) ^ (1 / γ) * u := lt_mul_of_one_lt_left hu_pos h256_gt1
          _ = (m : ℝ) / x := hprod_eq
          _ ≤ (m : ℝ) / (k : ℝ) := div_le_div_of_nonneg_left hm_pos.le hk_pos hk_le_x
      have hlog_le : Real.log u ≤ Real.log ((m : ℝ) / (k : ℝ)) :=
        Real.log_le_log hu_pos hu_lt_mk.le
      change A_ε * Real.log u ≤ A_k * Real.log ((m : ℝ) / (k : ℝ))
      exact mul_le_mul hAε_le_Ak hlog_le hlog_nn (hAε_pos.le.trans hAε_le_Ak)
  have hN_ge16 : 16 ≤ ⌊B_max⌋₊ := Nat.le_floor hB_ge16
  have hN_le_B : (⌊B_max⌋₊ : ℝ) ≤ B_max := Nat.floor_le (by linarith)
  have herr_avg :=
    nthMinimalError_gt_of_avgLB hp hpq hm hk_ge10 hk_cutoff hN_ge16 hN_le_B
  have hε_le_k : ε ≤ (1 / 256) * (k : ℝ) ^ (-γ) := by
    have hr := rpow_le_rpow_of_nonpos hk_pos hk_le_x (neg_nonpos.mpr hγ_pos.le)
    have hx_inv : x ^ (-γ) = 256 * ε := by
      simp only [x]
      rw [← Real.rpow_mul (by positivity),
        show (-1 / γ) * -γ = 1 by field_simp, Real.rpow_one]
    rw [hx_inv] at hr
    linarith
  exact ⟨hε_pos, hk_ge10, hk_cutoff, hB_ge16, hnu_le_B, hε_le_k.trans_lt herr_avg⟩

/-- Direct minimal-error form of the randomized complexity lower bound: there exists $c > 0$ such
that whenever $m \ge 4^p$, $\varepsilon$ lies between `epsPrecisionMin p q m` and
`complexityEpsZero p q`, and $n \le \nu(\varepsilon)$, the $n$-th minimal randomized non-adaptive
error strictly exceeds $\varepsilon$. -/
theorem lt_nthMinimalError_of_le_nu {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    ∃ c > 0, ∀ {m n : ℕ} {ε : ℝ},
      (4 : ℝ) ^ p.toReal ≤ (m : ℝ) →
      epsPrecisionMin p q m ≤ ε →
      ε ≤ complexityEpsZero p q →
      (n : ℝ) ≤ c * ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
          (m : ℝ) ^ (1 - 2 / p.toReal) *
          Real.log ((m : ℝ) * ε ^ (1 / ((p⁻¹).toReal - (q⁻¹).toReal))) →
        ε < nthMinimalError p q m n := by
  refine ⟨complexityNuConst p q, complexityNuConst_pos hp hpq, ?_⟩
  intro m n ε hm hε_lo hε_hi hn_le
  obtain ⟨_, _, _, _, hnu_le_B, herr_N⟩ := avgLB_bridge_of_eps_bounds hp hpq hm hε_lo hε_hi
  have hn_floor : n ≤ _ := Nat.le_floor (hn_le.trans hnu_le_B)
  exact herr_N.trans_le (nthMinimalError_antitone (one_le_two.trans hp) hpq.le m hn_floor)

/-- Non-asymptotic randomized $\varepsilon$-complexity lower bound: for $2 \le p < q \le \infty$,
there exists a constant $c > 0$ depending only on $(p, q)$ such that whenever $m \ge 4^p$ and
$\mathrm{epsPrecisionMin}(p, q, m) \le \varepsilon \le \mathrm{complexityEpsZero}(p, q)$, the
randomized non-adaptive $\varepsilon$-complexity strictly exceeds $\nu(\varepsilon)$. -/
theorem epsComplexity_gt_nu {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    ∃ c > 0, ∀ {m : ℕ} {ε : ℝ},
      (4 : ℝ) ^ p.toReal ≤ (m : ℝ) →
      epsPrecisionMin p q m ≤ ε →
      ε ≤ complexityEpsZero p q →
      c * ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
          (m : ℝ) ^ (1 - 2 / p.toReal) *
          Real.log ((m : ℝ) * ε ^ (1 / ((p⁻¹).toReal - (q⁻¹).toReal))) <
        (epsComplexity p q m ε : ℝ) := by
  refine ⟨complexityNuConst p q, complexityNuConst_pos hp hpq, ?_⟩
  intro m ε hm hε_lo hε_hi
  let γ := (p⁻¹).toReal - (q⁻¹).toReal
  let k : ℕ := ⌊(256 * ε) ^ (-1 / γ)⌋₊
  let B_max : ℝ :=
    (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
      (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ))
  obtain ⟨hε_pos, _, _, _, hnu_le_B, herr_N⟩ := avgLB_bridge_of_eps_bounds hp hpq hm hε_lo hε_hi
  have hlt_comp : ⌊B_max⌋₊ < epsComplexity p q m ε :=
    lt_epsComplexity_of_lt_nthMinimalError (one_le_two.trans hp) hpq.le hε_pos.le herr_N
  have hle_comp : (⌊B_max⌋₊ : ℝ) + 1 ≤ (epsComplexity p q m ε : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt_comp
  exact (hnu_le_B.trans_lt (Nat.lt_floor_add_one B_max)).trans_le hle_comp

/-! ### 3. Asymptotic error and $\varepsilon$-complexity bounds -/

private lemma exists_epsPrecisionMin_le_rpow {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {β : ℝ}
    (hβ₁ : β < (p⁻¹).toReal - (q⁻¹).toReal) :
    ∃ M₁ : ℕ, ∀ {m : ℕ}, M₁ < m → epsPrecisionMin p q m ≤ (m : ℝ) ^ (-β) := by
  have hp_pos : 0 < p.toReal := by linarith [p_toReal_ge_two hp hpq]
  let γ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
  let δ : ℝ := γ - β
  have hδ_pos : 0 < δ := sub_pos.mpr hβ₁
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · have hγ_eq : γ = 1 / p.toReal := by
      simp [γ, ENNReal.toReal_inv, one_div]
    let K : ℝ := Real.exp 1 / (4 * Real.sqrt p.toReal * Real.sqrt δ)
    have hK_pos : 0 < K := by positivity
    let M₁ : ℕ := max 2 ⌈K ^ (2 / δ)⌉₊
    refine ⟨M₁, fun {m} hm ↦ ?_⟩
    have hm2 : 2 ≤ m := le_of_lt ((le_max_left _ _).trans_lt hm)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_K : K ^ (2 / δ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans_lt hm).le)
    have hK_le : K ≤ (m : ℝ) ^ (δ / 2) := by
      have hr := Real.rpow_le_rpow (by positivity) hm_K (by positivity : 0 ≤ δ / 2)
      rwa [← Real.rpow_mul hK_pos.le,
        show (2 / δ) * (δ / 2) = 1 by field_simp, Real.rpow_one] at hr
    have hlog_le : Real.sqrt (Real.log (m : ℝ)) ≤ (m : ℝ) ^ (δ / 2) / Real.sqrt δ := by
      have h1 := log_le_rpow_div_pos hm_pos hδ_pos
      calc
        Real.sqrt (Real.log (m : ℝ))
          ≤ Real.sqrt ((m : ℝ) ^ δ / δ) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt ((m : ℝ) ^ δ) / Real.sqrt δ := Real.sqrt_div (by positivity) δ
        _ = (m : ℝ) ^ (δ / 2) / Real.sqrt δ := by
            rw [Real.sqrt_eq_rpow ((m : ℝ) ^ δ), ← Real.rpow_mul hm_pos.le]
            congr 2
            ring
    rw [epsPrecisionMin_top]
    calc
      (Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
          Real.sqrt (Real.log (m : ℝ))
        ≤ (Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
            ((m : ℝ) ^ (δ / 2) / Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = K * ((m : ℝ) ^ (-(1 / p.toReal)) * (m : ℝ) ^ (δ / 2)) := by
          simp only [K]
          ring
      _ ≤ (m : ℝ) ^ (δ / 2) * ((m : ℝ) ^ (-(1 / p.toReal)) * (m : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (m : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
          congr 1
          simp only [δ, hγ_eq]
          ring
  · have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    let K : ℝ := (1 / 4) * Real.sqrt (q.toReal / p.toReal)
    have hK_pos : 0 < K := by positivity
    let M₁ : ℕ := max 2 ⌈K ^ (1 / δ)⌉₊
    refine ⟨M₁, fun {m} hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := by
      have : 2 < m := (le_max_left _ _).trans_lt hm
      exact_mod_cast (by omega : 0 < m)
    have hm_K : K ^ (1 / δ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans_lt hm).le)
    have hK_le : K ≤ (m : ℝ) ^ δ := by
      have hr := Real.rpow_le_rpow (by positivity) hm_K hδ_pos.le
      rwa [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hr
    rw [epsPrecisionMin_def, ite_eq_right_iff.mpr fun h ↦ (hq_top h).elim]
    calc
      K * (m : ℝ) ^ (-γ)
        ≤ (m : ℝ) ^ δ * (m : ℝ) ^ (-γ) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (m : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hm_pos]
          congr 1
          simp only [δ]
          ring

/-- Sharp two-sided asymptotic error rates for randomized non-adaptive approximation of
$\ell_p^m \hookrightarrow \ell_q^m$ in the regime $2 \le p < q \le \infty$ and
$1 \le n \le m^\alpha$ ($0 < \alpha < 1$). -/
theorem nthMinimalError_asymp {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (m₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ {m n : ℕ}, m₀ < m → 1 ≤ n → (n : ℝ) ≤ (m : ℝ) ^ α →
        c * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
              ((1 - (p / q).toReal) / 2)) ≤
          nthMinimalError p q m n ∧
        nthMinimalError p q m n ≤
          C * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
              ((1 - (p / q).toReal) / 2)) := by
  have hp_real : 2 ≤ p.toReal := p_toReal_ge_two hp hpq
  have hp_pos : 0 < p.toReal := by linarith
  let γ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
  have hγ_pos : 0 < γ := gamma_pos hp hpq
  let θ : ℝ := (1 - (p / q).toReal) / 2
  have hθ_pos : 0 < θ := theta_pos hp hpq
  have hθ_eq : θ = (p.toReal / 2) * γ := theta_eq_half_p_mul_gamma hp hpq
  let c₀ : ℝ := complexityNuConst p q
  have hc₀_pos : 0 < c₀ := complexityNuConst_pos hp hpq
  let ε₀ : ℝ := complexityEpsZero p q
  have hε₀_pos : 0 < ε₀ := complexityEpsZero_pos hp hpq
  have hε₀_lt1 : ε₀ < 1 := complexityEpsZero_lt_one hp hpq
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  obtain ⟨M₁, hM₁⟩ :=
    exists_epsPrecisionMin_le_rpow hp hpq (β := γ / 2) (by linarith : γ / 2 < γ)
  let B_nu : ℝ := (Real.exp (max 1 (2 / (c₀ * p.toReal)))) ^ (1 / (1 - α))
  let B_eps0 : ℝ := max (ε₀ ^ (-2 / γ)) (ε₀ ^ (-1 / γ) * Real.exp (1 / c₀))
  let B_prec : ℝ :=
    if q = ⊤ then
      (2 * ((Real.exp 1) ^ 2 / (8 * c₀ * p.toReal ^ 2)) / (1 - α)) ^ (2 / (1 - α))
    else
      ((2 / (c₀ * p.toReal)) *
        ((1 / 4) * Real.sqrt (q.toReal / p.toReal)) ^ ((2 / p.toReal) / γ)) ^ (1 / (1 - α))
  let m₀ : ℕ :=
    max (max M₁ (max ⌈(4 : ℝ) ^ p.toReal⌉₊ ⌈(2 : ℝ) ^ (1 / α)⌉₊))
      (max ⌈B_nu⌉₊ (max ⌈B_eps0⌉₊ ⌈B_prec⌉₊))
  let c : ℝ := min ε₀ (((c₀ * p.toReal / 2) * (1 - α)) ^ θ)
  have hc_pos : 0 < c := lt_min hε₀_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨m₀, c, 11, hc_pos, by norm_num, ?_⟩
  intro m n hm hn1 hn_hi
  have hm_M₁ : M₁ < m := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm
  have hm_4p : (4 : ℝ) ^ p.toReal ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt hm).le)
  have hm_2α : (2 : ℝ) ^ (1 / α) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans_lt hm).le)
  have hm_Bnu : B_nu ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hm).le)
  have hm_Beps0 : B_eps0 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hm).le)
  have hm_Bprec : B_prec ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hm).le)
  have hm1_nat : 1 ≤ m := Nat.zero_lt_of_lt hm
  have hm1_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1_nat
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm2 : 2 ≤ m := by
    have h2_le_mα : (2 : ℝ) ≤ (m : ℝ) ^ α := by
      have hr := Real.rpow_le_rpow (by positivity) hm_2α hα₀.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα₀.ne', Real.rpow_one] at hr
    have hmα_le_m : (m : ℝ) ^ α ≤ (m : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hm1_real hα₁.le).trans_eq (Real.rpow_one _)
    exact_mod_cast (h2_le_mα.trans hmα_le_m)
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := sixteen_le_of_four_rpow_le hp hpq hm_4p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  refine ⟨?_, nthMinimalError_le_upper hp hpq hm2 hn1⟩
  have hprec_eps0 : epsPrecisionMin p q m ≤ ε₀ := by
    have hm_pow : ε₀ ^ (-2 / γ) ≤ (m : ℝ) := (le_max_left _ _).trans hm_Beps0
    have hr := rpow_le_rpow_of_nonpos (by positivity) hm_pow
      (neg_nonpos.mpr (by positivity : 0 ≤ γ / 2))
    rw [← Real.rpow_mul hε₀_pos.le,
      show (-2 / γ) * -(γ / 2) = 1 by field_simp, Real.rpow_one] at hr
    exact (hM₁ hm_M₁).trans hr
  have hbridge_nu : ∀ {ε : ℝ}, epsPrecisionMin p q m ≤ ε → ε ≤ ε₀ →
      (n : ℝ) ≤ nuFunc p q m ε → ε < nthMinimalError p q m n := by
    intro ε hlo hhi hnu
    obtain ⟨_, _, _, _, hnu_B, herr⟩ := avgLB_bridge_of_eps_bounds hp hpq hm_4p hlo hhi
    exact herr.trans_le
      (nthMinimalError_antitone (one_le_two.trans hp) hpq.le m (Nat.le_floor (hnu.trans hnu_B)))
  rcases le_or_gt (n : ℝ) (nuFunc p q m ε₀) with hn_small | hn_large
  · have herr0 : ε₀ < nthMinimalError p q m n := hbridge_nu hprec_eps0 le_rfl hn_small
    have hmin_le1 :
        min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^ θ) ≤ 1 :=
      min_le_left _ _
    have hc_le_eps0 : c ≤ ε₀ := min_le_left _ _
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hmin_nn :
        0 ≤ min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^ θ) :=
      le_min zero_le_one (by positivity)
    calc
      c * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^ θ)
        ≤ ε₀ * 1 := mul_le_mul hc_le_eps0 hmin_le1 hmin_nn hε₀_pos.le
      _ = ε₀ := mul_one ε₀
      _ ≤ nthMinimalError p q m n := herr0.le
  · have hmn_ge_rpow : (m : ℝ) ^ (1 - α) ≤ (m : ℝ) / (n : ℝ) := by
      have hdiv : (m : ℝ) / (m : ℝ) ^ α ≤ (m : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left hm_pos.le hn_pos hn_hi
      have hm_id : (m : ℝ) / (m : ℝ) ^ α = (m : ℝ) ^ (1 - α) := by
        rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_one, Real.rpow_neg hm_pos.le,
          div_eq_mul_inv]
      rwa [hm_id] at hdiv
    have hexp_le_mn : Real.exp (max 1 (2 / (c₀ * p.toReal))) ≤ (m : ℝ) / (n : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hm_Bnu h1α_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α_pos.ne', Real.rpow_one] at hr
      exact hr.trans hmn_ge_rpow
    have hmn_pos : 0 < (m : ℝ) / (n : ℝ) := by positivity
    have hlog_mn_max : max 1 (2 / (c₀ * p.toReal)) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le_mn
    have hlog_mn_ge1 : 1 ≤ Real.log ((m : ℝ) / (n : ℝ)) :=
      (le_max_left _ _).trans hlog_mn_max
    have hlog_mn_pos : 0 < Real.log ((m : ℝ) / (n : ℝ)) := zero_lt_one.trans_le hlog_mn_ge1
    have hcp_log_ge1 : 1 ≤ (c₀ * p.toReal / 2) * Real.log ((m : ℝ) / (n : ℝ)) := by
      have h2 : 2 / (c₀ * p.toReal) ≤ Real.log ((m : ℝ) / (n : ℝ)) :=
        (le_max_right _ _).trans hlog_mn_max
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c₀ * p.toReal / 2)
      rwa [show (c₀ * p.toReal / 2) * (2 / (c₀ * p.toReal)) = 1 by
        field_simp [hc₀_pos.ne', hp_pos.ne']] at hmul
    let D : ℝ :=
      (c₀ * p.toReal / 2) *
        ((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ))
    have hD_pos : 0 < D := by
      simp only [D]
      positivity
    let e_n : ℝ := D ^ θ
    have he_pos : 0 < e_n := Real.rpow_pos_of_pos hD_pos θ
    have hn_le_nu_en : (n : ℝ) ≤ nuFunc p q m e_n := by
      have he_pow1 : e_n ^ (-((2 / p.toReal) / γ)) = D⁻¹ := by
        simp only [e_n]
        rw [← Real.rpow_mul hD_pos.le, hθ_eq,
          show (p.toReal / 2 * γ) * -((2 / p.toReal) / γ) = -1 by
            field_simp [hp_pos.ne', hγ_pos.ne'],
          Real.rpow_neg_one]
      have he_pow2 : e_n ^ (1 / γ) = D ^ (p.toReal / 2) := by
        simp only [e_n]
        rw [← Real.rpow_mul hD_pos.le, hθ_eq]
        congr 1
        field_simp [hγ_pos.ne']
      have hm_D_eq :
          (m : ℝ) * D ^ (p.toReal / 2) =
            (((c₀ * p.toReal / 2) * Real.log ((m : ℝ) / (n : ℝ))) *
              ((m : ℝ) / (n : ℝ))) ^ (p.toReal / 2) := by
        have hm_id : (m : ℝ) = ((m : ℝ) ^ (2 / p.toReal)) ^ (p.toReal / 2) := by
          rw [← Real.rpow_mul hm_pos.le,
            show (2 / p.toReal) * (p.toReal / 2) = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
        have hm_D_base :
            (m : ℝ) ^ (2 / p.toReal) * D =
              ((c₀ * p.toReal / 2) * Real.log ((m : ℝ) / (n : ℝ))) * ((m : ℝ) / (n : ℝ)) := by
          simp only [D]
          have hm_add : (m : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal) = (m : ℝ) := by
            rw [← Real.rpow_add hm_pos, show 2 / p.toReal + (1 - 2 / p.toReal) = 1 by ring,
              Real.rpow_one]
          calc
            (m : ℝ) ^ (2 / p.toReal) *
                ((c₀ * p.toReal / 2) *
                  ((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ)))
              = (c₀ * p.toReal / 2) *
                  (((m : ℝ) ^ (2 / p.toReal) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
                    Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ)) := by ring
            _ = ((c₀ * p.toReal / 2) * Real.log ((m : ℝ) / (n : ℝ))) * ((m : ℝ) / (n : ℝ)) := by
                  rw [hm_add]
                  ring
        conv_lhs => rw [hm_id]
        rw [← Real.mul_rpow (by positivity) hD_pos.le, hm_D_base]
      have hlog_ge :
          (p.toReal / 2) * Real.log ((m : ℝ) / (n : ℝ)) ≤
            Real.log ((m : ℝ) * e_n ^ (1 / γ)) := by
        rw [he_pow2, hm_D_eq, Real.log_rpow (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.log_le_log hmn_pos (le_mul_of_one_le_left hmn_pos.le hcp_log_ge1)
      have hpref :
          c₀ * e_n ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal) =
            (2 / p.toReal) * ((n : ℝ) / Real.log ((m : ℝ) / (n : ℝ))) := by
        rw [he_pow1]
        simp only [D]
        have hm12_ne : (m : ℝ) ^ (1 - 2 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp [hc₀_pos.ne', hp_pos.ne', hm12_ne, hlog_mn_pos.ne', hn_pos.ne']
      calc
        (n : ℝ)
          = ((2 / p.toReal) * ((n : ℝ) / Real.log ((m : ℝ) / (n : ℝ)))) *
              ((p.toReal / 2) * Real.log ((m : ℝ) / (n : ℝ))) := by
            field_simp [hp_pos.ne', hlog_mn_pos.ne']
        _ ≤ ((2 / p.toReal) * ((n : ℝ) / Real.log ((m : ℝ) / (n : ℝ)))) *
              Real.log ((m : ℝ) * e_n ^ (1 / γ)) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        _ = nuFunc p q m e_n := by
            dsimp only [nuFunc, c₀, γ]
            rw [hpref]
    have he_le_eps0 : e_n ≤ ε₀ := by
      let L₀ : ℝ := (m : ℝ) * ε₀ ^ (1 / γ)
      have hL₀_pos : 0 < L₀ := by positivity
      have hm_L₀ : ε₀ ^ (-1 / γ) * Real.exp (1 / c₀) ≤ (m : ℝ) :=
        (le_max_right _ _).trans hm_Beps0
      have hexp_le_L₀ : Real.exp (1 / c₀) ≤ L₀ := by
        have hmul := mul_le_mul_of_nonneg_right hm_L₀ (by positivity : 0 ≤ ε₀ ^ (1 / γ))
        have hcanc : ε₀ ^ (-1 / γ) * ε₀ ^ (1 / γ) = 1 := by
          rw [← Real.rpow_add hε₀_pos, show -1 / γ + 1 / γ = 0 by ring, Real.rpow_zero]
        rwa [show ε₀ ^ (-1 / γ) * Real.exp (1 / c₀) * ε₀ ^ (1 / γ) =
          Real.exp (1 / c₀) * (ε₀ ^ (-1 / γ) * ε₀ ^ (1 / γ)) by ring, hcanc, mul_one] at hmul
      have hc₀_log_ge1 : 1 ≤ c₀ * Real.log L₀ := by
        have hlog : 1 / c₀ ≤ Real.log L₀ := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le_L₀
        have hmul := mul_le_mul_of_nonneg_left hlog hc₀_pos.le
        rwa [mul_one_div_cancel hc₀_pos.ne'] at hmul
      have hlogL₀_pos : 0 < Real.log L₀ := by
        by_contra hle
        push Not at hle
        have : c₀ * Real.log L₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le hle
        linarith
      let n₀_r : ℝ := nuFunc p q m ε₀
      have hn₀_pos : 0 < n₀_r := by
        simp only [n₀_r, nuFunc]
        exact mul_pos (mul_pos (mul_pos hc₀_pos (by positivity)) (by positivity)) hlogL₀_pos
      have hratio_mono :
          Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ) ≤ Real.log ((m : ℝ) / n₀_r) / n₀_r := by
        have hdiv_le : (m : ℝ) / (n : ℝ) ≤ (m : ℝ) / n₀_r :=
          div_le_div_of_nonneg_left hm_pos.le hn₀_pos hn_large.le
        have hlog_le : Real.log ((m : ℝ) / (n : ℝ)) ≤ Real.log ((m : ℝ) / n₀_r) :=
          Real.log_le_log hmn_pos hdiv_le
        have hinv_le : (n : ℝ)⁻¹ ≤ n₀_r⁻¹ := inv_anti₀ hn₀_pos hn_large.le
        simpa [div_eq_mul_inv] using
          mul_le_mul hlog_le hinv_le (inv_nonneg.mpr hn_pos.le) (hlog_mn_pos.le.trans hlog_le)
      have hm_div_n0 : (m : ℝ) / n₀_r ≤ L₀ ^ (2 / p.toReal) := by
        have hn0_id : n₀_r * L₀ ^ (2 / p.toReal) = (m : ℝ) * (c₀ * Real.log L₀) := by
          have hn0_eq :
              n₀_r = c₀ * ε₀ ^ (-((2 / p.toReal) / γ)) *
                (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log L₀ := rfl
          rw [hn0_eq]
          have hL0_pow :
              L₀ ^ (2 / p.toReal) = (m : ℝ) ^ (2 / p.toReal) * ε₀ ^ ((2 / p.toReal) / γ) := by
            dsimp only [L₀]
            rw [Real.mul_rpow hm_pos.le (by positivity), ← Real.rpow_mul hε₀_pos.le,
              show (1 / γ) * (2 / p.toReal) = (2 / p.toReal) / γ by ring]
          rw [hL0_pow]
          have hcanc_eps :
              ε₀ ^ (-((2 / p.toReal) / γ)) * ε₀ ^ ((2 / p.toReal) / γ) = 1 := by
            rw [← Real.rpow_add hε₀_pos, neg_add_cancel, Real.rpow_zero]
          have hcanc_m : (m : ℝ) ^ (1 - 2 / p.toReal) * (m : ℝ) ^ (2 / p.toReal) = (m : ℝ) := by
            rw [← Real.rpow_add hm_pos, show 1 - 2 / p.toReal + 2 / p.toReal = 1 by ring,
              Real.rpow_one]
          calc
            c₀ * ε₀ ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log L₀ *
                ((m : ℝ) ^ (2 / p.toReal) * ε₀ ^ ((2 / p.toReal) / γ))
              = (ε₀ ^ (-((2 / p.toReal) / γ)) * ε₀ ^ ((2 / p.toReal) / γ)) *
                  ((m : ℝ) ^ (1 - 2 / p.toReal) * (m : ℝ) ^ (2 / p.toReal)) *
                  (c₀ * Real.log L₀) := by ring
            _ = (m : ℝ) * (c₀ * Real.log L₀) := by rw [hcanc_eps, hcanc_m, one_mul]
        rw [div_le_iff₀ hn₀_pos, mul_comm, hn0_id]
        exact le_mul_of_one_le_right hm_pos.le hc₀_log_ge1
      have hlog_m_n0 : Real.log ((m : ℝ) / n₀_r) ≤ (2 / p.toReal) * Real.log L₀ := by
        have hpos_mn0 : 0 < (m : ℝ) / n₀_r := div_pos hm_pos hn₀_pos
        exact (Real.log_le_log hpos_mn0 hm_div_n0).trans_eq (Real.log_rpow hL₀_pos _)
      have hD_le : D ≤ ε₀ ^ ((2 / p.toReal) / γ) := by
        have hstep1 :
            D ≤ ((c₀ * p.toReal / 2) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
                (((2 / p.toReal) * Real.log L₀) / n₀_r) := by
          have h1 :
              Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ) ≤
                ((2 / p.toReal) * Real.log L₀) / n₀_r :=
            hratio_mono.trans (div_le_div_of_nonneg_right hlog_m_n0 hn₀_pos.le)
          calc
            D = ((c₀ * p.toReal / 2) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
                  (Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ)) := by
                simp only [D]
                ring
            _ ≤ ((c₀ * p.toReal / 2) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
                  (((2 / p.toReal) * Real.log L₀) / n₀_r) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        have hstep2 :
            ((c₀ * p.toReal / 2) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
                (((2 / p.toReal) * Real.log L₀) / n₀_r) =
              ε₀ ^ ((2 / p.toReal) / γ) := by
          have hn0_eq :
              n₀_r = c₀ * ε₀ ^ (-((2 / p.toReal) / γ)) *
                (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log L₀ := rfl
          have hm12_ne : (m : ℝ) ^ (1 - 2 / p.toReal) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          rw [hn0_eq, Real.rpow_neg hε₀_pos.le]
          field_simp [hc₀_pos.ne', hp_pos.ne', hm12_ne, hlogL₀_pos.ne',
            (Real.rpow_pos_of_pos hε₀_pos ((2 / p.toReal) / γ)).ne']
        exact hstep1.trans_eq hstep2
      calc
        e_n = D ^ θ := rfl
        _ ≤ (ε₀ ^ ((2 / p.toReal) / γ)) ^ θ := Real.rpow_le_rpow hD_pos.le hD_le hθ_pos.le
        _ = ε₀ := by
            rw [← Real.rpow_mul hε₀_pos.le, hθ_eq,
              show ((2 / p.toReal) / γ) * ((p.toReal / 2) * γ) = 1 by
                field_simp [hp_pos.ne', hγ_pos.ne'],
              Real.rpow_one]
    have hprec_en : epsPrecisionMin p q m ≤ e_n := by
      have hD_ge :
          ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) * (m : ℝ) ^ (-(2 / p.toReal)) ≤ D := by
        have h1 :
            (m : ℝ) ^ (1 - 2 / p.toReal) ≤
              (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (n : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hlog_mn_ge1
        have h2 :
            (m : ℝ) ^ (1 - 2 / p.toReal) / (n : ℝ) ≤
              (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
        have hm_split : (m : ℝ) ^ (1 - 2 / p.toReal) = (m : ℝ) * (m : ℝ) ^ (-(2 / p.toReal)) := by
          rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_one]
        calc
          ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) * (m : ℝ) ^ (-(2 / p.toReal))
            = (c₀ * p.toReal / 2) * ((m : ℝ) ^ (1 - 2 / p.toReal) / (n : ℝ)) := by
                rw [hm_split]
                ring
          _ ≤ D := mul_le_mul_of_nonneg_left h2 (by positivity)
      have he_ge :
          ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) ^ θ * (m : ℝ) ^ (-γ) ≤ e_n := by
        have hr := Real.rpow_le_rpow (by positivity) hD_ge hθ_pos.le
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm_pos.le, hθ_eq,
          show -(2 / p.toReal) * (p.toReal / 2 * γ) = -γ by field_simp [hp_pos.ne']] at hr
        rwa [← hθ_eq] at hr
      rcases eq_or_ne q ⊤ with rfl | hq_top
      · have hθ_half : θ = (1 : ℝ) / 2 := by simp [θ]
        have hγ_top : γ = 1 / p.toReal := by simp [γ, ENNReal.toReal_inv, one_div]
        let K_top : ℝ := (Real.exp 1) ^ 2 / (8 * c₀ * p.toReal ^ 2)
        have hKtop_pos : 0 < K_top := by positivity
        have hm_Ktop : (2 * K_top / (1 - α)) ^ (2 / (1 - α)) ≤ (m : ℝ) := by
          dsimp only [B_prec] at hm_Bprec
          rw [ite_eq_left rfl] at hm_Bprec
          exact hm_Bprec
        have hK_rpow : 2 * K_top / (1 - α) ≤ (m : ℝ) ^ ((1 - α) / 2) := by
          have hr := Real.rpow_le_rpow (by positivity) hm_Ktop (by positivity : 0 ≤ (1 - α) / 2)
          rwa [← Real.rpow_mul (by positivity),
            show (2 / (1 - α)) * ((1 - α) / 2) = 1 by field_simp [h1α_pos.ne'],
            Real.rpow_one] at hr
        have hlog_le_mn : K_top * Real.log (m : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
          have hlog_r := log_le_rpow_div_pos hm_pos (by positivity : 0 < (1 - α) / 2)
          calc
            K_top * Real.log (m : ℝ)
              ≤ K_top * ((m : ℝ) ^ ((1 - α) / 2) / ((1 - α) / 2)) :=
                mul_le_mul_of_nonneg_left hlog_r hKtop_pos.le
            _ = (2 * K_top / (1 - α)) * (m : ℝ) ^ ((1 - α) / 2) := by
                field_simp [h1α_pos.ne']
            _ ≤ (m : ℝ) ^ ((1 - α) / 2) * (m : ℝ) ^ ((1 - α) / 2) :=
                mul_le_mul_of_nonneg_right hK_rpow (by positivity)
            _ = (m : ℝ) ^ (1 - α) := by
                rw [← Real.rpow_add hm_pos]
                congr 1
                ring
            _ ≤ (m : ℝ) / (n : ℝ) := hmn_ge_rpow
        have hsq_le :
            ((Real.exp 1 / (4 * Real.sqrt p.toReal)) * Real.sqrt (Real.log (m : ℝ))) ^ 2 ≤
              (c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos (by linarith)).le
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hlog_nn]
          have hid :
              (Real.exp 1) ^ 2 / (4 ^ 2 * p.toReal) * Real.log (m : ℝ) =
                (c₀ * p.toReal / 2) * (K_top * Real.log (m : ℝ)) := by
            simp only [K_top]
            field_simp [hc₀_pos.ne', hp_pos.ne']
            ring
          rw [hid]
          exact mul_le_mul_of_nonneg_left hlog_le_mn (by positivity)
        have hsqrt_le :
            (Real.exp 1 / (4 * Real.sqrt p.toReal)) * Real.sqrt (Real.log (m : ℝ)) ≤
              ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) ^ θ := by
          rw [hθ_half, ← Real.sqrt_eq_rpow]
          have hlog_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos (by linarith)).le
          exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
        rw [epsPrecisionMin_top]
        refine ( ?_ : _ ≤ ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) ^ θ * (m : ℝ) ^ (-γ)).trans
          he_ge
        rw [hγ_top]
        calc
          (Real.exp 1 / (4 * Real.sqrt p.toReal)) * (m : ℝ) ^ (-(1 / p.toReal)) *
              Real.sqrt (Real.log (m : ℝ))
            = ((Real.exp 1 / (4 * Real.sqrt p.toReal)) * Real.sqrt (Real.log (m : ℝ))) *
                (m : ℝ) ^ (-(1 / p.toReal)) := by ring
          _ ≤ ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) ^ θ * (m : ℝ) ^ (-(1 / p.toReal)) :=
              mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      · have hq_pos : 0 < q.toReal :=
          ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
        let K_fin : ℝ := (1 / 4) * Real.sqrt (q.toReal / p.toReal)
        have hKfin_pos : 0 < K_fin := by positivity
        have hm_Kfin :
            ((2 / (c₀ * p.toReal)) * K_fin ^ ((2 / p.toReal) / γ)) ^ (1 / (1 - α)) ≤ (m : ℝ) := by
          dsimp only [B_prec] at hm_Bprec
          rw [ite_eq_right_iff.mpr fun h ↦ (hq_top h).elim] at hm_Bprec
          exact hm_Bprec
        have hmn_Kfin :
            (2 / (c₀ * p.toReal)) * K_fin ^ ((2 / p.toReal) / γ) ≤ (m : ℝ) / (n : ℝ) := by
          have hr := Real.rpow_le_rpow (by positivity) hm_Kfin h1α_pos.le
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α_pos.ne',
            Real.rpow_one] at hr
          exact hr.trans hmn_ge_rpow
        have hKfin_le : K_fin ≤ ((c₀ * p.toReal / 2) * ((m : ℝ) / (n : ℝ))) ^ θ := by
          have hmul := mul_le_mul_of_nonneg_left hmn_Kfin (by positivity : 0 ≤ c₀ * p.toReal / 2)
          rw [show (c₀ * p.toReal / 2) * ((2 / (c₀ * p.toReal)) * K_fin ^ ((2 / p.toReal) / γ)) =
            K_fin ^ ((2 / p.toReal) / γ) by field_simp [hc₀_pos.ne', hp_pos.ne']] at hmul
          have hr := Real.rpow_le_rpow (by positivity) hmul hθ_pos.le
          rwa [← Real.rpow_mul hKfin_pos.le, hθ_eq,
            show ((2 / p.toReal) / γ) * ((p.toReal / 2) * γ) = 1 by
              field_simp [hp_pos.ne', hγ_pos.ne'],
            Real.rpow_one, ← hθ_eq] at hr
        rw [epsPrecisionMin_def, ite_eq_right_iff.mpr fun h ↦ (hq_top h).elim]
        exact (mul_le_mul_of_nonneg_right hKfin_le (by positivity)).trans he_ge
    have herr_en : e_n < nthMinimalError p q m n :=
      hbridge_nu hprec_en he_le_eps0 hn_le_nu_en
    have hlog_mn_asymp : (1 - α) * Real.log (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hmn_ge_rpow
      rwa [Real.log_rpow hm_pos] at h1
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    let V : ℝ := (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)
    have hV_pos : 0 < V := by
      simp only [V]
      positivity
    have hD_ge_V : ((c₀ * p.toReal / 2) * (1 - α)) * V ≤ D := by
      have h1 :
          (m : ℝ) ^ (1 - 2 / p.toReal) * ((1 - α) * Real.log (m : ℝ)) / (n : ℝ) ≤
            (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog_mn_asymp (by positivity)) hn_pos.le
      calc
        ((c₀ * p.toReal / 2) * (1 - α)) * V
          = (c₀ * p.toReal / 2) *
              ((m : ℝ) ^ (1 - 2 / p.toReal) * ((1 - α) * Real.log (m : ℝ)) / (n : ℝ)) := by
            simp only [V]
            ring
        _ ≤ D := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hen_ge_V : (((c₀ * p.toReal / 2) * (1 - α)) ^ θ) * V ^ θ ≤ e_n := by
      rw [← Real.mul_rpow (by positivity) hV_pos.le]
      exact Real.rpow_le_rpow (by positivity) hD_ge_V hθ_pos.le
    have hc_le : c ≤ ((c₀ * p.toReal / 2) * (1 - α)) ^ θ := min_le_right _ _
    have hmin_nn : 0 ≤ min 1 (V ^ θ) := le_min zero_le_one (by positivity)
    calc
      c * min 1 (V ^ θ)
        ≤ (((c₀ * p.toReal / 2) * (1 - α)) ^ θ) * V ^ θ :=
          mul_le_mul hc_le (min_le_right 1 (V ^ θ)) hmin_nn (by positivity)
      _ ≤ e_n := hen_ge_V
      _ ≤ nthMinimalError p q m n := herr_en.le

/-- Sharp two-sided asymptotic $\varepsilon$-complexity bounds for randomized non-adaptive
approximation of $\ell_p^m \hookrightarrow \ell_q^m$ in the regime $2 \le p < q \le \infty$ and
$m^{-\beta} \le \varepsilon \le \varepsilon_0$ ($0 < \beta < 1/p - 1/q$). -/
theorem epsComplexity_asymp {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < (p⁻¹).toReal - (q⁻¹).toReal) :
    ∃ (m₀ : ℕ) (ε₀ c C : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ {m : ℕ} {ε : ℝ}, m₀ < m → (m : ℝ) ^ (-β) ≤ ε → ε ≤ ε₀ →
        c * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
              (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ≤
          (epsComplexity p q m ε : ℝ) ∧
        (epsComplexity p q m ε : ℝ) ≤
          C * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
              (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) := by
  have hp_real : 2 ≤ p.toReal := p_toReal_ge_two hp hpq
  let γ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
  have hγ_pos : 0 < γ := gamma_pos hp hpq
  have hγ_le1 : γ ≤ 1 := by
    have hp_inv_le : (p⁻¹).toReal ≤ 1 / 2 := by
      rw [ENNReal.toReal_inv, ← one_div]
      exact one_div_le_one_div_of_le two_pos hp_real
    have hq_inv_nn : 0 ≤ (q⁻¹).toReal := ENNReal.toReal_nonneg
    dsimp only [γ]
    linarith
  let ε₀ : ℝ := complexityEpsZero p q
  have hε₀_pos : 0 < ε₀ := complexityEpsZero_pos hp hpq
  have hε₀_lt1 : ε₀ < 1 := complexityEpsZero_lt_one hp hpq
  obtain ⟨c₀, hc₀_pos, hnu_gt⟩ := epsComplexity_gt_nu hp hpq
  obtain ⟨M₁, hM₁⟩ := exists_epsPrecisionMin_le_rpow hp hpq hβ₁
  let m₀ : ℕ := max (max M₁ ⌈(4 : ℝ) ^ p.toReal⌉₊) ⌈(ε₀ / 2) ^ (-1 / β)⌉₊
  have h1β_pos : 0 < 1 - β / γ := sub_pos.mpr ((div_lt_one hγ_pos).mpr hβ₁)
  let c : ℝ := c₀ * (1 - β / γ)
  let C : ℝ := (11 : ℝ) ^ ((2 / p.toReal) / γ) + 2
  refine ⟨m₀, ε₀, c, C, hε₀_pos, hε₀_lt1, mul_pos hc₀_pos h1β_pos, by positivity, ?_⟩
  intro m ε hm hε_lo hε_hi
  have hm_M₁ : M₁ < m := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm
  have hm_4p : (4 : ℝ) ^ p.toReal ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm).le)
  have hm_beta : (ε₀ / 2) ^ (-1 / β) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right _ _).trans_lt hm).le)
  have hm1_nat : 1 ≤ m := Nat.zero_lt_of_lt hm
  have hm1_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1_nat
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm2 : 2 ≤ m := by
    have h2_le_inv : (2 : ℝ) ≤ (ε₀ / 2) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, inv_div, le_div_iff₀ hε₀_pos]
      linarith
    have hinv_le_mβ : (ε₀ / 2) ^ (-1 : ℝ) ≤ (m : ℝ) ^ β := by
      have hr := Real.rpow_le_rpow (by positivity) hm_beta hβ₀.le
      rwa [← Real.rpow_mul (by positivity),
        show (-1 / β) * β = -1 by field_simp [hβ₀.ne']] at hr
    have hmβ_le_m : (m : ℝ) ^ β ≤ (m : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hm1_real (hβ₁.le.trans hγ_le1)).trans_eq
        (Real.rpow_one _)
    exact_mod_cast ((h2_le_inv.trans hinv_le_mβ).trans hmβ_le_m)
  have hε_pos : 0 < ε := (Real.rpow_pos_of_pos hm_pos (-β)).trans_le hε_lo
  have hprec_le : epsPrecisionMin p q m ≤ ε := (hM₁ hm_M₁).trans hε_lo
  refine ⟨?_, ?_⟩
  · have hcomp_gt := hnu_gt hm_4p hprec_le hε_hi
    have hm_eps_ge : (m : ℝ) ^ (1 - β / γ) ≤ (m : ℝ) * ε ^ (1 / γ) := by
      have hr : ((m : ℝ) ^ (-β)) ^ (1 / γ) ≤ ε ^ (1 / γ) :=
        Real.rpow_le_rpow (by positivity) hε_lo (by positivity)
      rw [← Real.rpow_mul hm_pos.le, show -β * (1 / γ) = -(β / γ) by ring] at hr
      calc
        (m : ℝ) ^ (1 - β / γ)
          = (m : ℝ) * (m : ℝ) ^ (-(β / γ)) := by
              rw [sub_eq_add_neg, Real.rpow_add hm_pos, Real.rpow_one]
        _ ≤ (m : ℝ) * ε ^ (1 / γ) := mul_le_mul_of_nonneg_left hr hm_pos.le
    have hlog_ge : (1 - β / γ) * Real.log (m : ℝ) ≤ Real.log ((m : ℝ) * ε ^ (1 / γ)) := by
      simpa [Real.log_rpow hm_pos] using Real.log_le_log (by positivity) hm_eps_ge
    calc
      c * (ε ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ))
        = (c₀ * ε ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
            ((1 - β / γ) * Real.log (m : ℝ)) := by
          simp only [c]
          ring
      _ ≤ (c₀ * ε ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal)) *
            Real.log ((m : ℝ) * ε ^ (1 / γ)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ = c₀ * ε ^ (-((2 / p.toReal) / γ)) * (m : ℝ) ^ (1 - 2 / p.toReal) *
            Real.log ((m : ℝ) * ε ^ (1 / γ)) := by ring
      _ ≤ (epsComplexity p q m ε : ℝ) := hcomp_gt.le
  · have hup := epsComplexity_le_upper hp hpq hm2 hε_pos (hε_hi.trans hε₀_lt1.le)
    simpa [C, γ, mul_assoc] using hup

/-- Main two-sided asymptotic bounds for randomized non-adaptive approximation of
$\ell_p^m \hookrightarrow \ell_q^m$ ($2 \le p < q \le \infty$), combining both the $n$-th minimal
error rate for $1 \le n \le m^\alpha$ ($0 < \alpha < 1$) and the $\varepsilon$-complexity rate for
$m^{-\beta} \le \varepsilon \le \varepsilon_0$ ($0 < \beta < 1/p - 1/q$). -/
theorem main_nonadaptive_randomized_bounds {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    (∀ {α : ℝ}, 0 < α → α < 1 →
      ∃ (m₀ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧
        ∀ {m n : ℕ}, m₀ < m → 1 ≤ n → (n : ℝ) ≤ (m : ℝ) ^ α →
          c * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
                ((1 - (p / q).toReal) / 2)) ≤
            nthMinimalError p q m n ∧
          nthMinimalError p q m n ≤
            C * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
                ((1 - (p / q).toReal) / 2))) ∧
    (∀ {β : ℝ}, 0 < β → β < (p⁻¹).toReal - (q⁻¹).toReal →
      ∃ (m₀ : ℕ) (ε₀ c C : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < c ∧ 0 < C ∧
        ∀ {m : ℕ} {ε : ℝ}, m₀ < m → (m : ℝ) ^ (-β) ≤ ε → ε ≤ ε₀ →
          c * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
                (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ≤
            (epsComplexity p q m ε : ℝ) ∧
          (epsComplexity p q m ε : ℝ) ≤
            C * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
                (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ))) :=
  ⟨fun hα₀ hα₁ ↦ nthMinimalError_asymp hp hpq hα₀ hα₁,
    fun hβ₀ hβ₁ ↦ epsComplexity_asymp hp hpq hβ₀ hβ₁⟩

/-! ### 4. Concrete intended-domain joint non-vacuity witnesses -/

private lemma exists_joint_witness_of_params {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < (p⁻¹).toReal - (q⁻¹).toReal) :
    ∃ (m k n_avg n : ℕ) (ε c₁ C₁ c₂ C₂ ε₀ : ℝ),
      (4 : ℝ) ^ p.toReal ≤ (m : ℝ) ∧
      10 ≤ k ∧
      (k : ℝ) ≤ avgLBCutoff p q m ∧
      16 ≤ n_avg ∧
      (n_avg : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ)) ∧
      (∀ A : DetNonadaAlg p q m n_avg,
        ENNReal.ofReal ((1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))) <
          avgErrorENNReal (truncatedMixtureMeasure p m k) A) ∧
      (1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) < nthMinimalError p q m n_avg ∧
      1 ≤ n ∧ n < m ∧ (n : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) ∧
      0 < c₁ ∧ 0 < C₁ ∧
      0 < c₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) ∧
      c₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) ≤ nthMinimalError p q m n ∧
      nthMinimalError p q m n ≤
        C₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
          ((1 - (p / q).toReal) / 2)) ∧
      0 < ε₀ ∧ ε₀ < 1 ∧ (m : ℝ) ^ (-β) < ε ∧ ε < ε₀ ∧
      0 < c₂ ∧ 0 < C₂ ∧
      0 < c₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ∧
      c₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ≤ (epsComplexity p q m ε : ℝ) ∧
      (epsComplexity p q m ε : ℝ) ≤
        C₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
          (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) := by
  obtain ⟨m₁, c₁, C₁, hc₁, hC₁, herr_asymp⟩ :=
    nthMinimalError_asymp hp hpq (α := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  obtain ⟨m₂, ε₀, c₂, C₂, hε₀_pos, hε₀_lt1, hc₂, hC₂, hcomp_asymp⟩ :=
    epsComplexity_asymp hp hpq hβ₀ hβ₁
  let γ : ℝ := (p⁻¹).toReal - (q⁻¹).toReal
  have hγ_pos : 0 < γ := gamma_pos hp hpq
  let ε_avg : ℝ := complexityEpsZero p q
  have hε_avg_pos : 0 < ε_avg := complexityEpsZero_pos hp hpq
  obtain ⟨M₃, hM₃⟩ :=
    exists_epsPrecisionMin_le_rpow hp hpq (β := γ / 2) (by linarith : γ / 2 < γ)
  let B_avg : ℝ := ε_avg ^ (-2 / γ)
  let B_int : ℝ := (ε₀ / 2) ^ (-1 / β)
  let M_all : ℕ :=
    max (max m₁ m₂) (max (max M₃ ⌈(4 : ℝ) ^ p.toReal⌉₊) (max ⌈B_avg⌉₊ ⌈B_int⌉₊))
  let m : ℕ := M_all + 1
  have hm_lt : M_all < m := Nat.lt_succ_self M_all
  have hm₁ : m₁ < m := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hm_lt
  have hm₂ : m₂ < m := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hm_lt
  have hm₃ : M₃ < m :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt hm_lt
  have hm_4p : (4 : ℝ) ^ p.toReal ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans_lt hm_lt).le)
  have hm_Bavg : B_avg ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt hm_lt).le)
  have hm_Bint : B_int ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt
          hm_lt).le)
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := sixteen_le_of_four_rpow_le hp hpq hm_4p
  have hm_nat16 : 16 ≤ m := by exact_mod_cast hm_ge16
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hprec_avg : epsPrecisionMin p q m ≤ ε_avg := by
    have hr := rpow_le_rpow_of_nonpos (by positivity) hm_Bavg
      (neg_nonpos.mpr (by positivity : 0 ≤ γ / 2))
    rw [← Real.rpow_mul hε_avg_pos.le,
      show (-2 / γ) * -(γ / 2) = 1 by field_simp, Real.rpow_one] at hr
    exact (hM₃ hm₃).trans hr
  obtain ⟨_, hk_lo, hk_hi, hB_ge16, _, _⟩ :=
    avgLB_bridge_of_eps_bounds hp hpq hm_4p hprec_avg le_rfl
  let k : ℕ := ⌊(256 * ε_avg) ^ (-1 / γ)⌋₊
  have hn16_le :
      ((16 : ℕ) : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ)) := by
    change (16 : ℝ) ≤ _
    exact hB_ge16
  have hm_beta_lt : (m : ℝ) ^ (-β) < ε₀ := by
    have hr := rpow_le_rpow_of_nonpos (by positivity) hm_Bint (neg_nonpos.mpr hβ₀.le)
    rw [← Real.rpow_mul (by positivity),
      show (-1 / β) * -β = 1 by field_simp, Real.rpow_one] at hr
    linarith
  let ε : ℝ := ((m : ℝ) ^ (-β) + ε₀) / 2
  have hε_gt : (m : ℝ) ^ (-β) < ε := by simp only [ε]; linarith
  have hε_lt : ε < ε₀ := by simp only [ε]; linarith
  have hε_pos : 0 < ε := (Real.rpow_pos_of_pos hm_pos (-β)).trans hε_gt
  have h2_le_sqrt_m : ((2 : ℕ) : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      ((2 : ℕ) : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      _ = (4 : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  obtain ⟨herr_lo, herr_hi⟩ := herr_asymp hm₁ (n := 2) (by omega) h2_le_sqrt_m
  obtain ⟨hcomp_lo, hcomp_hi⟩ := hcomp_asymp hm₂ hε_gt.le hε_lt.le
  refine ⟨m, k, 16, 2, ε, c₁, C₁, c₂, C₂, ε₀,
    hm_4p, hk_lo, hk_hi, le_rfl, hn16_le,
    fun A ↦ avgErrorENNReal_truncatedMixtureMeasure_gt hp hpq hm_4p hk_lo hk_hi le_rfl hn16_le A,
    nthMinimalError_gt_of_avgLB hp hpq hm_4p hk_lo hk_hi le_rfl hn16_le,
    by omega, by omega, h2_le_sqrt_m, hc₁, hC₁, ?_, herr_lo, herr_hi,
    hε₀_pos, hε₀_lt1, hε_gt, hε_lt, hc₂, hC₂, ?_, hcomp_lo, hcomp_hi⟩
  · exact mul_pos hc₁ (lt_min zero_lt_one (by positivity))
  · positivity

/-- Concrete intended-domain non-vacuity witness in the finite-target noisy-vector regime
$(p, q) = (3, 6)$, simultaneously inhabiting the average-case lower-bound hypotheses and strict
conclusion as well as the main asymptotic error ($\alpha = 1/2$) and $\varepsilon$-complexity
($\beta = 1/12 < 1/3 - 1/6$) bounds. -/
theorem exists_intendedDomain_witness_finite_q :
    let p : ℝ≥0∞ := 3
    let q : ℝ≥0∞ := 6
    ∃ (m k n_avg n : ℕ) (ε c₁ C₁ c₂ C₂ ε₀ : ℝ),
      2 ≤ p ∧ p < q ∧
      (4 : ℝ) ^ p.toReal ≤ (m : ℝ) ∧
      10 ≤ k ∧
      (k : ℝ) ≤ avgLBCutoff p q m ∧
      16 ≤ n_avg ∧
      (n_avg : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ)) ∧
      (∀ A : DetNonadaAlg p q m n_avg,
        ENNReal.ofReal ((1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))) <
          avgErrorENNReal (truncatedMixtureMeasure p m k) A) ∧
      (1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) < nthMinimalError p q m n_avg ∧
      1 ≤ n ∧ n < m ∧ (n : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) ∧
      0 < c₁ ∧ 0 < C₁ ∧
      0 < c₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) ∧
      c₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) ≤ nthMinimalError p q m n ∧
      nthMinimalError p q m n ≤
        C₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
          ((1 - (p / q).toReal) / 2)) ∧
      0 < ε₀ ∧ ε₀ < 1 ∧ (m : ℝ) ^ (-(1 / 12 : ℝ)) < ε ∧ ε < ε₀ ∧
      0 < c₂ ∧ 0 < C₂ ∧
      0 < c₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ∧
      c₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ≤ (epsComplexity p q m ε : ℝ) ∧
      (epsComplexity p q m ε : ℝ) ≤
        C₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
          (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) := by
  intro p q
  have hp : 2 ≤ p := by norm_num [p]
  have hpq : p < q := by norm_num [p, q]
  have hβ₁ : (1 / 12 : ℝ) < (p⁻¹).toReal - (q⁻¹).toReal := by
    simp only [p, q, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨m, k, n_avg, n, ε, c₁, C₁, c₂, C₂, ε₀, h⟩ :=
    exists_joint_witness_of_params hp hpq (β := 1 / 12) (by norm_num) hβ₁
  exact ⟨m, k, n_avg, n, ε, c₁, C₁, c₂, C₂, ε₀, hp, hpq, h⟩

/-- Concrete intended-domain non-vacuity witness in the uniform-norm target noisy-vector regime
$(p, q) = (3, \infty)$, simultaneously inhabiting the average-case lower-bound hypotheses and
strict conclusion as well as the main asymptotic error ($\alpha = 1/2$) and
$\varepsilon$-complexity ($\beta = 1/6 < 1/3$) bounds. -/
theorem exists_intendedDomain_witness_top_q :
    let p : ℝ≥0∞ := 3
    let q : ℝ≥0∞ := ⊤
    ∃ (m k n_avg n : ℕ) (ε c₁ C₁ c₂ C₂ ε₀ : ℝ),
      2 ≤ p ∧ p < q ∧
      (4 : ℝ) ^ p.toReal ≤ (m : ℝ) ∧
      10 ≤ k ∧
      (k : ℝ) ≤ avgLBCutoff p q m ∧
      16 ≤ n_avg ∧
      (n_avg : ℝ) ≤ (1 / (54 * p.toReal)) * (k : ℝ) ^ (2 / p.toReal) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log ((m : ℝ) / (k : ℝ)) ∧
      (∀ A : DetNonadaAlg p q m n_avg,
        ENNReal.ofReal ((1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal))) <
          avgErrorENNReal (truncatedMixtureMeasure p m k) A) ∧
      (1 / 256) * (k : ℝ) ^ (-((p⁻¹).toReal - (q⁻¹).toReal)) < nthMinimalError p q m n_avg ∧
      1 ≤ n ∧ n < m ∧ (n : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) ∧
      0 < c₁ ∧ 0 < C₁ ∧
      0 < c₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) ∧
      c₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) ≤ nthMinimalError p q m n ∧
      nthMinimalError p q m n ≤
        C₁ * min 1 (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
          ((1 - (p / q).toReal) / 2)) ∧
      0 < ε₀ ∧ ε₀ < 1 ∧ (m : ℝ) ^ (-(1 / 6 : ℝ)) < ε ∧ ε < ε₀ ∧
      0 < c₂ ∧ 0 < C₂ ∧
      0 < c₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ∧
      c₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) ≤ (epsComplexity p q m ε : ℝ) ∧
      (epsComplexity p q m ε : ℝ) ≤
        C₂ * (ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
          (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) := by
  intro p q
  have hp : 2 ≤ p := by norm_num [p]
  have hpq : p < q := by simp [p, q]
  have hβ₁ : (1 / 6 : ℝ) < (p⁻¹).toReal - (q⁻¹).toReal := by
    simp only [p, q, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  obtain ⟨m, k, n_avg, n, ε, c₁, C₁, c₂, C₂, ε₀, h⟩ :=
    exists_joint_witness_of_params hp hpq (β := 1 / 6) (by norm_num) hβ₁
  exact ⟨m, k, n_avg, n, ε, c₁, C₁, c₂, C₂, ε₀, hp, hpq, h⟩

end Papers.arxiv_2608_00148
