module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "A note on the parameter
   $\ell$ in Buchbinder--Feldman's deterministic submodular matroid algorithm",
   arXiv:2604.27362, https://arxiv.org/abs/2604.27362. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27362.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Pólya--Szegő Bound and Query-Complexity Contraction (`arXiv:2604.27362`, §§1, 3, 5, 6)

This module formalizes Section 3, the loose Buchbinder--Feldman bound
(`\eqref{eq:bf-loose}`), the query-complexity contraction inequality (`main.tex:496-500`),
and the companion Padé / weak-logarithm inequalities listed in Section 6 (`main.tex:564-593`)
of Shisheng Li's note (`arXiv:2604.27362`).

## Main results

- `Papers.arxiv_2604_27362.log_weak`, `Papers.arxiv_2604_27362.log_pade`:
  elementary logarithm bounds (`main.tex:271, 564-575`).
- `Papers.arxiv_2604_27362.hermite_hadamard_concave_integral`,
  `Papers.arxiv_2604_27362.one_sub_mul_log_eq_integral`,
  `Papers.arxiv_2604_27362.integral_div_add_le_midpoint`:
  the integral representation and upper Hermite--Hadamard inequality (`\eqref{eq:HH}`).
- `Papers.arxiv_2604_27362.polya_szego_bound` / `bf24_lemma1pp_inv` / `bf24_lemma1pp`:
  Lemma 1 (`\label{lem:poly-szego}`, `\eqref{eq:sharp-ps}`):
  $(1 + 1/\ell)^{-\ell} \le e^{-1}(1 + 1/(2\ell))$ for every integer $\ell \ge 1$.
- `Papers.arxiv_2604_27362.exp_one_lt_one_add_inv_rpow_add_half`:
  the classical Pólya--Szegő / Khattri inequality $e < (1 + 1/n)^{n + 1/2}$ (`main.tex:234`).
- `Papers.arxiv_2604_27362.bf_loose_bound`, `Papers.arxiv_2604_27362.phi_ellBF_le`:
  Buchbinder--Feldman's loose bound `\eqref{eq:bf-loose}` and sufficiency of $\ell_{\mathrm{BF}}$.
- `Papers.arxiv_2604_27362.phi_ellPS_le`:
  analytic core of Proposition 2:
  $(1 + 1/\ell_{\mathrm{PS}})^{-\ell_{\mathrm{PS}}} \le e^{-1} + \varepsilon$.
- `Papers.arxiv_2604_27362.query_contraction_ps`:
  the query-complexity contraction $2^{\ell_{\mathrm{BF}}} / 2^{\ell_{\mathrm{PS}}} \ge
  2^{(1 - 1/(2e))/\varepsilon}$ (`main.tex:496-500`).
-/

public section

namespace Papers.arxiv_2604_27362

open MeasureTheory Set

/-! ## Elementary logarithm bounds (§3 & §6) -/

/-- Elementary lower bound $\frac{s}{1+s} \le \log(1+s)$ for $s \ge 0$ (`\eqref{eq:pade}`,
`main.tex:271, 564`). -/
theorem log_weak {s : ℝ} (hs : 0 ≤ s) :
    s / (1 + s) ≤ Real.log (1 + s) := by
  have hpos : 0 < 1 + s := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : s / (1 + s) = 1 - (1 + s)⁻¹ := by
    field_simp
    ring
  rwa [heq]

/-- Padé-form lower bound $\frac{2x}{2+x} \le \log(1+x)$ for $x \ge 0$ (`main.tex:569`). -/
theorem log_pade {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  simpa [add_comm] using Real.le_log_one_add_of_nonneg hx

/-! ## Hermite--Hadamard integral proof of Lemma 1 -/

/-- Upper half of the Hermite--Hadamard inequality on `[a, b]`: for a continuous concave function
`g` on `[a, b]` with `a < b`, $\frac{1}{b - a} \int_a^b g(u)\,du \le g((a+b)/2)$
(`main.tex:263-264`). -/
theorem hermite_hadamard_concave_integral {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc a b) g) (hgc : ContinuousOn g (Icc a b)) :
    (b - a)⁻¹ * ∫ u in a..b, g u ≤ g ((a + b) / 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hvol_ne0 : volume (Icc a b) ≠ 0 := by
    rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hba)
  have hvol_top : volume (Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hvol_real : volume.real (Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (le_of_lt hba)]
  have hfi : IntegrableOn id (Icc a b) volume :=
    continuousOn_id.integrableOn_Icc
  have hgi : IntegrableOn (g ∘ id) (Icc a b) volume :=
    hgc.integrableOn_Icc
  have hfs : ∀ᵐ u ∂volume.restrict (Icc a b), id u ∈ Icc a b :=
    ae_restrict_mem measurableSet_Icc
  have havg := hg.le_map_set_average hgc isClosed_Icc hvol_ne0 hvol_top hfs hfi hgi
  have hlhs : ⨍ u in Icc a b, g u ∂volume = (b - a)⁻¹ * ∫ u in a..b, g u := by
    rw [setAverage_eq, hvol_real, smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hab)]
  have hrhs : ⨍ u in Icc a b, u ∂volume = (a + b) / 2 := by
    rw [setAverage_eq, hvol_real, smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hab), integral_id]
    have hne : b - a ≠ 0 := ne_of_gt hba
    field_simp
    ring
  change (⨍ u in Icc a b, g u ∂volume) ≤ g (⨍ u in Icc a b, u ∂volume) at havg
  rwa [hlhs, hrhs] at havg

/-- Integral identity $1 - x \log(1 + 1/x) = \int_0^1 \frac{u}{x + u}\,du$ for $x > 0$
(`main.tex:254-260`). -/
theorem one_sub_mul_log_eq_integral {x : ℝ} (hx : 0 < x) :
    1 - x * Real.log (1 + 1 / x) = ∫ u in (0 : ℝ)..1, u / (x + u) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ t - x * Real.log (x + t)) (u / (x + u)) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hxu : x + u ≠ 0 := by linarith [hu.1]
    have h1 : HasDerivAt (fun t ↦ x + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add x
    have h2 : HasDerivAt (fun t ↦ Real.log (x + t)) (1 / (x + u)) u := by
      simpa using h1.log hxu
    have h3 : HasDerivAt (fun t ↦ t - x * Real.log (x + t)) (1 - x * (1 / (x + u))) u :=
      (hasDerivAt_id u).sub (h2.const_mul x)
    have hval : 1 - x * (1 / (x + u)) = u / (x + u) := by
      field_simp
      ring
    rwa [hval] at h3
  have hcont : ContinuousOn (fun u ↦ u / (x + u)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_
    intro u hu
    linarith [hu.1]
  have hint : IntervalIntegrable (fun u ↦ u / (x + u)) volume 0 1 :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hx1 : 0 < x + 1 := by linarith
  have hlog : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    have hdiv : 1 + 1 / x = (x + 1) / x := by
      field_simp
    rw [hdiv, Real.log_div (ne_of_gt hx1) (ne_of_gt hx)]
  rw [hlog, add_zero]
  ring

/-- The integrand $g(u) = u / (x + u)$ is concave on `[0, 1]` for every $x > 0$
(`main.tex:261-262`). -/
theorem concaveOn_div_add {x : ℝ} (hx : 0 < x) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u ↦ u / (x + u)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro u hu v hv a b ha hb hab
  have hxu : 0 < x + u := by linarith [hu.1]
  have hxv : 0 < x + v := by linarith [hv.1]
  have hmid : 0 < x + (a * u + b * v) := by
    have : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1)
    linarith
  have hdiff :
      (a * u + b * v) / (x + (a * u + b * v)) - (a * (u / (x + u)) + b * (v / (x + v))) =
        x * a * b * (u - v) ^ 2 / ((x + u) * (x + v) * (x + (a * u + b * v))) := by
    have hxu' : x + u ≠ 0 := ne_of_gt hxu
    have hxv' : x + v ≠ 0 := ne_of_gt hxv
    have hmid' : x + (a * u + b * v) ≠ 0 := ne_of_gt hmid
    field_simp
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hnonneg : 0 ≤ x * a * b * (u - v) ^ 2 / ((x + u) * (x + v) * (x + (a * u + b * v))) := by
    positivity
  simpa [smul_eq_mul] using sub_nonneg.mp (hdiff ▸ hnonneg)

/-- Upper Hermite--Hadamard bound $\int_0^1 \frac{u}{x + u}\,du \le \frac{1}{2x + 1}$ for $x > 0$
(`\eqref{eq:HH}`, `main.tex:265-269`). -/
theorem integral_div_add_le_midpoint {x : ℝ} (hx : 0 < x) :
    ∫ u in (0 : ℝ)..1, u / (x + u) ≤ 1 / (2 * x + 1) := by
  have hcont : ContinuousOn (fun u ↦ u / (x + u)) (Icc (0 : ℝ) 1) := by
    refine continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_
    intro u hu
    linarith [hu.1]
  have hhh := hermite_hadamard_concave_integral (by norm_num : (0 : ℝ) < 1)
    (concaveOn_div_add hx) hcont
  have hval : ((0 : ℝ) + 1) / 2 / (x + ((0 : ℝ) + 1) / 2) = 1 / (2 * x + 1) := by
    have hne : 2 * x + 1 ≠ 0 := by linarith
    have hne' : x + ((0 : ℝ) + 1) / 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [sub_zero, inv_one, one_mul, hval] at hhh
  exact hhh

/-- Logarithmic form of Lemma 1 (`\eqref{eq:log-form}`, `main.tex:250-253`):
$1 - x \log(1 + 1/x) \le \log(1 + 1/(2x))$ for every $x > 0$. -/
theorem one_sub_mul_log_le_log_one_add_inv_two_mul {x : ℝ} (hx : 0 < x) :
    1 - x * Real.log (1 + 1 / x) ≤ Real.log (1 + 1 / (2 * x)) := by
  rw [one_sub_mul_log_eq_integral hx]
  have h1 : ∫ u in (0 : ℝ)..1, u / (x + u) ≤ 1 / (2 * x + 1) :=
    integral_div_add_le_midpoint hx
  have hs : 0 ≤ 1 / (2 * x) := by positivity
  have h2 := log_weak hs
  have heq : 1 / (2 * x) / (1 + 1 / (2 * x)) = 1 / (2 * x + 1) := by
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h2x1 : 2 * x + 1 ≠ 0 := by linarith
    field_simp
  linarith [heq ▸ h2]

/-- Real-valued Pólya--Szegő bound: for every real $x > 0$,
$(1 + 1/x)^{-x} \le \frac{1}{e}(1 + \frac{1}{2x})$. -/
theorem polya_szego_bound_real {x : ℝ} (hx : 0 < x) :
    phi x ≤ (Real.exp 1)⁻¹ * (1 + 1 / (2 * x)) := by
  have hlog := one_sub_mul_log_le_log_one_add_inv_two_mul hx
  have hpos : 0 < 1 + 1 / (2 * x) := by positivity
  have hexp : Real.exp (1 - x * Real.log (1 + 1 / x)) ≤ 1 + 1 / (2 * x) := by
    calc
      Real.exp (1 - x * Real.log (1 + 1 / x)) ≤ Real.exp (Real.log (1 + 1 / (2 * x))) :=
        Real.exp_le_exp.mpr hlog
      _ = 1 + 1 / (2 * x) := Real.exp_log hpos
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, ← phi_eq_exp_neg_mul_log hx] at hexp
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc
    phi x = (Real.exp 1)⁻¹ * (Real.exp 1 * phi x) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt he), one_mul]
    _ ≤ (Real.exp 1)⁻¹ * (1 + 1 / (2 * x)) :=
      mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (le_of_lt he))

/-- **Lemma 1** (`\label{lem:poly-szego}`, `\eqref{eq:sharp-ps}`, `main.tex:223-230`):
For every integer $\ell \ge 1$,
$(1 + 1/\ell)^{-\ell} \le \frac{1}{e}(1 + \frac{1}{2\ell})$. -/
theorem polya_szego_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    phi ℓ ≤ (Real.exp 1)⁻¹ * (1 + 1 / (2 * (ℓ : ℝ))) :=
  polya_szego_bound_real (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ)

/-- Reciprocal `zpow` form of Lemma 1 (`bf24_lemma1pp_inv`, `main.tex:228, 591`). -/
theorem bf24_lemma1pp_inv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (1 + 1 / (ℓ : ℝ)) ^ (-(ℓ : ℤ)) ≤ (Real.exp 1)⁻¹ * (1 + 1 / (2 * (ℓ : ℝ))) := by
  rw [← phi_nat_eq_zpow]
  exact polya_szego_bound hℓ

/-- Multiplicative form of Lemma 1 (`bf24_lemma1pp`, `main.tex:583-585`):
for every integer $\ell \ge 1$, $e \le (1 + 1/\ell)^\ell \cdot (1 + 1/(2\ell))$. -/
theorem bf24_lemma1pp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.exp 1 ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ * (1 + 1 / (2 * (ℓ : ℝ))) := by
  have h := polya_szego_bound hℓ
  rw [phi_nat_eq_inv_pow] at h
  have hpow : 0 < (1 + 1 / (ℓ : ℝ)) ^ ℓ := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (mul_pos he hpow))
  have hlhs : Real.exp 1 * (1 + 1 / (ℓ : ℝ)) ^ ℓ * ((1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹ = Real.exp 1 := by
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow), mul_one]
  have hrhs :
      Real.exp 1 * (1 + 1 / (ℓ : ℝ)) ^ ℓ * ((Real.exp 1)⁻¹ * (1 + 1 / (2 * (ℓ : ℝ)))) =
        (1 + 1 / (ℓ : ℝ)) ^ ℓ * (1 + 1 / (2 * (ℓ : ℝ))) := by
    field_simp
  linarith

/-- Auxiliary $2\times$ refinement listed in Section 6 (`bf24_lemma1`, `main.tex:579-582`):
for every integer $\ell \ge 1$, $e \le (1 + 1/\ell)^\ell \cdot (1 + 1/\ell)$. -/
theorem bf24_lemma1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.exp 1 ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ * (1 + 1 / (ℓ : ℝ)) := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ
  have h1 := bf24_lemma1pp hℓ
  have h2 : 1 + 1 / (2 * (ℓ : ℝ)) ≤ 1 + 1 / (ℓ : ℝ) := by
    have : 1 / (2 * (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hℓpos]
      linarith
    linarith
  calc
    Real.exp 1 ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ * (1 + 1 / (2 * (ℓ : ℝ))) := h1
    _ ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ * (1 + 1 / (ℓ : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Classical Pólya--Szegő / Khattri inequality (`main.tex:129, 234`):
for every integer $n \ge 1$, $e < (1 + 1/n)^{n + 1/2}$. -/
theorem exp_one_lt_one_add_inv_rpow_add_half {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 < (1 + 1 / (n : ℝ)) ^ ((n : ℝ) + 1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  have hx : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hpade := Real.lt_log_one_add_of_pos hx
  have halg : 2 * (1 / (n : ℝ)) / (1 / (n : ℝ) + 2) = ((n : ℝ) + 1 / 2)⁻¹ := by
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
    have hn12 : (n : ℝ) + 1 / 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [halg] at hpade
  have hmul : 1 < ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ)) := by
    have hpos' : 0 < (n : ℝ) + 1 / 2 := by linarith
    calc
      1 = ((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 / 2)⁻¹ := (mul_inv_cancel₀ (ne_of_gt hpos')).symm
      _ < ((n : ℝ) + 1 / 2) * Real.log (1 + 1 / (n : ℝ)) :=
        mul_lt_mul_of_pos_left hpade hpos'
  have hbase : 0 < 1 + 1 / (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hbase, mul_comm]
  exact Real.exp_lt_exp.mpr hmul

/-! ## Buchbinder--Feldman's loose bound, analytic Proposition 2, and query contraction -/

/-- Buchbinder--Feldman's loose bound (`\eqref{eq:bf-loose}`, `main.tex:99-104`):
for every integer $\ell \ge 2$,
$(1 + 1/\ell)^{-\ell} \le \frac{1}{e(1 - 1/\ell)} \le \frac{1}{e}(1 + 2/\ell)$. -/
theorem bf_loose_bound {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    phi ℓ ≤ (Real.exp 1 * (1 - 1 / (ℓ : ℝ)))⁻¹ ∧
      (Real.exp 1 * (1 - 1 / (ℓ : ℝ)))⁻¹ ≤ (Real.exp 1)⁻¹ * (1 + 2 / (ℓ : ℝ)) := by
  have hℓ1 : 1 ≤ ℓ := le_trans (by decide) hℓ
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hsub_pos : 0 < 1 - 1 / (ℓ : ℝ) := by
    have : 1 / (ℓ : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hℓpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have hps := polya_szego_bound hℓ1
    have hcmp : 1 + 1 / (2 * (ℓ : ℝ)) ≤ (1 - 1 / (ℓ : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hsub_pos]
      have hprod :
          (1 + 1 / (2 * (ℓ : ℝ))) * (1 - 1 / (ℓ : ℝ)) =
            1 - 1 / (2 * (ℓ : ℝ)) - 1 / (2 * (ℓ : ℝ) ^ 2) := by
        field_simp
        ring
      have h1 : 0 < 1 / (2 * (ℓ : ℝ)) := by positivity
      have h2 : 0 < 1 / (2 * (ℓ : ℝ) ^ 2) := by positivity
      linarith
    calc
      phi ℓ ≤ (Real.exp 1)⁻¹ * (1 + 1 / (2 * (ℓ : ℝ))) := hps
      _ ≤ (Real.exp 1)⁻¹ * (1 - 1 / (ℓ : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr (le_of_lt he))
      _ = (Real.exp 1 * (1 - 1 / (ℓ : ℝ)))⁻¹ := by rw [mul_inv]
  · rw [mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt he))
    rw [inv_le_iff_one_le_mul₀ hsub_pos]
    have hprod : (1 - 1 / (ℓ : ℝ)) * (1 + 2 / (ℓ : ℝ)) = 1 + ((ℓ : ℝ) - 2) / (ℓ : ℝ) ^ 2 := by
      field_simp
      ring
    have hrem : 0 ≤ ((ℓ : ℝ) - 2) / (ℓ : ℝ) ^ 2 := by
      exact div_nonneg (by linarith) (by positivity)
    linarith

/-- Sufficiency of Buchbinder--Feldman's choice $\ell_{\mathrm{BF}} =
1 + \lceil 1/\varepsilon \rceil$ (`main.tex:105-110`): for every $\varepsilon > 0$,
$(1 + 1/\ell_{\mathrm{BF}})^{-\ell_{\mathrm{BF}}} \le e^{-1} + \varepsilon$. -/
theorem phi_ellBF_le {ε : ℝ} (hε : 0 < ε) :
    phi (ellBF ε) ≤ (Real.exp 1)⁻¹ + ε := by
  have h2 := two_le_ellBF hε
  have hloose := bf_loose_bound h2
  have hle : phi (ellBF ε) ≤ (Real.exp 1)⁻¹ * (1 + 2 / (ellBF ε : ℝ)) :=
    le_trans hloose.1 hloose.2
  have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hℓpos : (0 : ℝ) < (ellBF ε : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) h2
  have hℓge : 1 + 1 / ε ≤ (ellBF ε : ℝ) := one_add_inv_le_ellBF ε
  have hterm : (Real.exp 1)⁻¹ * (2 / (ellBF ε : ℝ)) ≤ ε := by
    have h1 : 2 < Real.exp 1 * ε * (ellBF ε : ℝ) := by
      have hε_ell : 1 < ε * (ellBF ε : ℝ) := by
        have : ε * (1 + 1 / ε) ≤ ε * (ellBF ε : ℝ) :=
          mul_le_mul_of_nonneg_left hℓge (le_of_lt hε)
        have heq : ε * (1 + 1 / ε) = ε + 1 := by
          field_simp
        linarith
      nlinarith
    have h2' : (Real.exp 1)⁻¹ * (2 / (ellBF ε : ℝ)) = 2 / (Real.exp 1 * (ellBF ε : ℝ)) := by
      field_simp
    rw [h2', div_le_iff₀ (mul_pos he hℓpos)]
    linarith
  linarith [mul_add (Real.exp 1)⁻¹ 1 (2 / (ellBF ε : ℝ))]

/-- Analytic core of **Proposition 2** (`\label{prop:ps}`, `main.tex:303-310`):
for every $\varepsilon > 0$, $\ell_{\mathrm{PS}} = \lceil 1/(2e\varepsilon) \rceil$ satisfies
$(1 + 1/\ell_{\mathrm{PS}})^{-\ell_{\mathrm{PS}}} \le e^{-1} + \varepsilon$. -/
theorem phi_ellPS_le {ε : ℝ} (hε : 0 < ε) :
    phi (ellPS ε) ≤ (Real.exp 1)⁻¹ + ε := by
  have h1 := polya_szego_bound (one_le_ellPS hε)
  have h2 := inv_two_exp_ellPS_le hε
  have hrew : (Real.exp 1)⁻¹ * (1 + 1 / (2 * (ellPS ε : ℝ))) =
      (Real.exp 1)⁻¹ + 1 / (2 * Real.exp 1 * (ellPS ε : ℝ)) := by
    have he : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have hℓ : (ellPS ε : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (one_le_ellPS hε))
    field_simp
  linarith

/-- Section 5 query-complexity contraction (`main.tex:496-500`):
for every $\varepsilon > 0$,
$\frac{2^{\ell_{\mathrm{BF}}}}{2^{\ell_{\mathrm{PS}}}} \ge 2^{(1 - 1/(2e))/\varepsilon}$
and $0.816 < 1 - 1/(2e) < 0.8161$. -/
theorem query_contraction_ps {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ ((1 - 1 / (2 * Real.exp 1)) / ε) ≤
      (2 : ℝ) ^ (ellBF ε) / (2 : ℝ) ^ (ellPS ε) ∧
    (0.816 : ℝ) < 1 - 1 / (2 * Real.exp 1) ∧
    1 - 1 / (2 * Real.exp 1) < (0.8161 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hbf : 1 + 1 / ε ≤ (ellBF ε : ℝ) := one_add_inv_le_ellBF ε
    have hps : (ellPS ε : ℝ) < 1 / (2 * Real.exp 1 * ε) + 1 :=
      ellPS_lt_inv_two_exp_mul_add_one hε
    have hdiff : (1 - 1 / (2 * Real.exp 1)) / ε ≤ (ellBF ε : ℝ) - (ellPS ε : ℝ) := by
      have heq : (1 - 1 / (2 * Real.exp 1)) / ε = 1 / ε - 1 / (2 * Real.exp 1 * ε) := by
        have hε0 : ε ≠ 0 := ne_of_gt hε
        have he0 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
        field_simp
      linarith
    have hdiv :
        (2 : ℝ) ^ (ellBF ε) / (2 : ℝ) ^ (ellPS ε) =
          (2 : ℝ) ^ ((ellBF ε : ℝ) - (ellPS ε : ℝ)) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast]
    rw [hdiv]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiff
  · have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_pos : (0 : ℝ) < 2 * Real.exp 1 := by positivity
    have hinv : 1 / (2 * Real.exp 1) < 0.184 := by
      rw [div_lt_iff₀ he_pos]
      linarith
    linarith
  · have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have he_pos : (0 : ℝ) < 2 * Real.exp 1 := by positivity
    have hinv : (0.1839 : ℝ) < 1 / (2 * Real.exp 1) := by
      rw [lt_div_iff₀ he_pos]
      linarith
    linarith

end Papers.arxiv_2604_27362
