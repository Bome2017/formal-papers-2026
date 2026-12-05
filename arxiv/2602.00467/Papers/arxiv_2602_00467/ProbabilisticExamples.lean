module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, "Logarithms and
   Stirling numbers associated with delta series", arXiv:2602.00467,
   https://arxiv.org/abs/2602.00467. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00467.DeltaSeries
public import Mathlib.Probability.Moments.Basic
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Probability.Moments.Cumulant

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Papers.arxiv_2602_00467.ClassicalAndCentralExamples
import Papers.arxiv_2602_00467.InversionAndBell
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Probabilistic Degenerate Stirling Numbers, Logarithms, and Uniform Law Expansion

Formalization of Section 3, Example (a) of Dae San Kim and Taekyun Kim, *Logarithms and Stirling
numbers associated with delta series* (`arXiv:2602.00467v1`, `LogStirlingNUmDelta.tex`,
lines 428–467):

- `mgfSeries` and `degMgfSeries`: formal moment-generating and degenerate moment-generating
  series of a real random variable $Y : \Omega \to \mathbb{R}$, together with
  `coeff_mgfSeries_eq_iteratedDeriv_mgf` identifying coefficients with iterated derivatives of
  `ProbabilityTheory.mgf Y μ` at $0$.
- `probDegExpSubOne`, `probDegStirlingSecond`, `probDegLog`, `probDegStirlingFirst`,
  `probDegBernoulliPoly`, and `probDegDeltaSeries`: probabilistic degenerate Stirling numbers
  $S_{2,\lambda}^Y(n, k)$ and $S_{1,\lambda}^Y(n, k)$, probabilistic degenerate logarithm
  $\log_\lambda^Y(1 + t)$, probabilistic degenerate Bernoulli polynomials
  $\beta_{n,\lambda}^{(Y,\alpha)}(x)$, and the associated delta series $f(t)$ with
  $\bar{f}(t) = \log \mathbb{E}[e_\lambda^Y(t)]$.
- Unification theorems `deltaInv_probDegDeltaSeries`, `deltaStirlingSecond_probDegDeltaSeries_eq`,
  `deltaStirlingFirst_probDegDeltaSeries_eq`, `deltaLog_probDegDeltaSeries_eq`, and
  `deltaBernoulliPoly_deltaInv_probDegDeltaSeries_eq`.
- `bernoulliPadeTwoSeries`, `bernoulliPadeTwo`, `uniformUnitMeasure`,
  `degMgfSeries_uniformUnitMeasure_mul_rescale_daehee`, and
  `probDegStirlingFirst_uniformUnitMeasure_one`: Bernoulli–Padé numbers $A_{2,n}$ and the
  multinomial expansion of $S_{1,\lambda}^Y(n, 1)$ for $Y \sim U[0, 1]$.

## Source correspondence

- `LogStirlingNUmDelta.tex`, Section 3, Example (a) (lines 428–467):
  - Eq. `(35)` (lines 434–441): `probDegStirlingSecond`, `probDegStirlingFirst`, `probDegLog`,
    `probDegBernoulliPoly`.
  - Lines 444–449: `coeff_log_degMgfSeries`.
  - Eq. `(36)` and lines 455–457: `probDegDeltaSeries`, `deltaInv_probDegDeltaSeries`,
    `deltaStirlingSecond_probDegDeltaSeries_eq`, `deltaStirlingFirst_probDegDeltaSeries_eq`,
    `deltaLog_probDegDeltaSeries_eq`, `deltaBernoulliPoly_deltaInv_probDegDeltaSeries_eq`.
  - Lines 459–467: `bernoulliPadeTwoSeries`, `bernoulliPadeTwo`, `uniformUnitMeasure`,
    `moment_id_uniformUnitMeasure`, `degMgfSeries_uniformUnitMeasure_mul_rescale_daehee`,
    `probDegStirlingFirst_uniformUnitMeasure_one`.
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset MeasureTheory ProbabilityTheory
open PowerSeries (constantCoeff exp log subst HasSubst)
open scoped Topology Interval

section Helpers

private lemma constantCoeff_map_ps {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (g : PowerSeries R) : constantCoeff (PowerSeries.map φ g) = φ (constantCoeff g) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma map_subst_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : PowerSeries R} (ha : HasSubst a) (f : PowerSeries R) :
    PowerSeries.map φ (f.subst a) = (f.map φ).subst (a.map φ) := PowerSeries.map_subst ha f

private lemma isDeltaSeries_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (exp R - 1) := by
  refine ⟨by simp [PowerSeries.constantCoeff_exp], ?_⟩
  rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
  simp

private lemma isDeltaSeries_log (R : Type*) [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (log R) := by
  refine ⟨PowerSeries.constantCoeff_log, ?_⟩
  rw [PowerSeries.coeff_one_log]
  exact isUnit_one

private lemma isDeltaSeries_subst {R : Type*} [CommRing R] {g h : PowerSeries R}
    (hg : IsDeltaSeries g) (hh : IsDeltaSeries h) : IsDeltaSeries (g.subst h) := by
  refine ⟨?_, ?_⟩
  · have hh0 : h.constantCoeff = 0 := by simpa [PowerSeries.constantCoeff_eq] using hh.1
    have hg0 : g.constantCoeff = 0 := by simpa [PowerSeries.constantCoeff_eq] using hg.1
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero hh0 g hg0]
  · rw [PowerSeries.coeff_one_subst hh.1 g, Algebra.algebraMap_self, RingHom.id_apply]
    exact hg.2.mul hh.2

private lemma coeff_pow_lt_zero {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : constantCoeff h = 0) {n k : ℕ} (hnk : n < k) : PowerSeries.coeff n (h ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh))

private lemma deltaBernoulliPoly_congr {f g : PowerSeries ℂ} (hf : IsDeltaSeries f)
    (hg : IsDeltaSeries g) (h : f = g) (α : ℂ) (n : ℕ) :
    deltaBernoulliPoly f hf α n = deltaBernoulliPoly g hg α n := by subst h; rfl

end Helpers

/-! ### Moment-generating and degenerate moment-generating series -/

section MgfSeries

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Formal moment-generating series
$\sum_{n=0}^{\infty} \frac{\mathbb{E}[Y^n]}{n!} t^n \in \mathbb{R}\llbracket t \rrbracket$. -/
noncomputable def mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • ProbabilityTheory.moment Y n μ

/-- Definitional unfolding of `mgfSeries`. -/
theorem mgfSeries_def (Y : Ω → ℝ) (μ : Measure Ω) :
    mgfSeries Y μ =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • ProbabilityTheory.moment Y n μ := rfl

/-- Coefficient $[t^n] \mathrm{mgfSeries}(Y, \mu) = \frac{1}{n!} \mathbb{E}[Y^n]$. -/
@[simp, grind =]
theorem coeff_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    PowerSeries.coeff n (mgfSeries Y μ) =
      (n.factorial : ℚ)⁻¹ • ProbabilityTheory.moment Y n μ := PowerSeries.coeff_mk _ _

/-- Constant term of `mgfSeries Y μ` equals $1$ under any probability measure $\mu$. -/
@[simp]
theorem constantCoeff_mgfSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    constantCoeff (mgfSeries Y μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mgfSeries]
  simp [ProbabilityTheory.moment_def]

/-- Identification of $[t^n] \mathrm{mgfSeries}(Y, \mu)$ with
$\frac{1}{n!} M_{Y,\mu}^{(n)}(0)$ when $0 \in \mathrm{int}(\mathcal{D}_{Y,\mu})$. -/
theorem coeff_mgfSeries_eq_iteratedDeriv_mgf {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : 0 ∈ interior (ProbabilityTheory.integrableExpSet Y μ)) (n : ℕ) :
    PowerSeries.coeff n (mgfSeries Y μ) =
      (n.factorial : ℝ)⁻¹ * iteratedDeriv n (ProbabilityTheory.mgf Y μ) 0 := by
  rw [coeff_mgfSeries, ProbabilityTheory.iteratedDeriv_mgf_zero_eq_moment hY n,
    Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]

/-- Formal degenerate moment-generating series
$\mathbb{E}[e_\lambda^Y(t)] = \sum_{n=0}^{\infty} \frac{\mathbb{E}[(Y)_{n,\lambda}]}{n!} t^n
\in \mathbb{R}\llbracket t \rrbracket$. -/
noncomputable def degMgfSeries (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • μ[fun ω ↦ degenerateDescFactorial lam (Y ω) n]

/-- Definitional unfolding of `degMgfSeries`. -/
theorem degMgfSeries_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    degMgfSeries Y μ lam = PowerSeries.mk fun n ↦
      (n.factorial : ℚ)⁻¹ • μ[fun ω ↦ degenerateDescFactorial lam (Y ω) n] := rfl

/-- Coefficient $[t^n] \mathrm{degMgfSeries}(Y, \mu, \lambda) =
\frac{1}{n!} \mathbb{E}[(Y)_{n,\lambda}]$. -/
@[simp, grind =]
theorem coeff_degMgfSeries (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degMgfSeries Y μ lam) =
      (n.factorial : ℚ)⁻¹ • μ[fun ω ↦ degenerateDescFactorial lam (Y ω) n] :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degMgfSeries Y μ lam` equals $1$ under any probability measure $\mu$. -/
@[simp]
theorem constantCoeff_degMgfSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) :
    constantCoeff (degMgfSeries Y μ lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degMgfSeries]
  simp [integral_const]

/-- Linear coefficient $[t^1] \mathrm{degMgfSeries}(Y, \mu, \lambda) = \mathbb{E}[Y]$. -/
theorem coeff_one_degMgfSeries (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    PowerSeries.coeff 1 (degMgfSeries Y μ lam) = μ[Y] := by
  rw [coeff_degMgfSeries]
  simp

/-- At $\lambda = 0$, `degMgfSeries Y μ 0` reduces to the classical moment-generating series
`mgfSeries Y μ`. -/
@[simp]
theorem degMgfSeries_zero_right (Y : Ω → ℝ) (μ : Measure Ω) :
    degMgfSeries Y μ 0 = mgfSeries Y μ := by
  ext n
  simp [ProbabilityTheory.moment_def]

/-- Shifted degenerate moment-generating series
$e_{Y,\lambda}(t) = \mathbb{E}[e_\lambda^Y(t)] - 1$. -/
noncomputable def probDegExpSubOne (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : PowerSeries ℝ :=
  degMgfSeries Y μ lam - 1

/-- Definitional unfolding of `probDegExpSubOne`. -/
theorem probDegExpSubOne_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    probDegExpSubOne Y μ lam = degMgfSeries Y μ lam - 1 := rfl

/-- Constant term of `probDegExpSubOne Y μ lam` vanishes under any probability measure $\mu$. -/
@[simp]
theorem constantCoeff_probDegExpSubOne (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) :
    constantCoeff (probDegExpSubOne Y μ lam) = 0 := by
  rw [probDegExpSubOne_def, map_sub, constantCoeff_degMgfSeries, map_one, sub_self]

/-- Linear coefficient $[t^1] e_{Y,\lambda}(t) = \mathbb{E}[Y]$. -/
@[simp]
theorem coeff_one_probDegExpSubOne (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    PowerSeries.coeff 1 (probDegExpSubOne Y μ lam) = μ[Y] := by
  rw [probDegExpSubOne_def, map_sub, coeff_one_degMgfSeries, PowerSeries.coeff_one]
  simp

/-- When $\mathbb{E}[Y] \ne 0$, $e_{Y,\lambda}(t) = \mathbb{E}[e_\lambda^Y(t)] - 1$ is a delta
series. -/
theorem isDeltaSeries_probDegExpSubOne (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    IsDeltaSeries (probDegExpSubOne Y μ lam) :=
  ⟨constantCoeff_probDegExpSubOne Y μ lam,
    by rw [coeff_one_probDegExpSubOne]; exact isUnit_iff_ne_zero.mpr hY⟩

end MgfSeries

/-! ### Probabilistic degenerate Stirling numbers, logarithm, and Bernoulli polynomials -/

section ProbabilisticStirlingAndUnification

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probabilistic degenerate Stirling numbers of the second kind $S_{2,\lambda}^Y(n, k)$
associated with $Y$, defined by
$\frac{1}{k!}(\mathbb{E}[e_\lambda^Y(t)] - 1)^k = \sum_{n=k}^{\infty} S_{2,\lambda}^Y(n, k)
\frac{t^n}{n!}$. -/
noncomputable def probDegStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) : ℝ :=
  ((n.factorial : ℚ) / (k.factorial : ℚ)) •
    PowerSeries.coeff n ((degMgfSeries Y μ lam - 1) ^ k)

/-- Definitional unfolding of `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond Y μ lam n k =
      ((n.factorial : ℚ) / (k.factorial : ℚ)) •
        PowerSeries.coeff n ((degMgfSeries Y μ lam - 1) ^ k) := rfl

/-- Generating-function coefficient identity
$[t^n](\mathbb{E}[e_\lambda^Y(t)] - 1)^k = \frac{k!}{n!} S_{2,\lambda}^Y(n, k)$. -/
theorem coeff_probDegExpSubOne_pow (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    PowerSeries.coeff n ((probDegExpSubOne Y μ lam) ^ k) =
      ((k.factorial : ℚ) / (n.factorial : ℚ)) • probDegStirlingSecond Y μ lam n k := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [probDegStirlingSecond_def, probDegExpSubOne_def, smul_smul,
    div_mul_div_cancel₀ hn, div_self hk, one_smul]

/-- Probabilistic degenerate Stirling numbers of the second kind vanish when $n < k$. -/
theorem probDegStirlingSecond_eq_zero_of_lt (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) {n k : ℕ} (hnk : n < k) :
    probDegStirlingSecond Y μ lam n k = 0 := by
  rw [probDegStirlingSecond_def, ← probDegExpSubOne_def,
    coeff_pow_lt_zero (constantCoeff_probDegExpSubOne Y μ lam) hnk, smul_zero]

/-- Series expansion of $\log \mathbb{E}[e_\lambda^Y(t)]$ in terms of $S_{2,\lambda}^Y(n, k)$
for every $n \ge 1$. -/
theorem coeff_log_degMgfSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) {n : ℕ} (_hn : 1 ≤ n) :
    PowerSeries.coeff n ((log ℝ).subst (degMgfSeries Y μ lam - 1)) =
      ((n.factorial : ℚ)⁻¹) • ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * probDegStirlingSecond Y μ lam n k := by
  have h0 : constantCoeff (degMgfSeries Y μ lam - 1) = 0 :=
    constantCoeff_probDegExpSubOne Y μ lam
  rw [PowerSeries.coeff_subst_eq_sum_range _ h0 n,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext; simp,
    PowerSeries.coeff_log, ite_eq_left rfl, zero_smul, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_k : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
  have hlog : PowerSeries.coeff k (log ℝ) =
      (-1 : ℝ) ^ (k - 1) * algebraMap ℚ ℝ ((k : ℚ)⁻¹) := by
    rw [PowerSeries.coeff_log, ite_eq_right (by omega), div_eq_mul_inv,
      map_mul, map_pow, map_neg, map_one]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp [add_assoc, pow_add]
  rw [← probDegExpSubOne_def, coeff_probDegExpSubOne_pow, hlog, smul_eq_mul,
    Rat.smul_def, Rat.smul_def, hfac_k]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast]
  field_simp [hk0, hn0]

section NonZeroMean

/-- Probabilistic degenerate logarithm $\log_\lambda^Y(1 + t) = \bar{e}_{Y,\lambda}(t)$
associated with $Y$. -/
noncomputable def probDegLog (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) : PowerSeries ℝ :=
  deltaInv (probDegExpSubOne Y μ lam) (isDeltaSeries_probDegExpSubOne Y μ lam hY)

/-- Definitional unfolding of `probDegLog`. -/
theorem probDegLog_def (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    probDegLog Y μ lam hY =
      deltaInv (probDegExpSubOne Y μ lam) (isDeltaSeries_probDegExpSubOne Y μ lam hY) := rfl

/-- Constant term of `probDegLog Y μ lam hY` is zero. -/
@[simp]
theorem constantCoeff_probDegLog (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    constantCoeff (probDegLog Y μ lam hY) = 0 :=
  constantCoeff_deltaInv _ _

/-- Linear coefficient $[t^1] \log_\lambda^Y(1 + t) = (\mathbb{E}[Y])^{-1}$. -/
@[simp]
theorem coeff_one_probDegLog (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    PowerSeries.coeff 1 (probDegLog Y μ lam hY) = (μ[Y])⁻¹ := by
  rw [probDegLog_def, coeff_one_deltaInv]
  have hinv := (isDeltaSeries_probDegExpSubOne Y μ lam hY).2.mul_val_inv
  rw [← coeff_one_probDegExpSubOne Y μ lam] at hY ⊢
  exact mul_left_cancel₀ hY (hinv.trans (mul_inv_cancel₀ hY).symm)

/-- `probDegLog Y μ lam hY` is a delta series. -/
theorem isDeltaSeries_probDegLog (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    IsDeltaSeries (probDegLog Y μ lam hY) :=
  isDeltaSeries_deltaInv _ _

/-- Probabilistic degenerate Stirling numbers of the first kind $S_{1,\lambda}^Y(n, k)$
associated with $Y$, defined by
$\frac{1}{k!}(\bar{e}_{Y,\lambda}(t))^k = \sum_{n=k}^{\infty} S_{1,\lambda}^Y(n, k)
\frac{t^n}{n!}$. -/
noncomputable def probDegStirlingFirst (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) (n k : ℕ) : ℝ :=
  ((n.factorial : ℚ) / (k.factorial : ℚ)) • PowerSeries.coeff n ((probDegLog Y μ lam hY) ^ k)

/-- Definitional unfolding of `probDegStirlingFirst`. -/
theorem probDegStirlingFirst_def (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) (n k : ℕ) :
    probDegStirlingFirst Y μ lam hY n k =
      ((n.factorial : ℚ) / (k.factorial : ℚ)) •
        PowerSeries.coeff n ((probDegLog Y μ lam hY) ^ k) := rfl

/-- Generating-function coefficient formula
$[t^n](\log_\lambda^Y(1 + t))^k = \frac{k!}{n!} S_{1,\lambda}^Y(n, k)$. -/
theorem coeff_probDegLog_pow (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) (n k : ℕ) :
    PowerSeries.coeff n ((probDegLog Y μ lam hY) ^ k) =
      ((k.factorial : ℚ) / (n.factorial : ℚ)) • probDegStirlingFirst Y μ lam hY n k := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [probDegStirlingFirst_def, smul_smul, div_mul_div_cancel₀ hn, div_self hk, one_smul]

/-- Probabilistic degenerate Stirling numbers of the first kind vanish when $n < k$. -/
theorem probDegStirlingFirst_eq_zero_of_lt (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) {n k : ℕ} (hnk : n < k) :
    probDegStirlingFirst Y μ lam hY n k = 0 := by
  rw [probDegStirlingFirst_def, coeff_pow_lt_zero (constantCoeff_probDegLog Y μ lam hY) hnk,
    smul_zero]

/-- Complexified logarithm of the degenerate moment-generating series
$\log \mathbb{E}[e_\lambda^Y(t)] \in \mathbb{C}\llbracket t \rrbracket$. -/
noncomputable def logProbDegMgfComplex (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    PowerSeries ℂ :=
  ((log ℝ).subst (degMgfSeries Y μ lam - 1)).map Complex.ofRealHom

/-- `logProbDegMgfComplex Y μ lam` is a delta series when $\mathbb{E}[Y] \ne 0$. -/
theorem isDeltaSeries_logProbDegMgfComplex (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) (hY : μ[Y] ≠ 0) :
    IsDeltaSeries (logProbDegMgfComplex Y μ lam) :=
  (isDeltaSeries_subst (isDeltaSeries_log ℝ)
    (isDeltaSeries_probDegExpSubOne Y μ lam hY)).map Complex.ofRealHom

/-- Probabilistic degenerate Bernoulli polynomials $\beta_{n,\lambda}^{(Y,\alpha)}(x)$ of
order $\alpha \in \mathbb{C}$, defined by
$\bigl(\frac{t}{\mathbb{E}[e_\lambda^Y(t)] - 1}\bigr)^{\alpha}
\bigl(\mathbb{E}[e_\lambda^Y(t)]\bigr)^{x} =
\sum_{n=0}^{\infty} \beta_{n,\lambda}^{(Y,\alpha)}(x) \frac{t^n}{n!}$. -/
noncomputable def probDegBernoulliPoly (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) (α : ℂ) (n : ℕ) : Polynomial ℂ :=
  (n.factorial : ℂ) • PowerSeries.coeff n
    ((invExpShiftPow (logProbDegMgfComplex Y μ lam)
        (isDeltaSeries_logProbDegMgfComplex Y μ lam hY) α).map Polynomial.C *
      (PowerSeries.binomialSeries (Polynomial ℂ)
        (Polynomial.X : Polynomial ℂ)).subst
        (((degMgfSeries Y μ lam - 1).map Complex.ofRealHom).map Polynomial.C))

/-- Definitional unfolding of `probDegBernoulliPoly`. -/
theorem probDegBernoulliPoly_def (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) (α : ℂ) (n : ℕ) :
    probDegBernoulliPoly Y μ lam hY α n =
      (n.factorial : ℂ) • PowerSeries.coeff n
        ((invExpShiftPow (logProbDegMgfComplex Y μ lam)
            (isDeltaSeries_logProbDegMgfComplex Y μ lam hY) α).map Polynomial.C *
          (PowerSeries.binomialSeries (Polynomial ℂ)
            (Polynomial.X : Polynomial ℂ)).subst
            (((degMgfSeries Y μ lam - 1).map Complex.ofRealHom).map Polynomial.C)) := rfl

/-- The delta series $f(t) = \bar{e}_{Y,\lambda}(e^t - 1)$ whose compositional inverse is
$\bar{f}(t) = \log \mathbb{E}[e_\lambda^Y(t)]$. -/
noncomputable def probDegDeltaSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) : PowerSeries ℝ :=
  (probDegLog Y μ lam hY).subst (exp ℝ - 1)

/-- Definitional unfolding of `probDegDeltaSeries`. -/
theorem probDegDeltaSeries_def (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    probDegDeltaSeries Y μ lam hY = (probDegLog Y μ lam hY).subst (exp ℝ - 1) := rfl

/-- `probDegDeltaSeries Y μ lam hY` is a delta series. -/
theorem isDeltaSeries_probDegDeltaSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    IsDeltaSeries (probDegDeltaSeries Y μ lam hY) :=
  isDeltaSeries_subst (isDeltaSeries_probDegLog Y μ lam hY) (isDeltaSeries_exp_sub_one ℝ)

/-- Compositional inverse identity
$\bar{f}(t) = \log \mathbb{E}[e_\lambda^Y(t)]$ (Eq. (36) of `arXiv:2602.00467v1`). -/
theorem deltaInv_probDegDeltaSeries (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    deltaInv (probDegDeltaSeries Y μ lam hY) (isDeltaSeries_probDegDeltaSeries Y μ lam hY) =
      (log ℝ).subst (degMgfSeries Y μ lam - 1) := by
  have hu : HasSubst (degMgfSeries Y μ lam - 1) :=
    (isDeltaSeries_probDegExpSubOne Y μ lam hY).hasSubst
  have hl : HasSubst ((log ℝ).subst (degMgfSeries Y μ lam - 1)) :=
    (isDeltaSeries_subst (isDeltaSeries_log ℝ)
      (isDeltaSeries_probDegExpSubOne Y μ lam hY)).hasSubst
  rw [deltaInv_eq_iff _ hl, probDegDeltaSeries_def,
    PowerSeries.subst_comp_subst_apply (isDeltaSeries_exp_sub_one ℝ).hasSubst hl,
    ← PowerSeries.subst_comp_subst_apply HasSubst.log hu,
    PowerSeries.subst_sub HasSubst.log, PowerSeries.subst_one, PowerSeries.subst_exp_log,
    add_sub_cancel_left, PowerSeries.subst_X hu,
    probDegLog_def, ← probDegExpSubOne_def, subst_deltaInv_left]

/-- Unification of Stirling numbers of the second kind:
$S_2(n, k; f(t)) = S_{2,\lambda}^Y(n, k)$. -/
theorem deltaStirlingSecond_probDegDeltaSeries_eq (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) (hY : μ[Y] ≠ 0) (n k : ℕ) :
    deltaStirlingSecond (probDegDeltaSeries Y μ lam hY)
        (isDeltaSeries_probDegDeltaSeries Y μ lam hY) n k =
      probDegStirlingSecond Y μ lam n k := by
  have hu : HasSubst (degMgfSeries Y μ lam - 1) :=
    (isDeltaSeries_probDegExpSubOne Y μ lam hY).hasSubst
  rw [deltaStirlingSecond_def, probDegStirlingSecond_def, deltaInv_probDegDeltaSeries,
    ← PowerSeries.subst_comp_subst_apply HasSubst.log hu,
    PowerSeries.subst_exp_log, PowerSeries.subst_add hu, PowerSeries.subst_one,
    PowerSeries.subst_X hu, add_sub_cancel_left]
  simp [Rat.smul_def, Rat.cast_div, Rat.cast_natCast]

/-- Unification of associated logarithms:
$\log_{f(t)}(1 + t) = \log_\lambda^Y(1 + t)$. -/
theorem deltaLog_probDegDeltaSeries_eq (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) (hY : μ[Y] ≠ 0) :
    deltaLog (probDegDeltaSeries Y μ lam hY) (isDeltaSeries_probDegDeltaSeries Y μ lam hY) =
      probDegLog Y μ lam hY := by
  rw [deltaLog_def, probDegDeltaSeries_def,
    PowerSeries.subst_comp_subst_apply (isDeltaSeries_exp_sub_one ℝ).hasSubst HasSubst.log,
    PowerSeries.subst_sub HasSubst.log, PowerSeries.subst_one, PowerSeries.subst_exp_log,
    add_sub_cancel_left, PowerSeries.X_subst]

/-- Unification of Stirling numbers of the first kind:
$S_1(n, k; f(t)) = S_{1,\lambda}^Y(n, k)$. -/
theorem deltaStirlingFirst_probDegDeltaSeries_eq (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) (hY : μ[Y] ≠ 0) (n k : ℕ) :
    deltaStirlingFirst (probDegDeltaSeries Y μ lam hY)
        (isDeltaSeries_probDegDeltaSeries Y μ lam hY) n k =
      probDegStirlingFirst Y μ lam hY n k := by
  rw [deltaStirlingFirst_def, probDegStirlingFirst_def, deltaLog_probDegDeltaSeries_eq]
  simp [Rat.smul_def, Rat.cast_div, Rat.cast_natCast]

/-- Unification of Bernoulli polynomials of order $\alpha$:
$B_{n,\bar{f}(t)}^{(\alpha)}(x) = \beta_{n,\lambda}^{(Y,\alpha)}(x)$. -/
theorem deltaBernoulliPoly_deltaInv_probDegDeltaSeries_eq (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) (hY : μ[Y] ≠ 0) (α : ℂ) (n : ℕ) :
    deltaBernoulliPoly
        ((deltaInv (probDegDeltaSeries Y μ lam hY)
            (isDeltaSeries_probDegDeltaSeries Y μ lam hY)).map Complex.ofRealHom)
        ((isDeltaSeries_deltaInv _ _).map Complex.ofRealHom) α n =
      probDegBernoulliPoly Y μ lam hY α n := by
  have heq : (deltaInv (probDegDeltaSeries Y μ lam hY)
      (isDeltaSeries_probDegDeltaSeries Y μ lam hY)).map Complex.ofRealHom =
      logProbDegMgfComplex Y μ lam := by
    rw [deltaInv_probDegDeltaSeries]; rfl
  rw [deltaBernoulliPoly_congr _ (isDeltaSeries_logProbDegMgfComplex Y μ lam hY) heq,
    deltaBernoulliPoly_def, probDegBernoulliPoly_def]
  congr 2
  let uC : PowerSeries (Polynomial ℂ) :=
    ((degMgfSeries Y μ lam - 1).map Complex.ofRealHom).map Polynomial.C
  have hu0 : constantCoeff uC = 0 := by
    dsimp [uC]
    rw [constantCoeff_map_ps, constantCoeff_map_ps, ← probDegExpSubOne_def,
      constantCoeff_probDegExpSubOne, map_zero, map_zero]
  have hu : HasSubst uC := HasSubst.of_constantCoeff_zero' hu0
  have hlog1 : logProbDegMgfComplex Y μ lam =
      (log ℂ).subst ((degMgfSeries Y μ lam - 1).map Complex.ofRealHom) := by
    have hm := PowerSeries.map_subst (h := Complex.ofRealHom)
      (isDeltaSeries_probDegExpSubOne Y μ lam hY).hasSubst (log ℝ)
    rw [PowerSeries.map_log] at hm
    exact hm
  have hlog : (logProbDegMgfComplex Y μ lam).map Polynomial.C =
      (log (Polynomial ℂ)).subst uC := by
    rw [hlog1]
    have hm := PowerSeries.map_subst (h := Polynomial.C)
      ((isDeltaSeries_probDegExpSubOne Y μ lam hY).map Complex.ofRealHom).hasSubst (log ℂ)
    rw [PowerSeries.map_log] at hm
    exact hm
  have hC : (PowerSeries.C (Polynomial.X : Polynomial ℂ) : PowerSeries (Polynomial ℂ)) =
      (PowerSeries.C (Polynomial.X : Polynomial ℂ)).subst uC := by
    ext k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_subst_eq_sum_range _ hu0 0, Finset.range_one, Finset.sum_singleton]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      rw [PowerSeries.coeff_succ_C, PowerSeries.coeff_subst_eq_sum_range _ hu0,
        Finset.sum_eq_zero]
      intro i _
      cases i with
      | zero => simp
      | succ i => simp [PowerSeries.coeff_succ_C]
  rw [hlog, hC, ← PowerSeries.subst_mul hu,
    ← PowerSeries.subst_comp_subst_apply HasSubst.log.mul_right hu,
    PowerSeries.subst_exp_C_mul_log]

end NonZeroMean

end ProbabilisticStirlingAndUnification

/-! ### Bernoulli–Padé numbers and uniform random variable $Y \sim U[0, 1]$ -/

section UniformExample

/-- Denominator series $\frac{2!(e^t - 1 - t)}{t^2} = \sum_{n=0}^{\infty} \frac{2}{(n+2)!} t^n
over $\mathbb{Q}$. -/
def bernoulliPadeTwoDenom : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (2 : ℚ) / ((n + 2).factorial : ℚ)

/-- Constant term of `bernoulliPadeTwoDenom` equals $1$. -/
@[simp]
theorem constantCoeff_bernoulliPadeTwoDenom : constantCoeff bernoulliPadeTwoDenom = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPadeTwoDenom, PowerSeries.coeff_mk]
  norm_num [Nat.factorial]

/-- `bernoulliPadeTwoDenom` is a unit in $\mathbb{Q}\llbracket t \rrbracket$. -/
theorem isUnit_bernoulliPadeTwoDenom : IsUnit bernoulliPadeTwoDenom :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Formal generating series
$\frac{t^2 / 2!}{e^t - 1 - t} = \sum_{n=0}^{\infty} A_{2,n} \frac{t^n}{n!}
\in \mathbb{Q}\llbracket t \rrbracket$. -/
noncomputable def bernoulliPadeTwoSeries : PowerSeries ℚ :=
  ↑(isUnit_bernoulliPadeTwoDenom.unit⁻¹)

/-- Multiplicative inverse relation
$\left(\sum_{n=0}^{\infty} \frac{2}{(n+2)!} t^n\right) \cdot \mathrm{bernoulliPadeTwoSeries}
= 1$. -/
theorem bernoulliPadeTwoDenom_mul_bernoulliPadeTwoSeries :
    bernoulliPadeTwoDenom * bernoulliPadeTwoSeries = 1 := by
  rw [bernoulliPadeTwoSeries]
  exact isUnit_bernoulliPadeTwoDenom.mul_val_inv

/-- The $n$-th Bernoulli–Padé number $A_{2,n} = n! [t^n] \frac{t^2 / 2!}{e^t - 1 - t}
\in \mathbb{Q}$. -/
noncomputable def bernoulliPadeTwo (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n bernoulliPadeTwoSeries

/-- Definitional unfolding of `bernoulliPadeTwo`. -/
theorem bernoulliPadeTwo_def (n : ℕ) :
    bernoulliPadeTwo n = (n.factorial : ℚ) * PowerSeries.coeff n bernoulliPadeTwoSeries := rfl

/-- Generating-function coefficient formula $[t^n] \mathrm{bernoulliPadeTwoSeries} =
\frac{A_{2,n}}{n!}$. -/
theorem coeff_bernoulliPadeTwoSeries (n : ℕ) :
    PowerSeries.coeff n bernoulliPadeTwoSeries = bernoulliPadeTwo n / (n.factorial : ℚ) := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [bernoulliPadeTwo_def, mul_div_cancel_left₀ _ hn]

/-- Base value $A_{2,0} = 1$. -/
@[simp]
theorem bernoulliPadeTwo_zero : bernoulliPadeTwo 0 = 1 := by
  have h0 := congrArg constantCoeff bernoulliPadeTwoDenom_mul_bernoulliPadeTwoSeries
  simp only [map_mul, constantCoeff_bernoulliPadeTwoDenom, one_mul, map_one] at h0
  rw [bernoulliPadeTwo_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  norm_num

/-- Uniform probability measure on $[0, 1]$. -/
noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `uniformUnitMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure where
  measure_univ := by simp [uniformUnitMeasure, Real.volume_Icc]

/-- The $n$-th raw moment of $Y \sim U[0, 1]$ equals $\frac{1}{n + 1}$. -/
theorem moment_id_uniformUnitMeasure (n : ℕ) :
    ProbabilityTheory.moment id n uniformUnitMeasure = 1 / ((n : ℝ) + 1) := by
  rw [ProbabilityTheory.moment_def, uniformUnitMeasure,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp [integral_pow]

/-- The mean of $Y \sim U[0, 1]$ equals $\frac{1}{2}$. -/
theorem integral_id_uniformUnitMeasure : uniformUnitMeasure[id] = 1 / 2 := by
  have h1 := moment_id_uniformUnitMeasure 1
  rw [ProbabilityTheory.moment_one id uniformUnitMeasure] at h1
  norm_num at h1
  exact h1

/-- The mean of $Y \sim U[0, 1]$ is nonzero. -/
theorem integral_id_uniformUnitMeasure_ne_zero : uniformUnitMeasure[id] ≠ 0 := by
  rw [integral_id_uniformUnitMeasure]
  norm_num

private noncomputable def degExpSubOneSeries (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else lam ^ (n - 1) / (n.factorial : ℝ)

private lemma constantCoeff_degExpSubOneSeries (lam : ℝ) :
    constantCoeff (degExpSubOneSeries lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, degExpSubOneSeries, PowerSeries.coeff_mk]
  simp

private lemma coeff_one_degExpSubOneSeries (lam : ℝ) :
    PowerSeries.coeff 1 (degExpSubOneSeries lam) = 1 := by
  rw [degExpSubOneSeries, PowerSeries.coeff_mk]
  simp

private lemma isDeltaSeries_degExpSubOneSeries (lam : ℝ) :
    IsDeltaSeries (degExpSubOneSeries lam) :=
  ⟨constantCoeff_degExpSubOneSeries lam,
    by rw [coeff_one_degExpSubOneSeries]; exact isUnit_one⟩

private lemma derivative_degExpSubOneSeries (lam : ℝ) :
    PowerSeries.derivative (R := ℝ) (degExpSubOneSeries lam) =
      PowerSeries.rescale lam (exp ℝ) := by
  ext n
  rw [PowerSeries.coeff_derivative, degExpSubOneSeries, PowerSeries.coeff_mk,
    ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Nat.factorial_succ]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [hn1, hnf]

private lemma one_add_C_mul_degExpSubOneSeries (lam : ℝ) :
    1 + PowerSeries.C lam * degExpSubOneSeries lam = PowerSeries.rescale lam (exp ℝ) := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_degExpSubOneSeries]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_C_mul, degExpSubOneSeries, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, ← mul_div_assoc,
        ← pow_succ', eq_ratCast]
      push_cast; ring

private lemma derivative_degExp_one (lam y : ℝ) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
        PowerSeries.derivative (R := ℝ) (PowerSeries.degExp lam y) =
      PowerSeries.C y * PowerSeries.degExp lam y := by
  ext n
  rw [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_derivative,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [PowerSeries.coeff_degExp, degenerateDescFactorial_succ,
      Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    simp only [Rat.smul_def, Rat.cast_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp [hn1, hn2, hnf]
    ring

private lemma degExp_subst_degExpSubOneSeries (lam y : ℝ) :
    (PowerSeries.degExp lam y).subst (degExpSubOneSeries lam) =
      PowerSeries.rescale y (exp ℝ) := by
  let F : PowerSeries ℝ := (PowerSeries.degExp lam y).subst (degExpSubOneSeries lam)
  have hs : HasSubst (degExpSubOneSeries lam) := (isDeltaSeries_degExpSubOneSeries lam).hasSubst
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by simpa [PowerSeries.constantCoeff_eq] using constantCoeff_degExpSubOneSeries lam),
      PowerSeries.constantCoeff_degExp]
    simp
  have hF' : PowerSeries.derivative (R := ℝ) F = PowerSeries.C y * F := by
    have hsub := congrArg (fun p : PowerSeries ℝ ↦ p.subst (degExpSubOneSeries lam))
      (derivative_degExp_one lam y)
    have hrhs := PowerSeries.subst_mul hs (PowerSeries.C y) (PowerSeries.degExp lam y)
    rw [PowerSeries.subst_C] at hrhs
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_add hs, PowerSeries.subst_one,
      PowerSeries.subst_mul hs, PowerSeries.subst_C, PowerSeries.subst_X hs, hrhs] at hsub
    have h1 : 1 + PowerSeries.C lam * degExpSubOneSeries lam =
        PowerSeries.rescale lam (exp ℝ) := one_add_C_mul_degExpSubOneSeries lam
    have h1' : 1 + MvPowerSeries.C lam * degExpSubOneSeries lam =
        PowerSeries.rescale lam (exp ℝ) := h1
    rw [h1', ← derivative_degExpSubOneSeries, mul_comm,
      ← PowerSeries.derivative_subst hs] at hsub
    change PowerSeries.derivative (R := ℝ)
        ((PowerSeries.degExp lam y).subst (degExpSubOneSeries lam)) =
      PowerSeries.C y * ((PowerSeries.degExp lam y).subst (degExpSubOneSeries lam))
    exact hsub
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n F = y ^ n * algebraMap ℚ ℝ ((n.factorial : ℚ)⁻¹) := by
    intro n
    induction n with
    | zero => simpa using hF0
    | succ n ih =>
      have hc := congrArg (PowerSeries.coeff n) hF'
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, ih] at hc
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast] at hc ⊢
      rw [Nat.factorial_succ]
      push_cast
      have hc2 : PowerSeries.coeff (n + 1) F * ((n : ℝ) + 1) =
          y ^ (n + 1) * (n.factorial : ℝ)⁻¹ := by
        rw [pow_succ']; linear_combination hc
      field_simp [hn1, hnf] at hc2 ⊢
      exact hc2
  ext n
  rw [hcoeff n, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div]

private noncomputable def uniformShiftSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (1 : ℝ) / ((n + 1).factorial : ℝ)

private lemma coeff_uniformShiftSeries (n : ℕ) :
    PowerSeries.coeff n uniformShiftSeries = (1 : ℝ) / ((n + 1).factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

private lemma degMgfSeries_uniformUnitMeasure_subst_degExpSubOneSeries (lam : ℝ) :
    (degMgfSeries id uniformUnitMeasure lam).subst (degExpSubOneSeries lam) =
      uniformShiftSeries := by
  ext m
  have hs0 : constantCoeff (degExpSubOneSeries lam) = 0 := constantCoeff_degExpSubOneSeries lam
  rw [PowerSeries.coeff_subst_eq_sum_range _ hs0 m, coeff_uniformShiftSeries]
  have hterm : ∀ n ∈ Finset.range (m + 1),
      PowerSeries.coeff n (degMgfSeries id uniformUnitMeasure lam) •
          PowerSeries.coeff m (degExpSubOneSeries lam ^ n) =
        ∫ y in (0 : ℝ)..1,
          PowerSeries.coeff n (PowerSeries.degExp lam y) •
            PowerSeries.coeff m (degExpSubOneSeries lam ^ n) := by
    intro n _
    rw [coeff_degMgfSeries, uniformUnitMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, smul_eq_mul, Rat.smul_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [PowerSeries.coeff_degExp, smul_eq_mul, Rat.smul_def, id_eq]
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
  · have hsum : ∀ y : ℝ,
        ∑ n ∈ Finset.range (m + 1),
          PowerSeries.coeff n (PowerSeries.degExp lam y) •
            PowerSeries.coeff m (degExpSubOneSeries lam ^ n) =
          y ^ m / (m.factorial : ℝ) := by
      intro y
      rw [← PowerSeries.coeff_subst_eq_sum_range _ hs0 m, degExp_subst_degExpSubOneSeries,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp [div_eq_mul_inv]
    simp_rw [hsum, intervalIntegral.integral_div, integral_pow]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hm1, hmf]
    ring
  · intro n _
    have hcont : Continuous fun y : ℝ ↦
        PowerSeries.coeff n (PowerSeries.degExp lam y) •
          PowerSeries.coeff m (degExpSubOneSeries lam ^ n) := by
      simp only [PowerSeries.coeff_degExp, degenerateDescFactorial_def]
      fun_prop
    exact hcont.intervalIntegrable 0 1

private noncomputable def uniformScaledPadeSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (1 : ℝ) / ((n + 2).factorial : ℝ)

private lemma isDeltaSeries_X_mul_uniformScaledPadeSeries :
    IsDeltaSeries (PowerSeries.X * uniformScaledPadeSeries) := by
  refine ⟨by simp, ?_⟩
  rw [PowerSeries.coeff_succ_X_mul, uniformScaledPadeSeries, PowerSeries.coeff_mk]
  norm_num [Nat.factorial]

private lemma probDegExpSubOne_uniformUnitMeasure_subst_degExpSubOneSeries (lam : ℝ) :
    (probDegExpSubOne id uniformUnitMeasure lam).subst (degExpSubOneSeries lam) =
      PowerSeries.X * uniformScaledPadeSeries := by
  have hs : HasSubst (degExpSubOneSeries lam) := (isDeltaSeries_degExpSubOneSeries lam).hasSubst
  rw [probDegExpSubOne_def, PowerSeries.subst_sub hs, PowerSeries.subst_one,
    degMgfSeries_uniformUnitMeasure_subst_degExpSubOneSeries]
  ext n
  cases n with
  | zero =>
    rw [map_sub, coeff_uniformShiftSeries, PowerSeries.coeff_one, ite_eq_left rfl,
      PowerSeries.coeff_zero_X_mul]
    norm_num
  | succ n =>
    rw [map_sub, coeff_uniformShiftSeries, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      sub_zero, PowerSeries.coeff_succ_X_mul, uniformScaledPadeSeries, PowerSeries.coeff_mk]

private lemma degLog_subst_degExpSubOneSeries (lam : ℝ) :
    (PowerSeries.degLog lam).subst (degExpSubOneSeries lam) = PowerSeries.X := by
  have hs := isDeltaSeries_degExpSubOneSeries lam
  have h1 := degExp_subst_degExpSubOneSeries lam 1
  rw [PowerSeries.rescale_one] at h1
  have h0 : constantCoeff (PowerSeries.degExp lam 1 - 1) = 0 := by
    simp [PowerSeries.constantCoeff_degExp]
  have hlog : (log ℝ).subst ((PowerSeries.degExp lam 1 - 1).subst (degExpSubOneSeries lam)) =
      PowerSeries.X := by
    rw [PowerSeries.subst_sub hs.hasSubst, PowerSeries.subst_one, h1]
    exact PowerSeries.subst_log_exp_sub_one ℝ
  rw [← PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h0) hs.hasSubst]
    at hlog
  have hdeg : (log ℝ).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.degLog lam := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by simpa [PowerSeries.constantCoeff_eq] using h0),
        PowerSeries.constantCoeff_log, map_zero, PowerSeries.coeff_degLog_zero]
    | succ n =>
      have hd : PowerSeries.derivative (R := ℝ)
          ((log ℝ).subst (PowerSeries.degExp lam 1 - 1)) =
          PowerSeries.derivative (R := ℝ) (PowerSeries.degLog lam) := by
        have hmul1 : (1 + PowerSeries.C lam * PowerSeries.X) *
            PowerSeries.derivative (R := ℝ) ((log ℝ).subst (PowerSeries.degExp lam 1 - 1)) = 1 := by
          have hchain := PowerSeries.derivative_subst (f := log ℝ)
            (HasSubst.of_constantCoeff_zero' h0)
          rw [PowerSeries.derivative_log] at hchain
          have hgeom_eq : (PowerSeries.mk fun k : ℕ ↦ (-1 : ℝ) ^ k) =
              PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℝ) 1 := by
            have hgeom : (PowerSeries.mk fun k : ℕ ↦ (-1 : ℝ) ^ k) *
                (1 + PowerSeries.X : PowerSeries ℝ) = 1 := by
              ext k; cases k with
              | zero => simp [mul_add]
              | succ k =>
                rw [mul_add, mul_one, map_add, mul_comm _ PowerSeries.X,
                  PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
                  ite_eq_right (Nat.succ_ne_zero k)]
                simp only [PowerSeries.coeff_mk, pow_succ]; ring
            have hinv : PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℝ) 1 *
                (1 + PowerSeries.X) = 1 :=
              PowerSeries.invOfUnit_mul _ 1 (by simp)
            have hu : IsUnit (1 + PowerSeries.X : PowerSeries ℝ) :=
              PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
            exact hu.mul_right_cancel (hgeom.trans hinv.symm)
          rw [hgeom_eq] at hchain
          have hinv : PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℝ) 1 *
              (1 + PowerSeries.X) = 1 :=
            PowerSeries.invOfUnit_mul _ 1 (by simp)
          have hinv_sub := congrArg (fun p : PowerSeries ℝ ↦ p.subst (PowerSeries.degExp lam 1 - 1))
            hinv
          rw [PowerSeries.subst_mul (HasSubst.of_constantCoeff_zero' h0),
            PowerSeries.subst_add (HasSubst.of_constantCoeff_zero' h0),
            PowerSeries.subst_one, PowerSeries.subst_X (HasSubst.of_constantCoeff_zero' h0),
            add_sub_cancel] at hinv_sub
          have hd_sub : PowerSeries.derivative (R := ℝ) (PowerSeries.degExp lam 1 - 1) =
              PowerSeries.derivative (R := ℝ) (PowerSeries.degExp lam 1) := by
            rw [map_sub, PowerSeries.derivative_one, sub_zero]
          have h1e := derivative_degExp_one lam 1
          rw [map_one, one_mul] at h1e
          calc
            (1 + PowerSeries.C lam * PowerSeries.X) *
                PowerSeries.derivative (R := ℝ) ((log ℝ).subst (PowerSeries.degExp lam 1 - 1))
              = ((PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℝ) 1).subst
                  (PowerSeries.degExp lam 1 - 1)) *
                  ((1 + PowerSeries.C lam * PowerSeries.X) *
                    PowerSeries.derivative (R := ℝ) (PowerSeries.degExp lam 1)) := by
                rw [hchain, hd_sub]; ring
            _ = ((PowerSeries.invOfUnit (1 + PowerSeries.X : PowerSeries ℝ) 1).subst
                  (PowerSeries.degExp lam 1 - 1)) * PowerSeries.degExp lam 1 := by rw [h1e]
            _ = 1 := by simpa using hinv_sub
        have hmul2 : (1 + PowerSeries.C lam * PowerSeries.X) *
            PowerSeries.derivative (R := ℝ) (PowerSeries.degLog lam) = 1 := by
          ext k
          cases k with
          | zero =>
            rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, mul_assoc,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero,
              PowerSeries.coeff_degLog_succ]
            simp
          | succ k =>
            rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, mul_assoc,
              PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
              PowerSeries.coeff_degLog_succ, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_one,
              ite_eq_right (Nat.succ_ne_zero k)]
            simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast,
              Nat.cast_add, Nat.cast_one]
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
            rw [pow_succ']
            field_simp [hk1, hk2]
            ring
        have hu_unit : IsUnit (1 + PowerSeries.C lam * PowerSeries.X) :=
          PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
        exact hu_unit.mul_left_cancel (hmul1.trans hmul2.symm)
      have hcn := congrArg (PowerSeries.coeff n) hd
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hcn
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hn1 hcn
  rwa [hdeg] at hlog

/-- For the uniform law $Y \sim U[0, 1]$, the degenerate moment-generating series satisfies
$\mathbb{E}[e_\lambda^Y(t)] \cdot D_\mathbb{R}(\lambda t) = \frac{e_\lambda(t) - 1}{t}$. -/
theorem degMgfSeries_uniformUnitMeasure_mul_rescale_daehee (lam : ℝ) :
    degMgfSeries id uniformUnitMeasure lam * PowerSeries.rescale lam (PowerSeries.daehee ℝ) =
      expShift (PowerSeries.degLog lam) := by
  have hs := isDeltaSeries_degExpSubOneSeries lam
  have hmulX :
      (degMgfSeries id uniformUnitMeasure lam * PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
          PowerSeries.X =
        expShift (PowerSeries.degLog lam) * PowerSeries.X := by
    calc
      (degMgfSeries id uniformUnitMeasure lam * PowerSeries.rescale lam (PowerSeries.daehee ℝ)) *
          PowerSeries.X
        = degMgfSeries id uniformUnitMeasure lam * PowerSeries.degLog lam := by
          rw [PowerSeries.degLog_def]; ring
      _ = (exp ℝ).subst (PowerSeries.degLog lam) - 1 := by
          have h_eq_scaled : degExpSubOneSeries lam = scaledExpSubOne lam := by
            ext n; simp [degExpSubOneSeries, scaledExpSubOne_def, div_eq_mul_inv]
          have h_left :
              (degExpSubOneSeries lam).subst (PowerSeries.degLog lam) = PowerSeries.X := by
            rw [h_eq_scaled, ← deltaInv_scaledExpSubOne lam,
              subst_deltaInv_right (scaledExpSubOne lam) (isDeltaSeries_scaledExpSubOne lam)]
          have hsub_eq :
              PowerSeries.subst (degExpSubOneSeries lam)
                (degMgfSeries id uniformUnitMeasure lam * PowerSeries.degLog lam) =
              PowerSeries.subst (degExpSubOneSeries lam)
                (PowerSeries.subst (PowerSeries.degLog lam) (exp ℝ) - 1) := by
            have hexp_sub : PowerSeries.subst (degExpSubOneSeries lam)
                (PowerSeries.subst (PowerSeries.degLog lam) (exp ℝ)) =
                PowerSeries.subst PowerSeries.X (exp ℝ) := by
              rw [PowerSeries.subst_comp_subst_apply
                  (isDeltaSeries_degLog lam).hasSubst hs.hasSubst,
                degLog_subst_degExpSubOneSeries]
            have hleft : PowerSeries.subst (degExpSubOneSeries lam)
                (degMgfSeries id uniformUnitMeasure lam * PowerSeries.degLog lam) =
                PowerSeries.subst (degExpSubOneSeries lam)
                  (degMgfSeries id uniformUnitMeasure lam) *
                  PowerSeries.subst (degExpSubOneSeries lam) (PowerSeries.degLog lam) :=
              PowerSeries.subst_mul hs.hasSubst _ _
            have hright : PowerSeries.subst (degExpSubOneSeries lam)
                (PowerSeries.subst (PowerSeries.degLog lam) (exp ℝ) - 1) =
                exp ℝ - 1 := by
              rw [PowerSeries.subst_sub hs.hasSubst, PowerSeries.subst_one, hexp_sub,
                PowerSeries.X_subst]
            rw [hleft, degMgfSeries_uniformUnitMeasure_subst_degExpSubOneSeries,
              degLog_subst_degExpSubOneSeries, hright]
            ext n
            cases n with
            | zero =>
              simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp]
            | succ n =>
              rw [mul_comm, PowerSeries.coeff_succ_X_mul, coeff_uniformShiftSeries, map_sub,
                PowerSeries.coeff_exp, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
                sub_zero]
              simp
          have hlog_sub := congrArg (fun p : PowerSeries ℝ ↦ p.subst (PowerSeries.degLog lam))
            hsub_eq
          have hA_sub :
              HasSubst (degMgfSeries id uniformUnitMeasure lam * PowerSeries.degLog lam) :=
            HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_degLog])
          have hB_sub : HasSubst ((exp ℝ).subst (PowerSeries.degLog lam) - 1) :=
            HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_subst_exp])
          rwa [PowerSeries.subst_comp_subst_apply hs.hasSubst (isDeltaSeries_degLog lam).hasSubst,
            PowerSeries.subst_comp_subst_apply hs.hasSubst (isDeltaSeries_degLog lam).hasSubst,
            h_left, PowerSeries.X_subst, PowerSeries.X_subst] at hlog_sub
      _ = expShift (PowerSeries.degLog lam) * PowerSeries.X := by
          rw [mul_comm, X_mul_expShift (PowerSeries.constantCoeff_degLog lam)]
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) hmulX
  rwa [mul_comm _ PowerSeries.X, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at hn

/-- At $\lambda = 0$, the degenerate moment-generating series of $Y \sim U[0, 1]$ equals
$\mathrm{expShift}(\log_0(1 + t)) = \frac{e^t - 1}{t}$. -/
theorem degMgfSeries_uniformUnitMeasure_zero :
    degMgfSeries id uniformUnitMeasure 0 = expShift (PowerSeries.degLog 0) := by
  have h := degMgfSeries_uniformUnitMeasure_mul_rescale_daehee 0
  have h0 : PowerSeries.rescale (0 : ℝ) (PowerSeries.daehee ℝ) = 1 := by
    ext n; cases n <;> simp
  rwa [h0, mul_one] at h

/-- Multinomial expansion of $S_{1,\lambda}^Y(n, 1)$ for the uniform random variable
$Y \sim U[0, 1]$ (Section 3, Example (a), lines 459–467 of `arXiv:2602.00467v1`). -/
theorem probDegStirlingFirst_uniformUnitMeasure_one (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    probDegStirlingFirst id uniformUnitMeasure lam integral_id_uniformUnitMeasure_ne_zero n 1 =
      (2 : ℝ) ^ n * ∑ m ∈ Finset.range n, ((n - 1).choose m : ℝ) *
        (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m,
          (Nat.multinomial Finset.univ j : ℝ) * ∏ i : Fin n, (bernoulliPadeTwo (j i) : ℝ)) *
        lam ^ (n - m - 1) := by
  let h : PowerSeries ℝ := PowerSeries.X * uniformScaledPadeSeries
  have hh : IsDeltaSeries h := isDeltaSeries_X_mul_uniformScaledPadeSeries
  have hlog : probDegLog id uniformUnitMeasure lam integral_id_uniformUnitMeasure_ne_zero =
      (degExpSubOneSeries lam).subst (deltaInv h hh) := by
    rw [probDegLog_def, deltaInv_eq_iff _
      (isDeltaSeries_subst (isDeltaSeries_degExpSubOneSeries lam)
        (isDeltaSeries_deltaInv h hh)).hasSubst,
      ← PowerSeries.subst_comp_subst_apply
        (isDeltaSeries_degExpSubOneSeries lam).hasSubst
        (isDeltaSeries_deltaInv h hh).hasSubst,
      probDegExpSubOne_uniformUnitMeasure_subst_degExpSubOneSeries]
    exact subst_deltaInv_right h hh
  let uR : PowerSeries ℝ :=
    PowerSeries.C (1 / 2 : ℝ) * bernoulliPadeTwoDenom.map (algebraMap ℚ ℝ)
  have huR_eq : uniformScaledPadeSeries = uR := by
    ext k
    rw [uniformScaledPadeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, bernoulliPadeTwoDenom, PowerSeries.coeff_mk]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    ring
  have huR : IsUnit uR := by
    rw [← huR_eq]
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uniformScaledPadeSeries,
        PowerSeries.coeff_mk]
      norm_num [Nat.factorial])
  have hshift_h : shiftDivX h = uR := by
    ext k
    rw [coeff_shiftDivX, show h = PowerSeries.X * uR by simp [h, huR_eq],
      PowerSeries.coeff_succ_X_mul]
  have hinv_uR : invShiftDivX h hh =
      PowerSeries.C (2 : ℝ) * bernoulliPadeTwoSeries.map (algebraMap ℚ ℝ) := by
    have hmul : shiftDivX h *
        (PowerSeries.C (2 : ℝ) * bernoulliPadeTwoSeries.map (algebraMap ℚ ℝ)) = 1 := by
      rw [hshift_h]
      calc
        uR * (PowerSeries.C (2 : ℝ) * bernoulliPadeTwoSeries.map (algebraMap ℚ ℝ))
          = (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (2 : ℝ)) *
              (bernoulliPadeTwoDenom * bernoulliPadeTwoSeries).map (algebraMap ℚ ℝ) := by
            rw [map_mul]; ring
        _ = 1 := by
          rw [bernoulliPadeTwoDenom_mul_bernoulliPadeTwoSeries, map_one, ← map_mul]
          norm_num
    exact (isUnit_shiftDivX hh).mul_left_cancel ((isUnit_shiftDivX hh).mul_val_inv.trans hmul.symm)
  have hcoeff_log := lagrange_inversion_coeff h hh (degExpSubOneSeries lam) hn
  rw [← hlog, derivative_degExpSubOneSeries, hinv_uR, mul_pow, ← map_pow PowerSeries.C,
    ← map_pow (PowerSeries.map (algebraMap ℚ ℝ))] at hcoeff_log
  have hS1 : probDegStirlingFirst id uniformUnitMeasure lam
      integral_id_uniformUnitMeasure_ne_zero n 1 =
      ((n - 1).factorial : ℝ) *
        ((n : ℝ) * PowerSeries.coeff n
          (probDegLog id uniformUnitMeasure lam integral_id_uniformUnitMeasure_ne_zero)) := by
    rw [probDegStirlingFirst_def, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      Rat.smul_def, Rat.cast_natCast]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    ring
  rw [hS1, hcoeff_log, ← mul_assoc (n : ℝ),
    show (n : ℝ) * algebraMap ℚ ℝ (1 / (n : ℚ)) = 1 by
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      field_simp [hn0],
    one_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    show n - 1 + 1 = n by omega, ← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  dsimp only
  have hmn : m ≤ n - 1 := Nat.lt_succ_iff.mp (by rw [Finset.mem_range] at hm; omega)
  have hsub_refl : n - 1 - (n - 1 - m) = m := Nat.sub_sub_self hmn
  rw [hsub_refl]
  have hpow_prod : bernoulliPadeTwoSeries ^ n =
      ∏ _ : Fin n, bernoulliPadeTwoSeries := by simp
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, hpow_prod, PowerSeries.coeff_prod]
  have hprod_fin :
      (m.factorial : ℝ) *
          algebraMap ℚ ℝ
            (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) m,
              ∏ i : Fin n, PowerSeries.coeff (l i) bernoulliPadeTwoSeries) =
        ∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m,
          (Nat.multinomial Finset.univ j : ℝ) * ∏ i : Fin n, (bernoulliPadeTwo (j i) : ℝ) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun l _ i ↦ l i) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_finsuppAntidiag] at hl
      exact Finset.mem_piAntidiag.mpr ⟨hl.1, fun i _ ↦ Finset.mem_univ i⟩
    · intro l₁ _ l₂ _ h12
      ext i; exact congrFun h12 i
    · intro j hj
      rw [Finset.mem_piAntidiag] at hj
      refine ⟨Finsupp.equivFunOnFinite.symm j, ?_, funext fun i ↦ rfl⟩
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨hj.1, fun i _ ↦ Finset.mem_univ i⟩
    · intro l hl
      rw [Finset.mem_finsuppAntidiag] at hl
      have hspec : (∏ i : Fin n, ((l i).factorial : ℚ)) *
          (Nat.multinomial Finset.univ (fun i ↦ l i) : ℚ) = (m.factorial : ℚ) := by
        exact_mod_cast (by rw [Nat.multinomial_spec, hl.1] :
          (∏ i : Fin n, (l i).factorial) * Nat.multinomial Finset.univ (fun i ↦ l i) =
            m.factorial)
      have hp0 : (∏ i : Fin n, ((l i).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l i))
      simp_rw [coeff_bernoulliPadeTwoSeries]
      rw [Finset.prod_div_distrib, map_div₀, map_prod, map_prod]
      simp only [eq_ratCast, Rat.cast_natCast]
      have hspec_r : (∏ i : Fin n, ((l i).factorial : ℝ)) *
          (Nat.multinomial Finset.univ (fun i ↦ l i) : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast hspec
      have hp0_r : (∏ i : Fin n, ((l i).factorial : ℝ)) ≠ 0 := by exact_mod_cast hp0
      rw [← hspec_r]
      field_simp [hp0_r]
  have hchoose : ((n - 1).factorial : ℝ) * (1 / ((n - 1 - m).factorial : ℝ)) =
      ((n - 1).choose m : ℝ) * (m.factorial : ℝ) := by
    have hch : ((n - 1).choose m : ℝ) * (m.factorial : ℝ) * ((n - 1 - m).factorial : ℝ) =
        ((n - 1).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hsub0 : ((n - 1 - m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hsub0]
    linarith
  have hsub_eq : n - 1 - m = n - m - 1 := Nat.sub_right_comm n 1 m
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  calc
    ((n - 1).factorial : ℝ) *
        (lam ^ (n - 1 - m) * (1 / ((n - 1 - m).factorial : ℝ)) *
          ((2 : ℝ) ^ n *
            algebraMap ℚ ℝ
              (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) m,
                ∏ i : Fin n, PowerSeries.coeff (l i) bernoulliPadeTwoSeries)))
      = (2 : ℝ) ^ n *
          (((n - 1).factorial : ℝ) * (1 / ((n - 1 - m).factorial : ℝ))) *
          algebraMap ℚ ℝ
            (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) m,
              ∏ i : Fin n, PowerSeries.coeff (l i) bernoulliPadeTwoSeries) *
          lam ^ (n - 1 - m) := by ring
    _ = (2 : ℝ) ^ n * ((n - 1).choose m : ℝ) *
          ((m.factorial : ℝ) *
            algebraMap ℚ ℝ
              (∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) m,
                ∏ i : Fin n, PowerSeries.coeff (l i) bernoulliPadeTwoSeries)) *
          lam ^ (n - m - 1) := by rw [hchoose, hsub_eq]; ring
    _ = (2 : ℝ) ^ n * (((n - 1).choose m : ℝ) *
          (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m,
            (Nat.multinomial Finset.univ j : ℝ) * ∏ i : Fin n, (bernoulliPadeTwo (j i) : ℝ)) *
          lam ^ (n - m - 1)) := by rw [hprod_fin]; ring

/-- Generating-series expansion of $\log_\lambda^Y(1 + t)$ for the uniform random variable
$Y \sim U[0, 1]$ (Section 3, Example `(a)`, lines 460–463 of `arXiv:2602.00467v1`). -/
theorem probDegLog_uniformUnitMeasure_eq_expGenSeries (lam : ℝ) :
    probDegLog id uniformUnitMeasure lam integral_id_uniformUnitMeasure_ne_zero =
      PowerSeries.expGenSeries fun n ↦
        (2 : ℝ) ^ n * ∑ m ∈ Finset.range n, ((n - 1).choose m : ℝ) *
          (∑ j ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) m,
            (Nat.multinomial Finset.univ j : ℝ) * ∏ i : Fin n, (bernoulliPadeTwo (j i) : ℝ)) *
          lam ^ (n - m - 1) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_probDegLog,
      PowerSeries.coeff_expGenSeries_zero]
  | succ n =>
    rw [PowerSeries.coeff_expGenSeries_succ,
      ← probDegStirlingFirst_uniformUnitMeasure_one lam (Nat.succ_pos n),
      probDegStirlingFirst_def, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      Rat.smul_def, Rat.cast_natCast, ← mul_assoc]
    simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))), one_mul]

end UniformExample

end Papers.arxiv_2602_00467
