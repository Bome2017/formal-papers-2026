module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_30347.RingStructure

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bulk Spanning-Tree Weight and Large-Curvature $1/\lambda$ Expansion

Formalizes the one-ring wheel renewal model, the closed-form large-curvature intercept
$\mu_{\mathrm{wheel}}(0) = \frac{3}{2} - \frac{2\pi}{3\sqrt{3}}$, the outer-ring bridging
probability $\beta(p)$ and inner-ring overcount constant $B_1$, the palindromic sextic reduction
and irreducibility of its reduced cubic over $\mathbb{Q}$, and the derived large-curvature
expansions and tight rational bounds for $\mu(q)$ and $H_1/V$ from Sections 4.3 and 4.4 of
`arXiv:2609.30347v1`.

## Main declarations

* `expectedWheelComponents`, `wheelIntegrand`, `tendsto_expectedWheelComponents_div`, `muWheel`:
  finite-ring component expectation, renewal integrand $c(p; \alpha)$, infinite-ring limit
  $c(p; \alpha)$ as $r \to \infty$, and bulk integral $\mu_{\mathrm{wheel}}(\alpha)$.
* `muWheel_zero_eq`, `muWheel_zero_bounds`: exact evaluation
  $\mu_{\mathrm{wheel}}(0) = \frac{3}{2} - \frac{2\pi}{3\sqrt{3}}$ and tight rational enclosure
  $0.29079 < \mu_{\mathrm{wheel}}(0) < 0.29081$.
* `bridgingProb`, `bridgingProb_eq_geometric_sum`, `effRimProb`, `cEff`,
  `wheelIntegrand_zero_sub_cEff_eq`, `bridgeCorrectionB1`, `bridgeCorrectionB1_pos`,
  `bridgeCorrectionB1_bounds`, `sexticDen_eq_mul_cubic`, `b1ReducedCubic_irreducible`: outer-ring
  bridging probability $\beta(p)$, geometric-series derivation, effective rim probability
  $p_{\mathrm{eff}}$, rational form of $c(p;0) - c_{\mathrm{eff}}(p)$, positivity and numerical
  bounds $0.04702 < B_1 < 0.04723$, palindromic reduction of the sextic denominator in $p + p^{-1}$,
  and $\mathbb{Q}$-irreducibility of the reduced cubic $X^3 - 3X^2 + 2X + 1$.
* `muDerived`, `h1Derived`, `continuousAt_muWheel_zero`, `tendsto_muDerived`, `tendsto_h1Derived`,
  `h1Derived_limit_bounds`: continuity of $\mu_{\mathrm{wheel}}$ at $0$, large-curvature
  asymptotics $\mu_{\mathrm{derived}}(q) \to \frac{3}{2} - \frac{2\pi}{3\sqrt{3}}$ and
  $(H_1/V)_{\mathrm{derived}}(q) \to \frac{5}{4} - \frac{2\pi}{3\sqrt{3}}$ as $q \to \infty$, and
  tight rational enclosure $0.04079 < \frac{5}{4} - \frac{2\pi}{3\sqrt{3}} < 0.04081$.

## Source correspondence

* `curvature-percolation-homology.tex`, Sections 4.3 and 4.4, including `\label{eq:wheel}`, and
  `\label{eq:h1-derived}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology MeasureTheory intervalIntegral

/-! ### 1. One-Ring Wheel Renewal Model -/

/-- Expected number of new connected components contributed by a cycle of length $r$ in the
one-ring wheel renewal model, where rim edges are present with probability $p$
and each vertex independently lacks an inward spoke with probability $s$. -/
noncomputable def expectedWheelComponents (r : ℕ) (p s : ℝ) : ℝ :=
  (r : ℝ) * (∑ k ∈ Finset.Icc 1 (r - 1), (1 - p) ^ 2 * p ^ (k - 1) * s ^ k) +
    (r : ℝ) * (1 - p) * p ^ (r - 1) * s ^ r + p ^ r * s ^ r

@[simp]
theorem expectedWheelComponents_apply (r : ℕ) (p s : ℝ) :
    expectedWheelComponents r p s =
      (r : ℝ) * (∑ k ∈ Finset.Icc 1 (r - 1), (1 - p) ^ 2 * p ^ (k - 1) * s ^ k) +
        (r : ℝ) * (1 - p) * p ^ (r - 1) * s ^ r + p ^ r * s ^ r := by
  unfold expectedWheelComponents; rfl

/-- Per-vertex component density $c(p; \alpha)$ in the one-ring wheel renewal model:
$$c(p; \alpha) = \frac{(1 - p)^3 (1 - \alpha p)}{1 - p(1 - p)(1 - \alpha p)}.$$ -/
noncomputable def wheelIntegrand (α p : ℝ) : ℝ :=
  (1 - p) ^ 3 * (1 - α * p) / (1 - p * (1 - p) * (1 - α * p))

@[simp]
theorem wheelIntegrand_apply (α p : ℝ) :
    wheelIntegrand α p = (1 - p) ^ 3 * (1 - α * p) / (1 - p * (1 - p) * (1 - α * p)) := by
  unfold wheelIntegrand; rfl

private lemma geom_sum_range_mul (x : ℝ) (m : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range m, x ^ j) = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma expectedWheelComponents_succ_div (m : ℕ) (p s : ℝ) (h : 1 - p * s ≠ 0) :
    expectedWheelComponents (m + 1) p s / ((m + 1 : ℕ) : ℝ) =
      ((1 - p) ^ 2 * s + (1 - p) * (1 - s) * (p * s) ^ (m + 1)) / (1 - p * s) +
        (p * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum :
      (∑ k ∈ Finset.Icc 1 m, (1 - p) ^ 2 * p ^ (k - 1) * s ^ k) =
        (1 - p) ^ 2 * s * (∑ j ∈ Finset.range m, (p * s) ^ j) := by
    have hbij :
        ∑ k ∈ Finset.Icc 1 m, (1 - p) ^ 2 * p ^ (k - 1) * s ^ k =
          ∑ j ∈ Finset.range m, (1 - p) ^ 2 * p ^ j * s ^ (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ hEq
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc]
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [expectedWheelComponents_apply, Nat.add_sub_cancel, hsum]
  have hgeom := geom_sum_range_mul (p * s) m
  have halg :
      (1 - p * s) *
          ((1 - p) ^ 2 * s * (∑ j ∈ Finset.range m, (p * s) ^ j) +
            (1 - p) * p ^ m * s ^ (m + 1)) =
        (1 - p) ^ 2 * s + (1 - p) * (1 - s) * (p * s) ^ (m + 1) := by
    calc (1 - p * s) *
            ((1 - p) ^ 2 * s * (∑ j ∈ Finset.range m, (p * s) ^ j) +
              (1 - p) * p ^ m * s ^ (m + 1))
        = (1 - p) ^ 2 * s * ((1 - p * s) * (∑ j ∈ Finset.range m, (p * s) ^ j)) +
            (1 - p * s) * (1 - p) * p ^ m * s ^ (m + 1) := by ring
      _ = (1 - p) ^ 2 * s * (1 - (p * s) ^ m) +
            (1 - p * s) * (1 - p) * p ^ m * s ^ (m + 1) := by rw [hgeom]
      _ = (1 - p) ^ 2 * s + (1 - p) * (1 - s) * (p * s) ^ (m + 1) := by ring
  field_simp [hm1, h]
  linear_combination ((m + 1 : ℕ) : ℝ) * halg

/-- Infinite-ring limit of the one-ring wheel renewal model: for
$0 \le p < 1$ and $0 \le \alpha \le 1$, the expected number of new components per vertex
converges to $c(p; \alpha)$ as the ring length $r \to \infty$. -/
theorem tendsto_expectedWheelComponents_div {p α : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Tendsto (fun r : ℕ ↦ expectedWheelComponents r p ((1 - p) * (1 - α * p)) / (r : ℝ))
      atTop (𝓝 (wheelIntegrand α p)) := by
  set s : ℝ := (1 - p) * (1 - α * p)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have h1p_le : 1 - p ≤ 1 := by linarith
  have hαp_nonneg : 0 ≤ α * p := mul_nonneg hα₀ hp₀
  have hαp_le : α * p ≤ p := by nlinarith
  have h1αp_pos : 0 < 1 - α * p := by linarith
  have h1αp_le : 1 - α * p ≤ 1 := by linarith
  have hs_nonneg : 0 ≤ s := mul_nonneg (le_of_lt h1p_pos) (le_of_lt h1αp_pos)
  have hs_le : s ≤ 1 := by
    calc s = (1 - p) * (1 - α * p) := rfl
      _ ≤ 1 * 1 := mul_le_mul h1p_le h1αp_le (le_of_lt h1αp_pos) zero_le_one
      _ = 1 := one_mul 1
  have hps_nonneg : 0 ≤ p * s := mul_nonneg hp₀ hs_nonneg
  have hps_lt : p * s < 1 := by
    calc p * s ≤ p * 1 := mul_le_mul_of_nonneg_left hs_le hp₀
      _ = p := mul_one p
      _ < 1 := hp₁
  have hden : 1 - p * s ≠ 0 := ne_of_gt (sub_pos.mpr hps_lt)
  have hpow : Tendsto (fun r : ℕ ↦ (p * s) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hps_nonneg hps_lt
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun r : ℕ ↦ (p * s) ^ r / (r : ℝ)) atTop (𝓝 (0 * 0)) := by
    simpa only [div_eq_mul_inv] using hpow.mul hinv
  have hlim :
      Tendsto (fun r : ℕ ↦
        ((1 - p) ^ 2 * s + (1 - p) * (1 - s) * (p * s) ^ r) / (1 - p * s) +
          (p * s) ^ r / (r : ℝ))
        atTop (𝓝 (((1 - p) ^ 2 * s + (1 - p) * (1 - s) * 0) / (1 - p * s) + 0 * 0)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)).div_const (1 - p * s)).add hdiv
  have htarget :
      ((1 - p) ^ 2 * s + (1 - p) * (1 - s) * 0) / (1 - p * s) + 0 * 0 = wheelIntegrand α p := by
    rw [wheelIntegrand_apply]
    dsimp only [s]
    ring
  rw [htarget] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with r hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact (expectedWheelComponents_succ_div m p s hden).symm

/-- One-ring wheel contribution $\mu_{\mathrm{wheel}}(\alpha) = \int_0^1 c(p; \alpha)\,dp$ to the
bulk minimum-spanning-tree weight per vertex. -/
noncomputable def muWheel (α : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, wheelIntegrand α p

theorem muWheel_apply (α : ℝ) : muWheel α = ∫ p in (0 : ℝ)..1, wheelIntegrand α p := by
  unfold muWheel; rfl

/-! ### 2. Closed-Form Large-Curvature Intercept -/

private lemma quad_den_pos (p : ℝ) : 0 < p ^ 2 - p + 1 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

private lemma wheelIntegrand_zero_eq (p : ℝ) :
    wheelIntegrand 0 p = (2 - p) - 1 / ((p - 1 / 2) ^ 2 + 3 / 4) := by
  rw [wheelIntegrand_apply]
  have h0 : 1 - p * (1 - p) * (1 - 0 * p) = 1 - p + p ^ 2 := by ring
  rw [h0]
  have h1 : 1 - p + p ^ 2 ≠ 0 := by
    have hpos := quad_den_pos p
    linarith
  have h2 : (p - 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_wheelAntideriv (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 2 * t - t ^ 2 / 2 - (2 / Real.sqrt 3) * Real.arctan ((2 * t - 1) / Real.sqrt 3))
      (wheelIntegrand 0 x) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - t ^ 2 / 2) (2 - x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * x + x * 1) x := by
      convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
      · ext t
        simp [sq]
      · rfl
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((1 * x + x * 1) / 2) x := hsq.div_const 2
    convert h1.sub h2 using 1
    ring
  have harg : HasDerivAt (fun t : ℝ ↦ (2 * t - 1) / Real.sqrt 3) (2 / Real.sqrt 3) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) (2 * 1) x :=
      ((hasDerivAt_id x).const_mul 2).sub_const 1
    convert h1.div_const (Real.sqrt 3) using 1
    ring
  have harc :
      HasDerivAt (fun t : ℝ ↦ (2 / Real.sqrt 3) * Real.arctan ((2 * t - 1) / Real.sqrt 3))
        ((2 / Real.sqrt 3) *
          ((1 / (1 + ((2 * x - 1) / Real.sqrt 3) ^ 2)) * (2 / Real.sqrt 3))) x :=
    ((Real.hasDerivAt_arctan ((2 * x - 1) / Real.sqrt 3)).comp x harg).const_mul (2 / Real.sqrt 3)
  convert hlin.sub harc using 1
  rw [wheelIntegrand_zero_eq x]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden1 : 1 + ((2 * x - 1) / Real.sqrt 3) ^ 2 ≠ 0 := by positivity
  have hden2 : (x - 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by positivity
  field_simp [hsqrt3, hden1, hden2]
  rw [hsq3]
  ring

private lemma arctan_one_div_sqrt_three : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
  rw [← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Closed-form large-curvature limit of the one-ring wheel integral:
$$\mu_{\mathrm{wheel}}(0) = \frac{3}{2} - \frac{2\pi}{3\sqrt{3}}.$$ -/
theorem muWheel_zero_eq : muWheel 0 = 3 / 2 - 2 * Real.pi / (3 * Real.sqrt 3) := by
  rw [muWheel_apply]
  have hcont : Continuous (wheelIntegrand 0) := by
    rw [funext wheelIntegrand_zero_eq]
    refine (continuous_const.sub continuous_id).sub (continuous_const.div ?_ ?_)
    · exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
    · intro x
      positivity
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_wheelAntideriv x) (hcont.intervalIntegrable 0 1)
  rw [hftc]
  have h1 : (2 * (1 : ℝ) - 1) / Real.sqrt 3 = 1 / Real.sqrt 3 := by ring
  have h0 : (2 * (0 : ℝ) - 1) / Real.sqrt 3 = -(1 / Real.sqrt 3) := by ring
  rw [h1, h0, Real.arctan_neg, arctan_one_div_sqrt_three]
  ring

/-- Tight rational bounds matching the decimal expansion
$\mu_{\mathrm{wheel}}(0) = 0.290800\ldots$. -/
theorem muWheel_zero_bounds :
    29079 / 100000 < muWheel 0 ∧ muWheel 0 < 29081 / 100000 := by
  have hsqrt_lo : (173205 / 100000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 3 < 173206 / 100000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_pos : 0 < 3 * Real.sqrt 3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [muWheel_zero_eq, lt_sub_comm, div_lt_iff₀ hsqrt_pos]
    linarith [Real.pi_lt_d6]
  · rw [muWheel_zero_eq, sub_lt_comm, lt_div_iff₀ hsqrt_pos]
    linarith [Real.pi_gt_d6]

/-! ### 3. Outer-Ring Bridging Probability and Overcount Constant $B_1$ -/

/-- Outer-ring bridging probability $\beta(p) = \bigl(\frac{p}{1 - p + p^2}\bigr)^2$ that an
absent rim edge on an inner ring is bridged through its common $v$-type child on the next ring. -/
noncomputable def bridgingProb (p : ℝ) : ℝ :=
  (p / (1 - p + p ^ 2)) ^ 2

@[simp]
theorem bridgingProb_apply (p : ℝ) : bridgingProb p = (p / (1 - p + p ^ 2)) ^ 2 := by
  unfold bridgingProb; rfl

/-- Geometric-series derivation of the outer-ring bridging probability:
for $0 \le p < 1$,
$$\Bigl(\sum_{L=0}^{\infty} (1 - p) p^L \bigl(1 - (1 - p)^{L+1}\bigr)\Bigr)^2 = \beta(p).$$ -/
theorem bridgingProb_eq_geometric_sum {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' L : ℕ, (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1))) ^ 2 = bridgingProb p := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have h1p_le : 1 - p ≤ 1 := by linarith
  have hq_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp₀ (le_of_lt h1p_pos)
  have hq_lt : p * (1 - p) < 1 := by
    calc p * (1 - p) ≤ p * 1 := mul_le_mul_of_nonneg_left h1p_le hp₀
      _ = p := mul_one p
      _ < 1 := hp₁
  have hs1 : Summable (fun L : ℕ ↦ (1 - p) * p ^ L) :=
    (hasSum_geometric_of_lt_one hp₀ hp₁).summable.mul_left (1 - p)
  have hs2 : Summable (fun L : ℕ ↦ (1 - p) ^ 2 * (p * (1 - p)) ^ L) :=
    (hasSum_geometric_of_lt_one hq_nonneg hq_lt).summable.mul_left ((1 - p) ^ 2)
  have hrewrite :
      (fun L : ℕ ↦ (1 - p) * p ^ L * (1 - (1 - p) ^ (L + 1))) =
        (fun L : ℕ ↦ (1 - p) * p ^ L - (1 - p) ^ 2 * (p * (1 - p)) ^ L) := by
    ext L
    rw [mul_pow]
    ring
  rw [hrewrite, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one hp₀ hp₁, tsum_geometric_of_lt_one hq_nonneg hq_lt,
    bridgingProb_apply]
  have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p_pos
  have hq_ne : 1 - p * (1 - p) ≠ 0 := ne_of_gt (sub_pos.mpr hq_lt)
  have hden_ne : 1 - p + p ^ 2 ≠ 0 := by
    have hpos := quad_den_pos p
    linarith
  have hlin :
      (1 - p) * (1 - p)⁻¹ - (1 - p) ^ 2 * (1 - p * (1 - p))⁻¹ = p / (1 - p + p ^ 2) := by
    field_simp [h1p_ne, hq_ne, hden_ne]
    ring
  rw [hlin]

/-- Effective rim connectivity probability $p_{\mathrm{eff}}(p) = p + (1 - p)\beta(p)$ on an
inner ring. -/
noncomputable def effRimProb (p : ℝ) : ℝ :=
  p + (1 - p) * bridgingProb p

@[simp]
theorem effRimProb_apply (p : ℝ) : effRimProb p = p + (1 - p) * bridgingProb p := by
  unfold effRimProb; rfl

/-- Effective per-vertex component density $c_{\mathrm{eff}}(p)$ on an inner ring with rim
connectivity $p_{\mathrm{eff}}(p)$ and spoke probability $p$. -/
noncomputable def cEff (p : ℝ) : ℝ :=
  (1 - effRimProb p) ^ 2 * (1 - p) / (1 - effRimProb p * (1 - p))

@[simp]
theorem cEff_apply (p : ℝ) :
    cEff p = (1 - effRimProb p) ^ 2 * (1 - p) / (1 - effRimProb p * (1 - p)) := by
  unfold cEff; rfl

private lemma sextic_den_pos (p : ℝ) :
    0 < p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 := by
  have hid :
      p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 =
        (p - 1 / 2) ^ 2 * ((p ^ 2 - p + 7 / 8) ^ 2 + 115 / 64) + 23 / 64 := by ring
  rw [hid]
  positivity

/-- Exact rational-function identity for the inner-ring overcount integrand:
$$c(p; 0) - c_{\mathrm{eff}}(p) =
\frac{p^2(1 - p)^3(p^4 - p^3 + p^2 - p + 1)}{(p^2 - p + 1)^2
(p^6 - 3p^5 + 5p^4 - 5p^3 + 5p^2 - 3p + 1)}.$$ -/
theorem wheelIntegrand_zero_sub_cEff_eq (p : ℝ) :
    wheelIntegrand 0 p - cEff p =
      p ^ 2 * (1 - p) ^ 3 * (p ^ 4 - p ^ 3 + p ^ 2 - p + 1) /
        ((p ^ 2 - p + 1) ^ 2 *
          (p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1)) := by
  rw [wheelIntegrand_apply, cEff_apply, effRimProb_apply, bridgingProb_apply]
  have h0 : 1 - p * (1 - p) * (1 - 0 * p) = 1 - p + p ^ 2 := by ring
  have hq_eq : p ^ 2 - p + 1 = 1 - p + p ^ 2 := by ring
  rw [h0, hq_eq]
  have hq : 1 - p + p ^ 2 ≠ 0 := by
    have hpos := quad_den_pos p
    linarith
  have hs : p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 ≠ 0 :=
    ne_of_gt (sextic_den_pos p)
  have hceff_den :
      1 - (p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2) * (1 - p) ≠ 0 := by
    intro hzero
    have hmul := congrArg (fun x ↦ x * (1 - p + p ^ 2) ^ 2) hzero
    rw [zero_mul] at hmul
    have hid :
        (1 - (p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2) * (1 - p)) * (1 - p + p ^ 2) ^ 2 =
          p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 := by
      field_simp [hq]
      ring
    rw [hid] at hmul
    exact hs hmul
  have hcEff_simp :
      (1 - (p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2)) ^ 2 * (1 - p) /
          (1 - (p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2) * (1 - p)) =
        ((1 - p) ^ 7 * (p ^ 2 + 1) ^ 2) /
          ((1 - p + p ^ 2) ^ 2 *
            (p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1)) := by
    rw [div_eq_div_iff hceff_den (mul_ne_zero (pow_ne_zero 2 hq) hs)]
    field_simp [hq]
    ring
  rw [hcEff_simp, div_sub_div _ _ hq (mul_ne_zero (pow_ne_zero 2 hq) hs),
    div_eq_div_iff (mul_ne_zero hq (mul_ne_zero (pow_ne_zero 2 hq) hs))
      (mul_ne_zero (pow_ne_zero 2 hq) hs)]
  ring

/-- Inner-ring bridging overcount constant:
$$B_1 = \int_0^1 \bigl[c(p; 0) - c_{\mathrm{eff}}(p)\bigr]\,dp.$$ -/
noncomputable def bridgeCorrectionB1 : ℝ :=
  ∫ p in (0 : ℝ)..1, (wheelIntegrand 0 p - cEff p)

theorem bridgeCorrectionB1_apply :
    bridgeCorrectionB1 = ∫ p in (0 : ℝ)..1, (wheelIntegrand 0 p - cEff p) := by
  unfold bridgeCorrectionB1; rfl

private def b1Num (p : ℝ) : ℝ :=
  p ^ 2 * (1 - p) ^ 3 * (p ^ 4 - p ^ 3 + p ^ 2 - p + 1)

private def b1Den (p : ℝ) : ℝ :=
  (p ^ 2 - p + 1) ^ 2 * (p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1)

private lemma b1Den_pos (p : ℝ) : 0 < b1Den p :=
  mul_pos (sq_pos_of_pos (quad_den_pos p)) (sextic_den_pos p)

private lemma continuous_wheelIntegrand_zero_sub_cEff :
    Continuous (fun p : ℝ ↦ wheelIntegrand 0 p - cEff p) := by
  have hfun : (fun p : ℝ ↦ wheelIntegrand 0 p - cEff p) = fun p ↦ b1Num p / b1Den p := by
    ext p
    exact wheelIntegrand_zero_sub_cEff_eq p
  rw [hfun]
  refine Continuous.div ?_ ?_ (fun p ↦ ne_of_gt (b1Den_pos p))
  · unfold b1Num; fun_prop
  · unfold b1Den; fun_prop

private def quadApprox (m v d c p : ℝ) : ℝ :=
  v + d * (p - m) + c * (p - m) ^ 2

private lemma integral_quadApprox {a b m v d c : ℝ} (hm : m = (a + b) / 2) :
    ∫ p in a..b, quadApprox m v d c p = v * (b - a) + c * (b - a) ^ 3 / 12 := by
  have hderiv :
      ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ v * t + d * (t - m) ^ 2 / 2 + c * (t - m) ^ 3 / 3)
          (quadApprox m v d c x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ v * t) (v * 1) x := (hasDerivAt_id x).const_mul v
    have hsub : HasDerivAt (fun t : ℝ ↦ t - m) 1 x := (hasDerivAt_id x).sub_const m
    have hsq : HasDerivAt (fun t : ℝ ↦ (t - m) ^ 2) (1 * (x - m) + (x - m) * 1) x := by
      convert hsub.mul hsub using 1
      ext t
      simp [sq]
    have hcube :
        HasDerivAt (fun t : ℝ ↦ (t - m) ^ 3)
          (1 * (x - m) ^ 2 + (x - m) * (1 * (x - m) + (x - m) * 1)) x := by
      have hp3 : (fun t : ℝ ↦ (t - m) ^ 3) = (fun t : ℝ ↦ (t - m) * (t - m) ^ 2) := by
        ext t; ring
      rw [hp3]
      exact hsub.mul hsq
    have h2 : HasDerivAt (fun t : ℝ ↦ d * (t - m) ^ 2 / 2)
        (d * (1 * (x - m) + (x - m) * 1) / 2) x := (hsq.const_mul d).div_const 2
    have h3 : HasDerivAt (fun t : ℝ ↦ c * (t - m) ^ 3 / 3)
        (c * (1 * (x - m) ^ 2 + (x - m) * (1 * (x - m) + (x - m) * 1)) / 3) x :=
      (hcube.const_mul c).div_const 3
    convert (h1.add h2).add h3 using 1
    unfold quadApprox
    ring
  have hcont : Continuous (quadApprox m v d c) := by
    unfold quadApprox; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b), hm]
  ring

private def bernstein10 (a b c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 p : ℝ) : ℝ :=
  c0 * (b - p) ^ 10 + c1 * (p - a) * (b - p) ^ 9 + c2 * (p - a) ^ 2 * (b - p) ^ 8 +
    c3 * (p - a) ^ 3 * (b - p) ^ 7 + c4 * (p - a) ^ 4 * (b - p) ^ 6 +
    c5 * (p - a) ^ 5 * (b - p) ^ 5 + c6 * (p - a) ^ 6 * (b - p) ^ 4 +
    c7 * (p - a) ^ 7 * (b - p) ^ 3 + c8 * (p - a) ^ 8 * (b - p) ^ 2 +
    c9 * (p - a) ^ 9 * (b - p) + c10 * (p - a) ^ 10

private lemma bernstein10_nonneg {a b c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 p : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (hc5 : 0 ≤ c5) (hc6 : 0 ≤ c6) (hc7 : 0 ≤ c7) (hc8 : 0 ≤ c8) (hc9 : 0 ≤ c9)
    (hc10 : 0 ≤ c10) (hp : p ∈ Set.Icc a b) :
    0 ≤ bernstein10 a b c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 p := by
  have hpa : 0 ≤ p - a := sub_nonneg.mpr hp.1
  have hbp : 0 ≤ b - p := sub_nonneg.mpr hp.2
  unfold bernstein10
  positivity

private lemma subinterval_b1_bounds {a b m v d clo chi L H : ℝ}
    (hab : a ≤ b) (hm : m = (a + b) / 2)
    (blo0 blo1 blo2 blo3 blo4 blo5 blo6 blo7 blo8 blo9 blo10 : ℝ)
    (bhi0 bhi1 bhi2 bhi3 bhi4 bhi5 bhi6 bhi7 bhi8 bhi9 bhi10 : ℝ)
    (hblo : 0 ≤ blo0 ∧ 0 ≤ blo1 ∧ 0 ≤ blo2 ∧ 0 ≤ blo3 ∧ 0 ≤ blo4 ∧ 0 ≤ blo5 ∧
      0 ≤ blo6 ∧ 0 ≤ blo7 ∧ 0 ≤ blo8 ∧ 0 ≤ blo9 ∧ 0 ≤ blo10)
    (hbhi : 0 ≤ bhi0 ∧ 0 ≤ bhi1 ∧ 0 ≤ bhi2 ∧ 0 ≤ bhi3 ∧ 0 ≤ bhi4 ∧ 0 ≤ bhi5 ∧
      0 ≤ bhi6 ∧ 0 ≤ bhi7 ∧ 0 ≤ bhi8 ∧ 0 ≤ bhi9 ∧ 0 ≤ bhi10)
    (hid_lo : ∀ p : ℝ,
      b1Num p - quadApprox m v d clo p * b1Den p =
        (p - m) ^ 2 *
          bernstein10 a b blo0 blo1 blo2 blo3 blo4 blo5 blo6 blo7 blo8 blo9 blo10 p)
    (hid_hi : ∀ p : ℝ,
      quadApprox m v d chi p * b1Den p - b1Num p =
        (p - m) ^ 2 *
          bernstein10 a b bhi0 bhi1 bhi2 bhi3 bhi4 bhi5 bhi6 bhi7 bhi8 bhi9 bhi10 p)
    (hL : L = v * (b - a) + clo * (b - a) ^ 3 / 12)
    (hH : H = v * (b - a) + chi * (b - a) ^ 3 / 12) :
    L ≤ ∫ p in a..b, (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in a..b, (wheelIntegrand 0 p - cEff p) ≤ H := by
  rcases hblo with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  rcases hbhi with ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
  have hpt_lo : ∀ p ∈ Set.Icc a b, quadApprox m v d clo p ≤ wheelIntegrand 0 p - cEff p := by
    intro p hp
    rw [wheelIntegrand_zero_sub_cEff_eq p]
    change quadApprox m v d clo p ≤ b1Num p / b1Den p
    rw [le_div_iff₀ (b1Den_pos p), ← sub_nonneg, hid_lo p]
    exact mul_nonneg (sq_nonneg _)
      (bernstein10_nonneg c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 hp)
  have hpt_hi : ∀ p ∈ Set.Icc a b, wheelIntegrand 0 p - cEff p ≤ quadApprox m v d chi p := by
    intro p hp
    rw [wheelIntegrand_zero_sub_cEff_eq p]
    change b1Num p / b1Den p ≤ quadApprox m v d chi p
    rw [div_le_iff₀ (b1Den_pos p), ← sub_nonneg, hid_hi p]
    exact mul_nonneg (sq_nonneg _)
      (bernstein10_nonneg d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 hp)
  have hcont_lo : Continuous (quadApprox m v d clo) := by
    have hfun : quadApprox m v d clo = fun p ↦ v + d * (p - m) + clo * (p - m) ^ 2 := rfl
    rw [hfun]; fun_prop
  have hcont_hi : Continuous (quadApprox m v d chi) := by
    have hfun : quadApprox m v d chi = fun p ↦ v + d * (p - m) + chi * (p - m) ^ 2 := rfl
    rw [hfun]; fun_prop
  have hint_g : IntervalIntegrable (fun p : ℝ ↦ wheelIntegrand 0 p - cEff p) volume a b :=
    continuous_wheelIntegrand_zero_sub_cEff.intervalIntegrable a b
  refine ⟨?_, ?_⟩
  · calc L = v * (b - a) + clo * (b - a) ^ 3 / 12 := hL
      _ = ∫ p in a..b, quadApprox m v d clo p := (integral_quadApprox hm).symm
      _ ≤ ∫ p in a..b, (wheelIntegrand 0 p - cEff p) :=
        intervalIntegral.integral_mono_on hab (hcont_lo.intervalIntegrable a b) hint_g hpt_lo
  · calc ∫ p in a..b, (wheelIntegrand 0 p - cEff p)
        ≤ ∫ p in a..b, quadApprox m v d chi p :=
          intervalIntegral.integral_mono_on hab hint_g (hcont_hi.intervalIntegrable a b) hpt_hi
      _ = v * (b - a) + chi * (b - a) ^ 3 / 12 := integral_quadApprox hm
      _ = H := hH.symm

private lemma b1_sub_0 :
    (212337287565577 / 1070452572024068352) ≤
        ∫ p in (0 : ℝ)..((1 / 12) : ℝ), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in (0 : ℝ)..((1 / 12) : ℝ), (wheelIntegrand 0 p - cEff p) ≤
        (185551557250057 / 892043810020056960) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (93006008040 / 51622905672457))
    (d := (423443229325462148397120 / 4819031446776479398496233))
    (clo := 1) (chi := (6 / 5))
    (blo0 := (21217579324052610130682952771698688 / 4819031446776479398496233))
    (blo1 := (223244898073016648194964086727639040 / 4819031446776479398496233))
    (blo2 := (21284670061066826657139791705800704 / 98347580546458763234617))
    (blo3 := (2855576432192980773026913837506592768 / 4819031446776479398496233))
    (blo4 := (5082971128208882462447094790787051520 / 4819031446776479398496233))
    (blo5 := (6153866603866250424926193904377080832 / 4819031446776479398496233))
    (blo6 := (733812189644315852790578854777518336 / 688433063825211342642319))
    (blo7 := (2920995635285101788147062201630338944 / 4819031446776479398496233))
    (blo8 := (1083537060224369635360407420884525472 / 4819031446776479398496233))
    (blo9 := (33835660573012558354953263558631876 / 688433063825211342642319))
    (blo10 := (472923778853639340019254169049795 / 98347580546458763234617))
    (bhi0 := (192293828676705894979708932694474752 / 24095157233882396992481165))
    (bhi1 := (348653408746173830935189664998883328 / 4819031446776479398496233))
    (bhi2 := (145357374243723846065154001969348608 / 491737902732293816173085))
    (bhi3 := (17279784130599592990200164918154166272 / 24095157233882396992481165))
    (bhi4 := (27583313283675476799951231288056143872 / 24095157233882396992481165))
    (bhi5 := (6058241776639272967413777622109952000 / 4819031446776479398496233))
    (bhi6 := (3313279812402696040510173997634431488 / 3442165319126056713211595))
    (bhi7 := (12235028503100345013527560463948059392 / 24095157233882396992481165))
    (bhi8 := (4259263586066721212033353451381757504 / 24095157233882396992481165))
    (bhi9 := (25264239342894905397274528931918664 / 688433063825211342642319))
    (bhi10 := (1697881928105371945505539889450094 / 491737902732293816173085))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_1 :
    (39613800323 / 27256467133440) ≤
        ∫ p in ((1 / 12) : ℝ)..(1 / 6), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((1 / 12) : ℝ)..(1 / 6), (wheelIntegrand 0 p - cEff p) ≤
        (39876690631 / 27256467133440) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (9990904 / 591503193))
    (d := (558964470997184 / 2046058639352019))
    (clo := (19 / 20)) (chi := (23 / 20))
    (blo0 := (219369310248842049168521 / 37785016423860))
    (blo1 := (1931645738910287120507752 / 35895765602667))
    (blo2 := (253250516806169032956544217 / 1136699244084455))
    (blo3 := (616059423228738416584945536 / 1136699244084455))
    (blo4 := (973674736113510274961573688 / 1136699244084455))
    (blo5 := (208521139996366329235963648 / 227339848816891))
    (blo6 := (763851613608091649101147936 / 1136699244084455))
    (blo7 := (376538875419433232520165376 / 1136699244084455))
    (blo8 := (118781257103763312540510656 / 1136699244084455))
    (blo9 := (12860997777425137052432384 / 682019546450673))
    (blo10 := (4950878825812451102756608 / 3410097732253365))
    (bhi0 := (92792228331798178707883 / 37785016423860))
    (bhi1 := (917880398653830015723704 / 35895765602667))
    (bhi2 := (137138811038576561321398171 / 1136699244084455))
    (bhi3 := (385367190387481629465249408 / 1136699244084455))
    (bhi4 := (713085194838093103542873384 / 1136699244084455))
    (bhi5 := (181336646178341887909620992 / 227339848816891))
    (bhi6 := (801401487478467958421188448 / 1136699244084455))
    (bhi7 := (485817343305912280932067328 / 1136699244084455))
    (bhi8 := (193187957617355826533071168 / 1136699244084455))
    (bhi9 := (27290452245363863602604032 / 682019546450673))
    (bhi10 := (14439341333739696651148544 / 3410097732253365))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_2 :
    (6535776018228001 / 1696496403732549120) ≤
        ∫ p in ((1 / 6) : ℝ)..(1 / 4), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((1 / 6) : ℝ)..(1 / 4), (wheelIntegrand 0 p - cEff p) ≤
        (19705504929900007 / 5089489211197647360) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (1130422187400 / 24544218804001))
    (d := (515358856922980783026240 / 1252429681286229269965921))
    (clo := (3 / 10)) (chi := (7 / 10))
    (blo0 := (59430033805711513675548059260460544 / 6262148406431146349829605))
    (blo1 := (106350974883019505178606339379759104 / 1252429681286229269965921))
    (blo2 := (2122232805637623183547419226110071424 / 6262148406431146349829605))
    (blo3 := (993029974448170232726694159035332608 / 1252429681286229269965921))
    (blo4 := (203262150644933957602524221002365888 / 169247254227868820265665))
    (blo5 := (1535267242739275584678237393400713984 / 1252429681286229269965921))
    (blo6 := (5315943938446473525738705969508022352 / 6262148406431146349829605))
    (blo7 := (488678256460543981321316028747671424 / 1252429681286229269965921))
    (blo8 := (701831461228971177691306517725955862 / 6262148406431146349829605))
    (blo9 := (1693861720147918237649033571570216 / 96340744714325328458917))
    (blo10 := (78052561910612171634928891981689 / 74108265164865637276090))
    (bhi0 := (11784603313942112784367393340209664 / 6262148406431146349829605))
    (bhi1 := (31042979605813846895665332673419264 / 1252429681286229269965921))
    (bhi2 := (861904894310552782582072241868111744 / 6262148406431146349829605))
    (bhi3 := (544381451113342322786969727971518464 / 1252429681286229269965921))
    (bhi4 := (148198429337381031383110883950141248 / 169247254227868820265665))
    (bhi5 := (1483862262969768983226210201651931392 / 1252429681286229269965921))
    (bhi6 := (6862150643094313056179846045841822192 / 6262148406431146349829605))
    (bhi7 := (859669637444795264099328731103202944 / 1252429681286229269965921))
    (bhi8 := (1749270079184712028914465657365017122 / 6262148406431146349829605))
    (bhi9 := (6436818830460493294468059929364216 / 96340744714325328458917))
    (bhi10 := (529263600784609602721202606905659 / 74108265164865637276090))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_3 :
    (51087125479036999 / 7560286020160680960) ≤
        ∫ p in ((1 / 4) : ℝ)..(1 / 3), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((1 / 4) : ℝ)..(1 / 3), (wheelIntegrand 0 p - cEff p) ≤
        (8547942316457687 / 1260047670026780160) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (1487182668888 / 18229856337193))
    (d := (298622113044227595459648 / 727194008916183330667657))
    (clo := (-17 / 20)) (chi := (-3 / 10))
    (blo0 := (140485541669150994246791907437376717 / 14543880178323666613353140))
    (blo1 := (62232040466966870250761220535955097 / 727194008916183330667657))
    (blo2 := (1229637211933332583139585192341808112 / 3635970044580916653338285))
    (blo3 := (2848575295963406415627375222976718112 / 3635970044580916653338285))
    (blo4 := (4272285619076993474387984374967712576 / 3635970044580916653338285))
    (blo5 := (4317708430437696678298151616556292352 / 3635970044580916653338285))
    (blo6 := (2960483917351717038578812689351453696 / 3635970044580916653338285))
    (blo7 := (1347221451547566747519652813397041152 / 3635970044580916653338285))
    (blo8 := (383105093090171011305822982238994432 / 3635970044580916653338285))
    (blo9 := (11899143997907381268679848140537856 / 727194008916183330667657))
    (blo10 := (3527873406629817606375559708540928 / 3635970044580916653338285))
    (bhi0 := (11698214670243746153925609318559497 / 7271940089161833306676570))
    (bhi1 := (17264029974580198820089246867686090 / 727194008916183330667657))
    (bhi2 := (507185776065442525762556583481456224 / 3635970044580916653338285))
    (bhi3 := (1652748937396891146747893567288925504 / 3635970044580916653338285))
    (bhi4 := (3390543083429454571434585627242435712 / 3635970044580916653338285))
    (bhi5 := (4635577235395286803671290468369385984 / 3635970044580916653338285))
    (bhi6 := (4310974207447224080877013114911946752 / 3635970044580916653338285))
    (bhi7 := (2706177119122459592851697851534884864 / 3635970044580916653338285))
    (bhi8 := (1101153734681787248203291671553572864 / 3635970044580916653338285))
    (bhi9 := (52579727335287694305059041948336128 / 727194008916183330667657))
    (bhi10 := (28016169503855918528839254428614656 / 3635970044580916653338285))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_4 :
    (462005403869 / 51404720048640) ≤
        ∫ p in ((1 / 3) : ℝ)..(5 / 12), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((1 / 3) : ℝ)..(5 / 12), (wheelIntegrand 0 p - cEff p) ≤
        (926241915379 / 102809440097280) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (27009000 / 247900849))
    (d := (269327742772800 / 1254180223161649))
    (clo := (-19 / 10)) (chi := (-29 / 20))
    (blo0 := (716814885602476035670016 / 127977573792005))
    (blo1 := (8856677773973535748653056 / 179168603308807))
    (blo2 := (1224340744187807443052199936 / 6270901115808245))
    (blo3 := (569646875219718135763451904 / 1254180223161649))
    (blo4 := (616994446703139047928035328 / 895843016544035))
    (blo5 := (891437968104098968196633088 / 1254180223161649))
    (blo6 := (3167809068342035319095223168 / 6270901115808245))
    (blo7 := (305935536896517834215476800 / 1254180223161649))
    (blo8 := (9793436430928555092292128 / 127977573792005))
    (blo9 := (17649732956431670527464506 / 1254180223161649))
    (blo10 := (14442068045969767848417319 / 12541802231616490))
    (bhi0 := (191592706219330416934912 / 127977573792005))
    (bhi1 := (3580664930668184029560832 / 179168603308807))
    (bhi2 := (693475974271103715341402112 / 6270901115808245))
    (bhi3 := (432869209486161349950971904 / 1254180223161649))
    (bhi4 := (612651611615263192629820416 / 895843016544035))
    (bhi5 := (1137964758762199880544622848 / 1254180223161649))
    (bhi6 := (5148735124182705969514493376 / 6270901115808245))
    (bhi7 := (629976276944961068872510752 / 1254180223161649))
    (bhi8 := (25513627224809767763141136 / 127977573792005))
    (bhi9 := (58247392922402873790696397 / 1254180223161649))
    (bhi10 := (121133227047366624489407671 / 25083604463232980))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_5 :
    (50644674422861863 / 5396547210868823040) ≤
        ∫ p in ((5 / 12) : ℝ)..(1 / 2), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((5 / 12) : ℝ)..(1 / 2), (wheelIntegrand 0 p - cEff p) ≤
        (10144549893863081 / 1079309442173764608) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (1480850325240 / 13012507742257))
    (d := (-40925557168694891858880 / 391051634508772211416753))
    (clo := (-41 / 20)) (chi := (-7 / 4))
    (blo0 := (8778612300578289750473307394032677 / 7821032690175444228335060))
    (blo1 := (4510762587757936828688585359897278 / 391051634508772211416753))
    (blo2 := (107210766342083743660151262725979003 / 1955258172543861057083765))
    (blo3 := (308869555855434057279828825589071648 / 1955258172543861057083765))
    (blo4 := (593887364113762197484972618172003208 / 1955258172543861057083765))
    (blo5 := (158427314845772168423129317304867136 / 391051634508772211416753))
    (blo6 := (738956920020042584420950807629309024 / 1955258172543861057083765))
    (blo7 := (474415747244012988935047944228192768 / 1955258172543861057083765))
    (blo8 := (200098096706933962599100249820252736 / 1955258172543861057083765))
    (blo9 := (9995879862722225341808093139770880 / 391051634508772211416753))
    (blo10 := (5607289326749917833928398810910464 / 1955258172543861057083765))
    (bhi0 := (4480971328855641464735931511160501 / 1564206538035088845667012))
    (bhi1 := (10896294758337488404930145961193110 / 391051634508772211416753))
    (bhi2 := (47157118915965749206156517782386411 / 391051634508772211416753))
    (bhi3 := (119460701377187041276383010739214624 / 391051634508772211416753))
    (bhi4 := (195853280670552509018835808083387912 / 391051634508772211416753))
    (bhi5 := (216611997885594245227809488280810048 / 391051634508772211416753))
    (bhi6 := (163069077799544870532355719674700384 / 391051634508772211416753))
    (bhi7 := (82036439665070755134135947190133248 / 391051634508772211416753))
    (bhi8 := (26146703829288136865309794847702592 / 391051634508772211416753))
    (bhi9 := (4687911647758028081520791129323008 / 391051634508772211416753))
    (bhi10 := (346921285698041775547208664727296 / 391051634508772211416753))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_6 :
    (8339733486569227 / 1079309442173764608) ≤
        ∫ p in ((1 / 2) : ℝ)..(7 / 12), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((1 / 2) : ℝ)..(7 / 12), (wheelIntegrand 0 p - cEff p) ≤
        (41854817525753219 / 5396547210868823040) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (1215971647176 / 13012507742257))
    (d := (-139416023715548931628992 / 391051634508772211416753))
    (clo := (-5 / 4)) (chi := (-13 / 20))
    (blo0 := (420471929123098586234809544823552 / 391051634508772211416753))
    (blo1 := (6154731578618867816974345820585472 / 391051634508772211416753))
    (blo2 := (36767116758653484816847997862363456 / 391051634508772211416753))
    (blo3 := (123036870394263557009404459435571712 / 391051634508772211416753))
    (blo4 := (260484249490752759943351315453756128 / 391051634508772211416753))
    (blo5 := (368552658347354704209135390974240064 / 391051634508772211416753))
    (blo6 := (355288954251922366245873927276497256 / 391051634508772211416753))
    (blo7 := (231441476907279078859944940409672352 / 391051634508772211416753))
    (blo8 := (97797655568680565253906848678268687 / 391051634508772211416753))
    (blo9 := (24259879025673544789023860177265630 / 391051634508772211416753))
    (blo10 := (10748673018185169525616253063588369 / 1564206538035088845667012))
    (bhi0 := (12581431864864760492154836544976128 / 1955258172543861057083765))
    (bhi1 := (23212851442341639029683422717602304 / 391051634508772211416753))
    (bhi2 := (477827647913481869767058458805714112 / 1955258172543861057083765))
    (bhi3 := (1154011539167415744164433063179859456 / 1955258172543861057083765))
    (bhi4 := (1806183370581770074448702234736841248 / 1955258172543861057083765))
    (bhi5 := (381525967115378123092742220197114304 / 391051634508772211416753))
    (bhi6 := (1369862763673437653928933680795399256 / 1955258172543861057083765))
    (bhi7 := (655138740946343133023763056521927776 / 1955258172543861057083765))
    (bhi8 := (197004444000422153112333459884478681 / 1955258172543861057083765))
    (bhi9 := (6554235666517305678213602464915146 / 391051634508772211416753))
    (bhi10 := (8623572798787146520224664581728519 / 7821032690175444228335060))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_7 :
    (1242450 / 247900849) ≤
        ∫ p in ((7 / 12) : ℝ)..(2 / 3), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((7 / 12) : ℝ)..(2 / 3), (wheelIntegrand 0 p - cEff p) ≤
        (51774787249 / 10280944009728) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (14909400 / 247900849))
    (d := (-511841367299520 / 1254180223161649))
    (clo := 0) (chi := (1 / 2))
    (blo0 := (1650842743749070398554880 / 1254180223161649))
    (blo1 := (23072168583797199436143360 / 1254180223161649))
    (blo2 := (2723466167154820789217280 / 25595514758401))
    (blo3 := (435181212904594161779232768 / 1254180223161649))
    (blo4 := (901063888057824944138256384 / 1254180223161649))
    (blo5 := (1249688562346128187232354304 / 1254180223161649))
    (blo6 := (168964890933916175937306624 / 179168603308807))
    (blo7 := (757296763522032743680573440 / 1254180223161649))
    (blo8 := (314812209197210980728176640 / 1254180223161649))
    (blo9 := (10982963996610572530483200 / 179168603308807))
    (blo10 := (171192583796772537630720 / 25595514758401))
    (bhi0 := (13366910416869210334694941 / 2508360446323298))
    (bhi1 := (61257971281574516472924310 / 1254180223161649))
    (bhi2 := (5122547978564806511990112 / 25595514758401))
    (bhi3 := (604720802474826841651864512 / 1254180223161649))
    (bhi4 := (947057043614339786663902848 / 1254180223161649))
    (bhi5 := (1005203356394203866924596736 / 1254180223161649))
    (bhi6 := (104289788692395433075550208 / 179168603308807))
    (bhi7 := (356609997262277796002119680 / 1254180223161649))
    (bhi8 := (111369283793658165581512704 / 1254180223161649))
    (bhi9 := (2836305675213560556421120 / 179168603308807))
    (bhi10 := (30675769941406674059264 / 25595514758401))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_8 :
    (1272582114977065 / 504019068010712064) ≤
        ∫ p in ((2 / 3) : ℝ)..(3 / 4), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((2 / 3) : ℝ)..(3 / 4), (wheelIntegrand 0 p - cEff p) ≤
        (19161651150004747 / 7560286020160680960) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (544423723368 / 18229856337193))
    (d := (-219980364822398045218752 / 727194008916183330667657))
    (clo := (3 / 4)) (chi := (19 / 20))
    (blo0 := (682757158747058502495249305960448 / 727194008916183330667657))
    (blo1 := (8421003528024618608319141553963008 / 727194008916183330667657))
    (blo2 := (44683765696502519419458193744429056 / 727194008916183330667657))
    (blo3 := (136231452267085791295575848290197504 / 727194008916183330667657))
    (blo4 := (266452964353318443705155770415299584 / 727194008916183330667657))
    (blo5 := (351155829945692159459314092759262464 / 727194008916183330667657))
    (blo6 := (316889264640726164506587214165568064 / 727194008916183330667657))
    (blo7 := (193814654770161537610936484202563232 / 727194008916183330667657))
    (blo8 := (77019323332112354805477273001506096 / 727194008916183330667657))
    (blo9 := (17978876837495107819698966333677433 / 727194008916183330667657))
    (blo10 := (7494968666029113391934780035598601 / 2908776035664733322670628))
    (bhi0 := (8056775264623156991238231338254336 / 3635970044580916653338285))
    (bhi1 := (15025858774955408873040454841991168 / 727194008916183330667657))
    (bhi2 := (316311654343654042724205269020606464 / 3635970044580916653338285))
    (bhi3 := (792805855271853349111702818524258304 / 3635970044580916653338285))
    (bhi4 := (1311901769069386370367248713110193152 / 3635970044580916653338285))
    (bhi5 := (1499961092392624105237772112540297984 / 3635970044580916653338285))
    (bhi6 := (1202036841344168466857089384521304512 / 3635970044580916653338285))
    (bhi7 := (667771901916573243718142593629236064 / 3635970044580916653338285))
    (bhi8 := (246475378975356447391574280746383824 / 3635970044580916653338285))
    (bhi9 := (10928785141249280933337567267646635 / 727194008916183330667657))
    (bhi10 := (22118600673359337242014509303641799 / 14543880178323666613353140))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_9 :
    (9405250077732013 / 10178978422395294720) ≤
        ∫ p in ((3 / 4) : ℝ)..(5 / 6), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((3 / 4) : ℝ)..(5 / 6), (wheelIntegrand 0 p - cEff p) ≤
        (529331731764001 / 565498801244183040) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (262910163000 / 24544218804001))
    (d := (-199567533593246402059200 / 1252429681286229269965921))
    (clo := (13 / 20)) (chi := (9 / 10))
    (blo0 := (526318108463672558723799494797239 / 148216530329731274552180))
    (blo1 := (3400801753480021886468679362036268 / 96340744714325328458917))
    (blo2 := (984302116268709148075328578673956101 / 6262148406431146349829605))
    (blo3 := (516879328675755415136290490080378944 / 1252429681286229269965921))
    (blo4 := (4428822308465210578059923352233631576 / 6262148406431146349829605))
    (blo5 := (1034530548575341992999959760177794688 / 1252429681286229269965921))
    (blo6 := (112607333141865837073302962346069024 / 169247254227868820265665))
    (blo7 := (456579044202785724203379178114040832 / 1252429681286229269965921))
    (blo8 := (813134559288828972423902140800176832 / 6262148406431146349829605))
    (blo9 := (33935939673582855481155582541151232 / 1252429681286229269965921))
    (blo10 := (15709169255086129382764760804294912 / 6262148406431146349829605))
    (bhi0 := (116413547452677329610682439405973 / 74108265164865637276090))
    (bhi1 := (1680873590650235321104504076047752 / 96340744714325328458917))
    (bhi2 := (547636346489842856053279030757902014 / 6262148406431146349829605))
    (bhi3 := (325838105015081613251612484826417536 / 1252429681286229269965921))
    (bhi4 := (3182486804997781035639171657360021264 / 6262148406431146349829605))
    (bhi5 := (852425392492810861940319986730108672 / 1252429681286229269965921))
    (bhi6 := (107055529347081031042718978249247936 / 169247254227868820265665))
    (bhi7 := (504303096773159622992660751265241088 / 1252429681286229269965921))
    (bhi8 := (1051951503178781006407030026686187648 / 6262148406431146349829605))
    (bhi9 := (51935281881937989565264212492085248 / 1252429681286229269965921))
    (bhi10 := (28799978944697387154682397071123968 / 6262148406431146349829605))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_10 :
    (5435008439 / 27256467133440) ≤
        ∫ p in ((5 / 6) : ℝ)..(11 / 12), (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((5 / 6) : ℝ)..(11 / 12), (wheelIntegrand 0 p - cEff p) ≤
        (480301777 / 2271372261120) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (1295560 / 591503193))
    (d := (-37047589458880 / 682019546450673))
    (clo := (7 / 20)) (chi := (3 / 5))
    (blo0 := (5449118020708159822672128 / 1136699244084455))
    (blo1 := (10536063847345037229410304 / 227339848816891))
    (blo2 := (227962099183439188043895488 / 1136699244084455))
    (blo3 := (580927581892174609495021568 / 1136699244084455))
    (blo4 := (964357776621165614575487648 / 1136699244084455))
    (blo5 := (217599915705337830384173824 / 227339848816891))
    (blo6 := (843154906680906368348578904 / 1136699244084455))
    (blo7 := (441938899292647952814363008 / 1136699244084455))
    (blo8 := (149338017517177299124566581 / 1136699244084455))
    (blo9 := (307365876392183833791640 / 11965255200889))
    (blo10 := (27525974312464154425271 / 12595005474620))
    (bhi0 := (2630140379105235074788352 / 1136699244084455))
    (bhi1 := (6193706995483713043521536 / 227339848816891))
    (bhi2 := (161999419217959735798081792 / 1136699244084455))
    (bhi3 := (497017691514507282320269312 / 1136699244084455))
    (bhi4 := (992208599737033894827432832 / 1136699244084455))
    (bhi5 := (269722317013047441047806976 / 227339848816891))
    (bhi6 := (1265295007008597854781979936 / 1136699244084455))
    (bhi7 := (809844367727627104748380672 / 1136699244084455))
    (bhi8 := (338648642288754693722861404 / 1136699244084455))
    (bhi9 := (879936680926198306304800 / 11965255200889))
    (bhi10 := (25635333357367318464141 / 3148751368655))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

private lemma b1_sub_11 :
    (324129938 / 51622905672457) ≤
        ∫ p in ((11 / 12) : ℝ)..1, (wheelIntegrand 0 p - cEff p) ∧
      ∫ p in ((11 / 12) : ℝ)..1, (wheelIntegrand 0 p - cEff p) ≤
        (78507539249929 / 4281810288096273408) := by
  refine subinterval_b1_bounds (by norm_num) rfl
    (v := (3889559256 / 51622905672457))
    (d := (-26488898961385844786112 / 4819031446776479398496233))
    (clo := 0) (chi := (1 / 4))
    (blo0 := (753594475453592646214810141302528 / 98347580546458763234617))
    (blo1 := (51874498051106678867718358909537536 / 688433063825211342642319))
    (blo2 := (1602944928347037305868364981783919616 / 4819031446776479398496233))
    (blo3 := (4181547127116374226285393138179346432 / 4819031446776479398496233))
    (blo4 := (1019424837285496859514458160655908864 / 688433063825211342642319))
    (blo5 := (8320337025410247231227784100937662464 / 4819031446776479398496233))
    (blo6 := (6708901382460868121517611753643442176 / 4819031446776479398496233))
    (blo7 := (3691409687849497926229315533476462592 / 4819031446776479398496233))
    (blo8 := (27047193350104338320029325614645248 / 98347580546458763234617))
    (blo9 := (280056906259372163929401442330214400 / 4819031446776479398496233))
    (blo10 := (26413457734516238412776215230283776 / 4819031446776479398496233))
    (bhi0 := (1048122920559198060742570169488957 / 393390322185835052938468))
    (bhi1 := (22000376843777650822566381703650639 / 688433063825211342642319))
    (bhi2 := (816292293450105041340482657167176600 / 4819031446776479398496233))
    (bhi3 := (2528454542765089262280324729845592096 / 4819031446776479398496233))
    (bhi4 := (726160352870571966601308907224596928 / 688433063825211342642319))
    (bhi5 := (6944798450221657009197180307171128576 / 4819031446776479398496233))
    (bhi6 := (6540640848719104156529064556854408192 / 4819031446776479398496233))
    (bhi7 := (4198006885041626287604367992945319936 / 4819031446776479398496233))
    (bhi8 := (35897987787160156517683914509942784 / 98347580546458763234617))
    (bhi9 := (434815977264615934983290747327938560 / 4819031446776479398496233))
    (bhi10 := (48181973589725997995504708907958272 / 4819031446776479398496233))
    (by norm_num) (by norm_num)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by intro p; unfold b1Num b1Den quadApprox bernstein10; ring)
    (by norm_num) (by norm_num)

/-- Two-sided rational enclosure $0.04702 < B_1 < 0.04723$ for the inner-ring bridging overcount
constant. -/
theorem bridgeCorrectionB1_bounds :
    4702 / 100000 < bridgeCorrectionB1 ∧ bridgeCorrectionB1 < 4723 / 100000 := by
  rw [bridgeCorrectionB1_apply]
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun p : ℝ ↦ wheelIntegrand 0 p - cEff p) volume a b :=
    fun a b ↦ continuous_wheelIntegrand_zero_sub_cEff.intervalIntegrable a b
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 12)) (hint (1 / 12) (1 / 6))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 6)) (hint (1 / 6) (1 / 4))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 4)) (hint (1 / 4) (1 / 3))
  have ha4 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 3)) (hint (1 / 3) (5 / 12))
  have ha5 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (5 / 12)) (hint (5 / 12) (1 / 2))
  have ha6 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (1 / 2)) (hint (1 / 2) (7 / 12))
  have ha7 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (7 / 12)) (hint (7 / 12) (2 / 3))
  have ha8 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (2 / 3)) (hint (2 / 3) (3 / 4))
  have ha9 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (3 / 4)) (hint (3 / 4) (5 / 6))
  have ha10 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (5 / 6)) (hint (5 / 6) (11 / 12))
  have ha11 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (11 / 12)) (hint (11 / 12) 1)
  have s0 := b1_sub_0
  have s1 := b1_sub_1
  have s2 := b1_sub_2
  have s3 := b1_sub_3
  have s4 := b1_sub_4
  have s5 := b1_sub_5
  have s6 := b1_sub_6
  have s7 := b1_sub_7
  have s8 := b1_sub_8
  have s9 := b1_sub_9
  have s10 := b1_sub_10
  have s11 := b1_sub_11
  constructor <;> linarith

/-- Strict positivity of the inner-ring bridging overcount constant:
$B_1 > 0$. -/
theorem bridgeCorrectionB1_pos : 0 < bridgeCorrectionB1 := by
  linarith [bridgeCorrectionB1_bounds.1]

/-- Palindromic reduction of the sextic denominator factor in $c(p; 0) - c_{\mathrm{eff}}(p)$:
for $p \ne 0$,
$$p^6 - 3p^5 + 5p^4 - 5p^3 + 5p^2 - 3p + 1 =
p^3 \bigl((p + p^{-1})^3 - 3(p + p^{-1})^2 + 2(p + p^{-1}) + 1\bigr).$$ -/
theorem sexticDen_eq_mul_cubic {p : ℝ} (hp : p ≠ 0) :
    p ^ 6 - 3 * p ^ 5 + 5 * p ^ 4 - 5 * p ^ 3 + 5 * p ^ 2 - 3 * p + 1 =
      p ^ 3 * ((p + p⁻¹) ^ 3 - 3 * (p + p⁻¹) ^ 2 + 2 * (p + p⁻¹) + 1) := by
  field_simp [hp]
  ring

section

open Polynomial

/-- Irreducibility over $\mathbb{Q}$ of the reduced cubic $X^3 - 3X^2 + 2X + 1$ in $p + p^{-1}$
from the palindromic sextic denominator. -/
theorem b1ReducedCubic_irreducible :
    Irreducible (X ^ 3 - 3 * X ^ 2 + 2 * X + 1 : Polynomial ℚ) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · have hdeg : (X ^ 3 - 3 * X ^ 2 + 2 * X + 1 : Polynomial ℚ).natDegree = 3 := by
      compute_degree!
    rw [hdeg]
    decide
  · intro r hr
    let fZ : Polynomial ℤ := X ^ 3 - 3 * X ^ 2 + 2 * X + 1
    have hfZ_monic : fZ.Monic := by
      dsimp [fZ]
      monicity!
    have hr_eval : eval r (X ^ 3 - 3 * X ^ 2 + 2 * X + 1 : Polynomial ℚ) = 0 := hr.eq_zero
    have hr_eq : r ^ 3 - 3 * r ^ 2 + 2 * r + 1 = 0 := by
      simpa using hr_eval
    have haeval : aeval r fZ = 0 := by
      simpa [fZ, map_ofNat] using hr_eq
    have hnum : IsFractionRing.num ℤ r ∣ 1 := by
      simpa [fZ] using num_dvd_of_is_root haeval
    have hden : (IsFractionRing.den ℤ r : ℤ) ∣ 1 := by
      simpa [fZ, hfZ_monic.leadingCoeff] using den_dvd_of_is_root haeval
    have hnum_cases : IsFractionRing.num ℤ r = 1 ∨ IsFractionRing.num ℤ r = -1 :=
      Int.natAbs_eq_iff.mp (Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hnum))
    have hden_cases : (IsFractionRing.den ℤ r : ℤ) = 1 ∨ (IsFractionRing.den ℤ r : ℤ) = -1 :=
      Int.natAbs_eq_iff.mp (Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hden))
    have hr_div :
        r = ((IsFractionRing.num ℤ r : ℤ) : ℚ) / ((IsFractionRing.den ℤ r : ℤ) : ℚ) := by
      simpa using (IsFractionRing.mk'_num_den' ℤ r).symm
    have h1 : eval (1 : ℚ) (X ^ 3 - 3 * X ^ 2 + 2 * X + 1) ≠ 0 := by
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      norm_num
    have hm1 : eval (-1 : ℚ) (X ^ 3 - 3 * X ^ 2 + 2 * X + 1) ≠ 0 := by
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      norm_num
    rcases hnum_cases with hnum1 | hnum1 <;> rcases hden_cases with hden1 | hden1
    · have hr1 : r = 1 := by rw [hr_div, hnum1, hden1]; norm_num
      exact h1 (hr1 ▸ hr_eval)
    · have hrm1 : r = -1 := by rw [hr_div, hnum1, hden1]; norm_num
      exact hm1 (hrm1 ▸ hr_eval)
    · have hrm1 : r = -1 := by rw [hr_div, hnum1, hden1]; norm_num
      exact hm1 (hrm1 ▸ hr_eval)
    · have hr1 : r = 1 := by rw [hr_div, hnum1, hden1]; norm_num
      exact h1 (hr1 ▸ hr_eval)

end

/-! ### 4. Derived Curves and Large-Curvature Asymptotics -/

/-- First-order derived bulk minimum-spanning-tree weight per vertex:
$$\mu_{\mathrm{derived}}(q) = \mu_{\mathrm{wheel}}\!\left(\frac{1}{\lambda(q)}\right) -
\frac{B_1}{\lambda(q)}.$$ -/
noncomputable def muDerived (q : ℕ) : ℝ :=
  muWheel (1 / growthRate q) - bridgeCorrectionB1 / growthRate q

theorem muDerived_apply (q : ℕ) :
    muDerived q = muWheel (1 / growthRate q) - bridgeCorrectionB1 / growthRate q := by
  unfold muDerived; rfl

/-- First-order derived persistent $H_1$ per vertex:
$$(H_1 / V)_{\mathrm{derived}}(q) = \mu_{\mathrm{derived}}(q) - \frac{1}{4} +
\frac{1}{4\lambda(q)}.$$ -/
noncomputable def h1Derived (q : ℕ) : ℝ :=
  muDerived q - 1 / 4 + 1 / (4 * growthRate q)

theorem h1Derived_apply (q : ℕ) :
    h1Derived q = muDerived q - 1 / 4 + 1 / (4 * growthRate q) := by
  unfold h1Derived; rfl

private lemma wheelIntegrand_den_lower_bound {α p : ℝ}
    (hα : |α| ≤ 1 / 2) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    5 / 8 ≤ 1 - p * (1 - p) * (1 - α * p) := by
  rcases hp with ⟨hp₀, hp₁⟩
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hp1p_le : p * (1 - p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hp1p_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp₀ h1p₀
  have hα_bounds := abs_le.mp hα
  have hαp_ge : -(1 / 2 : ℝ) ≤ α * p := by nlinarith
  have h1αp_le : 1 - α * p ≤ 3 / 2 := by linarith
  have hprod : p * (1 - p) * (1 - α * p) ≤ 3 / 8 := by
    nlinarith
  linarith

private lemma wheelIntegrand_diff_bound {α p : ℝ}
    (hα : |α| ≤ 1 / 2) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |wheelIntegrand α p - wheelIntegrand 0 p| ≤ (32 / 15) * |α| := by
  have hd1_ge : 5 / 8 ≤ 1 - p * (1 - p) * (1 - α * p) := wheelIntegrand_den_lower_bound hα hp
  have hd0_ge : 3 / 4 ≤ 1 - p * (1 - p) := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hd1_pos : 0 < 1 - p * (1 - p) * (1 - α * p) := by linarith
  have hd0_pos : 0 < 1 - p * (1 - p) := by linarith
  have hd_prod_ge : 15 / 32 ≤ (1 - p * (1 - p) * (1 - α * p)) * (1 - p * (1 - p)) := by
    nlinarith
  have hd_prod_pos : 0 < (1 - p * (1 - p) * (1 - α * p)) * (1 - p * (1 - p)) := by linarith
  have hdiff :
      wheelIntegrand α p - wheelIntegrand 0 p =
        (-α * p * (1 - p) ^ 3) /
          ((1 - p * (1 - p) * (1 - α * p)) * (1 - p * (1 - p))) := by
    rw [wheelIntegrand_apply, wheelIntegrand_apply]
    have h0 : 1 - p * (1 - p) * (1 - 0 * p) = 1 - p + p ^ 2 := by ring
    have h1 : 1 - p * (1 - p) * (1 - α * p) = 1 - p + p ^ 2 + p ^ 2 * α - p ^ 3 * α := by ring
    have h2 : 1 - p * (1 - p) = 1 - p + p ^ 2 := by ring
    rw [h0, h1, h2]
    have hd1_ne : 1 - p + p ^ 2 + p ^ 2 * α - p ^ 3 * α ≠ 0 := by intro h; linarith
    have hd0_ne : 1 - p + p ^ 2 ≠ 0 := by intro h; linarith
    field_simp [hd1_ne, hd0_ne]
    ring
  rw [hdiff, abs_div, abs_of_pos hd_prod_pos, div_le_iff₀ hd_prod_pos]
  rcases hp with ⟨hp₀, hp₁⟩
  have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1p_le : 1 - p ≤ 1 := by linarith
  have hnum_abs : |-α * p * (1 - p) ^ 3| = |α| * (p * (1 - p) ^ 3) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hp₀, abs_of_nonneg (pow_nonneg h1p₀ 3)]
    ring
  have hpoly_le : p * (1 - p) ^ 3 ≤ 1 := by
    have hpow_le : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ h1p₀ h1p_le
    nlinarith
  rw [hnum_abs]
  nlinarith [abs_nonneg α]

private lemma muWheel_diff_bound {α : ℝ} (hα : |α| ≤ 1 / 2) :
    |muWheel α - muWheel 0| ≤ (32 / 15) * |α| := by
  rw [muWheel_apply, muWheel_apply]
  have hcont_α : ContinuousOn (wheelIntegrand α) (Set.Icc 0 1) := by
    have hfun : wheelIntegrand α =
        fun p ↦ (1 - p) ^ 3 * (1 - α * p) / (1 - p * (1 - p) * (1 - α * p)) :=
      funext (wheelIntegrand_apply α)
    rw [hfun]
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have hpos : 0 < 1 - p * (1 - p) * (1 - α * p) :=
      lt_of_lt_of_le (by norm_num) (wheelIntegrand_den_lower_bound hα hp)
    exact ne_of_gt hpos
  have hcont_0 : ContinuousOn (wheelIntegrand 0) (Set.Icc 0 1) := by
    have hfun : wheelIntegrand 0 =
        fun p ↦ (1 - p) ^ 3 * (1 - 0 * p) / (1 - p * (1 - p) * (1 - 0 * p)) :=
      funext (wheelIntegrand_apply 0)
    rw [hfun]
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have hpos : 0 < 1 - p * (1 - p) := by nlinarith [sq_nonneg (p - 1 / 2)]
    linarith
  have hint_α : IntervalIntegrable (wheelIntegrand α) volume 0 1 :=
    hcont_α.intervalIntegrable_of_Icc zero_le_one
  have hint_0 : IntervalIntegrable (wheelIntegrand 0) volume 0 1 :=
    hcont_0.intervalIntegrable_of_Icc zero_le_one
  rw [← intervalIntegral.integral_sub hint_α hint_0]
  calc |∫ p in (0 : ℝ)..1, (wheelIntegrand α p - wheelIntegrand 0 p)|
      ≤ ∫ p in (0 : ℝ)..1, |wheelIntegrand α p - wheelIntegrand 0 p| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _p in (0 : ℝ)..1, ((32 / 15 : ℝ) * |α|) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hint_α.sub hint_0).abs intervalIntegrable_const ?_
        intro p hp
        exact wheelIntegrand_diff_bound hα hp
    _ = (32 / 15) * |α| := by simp

/-- Continuity of the one-ring wheel integral $\mu_{\mathrm{wheel}}(\alpha)$ at $\alpha = 0$. -/
theorem continuousAt_muWheel_zero : ContinuousAt muWheel 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 3), lt_min (by norm_num) (by linarith), ?_⟩
  intro α hα
  rw [Real.dist_eq] at hα ⊢
  rw [sub_zero] at hα
  have hα1 : |α| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hα (min_le_left _ _))
  have hα2 : |α| < ε / 3 := lt_of_lt_of_le hα (min_le_right _ _)
  have hb := muWheel_diff_bound hα1
  linarith [abs_nonneg α]

private lemma tendsto_growthRate_atTop : Tendsto (fun q : ℕ ↦ growthRate q) atTop atTop := by
  have hsub : Tendsto (fun q : ℕ ↦ (q : ℝ) - 5) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hsub
  filter_upwards [eventually_ge_atTop 7] with q hq
  exact le_of_lt (sub_five_lt_growthRate hq)

/-- Large-curvature limit of the derived bulk minimum-spanning-tree weight per vertex:
$$\lim_{q \to \infty} \mu_{\mathrm{derived}}(q) =
\frac{3}{2} - \frac{2\pi}{3\sqrt{3}}.$$ -/
theorem tendsto_muDerived :
    Tendsto (fun q : ℕ ↦ muDerived q) atTop (𝓝 (3 / 2 - 2 * Real.pi / (3 * Real.sqrt 3))) := by
  have hinv : Tendsto (fun q : ℕ ↦ 1 / growthRate q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_growthRate_atTop
  have hwheel : Tendsto (fun q : ℕ ↦ muWheel (1 / growthRate q)) atTop (𝓝 (muWheel 0)) :=
    continuousAt_muWheel_zero.tendsto.comp hinv
  have hb1 : Tendsto (fun q : ℕ ↦ bridgeCorrectionB1 / growthRate q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_growthRate_atTop
  have hlim := hwheel.sub hb1
  rw [muWheel_zero_eq, sub_zero] at hlim
  exact hlim

/-- Large-curvature limit of total persistent $H_1$ per vertex:
$$\lim_{q \to \infty} (H_1 / V)_{\mathrm{derived}}(q) =
\frac{5}{4} - \frac{2\pi}{3\sqrt{3}}.$$ -/
theorem tendsto_h1Derived :
    Tendsto (fun q : ℕ ↦ h1Derived q) atTop (𝓝 (5 / 4 - 2 * Real.pi / (3 * Real.sqrt 3))) := by
  have h4 : Tendsto (fun q : ℕ ↦ 4 * growthRate q) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_growthRate_atTop
  have hbnd : Tendsto (fun q : ℕ ↦ 1 / (4 * growthRate q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h4
  have hlim := (tendsto_muDerived.sub (tendsto_const_nhds (x := (1 / 4 : ℝ)))).add hbnd
  have halg :
      (3 / 2 - 2 * Real.pi / (3 * Real.sqrt 3)) - (1 / 4 : ℝ) + 0 =
        5 / 4 - 2 * Real.pi / (3 * Real.sqrt 3) := by ring
  rw [halg] at hlim
  exact hlim

/-- Tight rational bounds matching the decimal expansion
$\frac{5}{4} - \frac{2\pi}{3\sqrt{3}} = 0.04080\ldots$. -/
theorem h1Derived_limit_bounds :
    4079 / 100000 < 5 / 4 - 2 * Real.pi / (3 * Real.sqrt 3) ∧
      5 / 4 - 2 * Real.pi / (3 * Real.sqrt 3) < 4081 / 100000 := by
  have h := muWheel_zero_bounds
  rw [muWheel_zero_eq] at h
  constructor <;> linarith

end Papers.arxiv_2609_30347
