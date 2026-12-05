module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aiken Kazin and Shirali Kadyrov,
"Infinitely Many Off-Critical-Line Zeros of the Tempered Xi Function: A Disproof of Yang's
Conjecture", arXiv:2609.29898 (v1), https://arxiv.org/abs/2609.29898v1. Original paper copyright
(c) 2026 Aiken Kazin and Shirali Kadyrov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Papers.arxiv_2609_29898.ComplexUpperGamma
public import Papers.arxiv_2609_29898.SineKernel

/-!
# Incomplete-Gamma Series Expansion of the Tempered Xi Function

This module formalizes the analytical upper-incomplete-gamma series expansion of Yang's tempered xi
function from Section 5 of Aiken Kazin and Shirali Kadyrov, *"Infinitely Many Off-Critical-Line
Zeros of the Tempered Xi Function: A Disproof of Yang's Conjecture"* (`arXiv:2609.29898v1`).

Writing $a_n = \pi n^2$ (`Real.temperedThetaMode n`) and $w = s - 1/2$, each positive-integer
Jacobi theta mode contributes the entire term
$$G_n(w) = a_n^{-1/4 - w/2}
  \left[\Gamma\!\left(\frac{9}{4} + \frac{w}{2}, a_n\right)
    - \frac{3}{2}\,\Gamma\!\left(\frac{5}{4} + \frac{w}{2}, a_n\right)\right]$$
(`Complex.temperedGammaTerm n w`), which equals the Mellin-type Laplace tail integral
$$\int_1^\infty \left(a_n^2 x^{5/4} - \frac{3}{2}\,a_n x^{1/4}\right) e^{-a_n x} x^{w/2}\,dx.$$
Uniform polynomial-exponential bounds on `Complex.upperIncompleteGamma` over half-planes yield
summable uniform majorants on every closed ball in $\mathbb{C}$, establishing local uniform
convergence of $\sum_{n=1}^\infty G_n(w)$ and $\sum_{n=1}^\infty \bigl(G_n(w) - G_n(-w)\bigr)$ on
$\mathbb{C}$, and Fubini–Tonelli interchange with `Complex.temperedXi` yields
$$\widehat\xi\!\left(\frac{1}{2} + w\right) = 2 \sum_{n=1}^\infty \bigl(G_n(w) - G_n(-w)\bigr).$$

## Main declarations

- `Complex.temperedGammaTerm`, `Complex.temperedGammaTerm_def`,
  `Complex.temperedGammaTerm_zero`, `Complex.temperedGammaTerm_ofReal`,
  `Complex.temperedGammaTerm_ofReal_im`: mode term $G_n(w)$, central evaluation, and real-axis
  values.
- `Complex.differentiable_temperedGammaTerm`, `Complex.continuous_temperedGammaTerm`,
  `Complex.conj_temperedGammaTerm`: entireness, continuity, and Schwarz reflection
  $\overline{G_n(w)} = G_n(\overline{w})$.
- `Complex.integrableOn_Ioi_one_mode_mul_cpow`,
  `Complex.integral_Ioi_one_mode_mul_cpow_eq_temperedGammaTerm`: integrability and termwise
  integral representation of $G_n(w)$ on $(1, \infty)$.
- `Complex.exists_summable_norm_temperedGammaTerm_le_on_closedBall`,
  `Complex.summable_temperedGammaTerm`, `Complex.summable_temperedGammaTerm_sub`,
  `Complex.hasSumUniformlyOn_temperedGammaTerm_closedBall`,
  `Complex.hasSumUniformlyOn_temperedGammaTerm_sub_closedBall`,
  `Complex.hasSumLocallyUniformly_temperedGammaTerm`,
  `Complex.hasSumLocallyUniformlyOn_temperedGammaTerm`,
  `Complex.hasSumLocallyUniformly_temperedGammaTerm_sub`,
  `Complex.hasSumLocallyUniformlyOn_temperedGammaTerm_sub`: summable closed-ball majorants and
  local uniform convergence on $\mathbb{C}$.
- `Complex.hasSum_two_mul_temperedGammaTerm_sub`,
  `Complex.temperedXi_half_add_eq_tsum_temperedGammaTerm`,
  `Complex.temperedXi_eq_tsum_temperedGammaTerm`,
  `Complex.temperedSineTransform_eq_tsum_temperedGammaTerm`,
  `Complex.hasSumUniformlyOn_two_mul_temperedGammaTerm_sub_closedBall`,
  `Complex.hasSumLocallyUniformlyOn_two_mul_temperedGammaTerm_sub`: termwise Fubini interchange and
  locally uniformly convergent incomplete-gamma expansion of $\widehat\xi$ and $S$.

## Source correspondence

- `disproof.tex` (`arXiv:2609.29898v1`):
  - Section 5 (`\label{sec:numerics}`):
    - Equation (`\label{eq:Gn}`): `Complex.temperedGammaTerm`, `Complex.temperedGammaTerm_def`,
      `Complex.differentiable_temperedGammaTerm`, `Complex.continuous_temperedGammaTerm`,
      `Complex.conj_temperedGammaTerm`, `Complex.integrableOn_Ioi_one_mode_mul_cpow`,
      `Complex.integral_Ioi_one_mode_mul_cpow_eq_temperedGammaTerm`
    - Local uniform convergence of the incomplete-gamma series:
      `Complex.exists_summable_norm_temperedGammaTerm_le_on_closedBall`,
      `Complex.summable_temperedGammaTerm`, `Complex.summable_temperedGammaTerm_sub`,
      `Complex.hasSumUniformlyOn_temperedGammaTerm_closedBall`,
      `Complex.hasSumUniformlyOn_temperedGammaTerm_sub_closedBall`,
      `Complex.hasSumLocallyUniformly_temperedGammaTerm`,
      `Complex.hasSumLocallyUniformlyOn_temperedGammaTerm`,
      `Complex.hasSumLocallyUniformly_temperedGammaTerm_sub`,
      `Complex.hasSumLocallyUniformlyOn_temperedGammaTerm_sub`,
      `Complex.hasSumUniformlyOn_two_mul_temperedGammaTerm_sub_closedBall`,
      `Complex.hasSumLocallyUniformlyOn_two_mul_temperedGammaTerm_sub`
    - Equation (`\label{eq:gamma-series}`): `Complex.hasSum_two_mul_temperedGammaTerm_sub`,
      `Complex.temperedXi_half_add_eq_tsum_temperedGammaTerm`,
      `Complex.temperedXi_eq_tsum_temperedGammaTerm`,
      `Complex.temperedSineTransform_eq_tsum_temperedGammaTerm`

-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2609_29898

namespace Complex

open _root_.Complex

/-! ### Mode Terms $G_n(w)$, Holomorphy, and Conjugation Symmetry -/

/-- The $n$-th upper-incomplete-gamma mode term
$$G_n(w) = a_n^{-1/4 - w/2}
  \left[\Gamma\!\left(\frac{9}{4} + \frac{w}{2}, a_n\right)
    - \frac{3}{2}\,\Gamma\!\left(\frac{5}{4} + \frac{w}{2}, a_n\right)\right]$$
with $a_n = \pi n^2$ (`Real.temperedThetaMode n`) for $n \in \mathbb{N}_+$ and $w \in \mathbb{C}$.
-/
noncomputable def temperedGammaTerm (n : ℕ+) (w : ℂ) : ℂ :=
  (Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2) *
    (Complex.upperIncompleteGamma (9 / 4 + w / 2) (Real.temperedThetaMode n) -
      (3 / 2 : ℂ) * Complex.upperIncompleteGamma (5 / 4 + w / 2) (Real.temperedThetaMode n))

/-- Unfolding lemma for `Complex.temperedGammaTerm`. -/
theorem temperedGammaTerm_def (n : ℕ+) (w : ℂ) :
    temperedGammaTerm n w =
      (Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2) *
        (Complex.upperIncompleteGamma (9 / 4 + w / 2) (Real.temperedThetaMode n) -
          (3 / 2 : ℂ) *
            Complex.upperIncompleteGamma (5 / 4 + w / 2) (Real.temperedThetaMode n)) := by
  rfl

/-- Central evaluation of `Complex.temperedGammaTerm` at $w = 0$. -/
@[simp, grind =]
theorem temperedGammaTerm_zero (n : ℕ+) :
    temperedGammaTerm n 0 =
      (Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ)) *
        (Complex.upperIncompleteGamma (9 / 4) (Real.temperedThetaMode n) -
          (3 / 2 : ℂ) * Complex.upperIncompleteGamma (5 / 4) (Real.temperedThetaMode n)) := by
  rw [temperedGammaTerm_def]
  simp

/-- Entireness of `Complex.temperedGammaTerm n` on $\mathbb{C}$ for every $n \in \mathbb{N}_+$. -/
@[fun_prop]
theorem differentiable_temperedGammaTerm (n : ℕ+) : Differentiable ℂ (temperedGammaTerm n) := by
  rw [funext (temperedGammaTerm_def n)]
  have ha : 0 < Real.temperedThetaMode n := Real.temperedThetaMode_pos n
  have ha_ne : (Real.temperedThetaMode n : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hpow : Differentiable ℂ
      (fun w : ℂ ↦ (Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2)) :=
    ((differentiable_const (-(1 / 4 : ℂ))).sub
      (differentiable_id.div_const 2)).const_cpow (Or.inl ha_ne)
  have hg1 : Differentiable ℂ
      (fun w : ℂ ↦ Complex.upperIncompleteGamma (9 / 4 + w / 2) (Real.temperedThetaMode n)) :=
    (differentiable_upperIncompleteGamma_left ha).comp
      ((differentiable_const (9 / 4 : ℂ)).add (differentiable_id.div_const 2))
  have hg2 : Differentiable ℂ
      (fun w : ℂ ↦ Complex.upperIncompleteGamma (5 / 4 + w / 2) (Real.temperedThetaMode n)) :=
    (differentiable_upperIncompleteGamma_left ha).comp
      ((differentiable_const (5 / 4 : ℂ)).add (differentiable_id.div_const 2))
  exact hpow.mul (hg1.sub (hg2.const_mul (3 / 2 : ℂ)))

/-- Continuity of `Complex.temperedGammaTerm n` on $\mathbb{C}$ for every $n \in \mathbb{N}_+$. -/
@[fun_prop]
theorem continuous_temperedGammaTerm (n : ℕ+) : Continuous (temperedGammaTerm n) :=
  (differentiable_temperedGammaTerm n).continuous

private lemma conj_ofReal_cpow_of_pos {a : ℝ} (ha : 0 < a) (z : ℂ) :
    starRingEnd ℂ ((a : ℂ) ^ z) = (a : ℂ) ^ (starRingEnd ℂ z) := by
  have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [cpow_def_of_ne_zero ha_ne, cpow_def_of_ne_zero ha_ne, ← exp_conj, map_mul,
    ← ofReal_log ha.le, conj_ofReal]

/-- Schwarz reflection symmetry $\overline{G_n(w)} = G_n(\overline{w})$ for all
$n \in \mathbb{N}_+$ and $w \in \mathbb{C}$. -/
theorem conj_temperedGammaTerm (n : ℕ+) (w : ℂ) :
    starRingEnd ℂ (temperedGammaTerm n w) = temperedGammaTerm n (starRingEnd ℂ w) := by
  have ha : 0 < Real.temperedThetaMode n := Real.temperedThetaMode_pos n
  simp only [temperedGammaTerm_def, map_mul, map_sub, map_neg, map_add, map_div₀, map_ofNat,
    map_one, conj_ofReal_cpow_of_pos ha, conj_upperIncompleteGamma]

/-- Real-axis formula expressing `Complex.temperedGammaTerm n (r : ℂ)` in terms of
`Real.upperIncompleteGamma` for $r \in \mathbb{R}$. -/
theorem temperedGammaTerm_ofReal (n : ℕ+) (r : ℝ) :
    temperedGammaTerm n (r : ℂ) =
      ((Real.temperedThetaMode n ^ (-(1 / 4 : ℝ) - r / 2) *
          (Real.upperIncompleteGamma (9 / 4 + r / 2) (Real.temperedThetaMode n) -
            (3 / 2 : ℝ) *
              Real.upperIncompleteGamma (5 / 4 + r / 2) (Real.temperedThetaMode n)) : ℝ) : ℂ) := by
  have ha : 0 < Real.temperedThetaMode n := Real.temperedThetaMode_pos n
  simp only [temperedGammaTerm_def, ofReal_mul, ofReal_cpow ha.le, ofReal_sub, ofReal_neg,
    ← upperIncompleteGamma_ofReal_of_pos_right _ ha, ofReal_add, ofReal_div, ofReal_ofNat,
    ofReal_one]

/-- On the real axis, `Complex.temperedGammaTerm n (r : ℂ)` has zero imaginary part. -/
@[simp, grind =]
theorem temperedGammaTerm_ofReal_im (n : ℕ+) (r : ℝ) :
    (temperedGammaTerm n (r : ℂ)).im = 0 := by
  rw [temperedGammaTerm_ofReal, ofReal_im]

/-! ### Termwise Integral Representation on $(1, \infty)$ -/

private noncomputable def modeProfileTerm (n : ℕ+) (x : ℝ) : ℝ :=
  (Real.temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
      (3 / 2 : ℝ) * Real.temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
    Real.exp (-Real.temperedThetaMode n * x)

private lemma mode_mul_cpow_eq_sub (n : ℕ+) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ (w / 2) =
      (Real.temperedThetaMode n : ℂ) ^ 2 *
          ((x : ℂ) ^ ((9 / 4 + w / 2) - 1) *
            Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ))) -
        ((3 / 2 : ℂ) * (Real.temperedThetaMode n : ℂ)) *
          ((x : ℂ) ^ ((5 / 4 + w / 2) - 1) *
            Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ))) := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hp54 : ((x ^ (5 / 4 : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (w / 2) =
      (x : ℂ) ^ ((9 / 4 + w / 2) - 1) := by
    rw [ofReal_cpow hx.le, ← cpow_add _ _ hx_ne]
    congr 1
    push_cast
    ring
  have hp14 : ((x ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (w / 2) =
      (x : ℂ) ^ ((5 / 4 + w / 2) - 1) := by
    rw [ofReal_cpow hx.le, ← cpow_add _ _ hx_ne]
    congr 1
    push_cast
    ring
  have hexp : ((Real.exp (-Real.temperedThetaMode n * x) : ℝ) : ℂ) =
      Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ)) := by
    rw [ofReal_exp, ← ofReal_neg, neg_mul]
  dsimp only [modeProfileTerm]
  rw [ofReal_mul, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_mul, ofReal_mul, ofReal_div,
    ofReal_ofNat, ofReal_ofNat, hexp]
  linear_combination
    (Real.temperedThetaMode n : ℂ) ^ 2 *
        Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ)) * hp54 -
      (3 / 2 : ℂ) * (Real.temperedThetaMode n : ℂ) *
        Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ)) * hp14

/-- For every $n \in \mathbb{N}_+$ and $w \in \mathbb{C}$, the $n$-th weighted theta mode
$x \mapsto (a_n^2 x^{5/4} - \frac{3}{2} a_n x^{1/4}) e^{-a_n x} x^{w/2}$ is integrable on
$(1, \infty)$. -/
theorem integrableOn_Ioi_one_mode_mul_cpow (n : ℕ+) (w : ℂ) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        (((Real.temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
              (3 / 2 : ℝ) * Real.temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
            Real.exp (-Real.temperedThetaMode n * x) : ℝ) : ℂ) * (x : ℂ) ^ (w / 2))
      (Set.Ioi (1 : ℝ)) := by
  have ha : 0 < Real.temperedThetaMode n := Real.temperedThetaMode_pos n
  have h1 := (integrableOn_cpow_mul_cexp_neg_mul_Ioi_one (9 / 4 + w / 2) ha).const_mul
    ((Real.temperedThetaMode n : ℂ) ^ 2)
  have h2 := (integrableOn_cpow_mul_cexp_neg_mul_Ioi_one (5 / 4 + w / 2) ha).const_mul
    ((3 / 2 : ℂ) * (Real.temperedThetaMode n : ℂ))
  exact IntegrableOn.congr_fun (h1.sub h2)
    (fun x hx ↦ (mode_mul_cpow_eq_sub n w (zero_lt_one.trans hx)).symm) measurableSet_Ioi

/-- Termwise Laplace-Mellin evaluation on $(1, \infty)$: for every $n \in \mathbb{N}_+$ and
$w \in \mathbb{C}$,
$$\int_1^\infty \left(a_n^2 x^{5/4} - \frac{3}{2}\,a_n x^{1/4}\right) e^{-a_n x} x^{w/2}\,dx
  = G_n(w).$$ -/
theorem integral_Ioi_one_mode_mul_cpow_eq_temperedGammaTerm (n : ℕ+) (w : ℂ) :
    ∫ x in Set.Ioi (1 : ℝ),
        (((Real.temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
              (3 / 2 : ℝ) * Real.temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
            Real.exp (-Real.temperedThetaMode n * x) : ℝ) : ℂ) * (x : ℂ) ^ (w / 2) =
      temperedGammaTerm n w := by
  have ha : 0 < Real.temperedThetaMode n := Real.temperedThetaMode_pos n
  have ha_ne : (Real.temperedThetaMode n : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hi1 := (integrableOn_cpow_mul_cexp_neg_mul_Ioi_one (9 / 4 + w / 2) ha).const_mul
    ((Real.temperedThetaMode n : ℂ) ^ 2)
  have hi2 := (integrableOn_cpow_mul_cexp_neg_mul_Ioi_one (5 / 4 + w / 2) ha).const_mul
    ((3 / 2 : ℂ) * (Real.temperedThetaMode n : ℂ))
  have hcongr :
      (∫ x in Set.Ioi (1 : ℝ),
          (((Real.temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
                (3 / 2 : ℝ) * Real.temperedThetaMode n * x ^ (1 / 4 : ℝ)) *
              Real.exp (-Real.temperedThetaMode n * x) : ℝ) : ℂ) * (x : ℂ) ^ (w / 2)) =
        ∫ x in Set.Ioi (1 : ℝ),
          ((Real.temperedThetaMode n : ℂ) ^ 2 *
              ((x : ℂ) ^ ((9 / 4 + w / 2) - 1) *
                Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ))) -
            ((3 / 2 : ℂ) * (Real.temperedThetaMode n : ℂ)) *
              ((x : ℂ) ^ ((5 / 4 + w / 2) - 1) *
                Complex.exp (-((Real.temperedThetaMode n * x : ℝ) : ℂ)))) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      mode_mul_cpow_eq_sub n w (zero_lt_one.trans hx)
  rw [hcongr, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_Ioi_one_cpow_mul_cexp_neg_mul (9 / 4 + w / 2) ha,
    integral_Ioi_one_cpow_mul_cexp_neg_mul (5 / 4 + w / 2) ha, temperedGammaTerm_def]
  have hc1 :
      (Real.temperedThetaMode n : ℂ) ^ 2 *
          (Real.temperedThetaMode n : ℂ) ^ (-(9 / 4 + w / 2)) =
        (Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2) := by
    rw [← cpow_natCast _ 2, ← cpow_add _ _ ha_ne]
    congr 1
    push_cast
    ring
  have hc2 :
      (Real.temperedThetaMode n : ℂ) *
          (Real.temperedThetaMode n : ℂ) ^ (-(5 / 4 + w / 2)) =
        (Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2) := by
    nth_rw 1 [← cpow_one (Real.temperedThetaMode n : ℂ)]
    rw [← cpow_add _ _ ha_ne]
    congr 1
    ring
  linear_combination
    Complex.upperIncompleteGamma (9 / 4 + w / 2) (Real.temperedThetaMode n) * hc1 -
      (3 / 2 : ℂ) *
        Complex.upperIncompleteGamma (5 / 4 + w / 2) (Real.temperedThetaMode n) * hc2

/-! ### Uniform Norm Majorants and Local Uniform Convergence on $\mathbb{C}$ -/

private lemma summable_temperedThetaMode_pow_mul_exp_neg (p : ℕ) :
    Summable fun n : ℕ+ ↦
      Real.temperedThetaMode n ^ p * Real.exp (-Real.temperedThetaMode n) := by
  have hnat :
      Summable fun n : ℕ+ ↦ (n : ℝ) ^ (2 * p) * Real.exp (-Real.temperedThetaMode n) := by
    rw [← Equiv.pnatEquivNat.symm.summable_iff]
    refine (Real.summable_pow_mul_exp_neg_pi_mul_sq_nat (2 * p) zero_lt_one).congr fun n ↦ ?_
    simp [Real.temperedThetaMode_def, neg_mul]
  refine (hnat.mul_left (Real.pi ^ p)).congr fun n ↦ ?_
  rw [Real.temperedThetaMode_def, mul_pow, ← pow_mul, mul_comm 2 p]
  ring

/-- On every closed ball $\overline{B}(0, R) \subset \mathbb{C}$, the mode terms
`Complex.temperedGammaTerm n w` admit a summable uniform norm majorant `u : ℕ+ → ℝ`. -/
theorem exists_summable_norm_temperedGammaTerm_le_on_closedBall (R : ℝ) :
    ∃ u : ℕ+ → ℝ, Summable u ∧
      ∀ n : ℕ+, ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖temperedGammaTerm n w‖ ≤ u n := by
  let R₀ : ℝ := max R 0
  let m : ℕ := ⌈R₀ / 2⌉₊
  obtain ⟨C, k, hC_pos, hG⟩ :=
    exists_norm_upperIncompleteGamma_le_pow_mul_exp (9 / 4 + R₀ / 2)
  let u : ℕ+ → ℝ := fun n ↦
    (5 / 2 : ℝ) * C *
      (Real.temperedThetaMode n ^ (m + k) * Real.exp (-Real.temperedThetaMode n))
  have hu : Summable u :=
    (summable_temperedThetaMode_pow_mul_exp_neg (m + k)).mul_left ((5 / 2 : ℝ) * C)
  refine ⟨u, hu, fun n w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hwR₀ : ‖w‖ ≤ R₀ := hw.trans (le_max_left R 0)
  have hw_abs : |w.re| ≤ R₀ := (abs_re_le_norm w).trans hwR₀
  have hw_low : -R₀ ≤ w.re := (abs_le.mp hw_abs).1
  have hw_high : w.re ≤ R₀ := (abs_le.mp hw_abs).2
  have ha_pos : 0 < Real.temperedThetaMode n := Real.temperedThetaMode_pos n
  have ha_one : 1 ≤ Real.temperedThetaMode n := by
    linarith [Real.three_div_two_lt_temperedThetaMode n]
  have hexp_le : (-(1 / 4 : ℂ) - w / 2).re ≤ (m : ℝ) := by
    have hm : R₀ / 2 ≤ (m : ℝ) := Nat.le_ceil (R₀ / 2)
    have hre : (-(1 / 4 : ℂ) - w / 2).re = -(1 / 4 : ℝ) - w.re / 2 := by
      simp [div_ofNat_re]
    linarith
  have hpow_le :
      ‖(Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2)‖ ≤
        Real.temperedThetaMode n ^ m := by
    rw [norm_cpow_eq_rpow_re_of_pos ha_pos, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ha_one hexp_le
  have hre94 : (9 / 4 + w / 2).re ≤ 9 / 4 + R₀ / 2 := by
    have hre : (9 / 4 + w / 2).re = 9 / 4 + w.re / 2 := by simp [div_ofNat_re]
    linarith
  have hre54 : (5 / 4 + w / 2).re ≤ 9 / 4 + R₀ / 2 := by
    have hre : (5 / 4 + w / 2).re = 5 / 4 + w.re / 2 := by simp [div_ofNat_re]
    linarith
  have hb1 := hG hre94 ha_one
  have hb2 := hG hre54 ha_one
  have hsub_le :
      ‖Complex.upperIncompleteGamma (9 / 4 + w / 2) (Real.temperedThetaMode n) -
          (3 / 2 : ℂ) *
            Complex.upperIncompleteGamma (5 / 4 + w / 2) (Real.temperedThetaMode n)‖ ≤
        (5 / 2 : ℝ) * C *
          (Real.temperedThetaMode n ^ k * Real.exp (-Real.temperedThetaMode n)) := by
    refine (norm_sub_le _ _).trans ?_
    have h32 : ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) := by norm_num
    rw [norm_mul, h32]
    linarith
  rw [temperedGammaTerm_def, norm_mul]
  calc
    ‖(Real.temperedThetaMode n : ℂ) ^ (-(1 / 4 : ℂ) - w / 2)‖ *
        ‖Complex.upperIncompleteGamma (9 / 4 + w / 2) (Real.temperedThetaMode n) -
          (3 / 2 : ℂ) *
            Complex.upperIncompleteGamma (5 / 4 + w / 2) (Real.temperedThetaMode n)‖
      ≤ Real.temperedThetaMode n ^ m *
          ((5 / 2 : ℝ) * C *
            (Real.temperedThetaMode n ^ k * Real.exp (-Real.temperedThetaMode n))) :=
        mul_le_mul hpow_le hsub_le (norm_nonneg _) (pow_nonneg ha_pos.le m)
    _ = u n := by
        dsimp only [u]
        rw [pow_add]
        ring

/-- Pointwise summability of `fun n : ℕ+ ↦ Complex.temperedGammaTerm n w` for every
$w \in \mathbb{C}$. -/
theorem summable_temperedGammaTerm (w : ℂ) :
    Summable (fun n : ℕ+ ↦ temperedGammaTerm n w) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_temperedGammaTerm_le_on_closedBall ‖w‖
  exact hu.of_norm_bounded fun n ↦
    hle n w (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))

/-- Pointwise summability of `fun n : ℕ+ ↦ Complex.temperedGammaTerm n w -`
`Complex.temperedGammaTerm n (-w)` for every $w \in \mathbb{C}$. -/
theorem summable_temperedGammaTerm_sub (w : ℂ) :
    Summable (fun n : ℕ+ ↦ temperedGammaTerm n w - temperedGammaTerm n (-w)) :=
  (summable_temperedGammaTerm w).sub (summable_temperedGammaTerm (-w))

/-- Uniform convergence of $\sum_{n \in \mathbb{N}_+} G_n(w)$ on every closed ball
$\overline{B}(0, R) \subset \mathbb{C}$. -/
theorem hasSumUniformlyOn_temperedGammaTerm_closedBall (R : ℝ) :
    HasSumUniformlyOn (fun n : ℕ+ ↦ fun w : ℂ ↦ temperedGammaTerm n w)
      (fun w : ℂ ↦ ∑' n : ℕ+, temperedGammaTerm n w) (Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_temperedGammaTerm_le_on_closedBall R
  exact hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum hu hle)

/-- Uniform convergence of $\sum_{n \in \mathbb{N}_+} \bigl(G_n(w) - G_n(-w)\bigr)$ on every closed
ball $\overline{B}(0, R) \subset \mathbb{C}$. -/
theorem hasSumUniformlyOn_temperedGammaTerm_sub_closedBall (R : ℝ) :
    HasSumUniformlyOn
      (fun n : ℕ+ ↦ fun w : ℂ ↦ temperedGammaTerm n w - temperedGammaTerm n (-w))
      (fun w : ℂ ↦ ∑' n : ℕ+, (temperedGammaTerm n w - temperedGammaTerm n (-w)))
      (Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_temperedGammaTerm_le_on_closedBall R
  refine hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
    (tendstoUniformlyOn_tsum (hu.mul_left 2) fun n w hw ↦ ?_)
  have hneg : -w ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hw
  linarith [norm_sub_le (temperedGammaTerm n w) (temperedGammaTerm n (-w)),
    hle n w hw, hle n (-w) hneg]

/-- Local uniform convergence of $\sum_{n \in \mathbb{N}_+} G_n(w)$ across $\mathbb{C}$. -/
theorem hasSumLocallyUniformly_temperedGammaTerm :
    HasSumLocallyUniformly (fun n : ℕ+ ↦ fun w : ℂ ↦ temperedGammaTerm n w)
      (fun w : ℂ ↦ ∑' n : ℕ+, temperedGammaTerm n w) := by
  refine hasSumLocallyUniformly_of_of_forall_exists_nhds fun w ↦
    ⟨Metric.closedBall (0 : ℂ) (‖w‖ + 1), ?_,
      hasSumUniformlyOn_temperedGammaTerm_closedBall (‖w‖ + 1)⟩
  exact Metric.closedBall_mem_nhds_of_mem
    (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))

/-- Local uniform convergence of $\sum_{n \in \mathbb{N}_+} G_n(w)$ on `Set.univ : Set ℂ`. -/
theorem hasSumLocallyUniformlyOn_temperedGammaTerm :
    HasSumLocallyUniformlyOn (fun n : ℕ+ ↦ fun w : ℂ ↦ temperedGammaTerm n w)
      (fun w : ℂ ↦ ∑' n : ℕ+, temperedGammaTerm n w) Set.univ :=
  hasSumLocallyUniformly_temperedGammaTerm.hasSumLocallyUniformlyOn

/-- Local uniform convergence of $\sum_{n \in \mathbb{N}_+} \bigl(G_n(w) - G_n(-w)\bigr)$ across
$\mathbb{C}$. -/
theorem hasSumLocallyUniformly_temperedGammaTerm_sub :
    HasSumLocallyUniformly
      (fun n : ℕ+ ↦ fun w : ℂ ↦ temperedGammaTerm n w - temperedGammaTerm n (-w))
      (fun w : ℂ ↦ ∑' n : ℕ+, (temperedGammaTerm n w - temperedGammaTerm n (-w))) := by
  refine hasSumLocallyUniformly_of_of_forall_exists_nhds fun w ↦
    ⟨Metric.closedBall (0 : ℂ) (‖w‖ + 1), ?_,
      hasSumUniformlyOn_temperedGammaTerm_sub_closedBall (‖w‖ + 1)⟩
  exact Metric.closedBall_mem_nhds_of_mem
    (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))

/-- Local uniform convergence of $\sum_{n \in \mathbb{N}_+} \bigl(G_n(w) - G_n(-w)\bigr)$ on
`Set.univ : Set ℂ`. -/
theorem hasSumLocallyUniformlyOn_temperedGammaTerm_sub :
    HasSumLocallyUniformlyOn
      (fun n : ℕ+ ↦ fun w : ℂ ↦ temperedGammaTerm n w - temperedGammaTerm n (-w))
      (fun w : ℂ ↦ ∑' n : ℕ+, (temperedGammaTerm n w - temperedGammaTerm n (-w)))
      Set.univ :=
  hasSumLocallyUniformly_temperedGammaTerm_sub.hasSumLocallyUniformlyOn

/-! ### Fubini Interchange and Incomplete-Gamma Series for $\widehat\xi$ -/

private lemma modeProfileTerm_pos (n : ℕ+) {x : ℝ} (hx : 1 ≤ x) :
    0 < modeProfileTerm n x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpow54 : x ^ (5 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * x := by
    rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  dsimp only [modeProfileTerm]
  rw [show Real.temperedThetaMode n ^ 2 * x ^ (5 / 4 : ℝ) -
      (3 / 2 : ℝ) * Real.temperedThetaMode n * x ^ (1 / 4 : ℝ) =
    Real.temperedThetaMode n * x ^ (1 / 4 : ℝ) * (Real.temperedThetaMode n * x - 3 / 2) by
      rw [hpow54]; ring]
  have ha_pos := Real.temperedThetaMode_pos n
  have ha_gt := Real.three_div_two_lt_temperedThetaMode n
  have hsub : 0 < Real.temperedThetaMode n * x - 3 / 2 := by nlinarith
  have hrpow : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  positivity

private lemma four_mul_sinh_half_log_eq_two_mul_sub_cpow (w : ℂ) {x : ℝ} (hx : 0 < x) :
    (4 : ℂ) *
        ((Real.temperedXiProfile x : ℂ) *
          Complex.sinh ((1 / 2 : ℂ) * (1 / 2 + w - 1 / 2) * (Real.log x : ℂ))) =
      2 * ((Real.temperedXiProfile x : ℂ) *
        ((x : ℂ) ^ (w / 2) - (x : ℂ) ^ ((-w) / 2))) := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have he1 :
      Complex.exp ((1 / 2 : ℂ) * (1 / 2 + w - 1 / 2) * (Real.log x : ℂ)) =
        (x : ℂ) ^ (w / 2) := by
    rw [cpow_def_of_ne_zero hx_ne, ← ofReal_log hx.le]
    congr 1
    ring
  have he2 :
      Complex.exp (-((1 / 2 : ℂ) * (1 / 2 + w - 1 / 2) * (Real.log x : ℂ))) =
        (x : ℂ) ^ ((-w) / 2) := by
    rw [cpow_def_of_ne_zero hx_ne, ← ofReal_log hx.le]
    congr 1
    ring
  rw [Complex.sinh, he1, he2]
  ring

/-- `HasSum` expansion $\sum_{n=1}^\infty 2\bigl(G_n(w) - G_n(-w)\bigr) = \widehat\xi(1/2 + w)$ for
every $w \in \mathbb{C}$, obtained by Fubini–Tonelli interchange on $(1, \infty)$. -/
theorem hasSum_two_mul_temperedGammaTerm_sub (w : ℂ) :
    HasSum (fun n : ℕ+ ↦ 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)))
      (temperedXi (1 / 2 + w)) := by
  let F : ℕ+ → ℝ → ℂ := fun n x ↦
    2 * (((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ (w / 2) -
      ((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ ((-w) / 2))
  have hF_int : ∀ n : ℕ+, Integrable (F n) (volume.restrict (Set.Ioi (1 : ℝ))) := fun n ↦
    ((integrableOn_Ioi_one_mode_mul_cpow n w).sub
      (integrableOn_Ioi_one_mode_mul_cpow n (-w))).const_mul 2
  have hF_sum : Summable fun n : ℕ+ ↦ ∫ x in Set.Ioi (1 : ℝ), ‖F n x‖ := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      ((summable_temperedGammaTerm (‖w‖ : ℂ)).norm.mul_left 4)
    have hmaj_int_c :
        IntegrableOn
          (fun x : ℝ ↦ ((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ ((‖w‖ : ℂ) / 2))
          (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_one_mode_mul_cpow n (‖w‖ : ℂ)
    have hmaj_re_eq :
        ∀ x ∈ Set.Ioi (1 : ℝ),
          modeProfileTerm n x * x ^ (‖w‖ / 2) =
            (((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ ((‖w‖ : ℂ) / 2)).re := by
      intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hcast :
          (((modeProfileTerm n x * x ^ (‖w‖ / 2) : ℝ) : ℂ)) =
            ((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ ((‖w‖ : ℂ) / 2) := by
        rw [ofReal_mul, ofReal_cpow hx0.le]
        push_cast
        rfl
      rw [← hcast, ofReal_re]
    have hmaj_int :
        IntegrableOn (fun x : ℝ ↦ modeProfileTerm n x * x ^ (‖w‖ / 2)) (Set.Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hmaj_int_c)
        (fun x hx ↦ (hmaj_re_eq x hx).symm) measurableSet_Ioi
    have hmono :
        (∫ x in Set.Ioi (1 : ℝ), ‖F n x‖) ≤
          ∫ x in Set.Ioi (1 : ℝ), 4 * (modeProfileTerm n x * x ^ (‖w‖ / 2)) := by
      refine setIntegral_mono_on (hF_int n).norm (hmaj_int.const_mul 4) measurableSet_Ioi
        fun x hx ↦ ?_
      have hx1 : 1 ≤ x := hx.le
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hm_pos : 0 ≤ modeProfileTerm n x := (modeProfileTerm_pos n hx1).le
      have hm_norm : ‖((modeProfileTerm n x : ℝ) : ℂ)‖ = modeProfileTerm n x := by
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hm_pos]
      have hw1 : (w / 2).re ≤ ‖w‖ / 2 := by
        rw [div_ofNat_re]
        linarith [re_le_norm w]
      have hw2 : ((-w) / 2).re ≤ ‖w‖ / 2 := by
        rw [div_ofNat_re, neg_re]
        linarith [(abs_le.mp (abs_re_le_norm w)).1]
      have hp1 : ‖(x : ℂ) ^ (w / 2)‖ ≤ x ^ (‖w‖ / 2) := by
        rw [norm_cpow_eq_rpow_re_of_pos hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 hw1
      have hp2 : ‖(x : ℂ) ^ ((-w) / 2)‖ ≤ x ^ (‖w‖ / 2) := by
        rw [norm_cpow_eq_rpow_re_of_pos hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 hw2
      dsimp only [F]
      rw [norm_mul, Complex.norm_ofNat]
      have htri := norm_sub_le
        (((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ (w / 2))
        (((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ ((-w) / 2))
      rw [norm_mul, norm_mul, hm_norm] at htri
      have hb1 := mul_le_mul_of_nonneg_left hp1 hm_pos
      have hb2 := mul_le_mul_of_nonneg_left hp2 hm_pos
      linarith
    have hint_eval :
        (∫ x in Set.Ioi (1 : ℝ), modeProfileTerm n x * x ^ (‖w‖ / 2)) =
          (temperedGammaTerm n (‖w‖ : ℂ)).re := by
      rw [setIntegral_congr_fun measurableSet_Ioi hmaj_re_eq]
      change (∫ x in Set.Ioi (1 : ℝ),
          Complex.reCLM (((modeProfileTerm n x : ℝ) : ℂ) * (x : ℂ) ^ ((‖w‖ : ℂ) / 2))) =
        (temperedGammaTerm n (‖w‖ : ℂ)).re
      rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hmaj_int_c]
      exact congrArg Complex.re (integral_Ioi_one_mode_mul_cpow_eq_temperedGammaTerm n (‖w‖ : ℂ))
    calc
      (∫ x in Set.Ioi (1 : ℝ), ‖F n x‖)
        ≤ ∫ x in Set.Ioi (1 : ℝ), 4 * (modeProfileTerm n x * x ^ (‖w‖ / 2)) := hmono
      _ = 4 * (temperedGammaTerm n (‖w‖ : ℂ)).re := by rw [integral_const_mul, hint_eval]
      _ ≤ 4 * ‖temperedGammaTerm n (‖w‖ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (re_le_norm _) (by positivity)
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm :
      (fun n : ℕ+ ↦ ∫ x in Set.Ioi (1 : ℝ), F n x) =
        fun n : ℕ+ ↦ 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)) := by
    ext n
    dsimp only [F, modeProfileTerm]
    rw [integral_const_mul, integral_sub (integrableOn_Ioi_one_mode_mul_cpow n w)
      (integrableOn_Ioi_one_mode_mul_cpow n (-w)),
      integral_Ioi_one_mode_mul_cpow_eq_temperedGammaTerm n w,
      integral_Ioi_one_mode_mul_cpow_eq_temperedGammaTerm n (-w)]
  have hrhs :
      (∫ x in Set.Ioi (1 : ℝ), ∑' n : ℕ+, F n x) = temperedXi (1 / 2 + w) := by
    rw [temperedXi_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [four_mul_sinh_half_log_eq_two_mul_sub_cpow w hx0,
      Real.temperedXiProfile_eq_tsum hx0]
    change (∑' n : ℕ+, F n x) =
      2 * ((((∑' n : ℕ+, modeProfileTerm n x : ℝ) : ℂ)) *
        ((x : ℂ) ^ (w / 2) - (x : ℂ) ^ ((-w) / 2)))
    rw [ofReal_tsum, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [F]; ring
  rwa [hterm, hrhs] at hhasSum

/-- Upper-incomplete-gamma series expansion in centered variable $w$:
$$\widehat\xi\!\left(\frac{1}{2} + w\right) = 2 \sum_{n=1}^\infty \bigl(G_n(w) - G_n(-w)\bigr)$$
for all $w \in \mathbb{C}$. -/
theorem temperedXi_half_add_eq_tsum_temperedGammaTerm (w : ℂ) :
    temperedXi (1 / 2 + w) =
      2 * ∑' n : ℕ+, (temperedGammaTerm n w - temperedGammaTerm n (-w)) := by
  rw [← (hasSum_two_mul_temperedGammaTerm_sub w).tsum_eq, tsum_mul_left]

/-- Upper-incomplete-gamma series expansion of Yang's tempered xi function for all
$s \in \mathbb{C}$:
$$\widehat\xi(s) = 2 \sum_{n=1}^\infty
  \left(G_n\!\left(s - \frac{1}{2}\right) - G_n\!\left(\frac{1}{2} - s\right)\right).$$ -/
theorem temperedXi_eq_tsum_temperedGammaTerm (s : ℂ) :
    temperedXi s =
      2 * ∑' n : ℕ+, (temperedGammaTerm n (s - 1 / 2) - temperedGammaTerm n (1 / 2 - s)) := by
  have hs : s = 1 / 2 + (s - 1 / 2) := by ring
  have hneg : -(s - 1 / 2) = 1 / 2 - s := by ring
  conv_lhs => rw [hs]
  rw [temperedXi_half_add_eq_tsum_temperedGammaTerm (s - 1 / 2), hneg]

/-- Upper-incomplete-gamma series expansion of the Fourier sine transform $S(z)$ for all
$z \in \mathbb{C}$:
$$S(z) = -2i \sum_{n=1}^\infty \bigl(G_n(i z) - G_n(-i z)\bigr).$$ -/
theorem temperedSineTransform_eq_tsum_temperedGammaTerm (z : ℂ) :
    temperedSineTransform z =
      -2 * Complex.I *
        ∑' n : ℕ+,
          (temperedGammaTerm n (Complex.I * z) - temperedGammaTerm n (-(Complex.I * z))) := by
  have h := temperedXi_half_add_I_mul z
  rw [temperedXi_half_add_eq_tsum_temperedGammaTerm (Complex.I * z)] at h
  have hmul := congrArg ((-Complex.I) * ·) h.symm
  linear_combination hmul + (temperedSineTransform z) * Complex.I_sq

/-- Uniform convergence of $\sum_{n \in \mathbb{N}_+} 2\bigl(G_n(w) - G_n(-w)\bigr)$ to
$\widehat\xi(1/2 + w)$ on every closed ball $\overline{B}(0, R) \subset \mathbb{C}$. -/
theorem hasSumUniformlyOn_two_mul_temperedGammaTerm_sub_closedBall (R : ℝ) :
    HasSumUniformlyOn
      (fun n : ℕ+ ↦ fun w : ℂ ↦ 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)))
      (fun w : ℂ ↦ temperedXi (1 / 2 + w))
      (Metric.closedBall (0 : ℂ) R) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_norm_temperedGammaTerm_le_on_closedBall R
  have hunif :
      HasSumUniformlyOn
        (fun n : ℕ+ ↦ fun w : ℂ ↦ 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)))
        (fun w : ℂ ↦ ∑' n : ℕ+, 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)))
        (Metric.closedBall (0 : ℂ) R) := by
    refine hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
      (tendstoUniformlyOn_tsum (hu.mul_left 4) fun n w hw ↦ ?_)
    have hneg : -w ∈ Metric.closedBall (0 : ℂ) R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hw
    rw [norm_mul, Complex.norm_ofNat]
    linarith [norm_sub_le (temperedGammaTerm n w) (temperedGammaTerm n (-w)),
      hle n w hw, hle n (-w) hneg]
  exact hunif.congr_right fun w _ ↦ (hasSum_two_mul_temperedGammaTerm_sub w).tsum_eq

/-- Local uniform convergence of $\sum_{n \in \mathbb{N}_+} 2\bigl(G_n(w) - G_n(-w)\bigr)$ to
$\widehat\xi(1/2 + w)$ on `Set.univ : Set ℂ`. -/
theorem hasSumLocallyUniformlyOn_two_mul_temperedGammaTerm_sub :
    HasSumLocallyUniformlyOn
      (fun n : ℕ+ ↦ fun w : ℂ ↦ 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)))
      (fun w : ℂ ↦ temperedXi (1 / 2 + w))
      Set.univ := by
  have hloc :
      HasSumLocallyUniformly
        (fun n : ℕ+ ↦ fun w : ℂ ↦ 2 * (temperedGammaTerm n w - temperedGammaTerm n (-w)))
        (fun w : ℂ ↦ temperedXi (1 / 2 + w)) := by
    refine hasSumLocallyUniformly_of_of_forall_exists_nhds fun w ↦
      ⟨Metric.closedBall (0 : ℂ) (‖w‖ + 1), ?_,
        hasSumUniformlyOn_two_mul_temperedGammaTerm_sub_closedBall (‖w‖ + 1)⟩
    exact Metric.closedBall_mem_nhds_of_mem
      (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
  exact hloc.hasSumLocallyUniformlyOn

end Complex

end Papers.arxiv_2609_29898

end
