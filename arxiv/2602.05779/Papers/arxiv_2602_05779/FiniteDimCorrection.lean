module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Dent, Jared Tanner, "How Controlling
   the Variance can Improve Training Stability of Sparsely Activated DNNs and CNNs",
   arXiv:2602.05779 (v2), https://arxiv.org/abs/2602.05779. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05779.EdgeOfChaos
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Finite-Dimensional Variance and Fourth-Moment Corrections

This module formalizes Section 2.2 (Finite dimensional correction) and Appendix E (Finite
dimensional correction) of Emily Dent and Jared Tanner, *"How Controlling the Variance can Improve
Training Stability of Sparsely Activated DNNs and CNNs"* (`arXiv:2602.05779v2`) under standard
Lean axioms.

In the finite-width expansion of a deep neural network with layer pre-activation variance map $V$,
the leading-order mean variance $q^{(\ell)}$, the fourth-moment non-Gaussianity fluctuation metric
$r^{(\ell)}$, and the next-leading-order ($1/n$) variance correction $\tilde{q}^{\{1\}(\ell)}$
satisfy
$$q^{(\ell+1)} = V(q^{(\ell)}), \qquad
  r^{(\ell+1)} = V'(q^{(\ell)})^2 r^{(\ell)} +
    \sigma_w^4 \left(\langle \phi^4(z) \rangle_{q^{(\ell)}} -
      \langle \phi^2(z) \rangle_{q^{(\ell)}}^2\right),$$
$$\tilde{q}^{\{1\}(\ell+1)} = V'(q^{(\ell)}) \tilde{q}^{\{1\}(\ell)} +
  \frac{1}{2} V''(q^{(\ell)}) r^{(\ell)}, \qquad
  \langle f(z) \rangle_q = \frac{1}{\sqrt{2 \pi q}} \int_{\mathbb{R}} f(z) e^{-z^2 / (2q)}\,dz.$$

When initialized at a fixed point $q^{(1)} = q^*$ with $V(q^*) = q^*$ and Gaussian first layer
($r^{(1)} = 0$, $\tilde{q}^{\{1\}(1)} = 0$), we establish stationarity $q^{(\ell)} = q^*$ for all
$\ell \ge 1$, geometric-sum and closed-form expressions for $r^{(\ell)}$ ($\ell \ge 2$),
convolutional-sum and closed-form expressions for $\tilde{q}^{\{1\}(\ell)}$ ($\ell \ge 3$), and the
uniform upper bound on $|\tilde{q}^{\{1\}(\ell)}|$ in the stable regime $0 < V'(q^*) < 1$.
Concrete Edge-of-Chaos instantiations on $\mathrm{CReLU}_{\tau,m}$ and $\mathrm{CST}_{\tau,m}$ are
proved in `StabilitySynthesis.lean`.

## Main declarations

* `Papers.arxiv_2602_05779.gaussianOperator`,
  `Papers.arxiv_2602_05779.gaussianOperator_eq_integral_gaussianReal`,
  `Papers.arxiv_2602_05779.gaussianOperator_eq_integral_stdGaussian`
* `Papers.arxiv_2602_05779.fourthMomentGap`,
  `Papers.arxiv_2602_05779.fourthMomentGap_nonneg_of_bdd`,
  `Papers.arxiv_2602_05779.fourthMomentGap_pos_of_two_intervals`
* `Papers.arxiv_2602_05779.varSeq_eq_fixedPoint`
* `Papers.arxiv_2602_05779.fourthMomentSeq_eq_sum`,
  `Papers.arxiv_2602_05779.fourthMomentSeq_eq_of_sq_ne_one`,
  `Papers.arxiv_2602_05779.fourthMomentSeq_eq`,
  `Papers.arxiv_2602_05779.neg_half_le_deriv_varianceMap_of_fixedPoint`,
  `Papers.arxiv_2602_05779.fourthMomentSeq_eq_varianceMap_fixedPoint`,
  `Papers.arxiv_2602_05779.exists_pos_tendsto_varianceMap_of_deriv_lt_one`
* `Papers.arxiv_2602_05779.nloVarSeq_two_eq_zero`,
  `Papers.arxiv_2602_05779.nloVarSeq_eq_sum`,
  `Papers.arxiv_2602_05779.nloVarSeq_closed_form`
* `Papers.arxiv_2602_05779.abs_nloVarSeq_le_at_fixedPoint`,
  `Papers.arxiv_2602_05779.abs_nloVarSeq_le`
* `Papers.arxiv_2602_05779.nloVarSeq_three_ne_unrepaired_formula`

## Source correspondence

* Section 2 (`main.tex:236` one-sided fixed-point convergence criterion $V'(q^*) < 1$):
  `neg_half_le_deriv_varianceMap_of_fixedPoint`, `exists_pos_tendsto_varianceMap_of_deriv_lt_one`.
* Section 2.2 (, `main.tex:408`): `gaussianOperator`,
  `gaussianOperator_def`, `gaussianOperator_eq_integral_gaussianReal`,
  `gaussianOperator_eq_integral_stdGaussian`, `fourthMomentGap`, `fourthMomentGap_def`,
  `fourthMomentGap_nonneg_of_bdd`, `fourthMomentGap_pos_of_two_intervals`.
* Section 2 (`\eqref{eq:vmap_general}`, `main.tex:233`), Section 2.2 (`main.tex:410, 417`), and
  Appendix E (, `\eqref{eq:app_vmap}`, `main.tex:1074, 1078`):
  `varSeq_eq_fixedPoint`.
* Appendix E, Lemma E.1 (, `main.tex:1086–1097`):
  `fourthMomentSeq_eq_sum`, `fourthMomentSeq_eq_of_sq_ne_one`, `fourthMomentSeq_eq`,
  `neg_half_le_deriv_varianceMap_of_fixedPoint`, `fourthMomentSeq_eq_varianceMap_fixedPoint`.
* Appendix E, Lemma E.2 (, `main.tex:1110–1121`):
  `nloVarSeq_two_eq_zero`, `nloVarSeq_eq_sum`.
* Section 2.2, Theorem 2.2 (, `\eqref{abs_upper_bound_nlo}`,
  `main.tex:419–426`) and Appendix E proof (`main.tex:1144–1152`): `nloVarSeq_closed_form`,
  `abs_nloVarSeq_le_at_fixedPoint`, `abs_nloVarSeq_le`, `nloVarSeq_three_ne_unrepaired_formula`.

## Formalization notes

* In the intermediate algebra of Appendix E (`main.tex:1144–1152` of `arXiv:2602.05779v2`),
  substituting $r^{(\ell-i-1)}$ from Lemma E.1 into Lemma E.2 yields exponent $2(\ell - i - 2)$
  rather than $2(\ell - i - 1)$, so the exact numerator factor in `nloVarSeq_closed_form` is
  $(1 - V'(q^*)^{\ell-2})(1 - V'(q^*)^{\ell-1})$ rather than
  $(1 - V'(q^*)^{\ell-2})(1 - V'(q^*)^{\ell+1})$ (`nloVarSeq_three_ne_unrepaired_formula`, with an
  unconditional Edge-of-Chaos witness on `crelu` in `StabilitySynthesis.lean`). Since both factors
  lie in $(0, 1]$ for $0 < V'(q^*) < 1$ and $\ell \ge 3$, the uniform upper bound of Theorem 2.2
  (`abs_nloVarSeq_le`, `\eqref{abs_upper_bound_nlo}`) holds unchanged.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2602_05779

/-- The Gaussian integral operator
$\langle f(z) \rangle_q = (2 \pi q)^{-1/2} \int_{\mathbb{R}} f(z) e^{-z^2 / (2q)}\,dz$
used in the finite-dimensional variance and fourth-moment recursion equations. -/
def gaussianOperator (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 / √(2 * Real.pi * q)) * ∫ z : ℝ, f z * Real.exp (-z ^ 2 / (2 * q))

/-- Defining formula for `gaussianOperator`. -/
theorem gaussianOperator_def (q : ℝ) (f : ℝ → ℝ) :
    gaussianOperator q f =
      (1 / √(2 * Real.pi * q)) * ∫ z : ℝ, f z * Real.exp (-z ^ 2 / (2 * q)) := by
  rfl

/-- The fourth-moment non-Gaussianity factor
$\langle \phi^4(z) \rangle_q - \langle \phi^2(z) \rangle_q^2$ driving the fourth-moment recursion
for activation function $\phi$ at variance $q$. -/
def fourthMomentGap (φ : ℝ → ℝ) (q : ℝ) : ℝ :=
  gaussianOperator q (fun z ↦ (φ z) ^ 4) - (gaussianOperator q (fun z ↦ (φ z) ^ 2)) ^ 2

/-- Defining formula for `fourthMomentGap`. -/
theorem fourthMomentGap_def (φ : ℝ → ℝ) (q : ℝ) :
    fourthMomentGap φ q =
      gaussianOperator q (fun z ↦ (φ z) ^ 4) -
        (gaussianOperator q (fun z ↦ (φ z) ^ 2)) ^ 2 := by
  rfl

/-- Representation of `gaussianOperator q f` for $q > 0$ as the expectation of $f$ under the
canonical Gaussian measure `ProbabilityTheory.gaussianReal 0 q.toNNReal`. -/
theorem gaussianOperator_eq_integral_gaussianReal {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) :
    gaussianOperator q f = ∫ z : ℝ, f z ∂gaussianReal 0 q.toNNReal := by
  have hv : q.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hq).ne'
  rw [gaussianOperator_def, integral_gaussianReal_eq_integral_smul hv,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [gaussianPDFReal_def, smul_eq_mul, Real.coe_toNNReal q hq.le, sub_zero, one_div]
  ring

/-- Representation of `gaussianOperator q f` for $q > 0$ as the expectation of
$z \mapsto f(\sqrt{q}\,z)$ under the canonical standard Gaussian measure
`ProbabilityTheory.gaussianReal 0 1`. -/
theorem gaussianOperator_eq_integral_stdGaussian {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) :
    gaussianOperator q f = ∫ z : ℝ, f (√q * z) ∂gaussianReal 0 1 := by
  have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq
  set g : ℝ → ℝ := fun y ↦ f y * Real.exp (-y ^ 2 / (2 * q))
  have hg_sub : ∀ z : ℝ, f (√q * z) * Real.exp (-z ^ 2 / 2) = g (√q * z) := fun z ↦ by
    simp only [g]
    have hexp : -z ^ 2 / 2 = -(√q * z) ^ 2 / (2 * q) := by
      rw [mul_pow, Real.sq_sqrt hq.le]
      field_simp [hq.ne']
    rw [hexp]
  rw [gaussianOperator_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : (∫ z : ℝ, gaussianPDFReal 0 1 z • f (√q * z)) =
      (1 / √(2 * Real.pi)) * ∫ z : ℝ, g (√q * z) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [gaussianPDFReal_zero_one_apply, smul_eq_mul, ← hg_sub z]
    ring
  rw [hpdf, MeasureTheory.Measure.integral_comp_mul_left g √q, abs_inv,
    abs_of_pos hsq_pos, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.sqrt_mul (by positivity), div_mul_eq_div_div, div_eq_mul_inv (1 / √(2 * Real.pi))]

private lemma fourthMomentGap_eq_centered_integral {φ : ℝ → ℝ} {M q : ℝ}
    (hcont : Continuous φ) (hbdd : ∀ z, |φ z| ≤ M) (hq : 0 < q) :
    fourthMomentGap φ q = (1 / √(2 * Real.pi * q)) *
      ∫ z : ℝ, ((φ z) ^ 2 - (∫ y : ℝ, (φ y) ^ 2 * Real.exp (-y ^ 2 / (2 * q))) /
        √(2 * Real.pi * q)) ^ 2 * Real.exp (-z ^ 2 / (2 * q)) ∧
      Integrable (fun z : ℝ ↦ ((φ z) ^ 2 -
        (∫ y : ℝ, (φ y) ^ 2 * Real.exp (-y ^ 2 / (2 * q))) / √(2 * Real.pi * q)) ^ 2 *
          Real.exp (-z ^ 2 / (2 * q))) := by
  set w : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / (2 * q))
  set Z : ℝ := √(2 * Real.pi * q)
  set I2 : ℝ := ∫ z : ℝ, (φ z) ^ 2 * w z
  set I4 : ℝ := ∫ z : ℝ, (φ z) ^ 4 * w z
  set t : ℝ := I2 / Z
  have hZ_pos : 0 < Z := by positivity
  have hw_eq : w = fun z ↦ Real.exp (-(1 / (2 * q)) * z ^ 2) := by
    ext z; simp only [w]; congr 1; ring
  have hw_cont : Continuous w := by rw [hw_eq]; fun_prop
  have hw_nonneg : ∀ z, 0 ≤ w z := fun z ↦ Real.exp_nonneg _
  have hw_int : Integrable w := by rw [hw_eq]; exact integrable_exp_neg_mul_sq (by positivity)
  have hw_eval : (∫ z : ℝ, w z) = Z := by
    rw [hw_eq, integral_gaussian (1 / (2 * q)), div_div_eq_mul_div, div_one,
      show Real.pi * (2 * q) = 2 * Real.pi * q by ring]
  have hint2 : Integrable (fun z ↦ (φ z) ^ 2 * w z) := by
    refine (hw_int.const_mul (M ^ 2)).mono' ((hcont.pow 2).mul hw_cont).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nonneg z)), ← sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbdd z) 2) (hw_nonneg z)
  have hint4 : Integrable (fun z ↦ (φ z) ^ 4 * w z) := by
    refine (hw_int.const_mul (M ^ 4)).mono' ((hcont.pow 4).mul hw_cont).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw_nonneg z)),
      show (φ z) ^ 4 = |φ z| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbdd z) 4) (hw_nonneg z)
  have hint_sub : Integrable (fun z ↦ (φ z) ^ 4 * w z - 2 * t * ((φ z) ^ 2 * w z)) :=
    hint4.sub (hint2.const_mul (2 * t))
  have hexp : (fun z ↦ ((φ z) ^ 2 - t) ^ 2 * w z) =
      fun z ↦ ((φ z) ^ 4 * w z - 2 * t * ((φ z) ^ 2 * w z)) + t ^ 2 * w z := by
    ext z; ring
  have hint_centered : Integrable (fun z : ℝ ↦ ((φ z) ^ 2 - t) ^ 2 * w z) := by
    rw [hexp]
    exact hint_sub.add (hw_int.const_mul (t ^ 2))
  have hcentered_eval :
      (∫ z : ℝ, ((φ z) ^ 2 - t) ^ 2 * w z) = I4 - 2 * t * I2 + t ^ 2 * Z := by
    rw [hexp, MeasureTheory.integral_add hint_sub (hw_int.const_mul (t ^ 2)),
      MeasureTheory.integral_sub hint4 (hint2.const_mul (2 * t)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_eval]
  refine ⟨?_, hint_centered⟩
  rw [fourthMomentGap_def, gaussianOperator_def, gaussianOperator_def]
  change (1 / Z) * I4 - ((1 / Z) * I2) ^ 2 = (1 / Z) * ∫ z : ℝ, ((φ z) ^ 2 - t) ^ 2 * w z
  rw [hcentered_eval]
  simp only [t]
  field_simp [hZ_pos.ne']
  ring

/-- Nonnegativity of `fourthMomentGap φ q` for any continuous bounded activation $\phi$ and
variance $q > 0$. -/
theorem fourthMomentGap_nonneg_of_bdd {φ : ℝ → ℝ} {M q : ℝ}
    (hcont : Continuous φ) (hbdd : ∀ z, |φ z| ≤ M) (hq : 0 < q) :
    0 ≤ fourthMomentGap φ q := by
  obtain ⟨hgap, _⟩ := fourthMomentGap_eq_centered_integral hcont hbdd hq
  rw [hgap]
  refine mul_nonneg (by positivity) (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ?_)
  exact Real.exp_nonneg _

/-- Strict positivity of `fourthMomentGap φ q` for a continuous bounded activation $\phi$
taking values with $(\phi(z))^2 \le M_1$ on $[a, b]$ ($a < b$) and $(\phi(z))^2 \ge M_2$ on
$[c, d]$ ($c < d$) for $M_1 < M_2$, at any variance $q > 0$. -/
theorem fourthMomentGap_pos_of_two_intervals {φ : ℝ → ℝ} {M a b c d M₁ M₂ q : ℝ}
    (hcont : Continuous φ) (hbdd : ∀ z, |φ z| ≤ M) (hab : a < b) (hcd : c < d)
    (hM : M₁ < M₂) (hlow : ∀ z ∈ Set.Icc a b, (φ z) ^ 2 ≤ M₁)
    (hhigh : ∀ z ∈ Set.Icc c d, M₂ ≤ (φ z) ^ 2) (hq : 0 < q) :
    0 < fourthMomentGap φ q := by
  obtain ⟨hgap, hint⟩ := fourthMomentGap_eq_centered_integral hcont hbdd hq
  set w : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / (2 * q))
  set Z : ℝ := √(2 * Real.pi * q)
  set t : ℝ := (∫ y : ℝ, (φ y) ^ 2 * w y) / Z
  have hZ_pos : 0 < Z := by positivity
  have hw_cont : Continuous w := by simp only [w]; fun_prop
  have hw_nonneg : ∀ z, 0 ≤ w z := fun z ↦ Real.exp_nonneg _
  have hfn_cont : Continuous (fun z : ℝ ↦ ((φ z) ^ 2 - t) ^ 2 * w z) :=
    (((hcont.pow 2).sub continuous_const).pow 2).mul hw_cont
  have hfn_nonneg : ∀ z, 0 ≤ ((φ z) ^ 2 - t) ^ 2 * w z :=
    fun z ↦ mul_nonneg (sq_nonneg _) (hw_nonneg z)
  have hint_pos : 0 < ∫ z : ℝ, ((φ z) ^ 2 - t) ^ 2 * w z := by
    rcases le_or_gt t ((M₁ + M₂) / 2) with ht | ht
    · have hle : (∫ z in Set.Icc c d, ((φ z) ^ 2 - t) ^ 2 * w z) ≤
          ∫ z : ℝ, ((φ z) ^ 2 - t) ^ 2 * w z :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall hfn_nonneg)
      have hpos_sub : 0 < ∫ z in c..d, ((φ z) ^ 2 - t) ^ 2 * w z := by
        refine intervalIntegral.integral_pos hcd hfn_cont.continuousOn
          (fun z _ ↦ hfn_nonneg z) ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hmid := hhigh ((c + d) / 2) ⟨by linarith, by linarith⟩
        exact mul_pos (sq_pos_of_pos (by linarith)) (Real.exp_pos _)
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hcd.le] at hle
      exact hpos_sub.trans_le hle
    · have hle : (∫ z in Set.Icc a b, ((φ z) ^ 2 - t) ^ 2 * w z) ≤
          ∫ z : ℝ, ((φ z) ^ 2 - t) ^ 2 * w z :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall hfn_nonneg)
      have hpos_sub : 0 < ∫ z in a..b, ((φ z) ^ 2 - t) ^ 2 * w z := by
        refine intervalIntegral.integral_pos hab hfn_cont.continuousOn
          (fun z _ ↦ hfn_nonneg z) ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hmid := hlow ((a + b) / 2) ⟨by linarith, by linarith⟩
        exact mul_pos (sq_pos_of_neg (by linarith)) (Real.exp_pos _)
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab.le] at hle
      exact hpos_sub.trans_le hle
  rw [hgap]
  exact mul_pos (div_pos zero_lt_one hZ_pos) hint_pos

/-- If the layer variance sequence satisfies $q(\ell + 1) = V(q(\ell))$ for all $\ell \ge 1$ and
is initialized at a fixed point $q(1) = q^*$ with $V(q^*) = q^*$, then $q(\ell) = q^*$ for every
layer $\ell \ge 1$. -/
theorem varSeq_eq_fixedPoint {V : ℝ → ℝ} {q : ℕ → ℝ} {qStar : ℝ}
    (hrec : ∀ ℓ ≥ 1, q (ℓ + 1) = V (q ℓ)) (h1 : q 1 = qStar) (hfp : V qStar = qStar)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    q ℓ = qStar := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact h1
  | succ k hk ih => rw [hrec k hk, ih, hfp]

/-- If the fourth-moment sequence $r$ satisfies the affine recursion
$r(\ell + 1) = V'(q^*)^2 r(\ell) + \sigma_w^4 (\langle \phi^4(z) \rangle_{q^*} -
\langle \phi^2(z) \rangle_{q^*}^2)$ for all $\ell \ge 1$ with $r(1) = 0$, then for $\ell \ge 2$,
$r(\ell) = \sigma_w^4 (\langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2)
\sum_{i=0}^{\ell-2} V'(q^*)^{2i}$. -/
theorem fourthMomentSeq_eq_sum {V φ : ℝ → ℝ} {r : ℕ → ℝ} {σw : ℝ} {qStar : ℝ}
    (hrec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hr1 : r 1 = 0) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    r ℓ = σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
      ∑ i ∈ Finset.Iic (ℓ - 2), (deriv V qStar) ^ (2 * i) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h2 := hrec 1 le_rfl
    rw [hr1] at h2
    rw [Nat.sub_self, ← Nat.range_succ_eq_Iic, Finset.sum_range_one, mul_zero, pow_zero, mul_one]
    linarith
  | succ k hk ih =>
    rw [hrec k (by omega), ih, show k + 1 - 2 = (k - 2) + 1 by omega,
      ← Nat.range_succ_eq_Iic (k - 2 + 1), Finset.sum_range_succ', Nat.range_succ_eq_Iic (k - 2)]
    have hsum :
        ∑ i ∈ Finset.Iic (k - 2), (deriv V qStar) ^ (2 * (i + 1)) =
          (deriv V qStar) ^ 2 * ∑ i ∈ Finset.Iic (k - 2), (deriv V qStar) ^ (2 * i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show 2 * (i + 1) = 2 + 2 * i by ring, pow_add]
    rw [hsum, mul_zero, pow_zero]
    ring

/-- If the fourth-moment sequence $r$ satisfies the affine recursion at $q^*$ with
$V'(q^*)^2 \ne 1$ and $r(1) = 0$, then for every $\ell \ge 2$,
$r(\ell) = \sigma_w^4 (\langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2)
\frac{1 - V'(q^*)^{2(\ell-1)}}{1 - V'(q^*)^2}$. -/
theorem fourthMomentSeq_eq_of_sq_ne_one {V φ : ℝ → ℝ} {r : ℕ → ℝ} {σw : ℝ} {qStar : ℝ}
    (hrec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hv : (deriv V qStar) ^ 2 ≠ 1) (hr1 : r 1 = 0) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    r ℓ = σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
      ((1 - (deriv V qStar) ^ (2 * (ℓ - 1))) / (1 - (deriv V qStar) ^ 2)) := by
  rw [fourthMomentSeq_eq_sum hrec hr1 hℓ]
  congr 1
  rw [← Nat.range_succ_eq_Iic, show ℓ - 2 + 1 = ℓ - 1 by omega,
    Finset.sum_congr rfl (fun i _ ↦ pow_mul (deriv V qStar) 2 i), geom_sum_eq hv, ← pow_mul,
    div_eq_div_iff (sub_ne_zero.mpr hv) (sub_ne_zero.mpr hv.symm)]
  ring

/-- Sharp repaired form of Lemma E.1: if the fourth-moment sequence
$r$ satisfies the affine recursion at $q^*$ with $V'(q^*) \ne 1$, $V'(q^*) \ne -1$, and
$r(1) = 0$, then for every $\ell \ge 2$,
$r(\ell) = \sigma_w^4 (\langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2)
\frac{1 - V'(q^*)^{2(\ell-1)}}{1 - V'(q^*)^2}$. -/
theorem fourthMomentSeq_eq {V φ : ℝ → ℝ} {r : ℕ → ℝ} {σw : ℝ} {qStar : ℝ}
    (hrec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hv1 : deriv V qStar ≠ 1) (hv_neg1 : deriv V qStar ≠ -1) (hr1 : r 1 = 0)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    r ℓ = σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
      ((1 - (deriv V qStar) ^ (2 * (ℓ - 1))) / (1 - (deriv V qStar) ^ 2)) := by
  refine fourthMomentSeq_eq_of_sq_ne_one hrec (fun hsq ↦ ?_) hr1 hℓ
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact hv1 h
  · exact hv_neg1 h

/-- At any fixed point $q^* > 0$ of $V = \mathrm{varianceMap}\;\phi\;\sigma_w^2\;\sigma_b^2$ with
$\sigma_w^2 \ge 0$ and $\sigma_b^2 \ge 0$, the derivative satisfies
$V'(q^*) \ge -1/2 > -1$ automatically. -/
theorem neg_half_le_deriv_varianceMap_of_fixedPoint {φ : ℝ → ℝ} {σwSq σbSq qStar : ℝ}
    (hq : 0 < qStar) (hσw : 0 ≤ σwSq) (hσb : 0 ≤ σbSq)
    (hfp : varianceMap φ σwSq σbSq qStar = qStar) :
    -1 / 2 ≤ deriv (varianceMap φ σwSq σbSq) qStar := by
  set V := varianceMap φ σwSq σbSq
  by_cases hdiff : DifferentiableAt ℝ V qStar
  · rcases eq_or_lt_of_le hσw with rfl | hσw_pos
    · have hVc : V = fun _ ↦ σbSq := funext fun q ↦ by simp [V, varianceMap_apply]
      rw [hVc, deriv_const]
      norm_num
    · set g : ℝ → ℝ → ℝ := fun q y ↦
        (φ y) ^ 2 * (Real.exp (-y ^ 2 / (2 * q)) / √(2 * Real.pi))
      have hg_nonneg : ∀ q y, 0 ≤ g q y := fun q y ↦ by
        simp only [g]; positivity
      have hg_mono : ∀ {q₁ q₂ : ℝ}, 0 < q₁ → q₁ ≤ q₂ → ∀ y, g q₁ y ≤ g q₂ y :=
        fun hq₁ h12 y ↦ by
        simp only [g]
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) (sq_nonneg _)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
      have hg_meas : ∀ {q₁ q₂ : ℝ}, 0 < q₁ → 0 < q₂ →
          AEStronglyMeasurable (g q₁) volume → AEStronglyMeasurable (g q₂) volume :=
        fun {q₁ q₂} _ _ hqm ↦ by
        have heq : g q₂ = fun y ↦
            g q₁ y * Real.exp (-y ^ 2 / (2 * q₂) - (-y ^ 2 / (2 * q₁))) := by
          ext y
          simp only [g]
          rw [Real.exp_sub]
          have hexp : Real.exp (-y ^ 2 / (2 * q₁)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp]
        rw [heq]
        exact hqm.mul (by fun_prop : Continuous fun y : ℝ ↦
          Real.exp (-y ^ 2 / (2 * q₂) - (-y ^ 2 / (2 * q₁)))).aestronglyMeasurable
      have hsub_eq : ∀ {q : ℝ}, 0 < q →
          (fun z : ℝ ↦ (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) = fun z ↦ g q (√q * z) :=
        fun {q} hq' ↦ funext fun z ↦ by
        simp only [g, gaussianPDFReal_zero_one_apply]
        congr 2
        rw [mul_pow, Real.sq_sqrt hq'.le]
        field_simp [hq'.ne']
      have hint_iff : ∀ {q : ℝ}, 0 < q →
          (Integrable (fun z ↦ (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) ↔ Integrable (g q)) :=
        fun {q} hq' ↦ by
        rw [hsub_eq hq']
        exact MeasureTheory.integrable_comp_mul_left_iff (g q) (Real.sqrt_pos.mpr hq').ne'
      have hG_eq : ∀ {q : ℝ}, 0 < q →
          √q * (V q - σbSq) = σwSq * ∫ y : ℝ, g q y := fun {q} hq' ↦ by
        have hsq_pos : 0 < √q := Real.sqrt_pos.mpr hq'
        rw [show V q - σbSq = σwSq * ∫ z : ℝ, (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z by
            simp only [V, varianceMap_apply]; ring,
          hsub_eq hq', MeasureTheory.Measure.integral_comp_mul_left (g q) √q,
          abs_inv, abs_of_pos hsq_pos, smul_eq_mul]
        field_simp [hsq_pos.ne']
      by_cases hint_star : Integrable (g qStar)
      · have hG_le : ∀ q ∈ Set.Ioo 0 qStar,
            √q * (V q - σbSq) ≤ √qStar * (V qStar - σbSq) := fun q hqm ↦ by
          rw [hG_eq hqm.1, hG_eq hq]
          refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ (hg_nonneg q))
            hint_star (ae_of_all _ (hg_mono hqm.1 hqm.2.le))) hσw
        set G : ℝ → ℝ := fun q ↦ √q * (V q - σbSq)
        have hG_deriv : HasDerivAt G
            ((1 / (2 * √qStar)) * (V qStar - σbSq) + √qStar * deriv V qStar) qStar := by
          have h1 := Real.hasDerivAt_sqrt hq.ne'
          have h2 := hdiff.hasDerivAt.sub_const σbSq
          exact (h1.mul h2).congr_deriv (by ring)
        have hslope_lim : Tendsto (slope G qStar) (𝓝[<] qStar)
            (𝓝 ((1 / (2 * √qStar)) * (V qStar - σbSq) + √qStar * deriv V qStar)) := by
          have hd := hG_deriv.hasDerivWithinAt (s := Set.Iic qStar)
          rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at hd
          exact hd
        have hslope_nn : ∀ᶠ q in 𝓝[<] qStar, 0 ≤ slope G qStar q := by
          filter_upwards [Ioo_mem_nhdsLT hq] with q hqm
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (sub_nonpos.mpr (hG_le q hqm)) (sub_neg.mpr hqm.2).le
        have hlim_nn : 0 ≤ (1 / (2 * √qStar)) * (V qStar - σbSq) + √qStar * deriv V qStar :=
          le_of_tendsto_of_tendsto tendsto_const_nhds hslope_lim hslope_nn
        rw [hfp] at hlim_nn
        have hsq_pos : 0 < √qStar := Real.sqrt_pos.mpr hq
        have hmul := mul_nonneg (by positivity : 0 ≤ 2 * √qStar) hlim_nn
        have halg : 2 * √qStar * ((1 / (2 * √qStar)) * (qStar - σbSq) + √qStar * deriv V qStar) =
            (qStar - σbSq) + 2 * qStar * deriv V qStar := by
          field_simp [hsq_pos.ne']
          linear_combination 2 * deriv V qStar * Real.mul_self_sqrt hq.le
        rw [halg] at hmul
        nlinarith
      · by_cases hex : ∃ q₀ ∈ Set.Ioo 0 qStar, ¬ Integrable (g q₀)
        · rcases hex with ⟨q₀, hq₀, hnot⟩
          have hV_const : ∀ q ∈ Set.Ioo q₀ qStar, V q = σbSq := fun q hqm ↦ by
            have hq_pos : 0 < q := hq₀.1.trans hqm.1
            have hni_q : ¬ Integrable (g q) := fun hint_q ↦ by
              exact hnot (hint_q.mono' (hg_meas hq_pos hq₀.1 hint_q.aestronglyMeasurable)
                (ae_of_all _ fun y ↦ by
                  rw [Real.norm_of_nonneg (hg_nonneg q₀ y)]
                  exact hg_mono hq₀.1 hqm.1.le y))
            have hni_z : ¬ Integrable (fun z ↦ (φ (√q * z)) ^ 2 * gaussianPDFReal 0 1 z) :=
              fun h ↦ hni_q ((hint_iff hq_pos).mp h)
            simp only [V, varianceMap_apply, integral_undef hni_z, mul_zero, zero_add]
          have hV_star : V qStar = σbSq := by
            have hni_z : ¬ Integrable (fun z ↦ (φ (√qStar * z)) ^ 2 * gaussianPDFReal 0 1 z) :=
              fun h ↦ hint_star ((hint_iff hq).mp h)
            simp only [V, varianceMap_apply, integral_undef hni_z, mul_zero, zero_add]
          have hev_eq : V =ᶠ[𝓝[<] qStar] fun _ ↦ σbSq := by
            filter_upwards [Ioo_mem_nhdsLT hq₀.2] with q hqm
            exact hV_const q hqm
          have hdw0 : HasDerivWithinAt V 0 (Set.Iic qStar) qStar := by
            rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev_eq] with q hq_eq
            rw [slope_def_field, hq_eq, hV_star, sub_self, zero_div]
          have hderiv0 : deriv V qStar = 0 := by
            rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic qStar),
              hdw0.derivWithin (uniqueDiffWithinAt_Iic qStar)]
          linarith
        · push Not at hex
          set qn : ℕ → ℝ := fun n ↦ qStar * (1 - 1 / ((n : ℝ) + 2))
          have hqn_mem : ∀ n : ℕ, qn n ∈ Set.Ioo 0 qStar := fun n ↦ by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
            have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) hn2
            exact ⟨mul_pos hq (by linarith), mul_lt_of_lt_one_right hq (by linarith)⟩
          have hqn_mono : Monotone qn := fun m n hmn ↦ by
            refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hq.le
            exact one_div_le_one_div_of_le (by positivity) (by gcongr)
          have hqn_lim : Tendsto qn atTop (𝓝 qStar) := by
            have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa [qn] using (tendsto_const_nhds (x := qStar)).mul
              ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
          have hmeas_star : AEStronglyMeasurable (g qStar) volume :=
            hg_meas (hqn_mem 0).1 hq (hex (qn 0) (hqn_mem 0)).aestronglyMeasurable
          have hint_lim : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, g (qn n) y) atTop
              (𝓝 ((√qStar * (V qStar - σbSq)) / σwSq)) := by
            have hV_cont : Tendsto (fun n : ℕ ↦ V (qn n)) atTop (𝓝 (V qStar)) :=
              hdiff.continuousAt.tendsto.comp hqn_lim
            have hsqrt_cont : Tendsto (fun n : ℕ ↦ √(qn n)) atTop (𝓝 √qStar) :=
              (Real.continuous_sqrt.tendsto qStar).comp hqn_lim
            have hnum : Tendsto (fun n : ℕ ↦ √(qn n) * (V (qn n) - σbSq) / σwSq) atTop
                (𝓝 (√qStar * (V qStar - σbSq) / σwSq)) :=
              (hsqrt_cont.mul (hV_cont.sub tendsto_const_nhds)).div_const σwSq
            refine hnum.congr (fun n ↦ ?_)
            rw [hG_eq (hqn_mem n).1, mul_div_cancel_left₀ _ hσw_pos.ne']
          set B : ℝ := √qStar * (V qStar - σbSq) / σwSq + 1
          have hint_le_B : ∀ n : ℕ, ∫ y : ℝ, g (qn n) y ≤ B := by
            rcases Metric.tendsto_atTop.mp hint_lim 1 zero_lt_one with ⟨N, hN⟩
            intro n
            rcases le_or_gt N n with hle | hlt
            · have hdist := hN n hle
              rw [Real.dist_eq, abs_lt] at hdist
              linarith
            · have hmono_int : (∫ y : ℝ, g (qn n) y) ≤ ∫ y : ℝ, g (qn N) y :=
                integral_mono_of_nonneg (ae_of_all _ (hg_nonneg (qn n)))
                  (hex (qn N) (hqn_mem N))
                  (ae_of_all _ (hg_mono (hqn_mem n).1 (hqn_mono hlt.le)))
              have hdist := hN N le_rfl
              rw [Real.dist_eq, abs_lt] at hdist
              linarith
          have hlin_tendsto : Tendsto
              (fun n : ℕ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (g (qn n) y)) atTop
              (𝓝 (∫⁻ y : ℝ, ENNReal.ofReal (g qStar y))) := by
            refine MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
              (fun n ↦ (hex (qn n) (hqn_mem n)).aemeasurable.ennreal_ofReal)
              (ae_of_all _ fun y m n hmn ↦ ENNReal.ofReal_le_ofReal
                (hg_mono (hqn_mem m).1 (hqn_mono hmn) y))
              (ae_of_all _ fun y ↦ ENNReal.tendsto_ofReal ?_)
            have hcont_g : ContinuousAt (fun q : ℝ ↦ g q y) qStar := by
              have hne : 2 * qStar ≠ 0 := by positivity
              simp only [g]
              fun_prop (disch := exact hne)
            exact hcont_g.tendsto.comp hqn_lim
          have hlin_le : ∀ n : ℕ,
              (∫⁻ y : ℝ, ENNReal.ofReal (g (qn n) y)) ≤ ENNReal.ofReal B := fun n ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hex (qn n) (hqn_mem n))
              (ae_of_all _ (hg_nonneg (qn n)))]
            exact ENNReal.ofReal_le_ofReal (hint_le_B n)
          have hfin : (∫⁻ y : ℝ, ENNReal.ofReal (g qStar y)) < ⊤ :=
            (le_of_tendsto hlin_tendsto (Filter.Eventually.of_forall hlin_le)).trans_lt
              ENNReal.ofReal_lt_top
          have hint_star' : Integrable (g qStar) := by
            refine ⟨hmeas_star, ?_⟩
            rw [HasFiniteIntegral]
            have hnorm_eq : (fun y : ℝ ↦ (‖g qStar y‖ₑ : ENNReal)) =
                fun y ↦ ENNReal.ofReal (g qStar y) := by
              ext y
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg qStar y)]
            simpa only [hnorm_eq] using hfin
          exact absurd hint_star' hint_star
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    norm_num

/-- Under the paper's standing fixed-point assumption $V = \mathrm{varianceMap}\;\phi\;
\sigma_w^2\;\sigma_b^2$ with $q^* > 0$, $\sigma_b^2 \ge 0$, and $V(q^*) = q^*$, Lemma E.1 holds
assuming only $V'(q^*) \ne 1$ and $r(1) = 0$ (since
$V'(q^*) \ge -1/2 > -1$ follows automatically). -/
theorem fourthMomentSeq_eq_varianceMap_fixedPoint {φ : ℝ → ℝ} {r : ℕ → ℝ} {σw σbSq qStar : ℝ}
    (hq : 0 < qStar) (hσb : 0 ≤ σbSq) (hfp : varianceMap φ (σw ^ 2) σbSq qStar = qStar)
    (hrec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv (varianceMap φ (σw ^ 2) σbSq) qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hv1 : deriv (varianceMap φ (σw ^ 2) σbSq) qStar ≠ 1) (hr1 : r 1 = 0)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    r ℓ = σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
      ((1 - (deriv (varianceMap φ (σw ^ 2) σbSq) qStar) ^ (2 * (ℓ - 1))) /
        (1 - (deriv (varianceMap φ (σw ^ 2) σbSq) qStar) ^ 2)) :=
  fourthMomentSeq_eq hrec hv1
    (fun hneg ↦ by
      linarith [neg_half_le_deriv_varianceMap_of_fixedPoint hq (sq_nonneg σw) hσb hfp])
    hr1 hℓ

/-- One-sided fixed-point convergence criterion (`main.tex:236`): at any fixed point
$q^* > 0$ of `varianceMap φ σwSq σbSq` with $\sigma_w^2 \ge 0$ and $\sigma_b^2 \ge 0$, if
$V = \mathrm{varianceMap}\;\phi\;\sigma_w^2\;\sigma_b^2$ is differentiable at $q^*$ with
$V'(q^*) < 1$, then $V'(q^*) \ge -1/2 > -1$ automatically (`|V'(q^*)| < 1`) and there exists
$\delta > 0$ such that every orbit $q^{(\ell + 1)} = V(q^{(\ell)})$ with $|q^{(0)} - q^*| < \delta$
converges to $q^*$. -/
theorem exists_pos_tendsto_varianceMap_of_deriv_lt_one {φ : ℝ → ℝ} {σwSq σbSq qStar : ℝ}
    (hq : 0 < qStar) (hσw : 0 ≤ σwSq) (hσb : 0 ≤ σbSq)
    (hfp : varianceMap φ σwSq σbSq qStar = qStar)
    (hdiff : DifferentiableAt ℝ (varianceMap φ σwSq σbSq) qStar)
    (hderiv : deriv (varianceMap φ σwSq σbSq) qStar < 1) :
    ∃ δ > 0, ∀ q : ℕ → ℝ, (∀ ℓ, q (ℓ + 1) = varianceMap φ σwSq σbSq (q ℓ)) →
      |q 0 - qStar| < δ →
      Tendsto q atTop (𝓝 qStar) ∧
        Tendsto (fun ℓ ↦ varianceMap φ σwSq σbSq (q ℓ)) atTop (𝓝 qStar) := by
  have hlb : -1 / 2 ≤ deriv (varianceMap φ σwSq σbSq) qStar :=
    neg_half_le_deriv_varianceMap_of_fixedPoint hq hσw hσb hfp
  exact exists_pos_tendsto_of_abs_deriv_lt_one hfp hdiff (abs_lt.mpr ⟨by linarith, hderiv⟩)

/-- Under the next-leading-order variance recursion
$\tilde{q}^{\{1\}(\ell + 1)} = V'(q^*) \tilde{q}^{\{1\}(\ell)} + \frac{1}{2} V''(q^*) r(\ell)$
with Gaussian first-layer initial conditions $\tilde{q}^{\{1\}(1)} = 0$ and $r(1) = 0$, the
second-layer next-leading-order correction also vanishes: $\tilde{q}^{\{1\}(2)} = 0$. -/
theorem nloVarSeq_two_eq_zero {V : ℝ → ℝ} {q1 r : ℕ → ℝ} {qStar : ℝ}
    (hrec : ∀ ℓ ≥ 1, q1 (ℓ + 1) = deriv V qStar * q1 ℓ + (1 / 2) * deriv (deriv V) qStar * r ℓ)
    (hq1 : q1 1 = 0) (hr1 : r 1 = 0) :
    q1 2 = 0 := by
  have h2 := hrec 1 le_rfl
  rw [hq1, hr1] at h2
  linarith

/-- If the next-leading-order variance sequence $q_1$ satisfies
$q_1(\ell + 1) = V'(q^*) q_1(\ell) + \frac{1}{2} V''(q^*) r(\ell)$ for all $\ell \ge 1$ with
$q_1(1) = 0$ and $r(1) = 0$, then for every $\ell \ge 3$,
$q_1(\ell) = \frac{1}{2} V''(q^*) \sum_{i=0}^{\ell-3} V'(q^*)^i r(\ell - i - 1)$. -/
theorem nloVarSeq_eq_sum {V : ℝ → ℝ} {q1 r : ℕ → ℝ} {qStar : ℝ}
    (hrec : ∀ ℓ ≥ 1, q1 (ℓ + 1) = deriv V qStar * q1 ℓ + (1 / 2) * deriv (deriv V) qStar * r ℓ)
    (hq1 : q1 1 = 0) (hr1 : r 1 = 0) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    q1 ℓ = (1 / 2) * deriv (deriv V) qStar *
      ∑ i ∈ Finset.Iic (ℓ - 3), (deriv V qStar) ^ i * r (ℓ - i - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h3 := hrec 2 (by omega)
    rw [nloVarSeq_two_eq_zero hrec hq1 hr1] at h3
    rw [Nat.sub_self, ← Nat.range_succ_eq_Iic, Finset.sum_range_one, pow_zero, Nat.sub_zero,
      one_mul]
    linarith
  | succ k hk ih =>
    rw [hrec k (by omega), ih, show k + 1 - 3 = (k - 3) + 1 by omega,
      ← Nat.range_succ_eq_Iic (k - 3 + 1), Finset.sum_range_succ', Nat.range_succ_eq_Iic (k - 3)]
    have hsum :
        ∑ i ∈ Finset.Iic (k - 3), (deriv V qStar) ^ (i + 1) * r (k + 1 - (i + 1) - 1) =
          deriv V qStar * ∑ i ∈ Finset.Iic (k - 3), (deriv V qStar) ^ i * r (k - i - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + 1 - (i + 1) - 1 = k - i - 1 by omega, pow_succ']
      ring
    rw [hsum, show k + 1 - 0 - 1 = k by omega, pow_zero, one_mul]
    ring

/-- Under the coupled fourth-moment and next-leading-order variance recursions at fixed point
$q^*$ with $V'(q^*)^2 \ne 1$, $q_1(1) = 0$, and $r(1) = 0$, for every layer $\ell \ge 3$,
$q_1(\ell) = \frac{\sigma_w^4}{2} \frac{V''(q^*)}{1 - V'(q^*)^2}
(\langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2)
\frac{(1 - V'(q^*)^{\ell-2})(1 - V'(q^*)^{\ell-1})}{1 - V'(q^*)}$. -/
theorem nloVarSeq_closed_form {V φ : ℝ → ℝ} {q1 r : ℕ → ℝ} {σw qStar : ℝ}
    (hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) = deriv V qStar * q1 ℓ + (1 / 2) * deriv (deriv V) qStar * r ℓ)
    (hv : (deriv V qStar) ^ 2 ≠ 1) (hq1 : q1 1 = 0) (hr1 : r 1 = 0)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    q1 ℓ = (σw ^ 4 / 2) * (deriv (deriv V) qStar / (1 - (deriv V qStar) ^ 2)) *
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
        (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
      (((1 - (deriv V qStar) ^ (ℓ - 2)) * (1 - (deriv V qStar) ^ (ℓ - 1))) /
        (1 - deriv V qStar)) := by
  have hv_ne_one : deriv V qStar ≠ 1 := fun h ↦ hv (by rw [h, one_pow])
  have h1v : 1 - deriv V qStar ≠ 0 := sub_ne_zero.mpr hv_ne_one.symm
  have h1v2 : 1 - (deriv V qStar) ^ 2 ≠ 0 := sub_ne_zero.mpr hv.symm
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have hr2 := hr_rec 1 le_rfl
    have hq3 := hq1_rec 2 (by omega)
    rw [hr1, mul_zero, zero_add] at hr2
    rw [nloVarSeq_two_eq_zero hq1_rec hq1 hr1, mul_zero, zero_add, hr2] at hq3
    change q1 3 = _ at hq3
    rw [hq3]
    simp only [Nat.reduceSub, pow_one]
    field_simp [h1v, h1v2]
  | succ k hk ih =>
    rw [hq1_rec k (by omega), ih, fourthMomentSeq_eq_of_sq_ne_one hr_rec hv hr1 (by omega),
      show k + 1 - 2 = (k - 2) + 1 by omega, show k + 1 - 1 = (k - 2) + 2 by omega,
      show 2 * (k - 1) = (k - 2) + (k - 2) + 2 by omega, show k - 1 = (k - 2) + 1 by omega]
    simp only [pow_add, pow_one]
    field_simp [h1v, h1v2]
    ring

/-- Under the coupled fourth-moment and next-leading-order variance recursions at fixed point
$q^*$ with $0 < V'(q^*) < 1$, $q_1(1) = 0$, and $r(1) = 0$, for every layer $\ell \ge 3$,
$|q_1(\ell)| \le \frac{\sigma_w^4}{2} \frac{|V''(q^*)|\,
|\langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2|}
{(1 - V'(q^*))^2 (1 + V'(q^*))}$. -/
theorem abs_nloVarSeq_le_at_fixedPoint {V φ : ℝ → ℝ} {r q1 : ℕ → ℝ} {σw qStar : ℝ}
    (hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) = deriv V qStar * q1 ℓ + (1 / 2) * deriv (deriv V) qStar * r ℓ)
    (hv_pos : 0 < deriv V qStar) (hv_lt : deriv V qStar < 1)
    (hq1_init : q1 1 = 0) (hr_init : r 1 = 0) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    |q1 ℓ| ≤ (σw ^ 4 / 2) *
      (|deriv (deriv V) qStar| *
        |gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2| /
        ((1 - deriv V qStar) ^ 2 * (1 + deriv V qStar))) := by
  have hv_sq_lt : (deriv V qStar) ^ 2 < 1 := by nlinarith
  rw [nloVarSeq_closed_form hr_rec hq1_rec (ne_of_lt hv_sq_lt) hq1_init hr_init hℓ]
  have h1v_pos : 0 < 1 - deriv V qStar := sub_pos.mpr hv_lt
  have h1vp_pos : 0 < 1 + deriv V qStar := by linarith
  have h1v2_pos : 0 < 1 - (deriv V qStar) ^ 2 := sub_pos.mpr hv_sq_lt
  have hfac1_nonneg : 0 ≤ 1 - (deriv V qStar) ^ (ℓ - 2) :=
    sub_nonneg.mpr (pow_le_one₀ hv_pos.le hv_lt.le)
  have hfac2_nonneg : 0 ≤ 1 - (deriv V qStar) ^ (ℓ - 1) :=
    sub_nonneg.mpr (pow_le_one₀ hv_pos.le hv_lt.le)
  have hfac1_le : 1 - (deriv V qStar) ^ (ℓ - 2) ≤ 1 := by linarith [pow_pos hv_pos (ℓ - 2)]
  have hfac2_le : 1 - (deriv V qStar) ^ (ℓ - 1) ≤ 1 := by linarith [pow_pos hv_pos (ℓ - 1)]
  have hprod_nonneg := mul_nonneg hfac1_nonneg hfac2_nonneg
  have hprod_le : (1 - (deriv V qStar) ^ (ℓ - 2)) * (1 - (deriv V qStar) ^ (ℓ - 1)) ≤ 1 := by
    simpa using mul_le_mul hfac1_le hfac2_le hfac2_nonneg zero_le_one
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σw ^ 4 / 2), abs_div,
    abs_of_pos h1v2_pos, abs_div, abs_of_nonneg hprod_nonneg, abs_of_pos h1v_pos]
  have hdenom_eq :
      (σw ^ 4 / 2) * (|deriv (deriv V) qStar| / (1 - (deriv V qStar) ^ 2)) *
        |gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2| *
        (((1 - (deriv V qStar) ^ (ℓ - 2)) * (1 - (deriv V qStar) ^ (ℓ - 1))) /
          (1 - deriv V qStar)) =
      ((σw ^ 4 / 2) *
        (|deriv (deriv V) qStar| *
          |gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
            (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2| /
          ((1 - deriv V qStar) ^ 2 * (1 + deriv V qStar)))) *
        ((1 - (deriv V qStar) ^ (ℓ - 2)) * (1 - (deriv V qStar) ^ (ℓ - 1))) := by
    rw [show 1 - (deriv V qStar) ^ 2 = (1 - deriv V qStar) * (1 + deriv V qStar) by ring]
    field_simp [h1v_pos.ne', h1vp_pos.ne']
  rw [hdenom_eq]
  exact mul_le_of_le_one_right (by positivity) hprod_le

/-- Under the coupled variance recursion $q(\ell + 1) = V(q(\ell))$, fourth-moment recursion, and
next-leading-order variance recursion initialized at a fixed point $q(1) = q^*$ with
$V(q^*) = q^*$, $0 < V'(q^*) < 1$, $q_1(1) = 0$, and $r(1) = 0$, for every layer $\ell \ge 3$,
$|q_1(\ell)| \le \frac{\sigma_w^4}{2} \frac{|V''(q^*)|\,
|\langle \phi^4(z) \rangle_{q^*} - \langle \phi^2(z) \rangle_{q^*}^2|}
{(1 - V'(q^*))^2 (1 + V'(q^*))}$. -/
theorem abs_nloVarSeq_le {V φ : ℝ → ℝ} {q r q1 : ℕ → ℝ} {σw qStar : ℝ}
    (hq_rec : ∀ ℓ ≥ 1, q (ℓ + 1) = V (q ℓ))
    (hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V (q ℓ)) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator (q ℓ) (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator (q ℓ) (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) = deriv V (q ℓ) * q1 ℓ + (1 / 2) * deriv (deriv V) (q ℓ) * r ℓ)
    (hq_init : q 1 = qStar) (hfp : V qStar = qStar)
    (hv_pos : 0 < deriv V qStar) (hv_lt : deriv V qStar < 1)
    (hq1_init : q1 1 = 0) (hr_init : r 1 = 0) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    |q1 ℓ| ≤ (σw ^ 4 / 2) *
      (|deriv (deriv V) qStar| *
        |gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2| /
        ((1 - deriv V qStar) ^ 2 * (1 + deriv V qStar))) := by
  have hr_fp : ∀ k ≥ 1,
      r (k + 1) = (deriv V qStar) ^ 2 * r k +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) := fun k hk ↦ by
    rw [hr_rec k hk, varSeq_eq_fixedPoint hq_rec hq_init hfp hk]
  have hq1_fp : ∀ k ≥ 1,
      q1 (k + 1) = deriv V qStar * q1 k + (1 / 2) * deriv (deriv V) qStar * r k := fun k hk ↦ by
    rw [hq1_rec k hk, varSeq_eq_fixedPoint hq_rec hq_init hfp hk]
  exact abs_nloVarSeq_le_at_fixedPoint hr_fp hq1_fp hv_pos hv_lt hq1_init hr_init hℓ

/-- At layer $\ell = 3$, whenever $0 < V'(q^*) < 1$, $V''(q^*) \ne 0$, $\sigma_w \ne 0$, and
$\langle \phi^4(z) \rangle_{q^*} \ne \langle \phi^2(z) \rangle_{q^*}^2$, the exact
next-leading-order variance correction $q_1(3) = \frac{1}{2} V''(q^*) r(2)$ differs from the
closed-form expression with numerator exponent $\ell + 1 = 4$ in place of $\ell - 1 = 2$. -/
theorem nloVarSeq_three_ne_unrepaired_formula {V φ : ℝ → ℝ} {q1 r : ℕ → ℝ} {σw qStar : ℝ}
    (hr_rec : ∀ ℓ ≥ 1,
      r (ℓ + 1) = (deriv V qStar) ^ 2 * r ℓ +
        σw ^ 4 * (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2))
    (hq1_rec : ∀ ℓ ≥ 1,
      q1 (ℓ + 1) = deriv V qStar * q1 ℓ + (1 / 2) * deriv (deriv V) qStar * r ℓ)
    (hv_pos : 0 < deriv V qStar) (hv_lt : deriv V qStar < 1)
    (hv2_ne : deriv (deriv V) qStar ≠ 0) (hσ_ne : σw ≠ 0)
    (hgap_ne : gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2 ≠ 0)
    (hq1 : q1 1 = 0) (hr1 : r 1 = 0) :
    q1 3 ≠ (σw ^ 4 / 2) * (deriv (deriv V) qStar / (1 - (deriv V qStar) ^ 2)) *
      (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
        (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
      (((1 - (deriv V qStar) ^ (3 - 2)) * (1 - (deriv V qStar) ^ (3 + 1))) /
        (1 - deriv V qStar)) := by
  have hv_sq_ne : (deriv V qStar) ^ 2 ≠ 1 := by nlinarith
  rw [nloVarSeq_closed_form hr_rec hq1_rec hv_sq_ne hq1 hr1 (le_refl 3)]
  intro hEq
  have h1v_ne : 1 - deriv V qStar ≠ 0 := by linarith
  have h1v2_ne : 1 - (deriv V qStar) ^ 2 ≠ 0 := sub_ne_zero.mpr hv_sq_ne.symm
  have hpref_ne :
      (σw ^ 4 / 2) * (deriv (deriv V) qStar / (1 - (deriv V qStar) ^ 2)) *
        (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity [pow_ne_zero 4 hσ_ne]) (div_ne_zero hv2_ne h1v2_ne))
      hgap_ne
  have hmul :
      (σw ^ 4 / 2) * (deriv (deriv V) qStar / (1 - (deriv V qStar) ^ 2)) *
        (gaussianOperator qStar (fun z ↦ (φ z) ^ 4) -
          (gaussianOperator qStar (fun z ↦ (φ z) ^ 2)) ^ 2) *
        (((1 - (deriv V qStar) ^ (3 - 2)) * (1 - (deriv V qStar) ^ (3 - 1))) /
          (1 - deriv V qStar) -
        ((1 - (deriv V qStar) ^ (3 - 2)) * (1 - (deriv V qStar) ^ (3 + 1))) /
          (1 - deriv V qStar)) = 0 := by linarith
  have hdiff := (mul_eq_zero.mp hmul).resolve_left hpref_ne
  have hfac :
      ((1 - (deriv V qStar) ^ (3 - 2)) * (1 - (deriv V qStar) ^ (3 - 1))) /
        (1 - deriv V qStar) -
      ((1 - (deriv V qStar) ^ (3 - 2)) * (1 - (deriv V qStar) ^ (3 + 1))) /
        (1 - deriv V qStar) =
      -(deriv V qStar) ^ 2 * (1 - (deriv V qStar) ^ 2) := by
    simp only [Nat.reduceSub, Nat.reduceAdd]; field_simp [h1v_ne]; ring
  rw [hfac] at hdiff
  have hv_sq_pos : 0 < (deriv V qStar) ^ 2 := sq_pos_of_pos hv_pos
  have h1v2_pos : 0 < 1 - (deriv V qStar) ^ 2 := by nlinarith
  nlinarith

end Papers.arxiv_2602_05779

end

end
