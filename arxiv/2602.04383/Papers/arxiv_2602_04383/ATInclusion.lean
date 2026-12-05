module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383.
Original paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_04383.Defs
public import Papers.arxiv_2602_04383.TwoStepParisi

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2602_04383.ReplicaSymmetric
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Inclusion of the Replica-Symmetric Phase in the Generalized AT Region (`arXiv:2602.04383v1`)

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the general
inclusion $\mathrm{RS} \subset \mathrm{AT}$ cited in Section 1.3 (`The_generalized_AT-line.tex`,
lines 247–248, 326–351; Jagannath–Tobasco [Theorem 1.8] and Toninelli) of Jean-Christophe
Mourrat and Adrien Schertzer, *"On the local nature of the de Almeida-Thouless line for mixed
$p$-spin glasses"* (`arXiv:2602.04383v1`), proved via two-step replica-symmetry-breaking
perturbations around $m = 0$:

1. **AT-instability 2RSB perturbation (`not_isMinimizer_parisiDirac_of_one_lt_atCoeff`)**:
   Whenever $\beta \ne 0$, $\xi_0(1) > 0$, $q \in Q^*(\beta, h)$, and $\alpha(q, \beta, h) > 1$,
   there exist $q_2 \in (q, 1]$ and $m \in (0, 1)$ such that the two-atom Parisi measure
   $(1 - m)\delta_q + m\delta_{q_2}$ achieves strictly smaller Parisi functional value than
   $\delta_q$.
2. **Phase-diagram inclusion (`rsRegion_subset_atRegion`)**:
   For every finite-support nonnegative mixed $p$-spin coefficient sequence $c$,
   $\mathrm{RS} \subseteq \mathrm{AT}$.
-/

public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Elementary Hyperbolic Estimates and Fourth-Order Taylor Remainder for `log ∘ cosh` -/

section HyperbolicTaylor

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have h1 : Real.tanh x ^ 2 ≤ 1 := (tanh_sq_lt_one x).le
  nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x)]

private lemma sech_sq_eq_one_sub_tanh_sq (x : ℝ) :
    (Real.cosh x)⁻¹ ^ 2 = 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, inv_pow, div_pow]
  field_simp [(Real.cosh_pos x).ne']
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma abs_log_cosh_le (x : ℝ) : |Real.log (Real.cosh x)| ≤ |x| := by
  rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh x))]
  have hle : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
  exact (Real.log_le_log (Real.cosh_pos x) hle).trans_eq (Real.log_exp |x|)

private lemma continuous_log_cosh : Continuous fun x : ℝ ↦ Real.log (Real.cosh x) :=
  Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne'

private lemma cosh_add_le_cosh_mul_exp_abs (x u : ℝ) :
    Real.cosh (x + u) ≤ Real.cosh x * Real.exp |u| := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, show -(x + u) = -x + -u by ring, Real.exp_add]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-x)).le]

private lemma cosh_mul_exp_neg_abs_le_cosh_add (x u : ℝ) :
    Real.cosh x * Real.exp (-|u|) ≤ Real.cosh (x + u) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, show -(x + u) = -x + -u by ring, Real.exp_add]
  have h1 : Real.exp (-|u|) ≤ Real.exp u := Real.exp_le_exp.mpr (neg_abs_le u)
  have h2 : Real.exp (-|u|) ≤ Real.exp (-u) := by
    rw [← abs_neg u]; exact Real.exp_le_exp.mpr (neg_abs_le (-u))
  linarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le,
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-x)).le]

private lemma cosh_rpow_le_exp (x u a : ℝ) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    (Real.cosh (x + u)) ^ a ≤ Real.exp (2 * |x|) * Real.exp (2 * |u|) := by
  have h1 : Real.cosh (x + u) ≤ Real.exp (|x| + |u|) := by
    have hcx : Real.cosh x ≤ Real.exp |x| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
    exact (cosh_add_le_cosh_mul_exp_abs x u).trans
      ((mul_le_mul_of_nonneg_right hcx (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)
  have h2 := (Real.rpow_le_rpow (Real.cosh_pos _).le h1 ha0).trans
    (Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) ha2)
  rw [← Real.exp_mul, mul_comm _ (2 : ℝ)] at h2
  exact h2.trans_eq (by rw [mul_add, Real.exp_add])

private lemma cosh_rpow_mul_log_cosh_le_exp (x u a : ℝ) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    (Real.cosh (x + u)) ^ a * Real.log (Real.cosh (x + u)) ≤
      Real.exp (3 * |x|) * Real.exp (3 * |u|) := by
  have hpow := cosh_rpow_le_exp x u a ha0 ha2
  have hlog : Real.log (Real.cosh (x + u)) ≤ Real.exp (|x| + |u|) :=
    ((abs_log_cosh_le (x + u)).trans' (le_abs_self _)).trans
      ((abs_add_le x u).trans (by linarith [Real.add_one_le_exp (|x| + |u|)]))
  calc (Real.cosh (x + u)) ^ a * Real.log (Real.cosh (x + u))
    _ ≤ (Real.exp (2 * |x|) * Real.exp (2 * |u|)) * Real.exp (|x| + |u|) :=
      mul_le_mul hpow hlog (Real.log_nonneg (Real.one_le_cosh _)) (by positivity)
    _ = Real.exp (3 * |x|) * Real.exp (3 * |u|) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add (3 * |x|)]; congr 1; ring

private lemma exp_div_two_mul_cosh_eq (x : ℝ) :
    Real.exp x / (2 * Real.cosh x) = (1 + Real.tanh x) / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  field_simp [hpos]; ring

private lemma exp_neg_div_two_mul_cosh_eq (x : ℝ) :
    Real.exp (-x) / (2 * Real.cosh x) = (1 - Real.tanh x) / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  field_simp [hpos]; ring

private noncomputable def logCoshD1 (x : ℝ) : ℝ := Real.tanh x
private noncomputable def logCoshD2 (x : ℝ) : ℝ := 1 - Real.tanh x ^ 2
private noncomputable def logCoshD3 (x : ℝ) : ℝ := -2 * Real.tanh x + 2 * Real.tanh x ^ 3
private noncomputable def logCoshD4 (x : ℝ) : ℝ := -2 + 8 * Real.tanh x ^ 2 - 6 * Real.tanh x ^ 4
private noncomputable def logCoshD5 (x : ℝ) : ℝ :=
  (16 * Real.tanh x - 24 * Real.tanh x ^ 3) * (1 - Real.tanh x ^ 2)

private lemma hasDerivAt_real_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  rw [div_pow]; field_simp [(Real.cosh_pos x).ne']

private lemma hasDerivAt_log_cosh (x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (Real.cosh y)) (logCoshD1 x) x := by
  convert ((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne') using 1
  rw [logCoshD1, Real.tanh_eq_sinh_div_cosh]

private lemma hasDerivAt_logCoshD2 (x : ℝ) : HasDerivAt logCoshD2 (logCoshD3 x) x := by
  have hd := ((hasDerivAt_real_tanh x).pow 2).const_sub 1
  exact hd.congr_deriv (by dsimp only [logCoshD3]; ring)

private lemma hasDerivAt_logCoshD3 (x : ℝ) : HasDerivAt logCoshD3 (logCoshD4 x) x := by
  have hd := ((hasDerivAt_real_tanh x).const_mul (-2)).add
    (((hasDerivAt_real_tanh x).pow 3).const_mul 2)
  exact hd.congr_deriv (by dsimp only [logCoshD4]; ring)

private lemma hasDerivAt_logCoshD4 (x : ℝ) : HasDerivAt logCoshD4 (logCoshD5 x) x := by
  have hd := (((hasDerivAt_real_tanh x).pow 2).const_mul 8 |>.const_add (-2)).sub
    (((hasDerivAt_real_tanh x).pow 4).const_mul 6)
  exact hd.congr_deriv (by dsimp only [logCoshD5]; ring)

private lemma abs_logCoshD5_le (x : ℝ) : |logCoshD5 x| ≤ 40 := by
  dsimp only [logCoshD5]
  have ht : |Real.tanh x| ≤ 1 := abs_tanh_le_one x
  have hc : |1 - Real.tanh x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (tanh_sq_lt_one x).le)]; linarith [sq_nonneg (Real.tanh x)]
  have h3 : |Real.tanh x ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  have hlin : |16 * Real.tanh x - 24 * Real.tanh x ^ 3| ≤ 40 := by
    have h1 := abs_sub (16 * Real.tanh x) (24 * Real.tanh x ^ 3)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)] at h1
    linarith
  rw [abs_mul]
  exact (mul_le_mul hlin hc (abs_nonneg _) (by norm_num)).trans_eq (mul_one 40)

private lemma abs_le_of_abs_deriv_le {ψ ψ' : ℝ → ℝ} {n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hψ0 : ψ 0 = 0) (hd : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hbound : ∀ y, |ψ' y| ≤ K * |y| ^ n) (u : ℝ) : |ψ u| ≤ K * |u| ^ (n + 1) := by
  have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := ψ) (f' := ψ') (C := K * |u| ^ n) (s := Set.uIcc 0 u)
    (fun y _ ↦ (hd y).hasDerivWithinAt)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs]
      have hyu : |y| ≤ |u| := by
        rcases Set.mem_uIcc.mp hy with ⟨hy0, hy1⟩ | ⟨hy1, hy0⟩
        · rw [abs_of_nonneg hy0, abs_of_nonneg (hy0.trans hy1)]; exact hy1
        · rw [abs_of_nonpos hy0, abs_of_nonpos (hy1.trans hy0)]; linarith
      exact (hbound y).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hyu n) hK))
    (convex_uIcc 0 u) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [hψ0, sub_zero, Real.norm_eq_abs] at hconv
  simpa [pow_succ, mul_assoc] using hconv

private noncomputable def logCoshTaylor4 (x u : ℝ) : ℝ :=
  Real.log (Real.cosh x) + logCoshD1 x * u + (logCoshD2 x / 2) * u ^ 2 +
    (logCoshD3 x / 6) * u ^ 3 + (logCoshD4 x / 24) * u ^ 4

private lemma abs_log_cosh_add_sub_taylor4_le (x u : ℝ) :
    |Real.log (Real.cosh (x + u)) - logCoshTaylor4 x u| ≤ 40 * |u| ^ 5 := by
  let r4 : ℝ → ℝ := fun v ↦ logCoshD4 (x + v) - logCoshD4 x
  let r3 : ℝ → ℝ := fun v ↦ logCoshD3 (x + v) - (logCoshD3 x + logCoshD4 x * v)
  let r2 : ℝ → ℝ := fun v ↦
    logCoshD2 (x + v) - (logCoshD2 x + logCoshD3 x * v + (logCoshD4 x / 2) * v ^ 2)
  let r1 : ℝ → ℝ := fun v ↦ logCoshD1 (x + v) -
    (logCoshD1 x + logCoshD2 x * v + (logCoshD3 x / 2) * v ^ 2 + (logCoshD4 x / 6) * v ^ 3)
  have hr4 := abs_le_of_abs_deriv_le (ψ := r4) (n := 0) (K := 40) (by norm_num)
    (by dsimp only [r4]; simp)
    (fun v ↦ (((hasDerivAt_logCoshD4 (x + v)).comp v
      ((hasDerivAt_id v).const_add x)).sub_const (logCoshD4 x)).congr_deriv (mul_one _))
    (fun v ↦ by simpa using abs_logCoshD5_le (x + v))
  have hr3 := abs_le_of_abs_deriv_le (ψ := r3) (by norm_num) (by dsimp only [r3]; simp)
    (fun v ↦ (((hasDerivAt_logCoshD3 (x + v)).comp v
      ((hasDerivAt_id v).const_add x)).congr_deriv (mul_one _)).sub
      (((hasDerivAt_id v).const_mul (logCoshD4 x)).const_add (logCoshD3 x))
      |>.congr_deriv (by dsimp only [r4]; ring)) hr4
  have hr2 := abs_le_of_abs_deriv_le (ψ := r2) (by norm_num) (by dsimp only [r2]; simp)
    (fun v ↦ (((hasDerivAt_logCoshD2 (x + v)).comp v
      ((hasDerivAt_id v).const_add x)).congr_deriv (mul_one _)).sub
      ((((hasDerivAt_id v).const_mul (logCoshD3 x)).const_add (logCoshD2 x)).add
        ((hasDerivAt_pow 2 v).const_mul (logCoshD4 x / 2)))
      |>.congr_deriv (by dsimp only [r3]; push_cast; ring)) hr3
  have hr1 := abs_le_of_abs_deriv_le (ψ := r1) (by norm_num) (by dsimp only [r1]; simp)
    (fun v ↦ (((hasDerivAt_real_tanh (x + v)).comp v
      ((hasDerivAt_id v).const_add x)).congr_deriv (mul_one _)).sub
      (((((hasDerivAt_id v).const_mul (logCoshD2 x)).const_add (logCoshD1 x)).add
        ((hasDerivAt_pow 2 v).const_mul (logCoshD3 x / 2))).add
        ((hasDerivAt_pow 3 v).const_mul (logCoshD4 x / 6)))
      |>.congr_deriv (by dsimp only [r2, logCoshD2]; push_cast; ring)) hr2
  exact abs_le_of_abs_deriv_le
    (ψ := fun v ↦ Real.log (Real.cosh (x + v)) - logCoshTaylor4 x v)
    (by norm_num) (by simp [logCoshTaylor4])
    (fun v ↦ (((hasDerivAt_log_cosh (x + v)).comp v
      ((hasDerivAt_id v).const_add x)).congr_deriv (mul_one _)).sub
      ((((((hasDerivAt_id v).const_mul (logCoshD1 x)).const_add (Real.log (Real.cosh x))).add
        ((hasDerivAt_pow 2 v).const_mul (logCoshD2 x / 2))).add
        ((hasDerivAt_pow 3 v).const_mul (logCoshD3 x / 6))).add
        ((hasDerivAt_pow 4 v).const_mul (logCoshD4 x / 24)))
      |>.congr_deriv (by dsimp only [r1]; push_cast; ring)) hr1 u

end HyperbolicTaylor

/-! ### Gaussian Moments, Shifting, and Tilted `log ∘ cosh` Expansion -/

section GaussianTilting

private lemma integrable_exp_mul_abs_gaussianReal (C : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (C * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal |C|).add
    (integrable_exp_mul_gaussianReal (-|C|))).mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 z with hz | hz
  · have hle : C * |z| ≤ |C| * z := by
      rw [abs_of_nonneg hz]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hz
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hle : C * |z| ≤ (-|C|) * z := by
      calc C * |z| = C * (-z) := by rw [abs_of_neg hz]
        _ ≤ |C| * (-z) := mul_le_mul_of_nonneg_right (le_abs_self C) (neg_nonneg.mpr hz.le)
        _ = (-|C|) * z := by ring
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma integrable_log_cosh_affine (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (Real.cosh (a + b * z))) (gaussianReal 0 1) := by
  refine ((integrable_const |a|).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |b|)).mono'
    (continuous_log_cosh.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |Real.log (Real.cosh (a + b * z))| ≤ |a + b * z| := abs_log_cosh_le _
    _ ≤ |a| + |b * z| := abs_add_le _ _
    _ = |a| + |b| * |z| := by rw [abs_mul]

private lemma integrable_abs_z_pow_le_five (k : ℕ) (hk : k ≤ 5) :
    Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal 0 1) := by
  have h5 : Integrable (fun z : ℝ ↦ |z| ^ 5) (gaussianReal 0 1) := by
    have hmem := (memLp_id_gaussianReal (μ := 0) (v := 1) 5).integrable_norm_rpow
      (by norm_num) ENNReal.ofNat_ne_top
    simpa [Real.norm_eq_abs] using hmem
  refine ((integrable_const 1).add h5).mono' (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg z) k)]
  by_cases hz : |z| ≤ 1
  · exact (pow_le_one₀ (abs_nonneg z) hz).trans (le_add_of_nonneg_right (by positivity))
  · push Not at hz; exact (pow_le_pow_right₀ hz.le hk).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_z_pow_le_five (k : ℕ) (hk : k ≤ 5) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) :=
  (integrable_abs_z_pow_le_five k hk).mono' (by fun_prop)
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_pow])

private lemma integrable_one_add_abs_pow_five :
    Integrable (fun z : ℝ ↦ (1 + |z|) ^ 5) (gaussianReal 0 1) := by
  have heq : (fun z : ℝ ↦ (1 + |z|) ^ 5) = fun z : ℝ ↦
      1 + 5 * |z| ^ 1 + 10 * |z| ^ 2 + 10 * |z| ^ 3 + 5 * |z| ^ 4 + |z| ^ 5 := by ext z; ring
  rw [heq]
  exact (((((integrable_const 1).add ((integrable_abs_z_pow_le_five 1 (by omega)).const_mul 5)).add
    ((integrable_abs_z_pow_le_five 2 (by omega)).const_mul 10)).add
    ((integrable_abs_z_pow_le_five 3 (by omega)).const_mul 10)).add
    ((integrable_abs_z_pow_le_five 4 (by omega)).const_mul 5)).add
    (integrable_abs_z_pow_le_five 5 (by omega))

private lemma integral_poly4_gaussianReal (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ z : ℝ, (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4) ∂gaussianReal 0 1 =
      c₀ + c₂ + 3 * c₄ := by
  have hi0 := integrable_const (μ := gaussianReal 0 1) c₀
  have hi1 : Integrable (fun z : ℝ ↦ c₁ * z) (gaussianReal 0 1) := by
    simpa using (integrable_z_pow_le_five 1 (by omega)).const_mul c₁
  have hi2 := (integrable_z_pow_le_five 2 (by omega)).const_mul c₂
  have hi3 := (integrable_z_pow_le_five 3 (by omega)).const_mul c₃
  have hi4 := (integrable_z_pow_le_five 4 (by omega)).const_mul c₄
  have hi01 : Integrable (fun z : ℝ ↦ c₀ + c₁ * z) (gaussianReal 0 1) := hi0.add hi1
  have hi012 : Integrable (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2) (gaussianReal 0 1) :=
    hi01.add hi2
  have hi0123 : Integrable (fun z : ℝ ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3) (gaussianReal 0 1) :=
    hi012.add hi3
  have hz1 : ∫ z : ℝ, z ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hz2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hz3 : ∫ z : ℝ, z ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment, hz1] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hz4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2,
    integral_add hi0 hi1, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hz1, hz2, hz3, hz4]
  ring

private lemma integral_exp_mul_gaussianReal_eq (t : ℝ) :
    ∫ z : ℝ, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t

private lemma integral_exp_mul_mul_gaussianReal (t : ℝ) (g : ℝ → ℝ) :
    ∫ z : ℝ, Real.exp (t * z) * g z ∂gaussianReal 0 1 =
      Real.exp (t ^ 2 / 2) * ∫ z : ℝ, g (z + t) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsh := integral_add_right_eq_self (μ := volume)
    (fun z : ℝ ↦ gaussianPDFReal 0 1 z • (Real.exp (t * z) * g z)) t
  have heq : (fun z : ℝ ↦ gaussianPDFReal 0 1 (z + t) • (Real.exp (t * (z + t)) * g (z + t))) =
      fun z : ℝ ↦ Real.exp (t ^ 2 / 2) * (gaussianPDFReal 0 1 z * g (z + t)) := by
    ext z
    rw [smul_eq_mul, gaussianPDFReal_def]
    dsimp only
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : Real.exp (-(z + t) ^ 2 / 2) * Real.exp (t * (z + t)) =
        Real.exp (t ^ 2 / 2) * Real.exp (-z ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination (Real.sqrt (2 * Real.pi))⁻¹ * g (z + t) * hexp
  rw [← hsh, heq, integral_const_mul]
  congr 1; symm
  simpa [smul_eq_mul] using (integral_gaussianReal_eq_integral_smul
    (μ := 0) (v := 1) (f := fun z ↦ g (z + t)) one_ne_zero)

private lemma integral_cosh_add_gaussianReal (x s : ℝ) :
    ∫ z₂ : ℝ, Real.cosh (x + s * z₂) ∂gaussianReal 0 1 = Real.cosh x * Real.exp (s ^ 2 / 2) := by
  have heq : (fun z₂ : ℝ ↦ Real.cosh (x + s * z₂)) =
      fun z₂ : ℝ ↦ (Real.exp x / 2) * Real.exp (s * z₂) +
        (Real.exp (-x) / 2) * Real.exp ((-s) * z₂) := by
    ext z₂
    rw [Real.cosh_eq, Real.exp_add, show -(x + s * z₂) = -x + (-s) * z₂ by ring, Real.exp_add]
    ring
  rw [heq, integral_add ((integrable_exp_mul_gaussianReal s).const_mul _)
      ((integrable_exp_mul_gaussianReal (-s)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_exp_mul_gaussianReal_eq s, integral_exp_mul_gaussianReal_eq (-s),
    Real.cosh_eq, neg_sq]
  ring

private lemma integral_cosh_mul_log_cosh_div_eq (x : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∫ z₂ : ℝ, Real.cosh (x + Real.sqrt Δ * z₂) *
        Real.log (Real.cosh (x + Real.sqrt Δ * z₂)) ∂gaussianReal 0 1) /
      (Real.cosh x * Real.exp (Δ / 2)) =
      ((1 + Real.tanh x) / 2) *
        (∫ z₂ : ℝ, Real.log (Real.cosh (x + Δ + Real.sqrt Δ * z₂)) ∂gaussianReal 0 1) +
      ((1 - Real.tanh x) / 2) *
        (∫ z₂ : ℝ, Real.log (Real.cosh (x - Δ + Real.sqrt Δ * z₂)) ∂gaussianReal 0 1) := by
  set s : ℝ := Real.sqrt Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg Δ
  have hint_fn (t : ℝ) : Integrable
      (fun z₂ : ℝ ↦ Real.exp (t * z₂) * Real.log (Real.cosh (x + s * z₂)))
      (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_abs_gaussianReal (|t| + s + 1)).const_mul (|x| + 1)).mono'
      (by fun_prop) (Eventually.of_forall fun z₂ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (t * z₂) ≤ Real.exp (|t| * |z₂|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul t z₂))
    have ha : |Real.log (Real.cosh (x + s * z₂))| ≤ |x| + s * |z₂| := by
      calc |Real.log (Real.cosh (x + s * z₂))| ≤ |x + s * z₂| := abs_log_cosh_le _
        _ ≤ |x| + |s * z₂| := abs_add_le _ _
        _ = |x| + s * |z₂| := by rw [abs_mul, abs_of_nonneg hs0]
    have hzexp : s * |z₂| ≤ Real.exp ((s + 1) * |z₂|) :=
      (show s * |z₂| ≤ (s + 1) * |z₂| by nlinarith [abs_nonneg z₂]).trans
        (by linarith [Real.add_one_le_exp ((s + 1) * |z₂|)])
    have h1exp : 1 ≤ Real.exp ((s + 1) * |z₂|) := Real.one_le_exp (by positivity)
    have h2 : |Real.log (Real.cosh (x + s * z₂))| ≤ (|x| + 1) * Real.exp ((s + 1) * |z₂|) := by
      nlinarith [abs_nonneg x]
    calc Real.exp (t * z₂) * |Real.log (Real.cosh (x + s * z₂))|
      _ ≤ Real.exp (|t| * |z₂|) * ((|x| + 1) * Real.exp ((s + 1) * |z₂|)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      _ = (|x| + 1) * Real.exp ((|t| + s + 1) * |z₂|) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have heq : (fun z₂ : ℝ ↦ Real.cosh (x + s * z₂) * Real.log (Real.cosh (x + s * z₂))) =
      fun z₂ : ℝ ↦
        (Real.exp x / 2) * (Real.exp (s * z₂) * Real.log (Real.cosh (x + s * z₂))) +
        (Real.exp (-x) / 2) * (Real.exp ((-s) * z₂) * Real.log (Real.cosh (x + s * z₂))) := by
    ext z₂
    rw [Real.cosh_eq, Real.exp_add, show -(x + s * z₂) = -x + (-s) * z₂ by ring, Real.exp_add]
    ring
  rw [heq, integral_add ((hint_fn s).const_mul _) ((hint_fn (-s)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_exp_mul_mul_gaussianReal s _, integral_exp_mul_mul_gaussianReal (-s) _,
    neg_sq, hs2]
  have hsh1 : (fun z₂ : ℝ ↦ Real.log (Real.cosh (x + s * (z₂ + s)))) =
      fun z₂ : ℝ ↦ Real.log (Real.cosh (x + Δ + s * z₂)) := by
    ext z₂; congr 2; rw [mul_add, ← sq, hs2]; ring
  have hsh2 : (fun z₂ : ℝ ↦ Real.log (Real.cosh (x + s * (z₂ + -s)))) =
      fun z₂ : ℝ ↦ Real.log (Real.cosh (x - Δ + s * z₂)) := by
    ext z₂; congr 2; rw [mul_add, mul_neg, ← sq, hs2]; ring
  rw [hsh1, hsh2, ← exp_div_two_mul_cosh_eq x, ← exp_neg_div_two_mul_cosh_eq x]
  field_simp [(Real.cosh_pos x).ne', (Real.exp_pos (Δ / 2)).ne']

private lemma tilted_log_cosh_branch_le (x Δ a : ℝ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (ha : |a| ≤ Δ) :
    (Real.log (Real.cosh x) + logCoshD1 x * a + (logCoshD2 x / 2) * (a ^ 2 + Δ) +
        (logCoshD3 x / 6) * (a ^ 3 + 3 * a * Δ) +
        (logCoshD4 x / 24) * (a ^ 4 + 6 * a ^ 2 * Δ + 3 * Δ ^ 2)) -
      40 * (Δ ^ 2 * Real.sqrt Δ) * (∫ z₂ : ℝ, (1 + |z₂|) ^ 5 ∂gaussianReal 0 1) ≤
    ∫ z₂ : ℝ, Real.log (Real.cosh (x + a + Real.sqrt Δ * z₂)) ∂gaussianReal 0 1 := by
  set s : ℝ := Real.sqrt Δ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hΔ_le_s : Δ ≤ s := by nlinarith [Real.sqrt_le_sqrt hΔ1, Real.sqrt_one]
  have hs5 : s ^ 5 = Δ ^ 2 * s := by rw [show s ^ 5 = (s ^ 2) ^ 2 * s by ring, hs2]
  have ht4_eq : (fun z₂ : ℝ ↦ logCoshTaylor4 x (a + s * z₂)) = fun z₂ : ℝ ↦
      (Real.log (Real.cosh x) + logCoshD1 x * a + (logCoshD2 x / 2) * a ^ 2 +
        (logCoshD3 x / 6) * a ^ 3 + (logCoshD4 x / 24) * a ^ 4) +
      (logCoshD1 x * s + logCoshD2 x * a * s + (logCoshD3 x / 2) * a ^ 2 * s +
        (logCoshD4 x / 6) * a ^ 3 * s) * z₂ +
      ((logCoshD2 x / 2) * s ^ 2 + (logCoshD3 x / 2) * a * s ^ 2 +
        (logCoshD4 x / 4) * a ^ 2 * s ^ 2) * z₂ ^ 2 +
      ((logCoshD3 x / 6) * s ^ 3 + (logCoshD4 x / 6) * a * s ^ 3) * z₂ ^ 3 +
      ((logCoshD4 x / 24) * s ^ 4) * z₂ ^ 4 := by ext z₂; dsimp only [logCoshTaylor4]; ring
  have hint_t4 : Integrable (fun z₂ : ℝ ↦ logCoshTaylor4 x (a + s * z₂)) (gaussianReal 0 1) := by
    rw [ht4_eq]
    have hi0 : Integrable (fun _ : ℝ ↦ Real.log (Real.cosh x) + logCoshD1 x * a +
        (logCoshD2 x / 2) * a ^ 2 + (logCoshD3 x / 6) * a ^ 3 + (logCoshD4 x / 24) * a ^ 4)
        (gaussianReal 0 1) := integrable_const _
    have hi1 : Integrable (fun z₂ : ℝ ↦ (logCoshD1 x * s + logCoshD2 x * a * s +
        (logCoshD3 x / 2) * a ^ 2 * s + (logCoshD4 x / 6) * a ^ 3 * s) * z₂)
        (gaussianReal 0 1) := by
      simpa only [pow_one] using (integrable_z_pow_le_five 1 (by omega)).const_mul
        (logCoshD1 x * s + logCoshD2 x * a * s + (logCoshD3 x / 2) * a ^ 2 * s +
          (logCoshD4 x / 6) * a ^ 3 * s)
    have hi2 : Integrable (fun z₂ : ℝ ↦ ((logCoshD2 x / 2) * s ^ 2 +
        (logCoshD3 x / 2) * a * s ^ 2 + (logCoshD4 x / 4) * a ^ 2 * s ^ 2) * z₂ ^ 2)
        (gaussianReal 0 1) := (integrable_z_pow_le_five 2 (by omega)).const_mul _
    have hi3 : Integrable (fun z₂ : ℝ ↦ ((logCoshD3 x / 6) * s ^ 3 +
        (logCoshD4 x / 6) * a * s ^ 3) * z₂ ^ 3) (gaussianReal 0 1) :=
      (integrable_z_pow_le_five 3 (by omega)).const_mul _
    have hi4 : Integrable (fun z₂ : ℝ ↦ ((logCoshD4 x / 24) * s ^ 4) * z₂ ^ 4)
        (gaussianReal 0 1) := (integrable_z_pow_le_five 4 (by omega)).const_mul _
    exact (((hi0.add hi1).add hi2).add hi3).add hi4
  have hint_eval :
      ∫ z₂ : ℝ, logCoshTaylor4 x (a + s * z₂) ∂gaussianReal 0 1 =
        Real.log (Real.cosh x) + logCoshD1 x * a + (logCoshD2 x / 2) * (a ^ 2 + Δ) +
          (logCoshD3 x / 6) * (a ^ 3 + 3 * a * Δ) +
          (logCoshD4 x / 24) * (a ^ 4 + 6 * a ^ 2 * Δ + 3 * Δ ^ 2) := by
    rw [ht4_eq, integral_poly4_gaussianReal]
    have hs4 : s ^ 4 = Δ ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    rw [hs2, hs4]; ring
  rw [← hint_eval]
  have hpt : ∀ z₂ : ℝ,
      logCoshTaylor4 x (a + s * z₂) - 40 * (Δ ^ 2 * s) * (1 + |z₂|) ^ 5 ≤
        Real.log (Real.cosh (x + a + s * z₂)) := fun z₂ ↦ by
    have hrem := abs_log_cosh_add_sub_taylor4_le x (a + s * z₂)
    rw [show x + (a + s * z₂) = x + a + s * z₂ by ring] at hrem
    have hu : |a + s * z₂| ≤ s * (1 + |z₂|) := by
      calc |a + s * z₂| ≤ |a| + |s * z₂| := abs_add_le _ _
        _ = |a| + s * |z₂| := by rw [abs_mul, abs_of_nonneg hs0]
        _ ≤ Δ + s * |z₂| := by gcongr
        _ ≤ s + s * |z₂| := by gcongr
        _ = s * (1 + |z₂|) := by ring
    have hpow5 : |a + s * z₂| ^ 5 ≤ (Δ ^ 2 * s) * (1 + |z₂|) ^ 5 :=
      (pow_le_pow_left₀ (abs_nonneg _) hu 5).trans_eq (by rw [mul_pow, hs5])
    have h40 : 40 * |a + s * z₂| ^ 5 ≤ 40 * (Δ ^ 2 * s) * (1 + |z₂|) ^ 5 :=
      (mul_le_mul_of_nonneg_left hpow5 (by norm_num)).trans_eq (mul_assoc _ _ _).symm
    linarith only [(abs_le.mp hrem).1, h40]
  have hm := integral_mono (hint_t4.sub (integrable_one_add_abs_pow_five.const_mul _))
    (integrable_log_cosh_affine (x + a) s) hpt
  dsimp only [Pi.sub_apply] at hm
  rwa [integral_sub hint_t4 (integrable_one_add_abs_pow_five.const_mul _),
    integral_const_mul] at hm

private lemma taylor4_cosh_poly_bound {t Δ s M5 : ℝ} (ht2 : t ^ 2 ≤ 1)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hΔs : Δ ≤ s) :
    (Δ / 2) * t ^ 2 + (Δ ^ 2 / 4) * (1 - t ^ 2) ^ 2 - (6 + 40 * M5) * (Δ ^ 2 * s) ≤
      (Δ / 2) * t ^ 2 + (Δ ^ 2 / 4) * (1 - t ^ 2) ^ 2 +
        (-(1 / 3) * t ^ 2 * (1 - t ^ 2) + (1 / 4) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)) * Δ ^ 3 +
        ((1 / 24) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)) * Δ ^ 4 - 40 * M5 * (Δ ^ 2 * s) := by
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht4 : t ^ 4 ≤ 1 := by nlinarith [ht2, ht0]
  have ha : |-(1 / 3) * t ^ 2 * (1 - t ^ 2)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [ht2, ht0]
  have hb : |(1 / 4) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)| ≤ 4 := by
    rw [abs_le]; constructor <;> nlinarith [ht2, ht4, ht0]
  have herr3 : -5 ≤ -(1 / 3) * t ^ 2 * (1 - t ^ 2) + (1 / 4) * (-2 + 8 * t ^ 2 - 6 * t ^ 4) := by
    linarith only [(abs_le.mp ha).1, (abs_le.mp hb).1]
  have herr4 : -1 ≤ (1 / 24) * (-2 + 8 * t ^ 2 - 6 * t ^ 4) := by nlinarith [ht2, ht4, ht0]
  have hΔ3 : Δ ^ 3 ≤ Δ ^ 2 * s := by nlinarith [sq_nonneg Δ, hΔs]
  have hΔ4 : Δ ^ 4 ≤ Δ ^ 2 * s := by nlinarith [pow_nonneg hΔ0 3, hΔ1, hΔ3]
  have hlo3 : -5 * (Δ ^ 2 * s) ≤
      (-(1 / 3) * t ^ 2 * (1 - t ^ 2) + (1 / 4) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)) * Δ ^ 3 :=
    le_trans (by linarith only [hΔ3]) (mul_le_mul_of_nonneg_right herr3 (pow_nonneg hΔ0 3))
  have hlo4 : -1 * (Δ ^ 2 * s) ≤ ((1 / 24) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)) * Δ ^ 4 :=
    le_trans (by linarith only [hΔ4]) (mul_le_mul_of_nonneg_right herr4 (pow_nonneg hΔ0 4))
  have hdist : (6 + 40 * M5) * (Δ ^ 2 * s) =
      5 * (Δ ^ 2 * s) + 1 * (Δ ^ 2 * s) + 40 * M5 * (Δ ^ 2 * s) := by ring
  linarith only [hlo3, hlo4, hdist]

private lemma tilted_log_cosh_expansion_ge (x : ℝ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    (Δ / 2) * Real.tanh x ^ 2 + (Δ ^ 2 / 4) * (Real.cosh x)⁻¹ ^ 4 -
        (6 + 40 * ∫ z₂ : ℝ, (1 + |z₂|) ^ 5 ∂gaussianReal 0 1) * (Δ ^ 2 * Real.sqrt Δ) ≤
      (∫ z₂ : ℝ, Real.cosh (x + Real.sqrt Δ * z₂) *
          Real.log (Real.cosh (x + Real.sqrt Δ * z₂)) ∂gaussianReal 0 1) /
        (Real.cosh x * Real.exp (Δ / 2)) - Real.log (Real.cosh x) - Δ / 2 := by
  rw [integral_cosh_mul_log_cosh_div_eq x hΔ0]
  set s : ℝ := Real.sqrt Δ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hΔ_le_s : Δ ≤ s := by
    calc Δ = s * s := hs2.symm.trans (sq s)
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hΔ1).trans_eq Real.sqrt_one) hs0
      _ = s := mul_one s
  set t : ℝ := Real.tanh x
  set pPlus : ℝ := (1 + t) / 2
  set pMinus : ℝ := (1 - t) / 2
  have hpPlus_nn : 0 ≤ pPlus := by dsimp only [pPlus, t]; linarith [abs_le.mp (abs_tanh_le_one x)]
  have hpMinus_nn : 0 ≤ pMinus := by
    dsimp only [pMinus, t]; linarith [abs_le.mp (abs_tanh_le_one x)]
  set M5 : ℝ := ∫ z₂ : ℝ, (1 + |z₂|) ^ 5 ∂gaussianReal 0 1
  have hb1 := tilted_log_cosh_branch_le x Δ Δ hΔ0 hΔ1 (abs_of_nonneg hΔ0).le
  have hb2 := tilted_log_cosh_branch_le x Δ (-Δ) hΔ0 hΔ1 (by rw [abs_neg, abs_of_nonneg hΔ0])
  simp_rw [← sub_eq_add_neg x Δ] at hb2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hpPlus_nn)
    (mul_le_mul_of_nonneg_left hb2 hpMinus_nn)
  have halg :
      pPlus * (Real.log (Real.cosh x) + logCoshD1 x * Δ + (logCoshD2 x / 2) * (Δ ^ 2 + Δ) +
          (logCoshD3 x / 6) * (Δ ^ 3 + 3 * Δ * Δ) +
          (logCoshD4 x / 24) * (Δ ^ 4 + 6 * Δ ^ 2 * Δ + 3 * Δ ^ 2) - 40 * (Δ ^ 2 * s) * M5) +
        pMinus * (Real.log (Real.cosh x) + logCoshD1 x * (-Δ) +
          (logCoshD2 x / 2) * ((-Δ) ^ 2 + Δ) +
          (logCoshD3 x / 6) * ((-Δ) ^ 3 + 3 * (-Δ) * Δ) +
          (logCoshD4 x / 24) * ((-Δ) ^ 4 + 6 * (-Δ) ^ 2 * Δ + 3 * Δ ^ 2) -
          40 * (Δ ^ 2 * s) * M5) -
        Real.log (Real.cosh x) - Δ / 2 =
      (Δ / 2) * t ^ 2 + (Δ ^ 2 / 4) * (1 - t ^ 2) ^ 2 +
        (-(1 / 3) * t ^ 2 * (1 - t ^ 2) + (1 / 4) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)) * Δ ^ 3 +
        ((1 / 24) * (-2 + 8 * t ^ 2 - 6 * t ^ 4)) * Δ ^ 4 - 40 * M5 * (Δ ^ 2 * s) := by
    dsimp only [pPlus, pMinus, logCoshD1, logCoshD2, logCoshD3, logCoshD4, t]; ring
  have hc4 : (Real.cosh x)⁻¹ ^ 4 = (1 - t ^ 2) ^ 2 := by
    calc (Real.cosh x)⁻¹ ^ 4 = ((Real.cosh x)⁻¹ ^ 2) ^ 2 := by ring
      _ = (1 - t ^ 2) ^ 2 := by rw [sech_sq_eq_one_sub_tanh_sq x]
  have hpoly := taylor4_cosh_poly_bound (M5 := M5) (tanh_sq_lt_one x).le hΔ0 hΔ1 hΔ_le_s
  rw [hc4]
  dsimp only [pPlus, pMinus, t, s] at hcomb halg hpoly ⊢
  linarith only [hcomb, halg, hpoly]

end GaussianTilting

/-! ### Differentiating the Parameterized Two-Atom Parisi Functional at `a = 1` -/

section TwoAtomDerivative

private noncomputable def twoAtomInnerInt (x s a : ℝ) : ℝ :=
  ∫ z₂ : ℝ, (Real.cosh (x + s * z₂)) ^ a ∂gaussianReal 0 1

private noncomputable def twoAtomInnerDerivInt (x s a : ℝ) : ℝ :=
  ∫ z₂ : ℝ, (Real.cosh (x + s * z₂)) ^ a * Real.log (Real.cosh (x + s * z₂)) ∂gaussianReal 0 1

private noncomputable def twoAtomParamFn (c : ℕ → ℝ) (q₁ q₂ β h a : ℝ) : ℝ :=
  a⁻¹ * (∫ z₁ : ℝ, Real.log (twoAtomInnerInt (h + Real.sqrt (xiDeriv c β q₁) * z₁)
      (Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁)) a) ∂gaussianReal 0 1) +
    (1 / 2) * (xiDeriv c β 1 - xiDeriv c β q₂) -
    (1 / 2) * a * (∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t) -
    (1 / 2) * (∫ t in Set.Icc q₂ 1, t * xiSecondDeriv c β t)

private lemma twoAtomInnerInt_one (x : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    twoAtomInnerInt x (Real.sqrt Δ) 1 = Real.cosh x * Real.exp (Δ / 2) := by
  simp only [twoAtomInnerInt, Real.rpow_one]
  rw [integral_cosh_add_gaussianReal, Real.sq_sqrt hΔ]

private lemma twoAtomParamFn_eq_paperParisiFunctional {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (hle : q₁ ≤ q₂) (β h : ℝ) {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) :
    twoAtomParamFn c q₁ q₂ β h (1 - m) =
      paperParisiFunctional c β h (twoAtomParisiMeasure q₁ q₂ hq₁ hq₂ m hm0 hm1) := by
  rw [paperParisiFunctional_twoAtomParisiMeasure hc hq₁ hq₂ hle hm0 hm1 β h,
    twoAtomParamFn, integral_const_mul]
  rfl

private lemma integral_mul_xiSecondDeriv_Icc {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Icc a b, t * xiSecondDeriv c β t =
      (b * xiDeriv c β b - xi c β b) - (a * xiDeriv c β a - xi c β a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦
      (((hasDerivAt_id t).mul (hasDerivAt_xiDeriv hc β t)).sub
        (hasDerivAt_xi hc β t)).congr_deriv
        (by simp only [id_eq]; ring))
    (continuous_id.mul (continuous_xiSecondDeriv hc β)).continuousOn.intervalIntegrable

private lemma twoAtomParamFn_one_eq_rsFreeEnergy {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1)
    (hle : q₁ ≤ q₂) (β h : ℝ) :
    twoAtomParamFn c q₁ q₂ β h 1 = paperParisiFunctional c β h (parisiDirac q₁ hq₁) := by
  rw [paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq₁ β h, rsFreeEnergy_def,
    twoAtomParamFn]
  set Δ : ℝ := xiDeriv c β q₂ - xiDeriv c β q₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (monotoneOn_xiDeriv hc β hq₁.1 hq₂.1 hle)
  have houter :
      (∫ z₁ : ℝ, Real.log (twoAtomInnerInt (h + Real.sqrt (xiDeriv c β q₁) * z₁)
          (Real.sqrt Δ) 1) ∂gaussianReal 0 1) =
        (∫ z₁ : ℝ, Real.log (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁))
          ∂gaussianReal 0 1) + Δ / 2 := by
    simp_rw [twoAtomInnerInt_one _ hΔ,
      Real.log_mul (Real.cosh_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [integral_add (integrable_log_cosh_affine _ _) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hsym :
      (∫ z₁ : ℝ, Real.log (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁)) ∂gaussianReal 0 1) =
        ∫ z₁ : ℝ, Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c q₁) * z₁))
          ∂gaussianReal 0 1 := by
    rw [xiDeriv_eq_sq_mul_xi0Deriv, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
    · rw [abs_of_neg hβ, neg_mul]
      have hmap : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      calc ∫ z₁ : ℝ, Real.log (Real.cosh (h + -(β * Real.sqrt (xi0Deriv c q₁)) * z₁))
            ∂gaussianReal 0 1
        _ = ∫ z₁ : ℝ, Real.log (Real.cosh (h + -(β * Real.sqrt (xi0Deriv c q₁)) * (-z₁)))
            ∂gaussianReal 0 1 := by
          conv_lhs => rw [← hmap]
          exact integral_map (by fun_prop)
            (continuous_log_cosh.comp (by fun_prop)).aestronglyMeasurable
        _ = ∫ z₁ : ℝ, Real.log (Real.cosh (h + β * Real.sqrt (xi0Deriv c q₁) * z₁))
            ∂gaussianReal 0 1 := by congr 1; ext z₁; ring_nf
  rw [houter, hsym, integral_mul_xiSecondDeriv_Icc hc β hle,
    integral_mul_xiSecondDeriv_Icc hc β hq₂.2]
  dsimp only [Δ]
  simp_rw [xi_eq_sq_mul_xi0, xiDeriv_eq_sq_mul_xi0Deriv]
  ring

private lemma twoAtomInnerInt_integrable (x : ℝ) {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    Integrable (fun z₂ : ℝ ↦ (Real.cosh (x + s * z₂)) ^ a) (gaussianReal 0 1) := by
  have ha0 : 0 ≤ a := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  have ha2 : a ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  refine ((integrable_exp_mul_abs_gaussianReal (2 * s)).const_mul (Real.exp (2 * |x|))).mono'
    ((Real.continuous_cosh.comp (by fun_prop)).rpow_const (fun _ ↦ Or.inl (Real.cosh_pos _).ne')
      |>.aestronglyMeasurable) (Eventually.of_forall fun z₂ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _),
    show 2 * s * |z₂| = 2 * |s * z₂| by rw [abs_mul, abs_of_nonneg hs, mul_assoc]]
  exact cosh_rpow_le_exp x (s * z₂) a ha0 ha2

private lemma twoAtomInnerInt_pos (x : ℝ) {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) : 0 < twoAtomInnerInt x s a := by
  refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (Real.cosh_pos _).le _) (twoAtomInnerInt_integrable x hs ha)).mpr ?_
  have hsupp : Function.support (fun z₂ : ℝ ↦ (Real.cosh (x + s * z₂)) ^ a) = Set.univ := by
    ext z₂; simp [(Real.rpow_pos_of_pos (Real.cosh_pos _) a).ne']
  rw [hsupp, measure_univ]; norm_num

private lemma twoAtomInnerInt_lower_bound (x : ℝ) {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    (Real.cosh x) ^ a * (∫ z₂ : ℝ, Real.exp (-2 * s * |z₂|) ∂gaussianReal 0 1) ≤
      twoAtomInnerInt x s a := by
  have ha0 : 0 ≤ a := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  have ha2 : a ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  rw [twoAtomInnerInt, ← integral_const_mul]
  refine integral_mono ((integrable_exp_mul_abs_gaussianReal (-2 * s)).const_mul _)
    (twoAtomInnerInt_integrable x hs ha) fun z₂ ↦ ?_
  have hc := cosh_mul_exp_neg_abs_le_cosh_add x (s * z₂)
  rw [abs_mul, abs_of_nonneg hs] at hc
  have hpow := Real.rpow_le_rpow (by positivity) hc ha0
  rw [Real.mul_rpow (Real.cosh_pos _).le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
  have hexp : Real.exp (-2 * s * |z₂|) ≤ Real.exp (-(s * |z₂|) * a) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs (abs_nonneg z₂)])
  exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (Real.cosh_pos _).le _)).trans hpow

private lemma twoAtomInnerDerivInt_integrable (x : ℝ) {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    Integrable (fun z₂ : ℝ ↦
      (Real.cosh (x + s * z₂)) ^ a * Real.log (Real.cosh (x + s * z₂))) (gaussianReal 0 1) := by
  have ha0 : 0 ≤ a := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  have ha2 : a ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  refine ((integrable_exp_mul_abs_gaussianReal (3 * s)).const_mul (Real.exp (3 * |x|))).mono'
    (((Real.continuous_cosh.comp (by fun_prop)).rpow_const
      (fun _ ↦ Or.inl (Real.cosh_pos _).ne')).mul
      (continuous_log_cosh.comp (by fun_prop)) |>.aestronglyMeasurable)
    (Eventually.of_forall fun z₂ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _),
    abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _)),
    show 3 * s * |z₂| = 3 * |s * z₂| by rw [abs_mul, abs_of_nonneg hs, mul_assoc]]
  exact cosh_rpow_mul_log_cosh_le_exp x (s * z₂) a ha0 ha2

private lemma twoAtomInnerDerivInt_div_le (x : ℝ) {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    0 ≤ twoAtomInnerDerivInt x s a / twoAtomInnerInt x s a ∧
      twoAtomInnerDerivInt x s a / twoAtomInnerInt x s a ≤
        |x| + s * (∫ z₂ : ℝ, |z₂| * Real.exp (2 * s * |z₂|) ∂gaussianReal 0 1) /
          (∫ z₂ : ℝ, Real.exp (-2 * s * |z₂|) ∂gaussianReal 0 1) := by
  have ha0 : 0 ≤ a := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  have ha2 : a ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  let c₁ : ℝ := ∫ z₂ : ℝ, Real.exp (-2 * s * |z₂|) ∂gaussianReal 0 1
  let C₂ : ℝ := ∫ z₂ : ℝ, |z₂| * Real.exp (2 * s * |z₂|) ∂gaussianReal 0 1
  have hc₁_pos : 0 < c₁ := by
    refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_mul_abs_gaussianReal (-2 * s))).mpr ?_
    have hsupp : Function.support (fun z₂ : ℝ ↦ Real.exp (-2 * s * |z₂|)) = Set.univ := by
      ext z₂; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; norm_num
  have hden := twoAtomInnerInt_lower_bound x hs ha
  have hden_pos : 0 < twoAtomInnerInt x s a := twoAtomInnerInt_pos x hs ha
  have hd_nn : 0 ≤ twoAtomInnerDerivInt x s a := integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _) (Real.log_nonneg (Real.one_le_cosh _))
  refine ⟨div_nonneg hd_nn hden_pos.le, ?_⟩
  have hint_prod : Integrable (fun z₂ : ℝ ↦ |z₂| * Real.exp (2 * s * |z₂|)) (gaussianReal 0 1) := by
    refine (integrable_exp_mul_abs_gaussianReal (2 * s + 1)).mono' (by fun_prop)
      (Eventually.of_forall fun z₂ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have hz : |z₂| ≤ Real.exp |z₂| := by linarith [Real.add_one_le_exp |z₂|]
    calc |z₂| * Real.exp (2 * s * |z₂|) ≤ Real.exp |z₂| * Real.exp (2 * s * |z₂|) :=
          mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ = Real.exp ((2 * s + 1) * |z₂|) := by rw [← Real.exp_add]; congr 1; ring
  have hpt : ∀ z₂ : ℝ,
      (Real.cosh (x + s * z₂)) ^ a * Real.log (Real.cosh (x + s * z₂)) ≤
        |x| * (Real.cosh (x + s * z₂)) ^ a +
          s * (Real.cosh x) ^ a * (|z₂| * Real.exp (2 * s * |z₂|)) := fun z₂ ↦ by
    have hlog : Real.log (Real.cosh (x + s * z₂)) ≤ |x| + s * |z₂| := by
      calc Real.log (Real.cosh (x + s * z₂)) ≤ |Real.log (Real.cosh (x + s * z₂))| :=
          le_abs_self _
        _ ≤ |x + s * z₂| := abs_log_cosh_le _
        _ ≤ |x| + |s * z₂| := abs_add_le _ _
        _ = |x| + s * |z₂| := by rw [abs_mul, abs_of_nonneg hs]
    have hc : (Real.cosh (x + s * z₂)) ^ a ≤ (Real.cosh x) ^ a * Real.exp (2 * s * |z₂|) := by
      have h1 := cosh_add_le_cosh_mul_exp_abs x (s * z₂)
      rw [abs_mul, abs_of_nonneg hs] at h1
      have h2 := Real.rpow_le_rpow (Real.cosh_pos _).le h1 ha0
      rw [Real.mul_rpow (Real.cosh_pos _).le (Real.exp_pos _).le, ← Real.exp_mul] at h2
      have h3 : Real.exp (s * |z₂| * a) ≤ Real.exp (2 * s * |z₂|) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs (abs_nonneg z₂)])
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (Real.cosh_pos _).le _))
    have hmul1 : (Real.cosh (x + s * z₂)) ^ a * Real.log (Real.cosh (x + s * z₂)) ≤
        |x| * (Real.cosh (x + s * z₂)) ^ a + s * |z₂| * (Real.cosh (x + s * z₂)) ^ a := by
      have := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (Real.cosh_pos (x + s * z₂)).le a)
      linarith
    have hmul2 : s * |z₂| * (Real.cosh (x + s * z₂)) ^ a ≤
        s * (Real.cosh x) ^ a * (|z₂| * Real.exp (2 * s * |z₂|)) := by
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg hs (abs_nonneg z₂)); linarith
    linarith
  have hintA := (twoAtomInnerInt_integrable x hs ha).const_mul |x|
  have hintB := hint_prod.const_mul (s * (Real.cosh x) ^ a)
  have hintAB : Integrable (fun z₂ : ℝ ↦
      |x| * (Real.cosh (x + s * z₂)) ^ a +
        s * (Real.cosh x) ^ a * (|z₂| * Real.exp (2 * s * |z₂|))) (gaussianReal 0 1) :=
    hintA.add hintB
  have hd_le := integral_mono (twoAtomInnerDerivInt_integrable x hs ha) hintAB hpt
  rw [integral_add hintA hintB, integral_const_mul, integral_const_mul] at hd_le
  rw [div_le_iff₀ hden_pos]
  have hC2_term : s * (Real.cosh x) ^ a * C₂ ≤ (s * C₂ / c₁) * twoAtomInnerInt x s a := by
    rw [← mul_le_mul_iff_left₀ hc₁_pos]
    have hC2_nn : 0 ≤ C₂ := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hden (mul_nonneg hs hC2_nn)
    calc s * (Real.cosh x) ^ a * C₂ * c₁ = s * C₂ * ((Real.cosh x) ^ a * c₁) := by ring
      _ ≤ s * C₂ * twoAtomInnerInt x s a := hmul
      _ = (s * C₂ / c₁) * twoAtomInnerInt x s a * c₁ := by field_simp [hc₁_pos.ne']
  calc twoAtomInnerDerivInt x s a ≤ |x| * twoAtomInnerInt x s a + s * (Real.cosh x) ^ a * C₂ :=
        hd_le
    _ ≤ |x| * twoAtomInnerInt x s a + (s * C₂ / c₁) * twoAtomInnerInt x s a := by linarith
    _ = (|x| + s * C₂ / c₁) * twoAtomInnerInt x s a := by ring

private lemma continuous_twoAtomInnerInt {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) : Continuous fun x ↦ twoAtomInnerInt x s a := by
  have ha0 : 0 ≤ a := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  have ha2 : a ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (F := fun x z₂ ↦ (Real.cosh (x + s * z₂)) ^ a)
    (bound := fun z₂ : ℝ ↦ Real.exp (2 * (|x₀| + 1)) * Real.exp (2 * s * |z₂|))
    (Eventually.of_forall fun x ↦ (twoAtomInnerInt_integrable x hs ha).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
      Eventually.of_forall fun z₂ ↦ ?_)
    ((integrable_exp_mul_abs_gaussianReal (2 * s)).const_mul _)
    (Eventually.of_forall fun z₂ ↦ ((Real.continuous_cosh.comp (by fun_prop)).rpow_const
      (fun _ ↦ Or.inl (Real.cosh_pos _).ne')).continuousAt)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _)]
  have hxDist : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hx' : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
  have h1 := cosh_rpow_le_exp x (s * z₂) a ha0 ha2
  rw [abs_mul, abs_of_nonneg hs, ← mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith : 2 * |x| ≤ 2 * (|x₀| + 1))) (Real.exp_pos _).le)

private lemma continuous_twoAtomInnerDerivInt {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) : Continuous fun x ↦ twoAtomInnerDerivInt x s a := by
  have ha0 : 0 ≤ a := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  have ha2 : a ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha); linarith
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated
    (F := fun x z₂ ↦ (Real.cosh (x + s * z₂)) ^ a * Real.log (Real.cosh (x + s * z₂)))
    (bound := fun z₂ : ℝ ↦ Real.exp (3 * (|x₀| + 1)) * Real.exp (3 * s * |z₂|))
    (Eventually.of_forall fun x ↦ (twoAtomInnerDerivInt_integrable x hs ha).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
      Eventually.of_forall fun z₂ ↦ ?_)
    ((integrable_exp_mul_abs_gaussianReal (3 * s)).const_mul _)
    (Eventually.of_forall fun z₂ ↦ (((Real.continuous_cosh.comp (by fun_prop)).rpow_const
      (fun _ ↦ Or.inl (Real.cosh_pos _).ne')).mul
      (continuous_log_cosh.comp (by fun_prop))).continuousAt)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _),
    abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _))]
  have hxDist : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  have hx' : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
  have h1 := cosh_rpow_mul_log_cosh_le_exp x (s * z₂) a ha0 ha2
  rw [abs_mul, abs_of_nonneg hs, ← mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith : 3 * |x| ≤ 3 * (|x₀| + 1))) (Real.exp_pos _).le)

private lemma hasDerivAt_twoAtomInnerInt (x : ℝ) {s : ℝ} (hs : 0 ≤ s) {a : ℝ}
    (ha : a ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    HasDerivAt (fun a' ↦ twoAtomInnerInt x s a') (twoAtomInnerDerivInt x s a) a := by
  have hball : Metric.ball (1 : ℝ) (1 / 2) ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds ha
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a' z₂ ↦ (Real.cosh (x + s * z₂)) ^ a')
    (F' := fun a' z₂ ↦ (Real.cosh (x + s * z₂)) ^ a' * Real.log (Real.cosh (x + s * z₂))) hball
    (Filter.eventually_of_mem hball fun a' ha' ↦
      (twoAtomInnerInt_integrable x hs ha').aestronglyMeasurable)
    (twoAtomInnerInt_integrable x hs ha)
      (twoAtomInnerDerivInt_integrable x hs ha).aestronglyMeasurable
    (Eventually.of_forall fun z₂ a' ha' ↦ ?_)
    ((integrable_exp_mul_abs_gaussianReal (3 * s)).const_mul (Real.exp (3 * |x|)))
    (Eventually.of_forall fun z₂ a' _ ↦ ?_)).2
  · have ha0 : 0 ≤ a' := by have := abs_lt.mp (Metric.mem_ball.mp ha'); linarith
    have ha2 : a' ≤ 2 := by have := abs_lt.mp (Metric.mem_ball.mp ha'); linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos _).le _),
      abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh _)),
      show 3 * s * |z₂| = 3 * |s * z₂| by rw [abs_mul, abs_of_nonneg hs, mul_assoc]]
    exact cosh_rpow_mul_log_cosh_le_exp x (s * z₂) a' ha0 ha2
  · have hpos : 0 < Real.cosh (x + s * z₂) := Real.cosh_pos _
    rw [show (fun b : ℝ ↦ (Real.cosh (x + s * z₂)) ^ b) =
        fun b : ℝ ↦ Real.exp (b * Real.log (Real.cosh (x + s * z₂))) from
      funext fun b ↦ (Real.rpow_def_of_pos hpos b).trans (congrArg Real.exp (mul_comm _ _))]
    exact (((hasDerivAt_id' a').mul_const (Real.log (Real.cosh (x + s * z₂)))).exp).congr_deriv
      (by rw [one_mul, mul_comm a', ← Real.rpow_def_of_pos hpos])

private lemma integrable_twoAtomDerivRatio (h s₁ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun z₁ : ℝ ↦
      twoAtomInnerDerivInt (h + s₁ * z₁) s 1 / twoAtomInnerInt (h + s₁ * z₁) s 1)
      (gaussianReal 0 1) := by
  have h1_ball : (1 : ℝ) ∈ Metric.ball (1 : ℝ) (1 / 2) := Metric.mem_ball_self (by norm_num)
  let c₁ : ℝ := ∫ z₂ : ℝ, Real.exp (-2 * s * |z₂|) ∂gaussianReal 0 1
  let C₂ : ℝ := ∫ z₂ : ℝ, |z₂| * Real.exp (2 * s * |z₂|) ∂gaussianReal 0 1
  have hcont : Continuous fun z₁ : ℝ ↦
      twoAtomInnerDerivInt (h + s₁ * z₁) s 1 / twoAtomInnerInt (h + s₁ * z₁) s 1 :=
    ((continuous_twoAtomInnerDerivInt hs h1_ball).comp (by fun_prop)).div
      ((continuous_twoAtomInnerInt hs h1_ball).comp (by fun_prop))
      fun z₁ ↦ (twoAtomInnerInt_pos _ hs h1_ball).ne'
  refine ((integrable_const (|h| + s * C₂ / c₁)).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |s₁|)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun z₁ ↦ ?_)
  obtain ⟨hnn, hle⟩ := twoAtomInnerDerivInt_div_le (h + s₁ * z₁) hs h1_ball
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have habs_x : |h + s₁ * z₁| ≤ |h| + |s₁| * |z₁| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul])
  dsimp only [Pi.add_apply]; linarith

private lemma hasDerivAt_twoAtomParamFn_one {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1)
    (hle : q₁ ≤ q₂) (β h : ℝ) :
    HasDerivAt (twoAtomParamFn c q₁ q₂ β h)
      ((∫ z₁ : ℝ,
        (twoAtomInnerDerivInt (h + Real.sqrt (xiDeriv c β q₁) * z₁)
            (Real.sqrt (xiDeriv c β q₂ - xiDeriv c β q₁)) 1 /
          (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁) *
            Real.exp ((xiDeriv c β q₂ - xiDeriv c β q₁) / 2)) -
          Real.log (Real.cosh (h + Real.sqrt (xiDeriv c β q₁) * z₁)) -
          (xiDeriv c β q₂ - xiDeriv c β q₁) / 2) ∂gaussianReal 0 1) -
        (1 / 2) * (∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t)) 1 := by
  set s₁ : ℝ := Real.sqrt (xiDeriv c β q₁)
  set Δ : ℝ := xiDeriv c β q₂ - xiDeriv c β q₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (monotoneOn_xiDeriv hc β hq₁.1 hq₂.1 hle)
  set s : ℝ := Real.sqrt Δ
  have hs : 0 ≤ s := Real.sqrt_nonneg Δ
  let c₁ : ℝ := ∫ z₂ : ℝ, Real.exp (-2 * s * |z₂|) ∂gaussianReal 0 1
  let C₂ : ℝ := ∫ z₂ : ℝ, |z₂| * Real.exp (2 * s * |z₂|) ∂gaussianReal 0 1
  have hball : Metric.ball (1 : ℝ) (1 / 2) ∈ 𝓝 (1 : ℝ) := Metric.ball_mem_nhds 1 (by norm_num)
  have hint_log1 :
      Integrable (fun z₁ : ℝ ↦ Real.log (twoAtomInnerInt (h + s₁ * z₁) s 1))
        (gaussianReal 0 1) := by
    have heq : (fun z₁ : ℝ ↦ Real.log (twoAtomInnerInt (h + s₁ * z₁) s 1)) =
        fun z₁ : ℝ ↦ Real.log (Real.cosh (h + s₁ * z₁)) + Δ / 2 := by
      ext z₁
      rw [twoAtomInnerInt_one _ hΔ, Real.log_mul (Real.cosh_pos _).ne' (Real.exp_pos _).ne',
        Real.log_exp]
    rw [heq]; exact (integrable_log_cosh_affine h s₁).add (integrable_const _)
  have hint_q := integrable_twoAtomDerivRatio h s₁ hs
  have hI : HasDerivAt
      (fun a' ↦ ∫ z₁ : ℝ, Real.log (twoAtomInnerInt (h + s₁ * z₁) s a') ∂gaussianReal 0 1)
      (∫ z₁ : ℝ, twoAtomInnerDerivInt (h + s₁ * z₁) s 1 /
        twoAtomInnerInt (h + s₁ * z₁) s 1 ∂gaussianReal 0 1) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun a' z₁ ↦ Real.log (twoAtomInnerInt (h + s₁ * z₁) s a'))
      (F' := fun a' z₁ ↦ twoAtomInnerDerivInt (h + s₁ * z₁) s a' /
        twoAtomInnerInt (h + s₁ * z₁) s a') hball
      (Filter.eventually_of_mem hball fun a' ha' ↦
        (((continuous_twoAtomInnerInt hs ha').comp (by fun_prop)).log
          fun z₁ ↦ (twoAtomInnerInt_pos _ hs ha').ne').aestronglyMeasurable)
      hint_log1 hint_q.aestronglyMeasurable (Eventually.of_forall fun z₁ a' ha' ↦ ?_)
      ((integrable_const (|h| + s * C₂ / c₁)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |s₁|))
      (Eventually.of_forall fun z₁ a' ha' ↦
        (hasDerivAt_twoAtomInnerInt (h + s₁ * z₁) hs ha').log
          (twoAtomInnerInt_pos _ hs ha').ne')).2
    obtain ⟨hnn, hle_r⟩ := twoAtomInnerDerivInt_div_le (h + s₁ * z₁) hs ha'
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have habs_x : |h + s₁ * z₁| ≤ |h| + |s₁| * |z₁| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul])
    dsimp only [Pi.add_apply]; linarith
  have hinv : HasDerivAt (fun a' : ℝ ↦ a'⁻¹ *
        ∫ z₁ : ℝ, Real.log (twoAtomInnerInt (h + s₁ * z₁) s a') ∂gaussianReal 0 1)
      ((-1) * (∫ z₁ : ℝ, Real.log (twoAtomInnerInt (h + s₁ * z₁) s 1) ∂gaussianReal 0 1) +
        1 * (∫ z₁ : ℝ, twoAtomInnerDerivInt (h + s₁ * z₁) s 1 /
          twoAtomInnerInt (h + s₁ * z₁) s 1 ∂gaussianReal 0 1)) 1 := by
    have hd := (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul hI
    convert hd using 1; norm_num
  have hrem2 :
      HasDerivAt (fun a' : ℝ ↦ (1 / 2) * a' * ∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t)
        ((1 / 2) * ∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t) 1 :=
    (((hasDerivAt_id' (1 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const
      (∫ t in Set.Icc q₁ q₂, t * xiSecondDeriv c β t)).congr_deriv (by ring)
  have hfull :=
    ((hinv.add (hasDerivAt_const 1 ((1 / 2) * (xiDeriv c β 1 - xiDeriv c β q₂)))).sub hrem2).sub
      (hasDerivAt_const 1 ((1 / 2) * ∫ t in Set.Icc q₂ 1, t * xiSecondDeriv c β t))
  refine hfull.congr_deriv ?_
  have heq : (fun z₁ : ℝ ↦
      twoAtomInnerDerivInt (h + s₁ * z₁) s 1 / twoAtomInnerInt (h + s₁ * z₁) s 1 -
        Real.log (twoAtomInnerInt (h + s₁ * z₁) s 1)) =
      fun z₁ : ℝ ↦
        twoAtomInnerDerivInt (h + s₁ * z₁) s 1 / (Real.cosh (h + s₁ * z₁) * Real.exp (Δ / 2)) -
          Real.log (Real.cosh (h + s₁ * z₁)) - Δ / 2 := by
    ext z₁
    rw [twoAtomInnerInt_one _ hΔ, Real.log_mul (Real.cosh_pos _).ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  have hdiff := integral_sub hint_q hint_log1
  rw [heq] at hdiff
  rw [add_zero, sub_zero]
  dsimp only [s, s₁, Δ]
  linarith

end TwoAtomDerivative

/-! ### Main Theorems: AT-Instability 2RSB Perturbation and `RS ⊆ AT` -/

section MainInclusion

private lemma integrable_tanh_sq_affine (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.tanh (a * z + b) ^ 2) (gaussianReal 0 1) :=
  Integrable.of_bound ((continuous_real_tanh.comp (by fun_prop)).pow 2).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)

private lemma integral_tanh_sq_affine_lt_one (a b : ℝ) :
    ∫ z : ℝ, Real.tanh (a * z + b) ^ 2 ∂gaussianReal 0 1 < 1 := by
  have hint := integrable_tanh_sq_affine a b
  have hpos : 0 < ∫ z : ℝ, (1 - Real.tanh (a * z + b) ^ 2) ∂gaussianReal 0 1 := by
    refine (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦
      show (0 : ℝ) ≤ 1 - Real.tanh (a * z + b) ^ 2 by linarith [tanh_sq_lt_one (a * z + b)])
      ((integrable_const 1).sub hint)).mpr ?_
    have heq : Function.support (fun z ↦ 1 - Real.tanh (a * z + b) ^ 2) = Set.univ := by
      ext z; simp [(sub_pos.mpr (tanh_sq_lt_one (a * z + b))).ne']
    rw [heq, measure_univ]; norm_num
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hpos
  linarith

private lemma monotoneOn_xiSecondDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    MonotoneOn (xiSecondDeriv c β) (Set.Ici 0) := by
  intro r hr s hs hrs
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, xiSecondDeriv_eq_sq_mul_xi0SecondDeriv,
    xi0SecondDeriv_eq_sum hc hP, xi0SecondDeriv_eq_sum hc hP]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (sq_nonneg β)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs k)
    (mul_nonneg (by positivity) (hc.nonneg (k + 2)))

private lemma integral_xiSecondDeriv_Icc {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Icc a b, xiSecondDeriv c β t = xiDeriv c β b - xiDeriv c β a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_xiDeriv hc β t)
    (continuous_xiSecondDeriv hc β).continuousOn.intervalIntegrable

/-- If $q \in Q^*(\beta, h)$ violates the generalized AT stability condition
$\alpha(q, \beta, h) > 1$ (with $\beta \ne 0$ and $\xi_0(1) > 0$), then the Dirac measure
$\delta_q$ is not a minimizer of the Parisi functional: there exist $q_2 \in (q, 1]$ and
$m \in (0, 1)$ such that the two-atom Parisi measure $(1 - m)\delta_q + m\delta_{q_2}$ achieves
strictly smaller Parisi functional value. -/
theorem not_isMinimizer_parisiDirac_of_one_lt_atCoeff {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hxi : 0 < xi0 c 1) {β : ℝ} (hβ : β ≠ 0) (h : ℝ)
    {q : ℝ} (hq_fp : q ∈ atFixedPoints c β h) (hat : 1 < atCoeff c q β h) :
    ∃ (q₂ : ℝ) (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1),
      q < q₂ ∧
      paperParisiFunctional c β h (twoAtomParisiMeasure q q₂ hq_fp.1 hq₂ m hm0 hm1) <
        paperParisiFunctional c β h (parisiDirac q hq_fp.1) := by
  have hq_icc : q ∈ Set.Icc (0 : ℝ) 1 := hq_fp.1
  have hq_eq : (∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) = q :=
    hq_fp.2
  have hq_lt1 : q < 1 := by rw [← hq_eq]; exact integral_tanh_sq_affine_lt_one _ _
  set I_sech4 : ℝ :=
    ∫ z, (Real.cosh (Real.sqrt (xiDeriv c β q) * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1
  have hI_sech4_nn : 0 ≤ I_sech4 := integral_nonneg fun _ ↦ by positivity
  have hxi2_pos : 0 < xiSecondDeriv c β q := by
    refine lt_of_le_of_ne (xiSecondDeriv_nonneg hq_icc.1) fun h0 ↦ ?_
    rw [atCoeff_def, ← h0, zero_mul] at hat; linarith
  have hxi2_mono : ∀ ⦃t : ℝ⦄, q ≤ t → xiSecondDeriv c β q ≤ xiSecondDeriv c β t := fun t ht ↦
    monotoneOn_xiSecondDeriv hc β hq_icc.1 (hq_icc.1.trans ht) ht
  set M₁ : ℝ := xiSecondDeriv c β 1
  have hM₁_pos : 0 < M₁ := by
    dsimp only [M₁]
    rw [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv]
    exact mul_pos (sq_pos_of_ne_zero hβ) (hc.xi0SecondDeriv_pos_of_pos hxi zero_lt_one)
  set η_xi : ℝ := (1 / 2) * xiSecondDeriv c β q * (atCoeff c q β h - 1)
  have hη_pos : 0 < η_xi := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ := Metric.continuousAt_iff.mp
    ((continuous_xiSecondDeriv hc β).continuousAt (x := q)) η_xi hη_pos
  set C_rem : ℝ := 6 + 40 * ∫ z₂ : ℝ, (1 + |z₂|) ^ 5 ∂gaussianReal 0 1
  set C_eps : ℝ := C_rem * M₁ ^ 2 * Real.sqrt M₁
  have hC_eps_nn : 0 ≤ C_eps := by
    have h1 : 0 ≤ ∫ z₂ : ℝ, (1 + |z₂|) ^ 5 ∂gaussianReal 0 1 :=
      integral_nonneg fun _ ↦ by positivity
    positivity
  set r_eps : ℝ := ((1 / 8) * xiSecondDeriv c β q * (atCoeff c q β h - 1)) / (2 * (C_eps + 1))
  have hr_pos : 0 < r_eps := by positivity
  set ε : ℝ := min ((1 - q) / 2) (min (δ₁ / 2) (min (1 / M₁) (r_eps ^ 2)))
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (lt_min (half_pos hδ₁_pos) (lt_min (one_div_pos.mpr hM₁_pos)
      (sq_pos_of_pos hr_pos)))
  have hε_1mq : ε ≤ (1 - q) / 2 := min_le_left _ _
  have hε_δ₁ : ε ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_M₁ : ε ≤ 1 / M₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_r : ε ≤ r_eps ^ 2 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  set q₂ : ℝ := q + ε
  have hq₂_gt : q < q₂ := by dsimp only [q₂]; linarith
  have hq₂_icc : q₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq_icc.1], by linarith⟩
  set Δ : ℝ := xiDeriv c β q₂ - xiDeriv c β q
  have hΔ_eq_int : Δ = ∫ t in Set.Icc q q₂, xiSecondDeriv c β t :=
    (integral_xiSecondDeriv_Icc hc β hq₂_gt.le).symm
  have hΔ_ge : ε * xiSecondDeriv c β q ≤ Δ := by
    rw [hΔ_eq_int]
    have hm : (∫ _ in Set.Icc q q₂, xiSecondDeriv c β q) ≤
        ∫ t in Set.Icc q q₂, xiSecondDeriv c β t :=
      setIntegral_mono_on continuousOn_const.integrableOn_Icc
        (continuous_xiSecondDeriv hc β).continuousOn.integrableOn_Icc measurableSet_Icc
        fun _ ht ↦ hxi2_mono ht.1
    rw [setIntegral_const, Real.volume_real_Icc_of_le hq₂_gt.le, smul_eq_mul,
      show q₂ - q = ε by dsimp only [q₂]; ring] at hm
    exact hm
  have hΔ_le : Δ ≤ ε * M₁ := by
    rw [hΔ_eq_int]
    have hm : (∫ t in Set.Icc q q₂, xiSecondDeriv c β t) ≤ ∫ _ in Set.Icc q q₂, M₁ :=
      setIntegral_mono_on (continuous_xiSecondDeriv hc β).continuousOn.integrableOn_Icc
        continuousOn_const.integrableOn_Icc measurableSet_Icc
        fun _ ht ↦ monotoneOn_xiSecondDeriv hc β (hq_icc.1.trans ht.1) zero_le_one
          (ht.2.trans hq₂_icc.2)
    rw [setIntegral_const, Real.volume_real_Icc_of_le hq₂_gt.le, smul_eq_mul,
      show q₂ - q = ε by dsimp only [q₂]; ring] at hm
    exact hm
  have hΔ0 : 0 ≤ Δ := le_trans (by positivity) hΔ_ge
  have hΔ1 : Δ ≤ 1 := hΔ_le.trans ((mul_le_mul_of_nonneg_right hε_M₁ hM₁_pos.le).trans_eq
    (one_div_mul_cancel hM₁_pos.ne'))
  have hd_param := hasDerivAt_twoAtomParamFn_one hc hq_icc hq₂_icc hq₂_gt.le β h
  set D : ℝ := (∫ z₁ : ℝ,
      (twoAtomInnerDerivInt (h + Real.sqrt (xiDeriv c β q) * z₁) (Real.sqrt Δ) 1 /
        (Real.cosh (h + Real.sqrt (xiDeriv c β q) * z₁) * Real.exp (Δ / 2)) -
        Real.log (Real.cosh (h + Real.sqrt (xiDeriv c β q) * z₁)) - Δ / 2) ∂gaussianReal 0 1) -
      (1 / 2) * (∫ t in Set.Icc q q₂, t * xiSecondDeriv c β t)
  have hD_pt : ∀ z₁ : ℝ,
      (Δ / 2) * Real.tanh (Real.sqrt (xiDeriv c β q) * z₁ + h) ^ 2 +
        (Δ ^ 2 / 4) * (Real.cosh (Real.sqrt (xiDeriv c β q) * z₁ + h))⁻¹ ^ 4 -
        C_rem * (Δ ^ 2 * Real.sqrt Δ) ≤
      twoAtomInnerDerivInt (h + Real.sqrt (xiDeriv c β q) * z₁) (Real.sqrt Δ) 1 /
        (Real.cosh (h + Real.sqrt (xiDeriv c β q) * z₁) * Real.exp (Δ / 2)) -
        Real.log (Real.cosh (h + Real.sqrt (xiDeriv c β q) * z₁)) - Δ / 2 := fun z₁ ↦ by
    simp only [twoAtomInnerDerivInt, Real.rpow_one]
    rw [add_comm (Real.sqrt (xiDeriv c β q) * z₁) h]
    exact tilted_log_cosh_expansion_ge (h + Real.sqrt (xiDeriv c β q) * z₁) hΔ0 hΔ1
  have hint_tanh := integrable_tanh_sq_affine (Real.sqrt (xiDeriv c β q)) h
  have hint_sech4 : Integrable
      (fun z₁ : ℝ ↦ (Real.cosh (Real.sqrt (xiDeriv c β q) * z₁ + h))⁻¹ ^ 4)
      (gaussianReal 0 1) :=
    Integrable.of_bound (((Real.continuous_cosh.comp (by fun_prop)).inv₀
      (fun _ ↦ (Real.cosh_pos _).ne')).pow 4).aestronglyMeasurable
      1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sech4_le_one _)
  have hint_rhs : Integrable (fun z₁ : ℝ ↦
      twoAtomInnerDerivInt (h + Real.sqrt (xiDeriv c β q) * z₁) (Real.sqrt Δ) 1 /
        (Real.cosh (h + Real.sqrt (xiDeriv c β q) * z₁) * Real.exp (Δ / 2)) -
        Real.log (Real.cosh (h + Real.sqrt (xiDeriv c β q) * z₁)) - Δ / 2)
      (gaussianReal 0 1) := by
    simp_rw [← twoAtomInnerInt_one _ hΔ0]
    exact ((integrable_twoAtomDerivRatio h (Real.sqrt (xiDeriv c β q)) (Real.sqrt_nonneg Δ)).sub
      (integrable_log_cosh_affine h _)).sub (integrable_const _)
  have hint_lhs_a : Integrable (fun z₁ : ℝ ↦
      (Δ / 2) * Real.tanh (Real.sqrt (xiDeriv c β q) * z₁ + h) ^ 2) (gaussianReal 0 1) :=
    hint_tanh.const_mul _
  have hint_lhs_b : Integrable (fun z₁ : ℝ ↦
      (Δ ^ 2 / 4) * (Real.cosh (Real.sqrt (xiDeriv c β q) * z₁ + h))⁻¹ ^ 4)
      (gaussianReal 0 1) := hint_sech4.const_mul _
  have hint_lhs_ab : Integrable (fun z₁ : ℝ ↦
      (Δ / 2) * Real.tanh (Real.sqrt (xiDeriv c β q) * z₁ + h) ^ 2 +
        (Δ ^ 2 / 4) * (Real.cosh (Real.sqrt (xiDeriv c β q) * z₁ + h))⁻¹ ^ 4)
      (gaussianReal 0 1) := hint_lhs_a.add hint_lhs_b
  have hint_lhs_c := integrable_const (μ := gaussianReal 0 1) (C_rem * (Δ ^ 2 * Real.sqrt Δ))
  have hmono_z1 := integral_mono (hint_lhs_ab.sub hint_lhs_c) hint_rhs hD_pt
  dsimp only [Pi.sub_apply, Pi.add_apply] at hmono_z1
  rw [integral_sub hint_lhs_ab hint_lhs_c, integral_add hint_lhs_a hint_lhs_b,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hq_eq] at hmono_z1
  have hpen_id : (Δ / 2) * q - (1 / 2) * (∫ t in Set.Icc q q₂, t * xiSecondDeriv c β t) =
      -(1 / 2) * (∫ t in Set.Icc q q₂, (t - q) * xiSecondDeriv c β t) := by
    have h1 : Δ * q = ∫ t in Set.Icc q q₂, q * xiSecondDeriv c β t := by
      rw [hΔ_eq_int, integral_const_mul]; ring
    have hsub : (∫ t in Set.Icc q q₂, t * xiSecondDeriv c β t - q * xiSecondDeriv c β t) =
        (∫ t in Set.Icc q q₂, t * xiSecondDeriv c β t) -
          ∫ t in Set.Icc q q₂, q * xiSecondDeriv c β t :=
      integral_sub
        (continuous_id.mul (continuous_xiSecondDeriv hc β)).continuousOn.integrableOn_Icc
        (continuous_const.mul (continuous_xiSecondDeriv hc β)).continuousOn.integrableOn_Icc
    rw [show (fun t : ℝ ↦ t * xiSecondDeriv c β t - q * xiSecondDeriv c β t) =
      fun t : ℝ ↦ (t - q) * xiSecondDeriv c β t from funext fun t ↦ by ring] at hsub
    linarith only [h1, hsub]
  have hpen_le : ∫ t in Set.Icc q q₂, (t - q) * xiSecondDeriv c β t ≤
      (xiSecondDeriv c β q + η_xi) * (ε ^ 2 / 2) := by
    have hpt_t : ∀ t ∈ Set.Icc q q₂,
        (t - q) * xiSecondDeriv c β t ≤ (t - q) * (xiSecondDeriv c β q + η_xi) := fun t ht ↦ by
      have hdist : dist t q < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2, hε_δ₁, hδ₁_pos]
      have hxi_close := (abs_lt.mp (by simpa only [Real.dist_eq] using hδ₁_cont hdist)).2
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ht.1)
    have hm : (∫ t in Set.Icc q q₂, (t - q) * xiSecondDeriv c β t) ≤
        ∫ t in Set.Icc q q₂, (t - q) * (xiSecondDeriv c β q + η_xi) :=
      setIntegral_mono_on
        (((continuous_id.sub continuous_const).mul
          (continuous_xiSecondDeriv hc β)).continuousOn.integrableOn_Icc)
        (((continuous_id.sub continuous_const).mul continuous_const).continuousOn.integrableOn_Icc)
        measurableSet_Icc hpt_t
    have hlin : ∫ t in Set.Icc q q₂, (t - q) * (xiSecondDeriv c β q + η_xi) =
        (xiSecondDeriv c β q + η_xi) * (ε ^ 2 / 2) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq₂_gt.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f' := fun t ↦ (t - q) * (xiSecondDeriv c β q + η_xi))
          (fun t _ ↦
            ((((hasDerivAt_id' t).sub_const q).pow 2).div_const 2 |>.const_mul
              (xiSecondDeriv c β q + η_xi)).congr_deriv (by push_cast; ring))
          ((continuous_id.sub continuous_const).mul
            continuous_const).continuousOn.intervalIntegrable]
      simp only [Pi.pow_apply]; dsimp only [q₂]; ring
    exact hm.trans_eq hlin
  have hquad_ge : (ε ^ 2 / 4) * xiSecondDeriv c β q * atCoeff c q β h ≤
      (Δ ^ 2 / 4) * I_sech4 := by
    have hsq : ε ^ 2 * xiSecondDeriv c β q ^ 2 ≤ Δ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hΔ_ge 2
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 4)) hI_sech4_nn
    rw [atCoeff_def]
    calc (ε ^ 2 / 4) * xiSecondDeriv c β q * (xiSecondDeriv c β q * I_sech4)
      _ = (ε ^ 2 * xiSecondDeriv c β q ^ 2 / 4) * I_sech4 := by ring
      _ ≤ (Δ ^ 2 / 4) * I_sech4 := hmul
  have hrem_le : C_rem * (Δ ^ 2 * Real.sqrt Δ) <
      ε ^ 2 * ((1 / 8) * xiSecondDeriv c β q * (atCoeff c q β h - 1)) := by
    have hΔ2 : Δ ^ 2 ≤ (ε * M₁) ^ 2 := pow_le_pow_left₀ hΔ0 hΔ_le 2
    have hΔsq : Real.sqrt Δ ≤ Real.sqrt (ε * M₁) := Real.sqrt_le_sqrt hΔ_le
    have hC_rem_nn : 0 ≤ C_rem := by
      have : 0 ≤ ∫ z₂ : ℝ, (1 + |z₂|) ^ 5 ∂gaussianReal 0 1 := integral_nonneg fun _ ↦ by positivity
      linarith
    have h1 : C_rem * (Δ ^ 2 * Real.sqrt Δ) ≤ C_eps * (ε ^ 2 * Real.sqrt ε) :=
      (by gcongr : C_rem * (Δ ^ 2 * Real.sqrt Δ) ≤
        C_rem * ((ε * M₁) ^ 2 * Real.sqrt (ε * M₁))).trans_eq
        (by dsimp only [C_eps]; rw [Real.sqrt_mul hε_pos.le]; ring)
    have hsq_eps : Real.sqrt ε ≤ r_eps := by
      have := Real.sqrt_le_sqrt hε_r; rwa [Real.sqrt_sq hr_pos.le] at this
    have hpos_m : 0 < xiSecondDeriv c β q * (atCoeff c q β h - 1) :=
      mul_pos hxi2_pos (sub_pos.mpr hat)
    have h2 : C_eps * Real.sqrt ε < (1 / 8) * xiSecondDeriv c β q * (atCoeff c q β h - 1) := by
      calc C_eps * Real.sqrt ε ≤ C_eps * r_eps := mul_le_mul_of_nonneg_left hsq_eps hC_eps_nn
        _ < (C_eps + 1) * r_eps := mul_lt_mul_of_pos_right (by linarith) hr_pos
        _ = (1 / 16) * xiSecondDeriv c β q * (atCoeff c q β h - 1) := by
          dsimp only [r_eps]; field_simp [(by linarith [hC_eps_nn] : C_eps + 1 ≠ 0)]; ring
        _ < (1 / 8) * xiSecondDeriv c β q * (atCoeff c q β h - 1) := by linarith
    calc C_rem * (Δ ^ 2 * Real.sqrt Δ) ≤ C_eps * (ε ^ 2 * Real.sqrt ε) := h1
      _ = ε ^ 2 * (C_eps * Real.sqrt ε) := by ring
      _ < ε ^ 2 * ((1 / 8) * xiSecondDeriv c β q * (atCoeff c q β h - 1)) :=
        mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hε_pos)
  have hD_pos : 0 < D := by
    dsimp only [D]
    have halg_D : -(1 / 2) * ((xiSecondDeriv c β q + η_xi) * (ε ^ 2 / 2)) +
        (ε ^ 2 / 4) * xiSecondDeriv c β q * atCoeff c q β h -
        ε ^ 2 * ((1 / 8) * xiSecondDeriv c β q * (atCoeff c q β h - 1)) = 0 := by
      dsimp only [η_xi]; ring
    linarith [hmono_z1, hpen_id, hpen_le, hquad_ge, hrem_le, halg_D]
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    hd_param.tendsto_slope_zero (D / 2) (half_pos hD_pos)
  set m : ℝ := min (δ₂ / 2) (1 / 2)
  have hm0 : 0 < m := lt_min (half_pos hδ₂_pos) (by norm_num)
  have hm1 : m < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hslope := abs_lt.mp (hδ₂_sub (neg_ne_zero.mpr hm0.ne') (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hm0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₂_pos)))
  rw [smul_eq_mul, ← sub_eq_add_neg 1 m] at hslope
  have hpos_slope :
      0 < (-m)⁻¹ * (twoAtomParamFn c q q₂ β h (1 - m) - twoAtomParamFn c q q₂ β h 1) := by linarith
  have hlt_param : twoAtomParamFn c q q₂ β h (1 - m) < twoAtomParamFn c q q₂ β h 1 := by
    by_contra hge; push Not at hge
    exact lt_irrefl _ (lt_of_lt_of_le hpos_slope (mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr hm0.le)) (sub_nonneg.mpr hge)))
  rw [twoAtomParamFn_eq_paperParisiFunctional hc hq_icc hq₂_icc hq₂_gt.le β h hm0 hm1,
    twoAtomParamFn_one_eq_rsFreeEnergy hc hq_icc hq₂_icc hq₂_gt.le β h] at hlt_param
  exact ⟨q₂, hq₂_icc, m, hm0, hm1, hq₂_gt, hlt_param⟩

private lemma abs_lip_affine_le {f : ℝ → ℝ} (hlip : ∀ x y, |f x - f y| ≤ |x - y|)
    (w0 s z : ℝ) : |f (w0 + z * s)| ≤ |f 0| + |w0| + |s| * |z| := by
  have hd := hlip (w0 + z * s) 0
  rw [sub_zero] at hd
  have htr := abs_sub_abs_le_abs_sub (f (w0 + z * s)) (f 0)
  have hadd : |w0 + z * s| ≤ |w0| + |s| * |z| :=
    (abs_add_le w0 (z * s)).trans_eq (by rw [abs_mul, mul_comm])
  linarith

private lemma integrable_linear_gaussianReal {f : ℝ → ℝ} (hf : Continuous f)
    (hlip : ∀ x y, |f x - f y| ≤ |x - y|) (w0 s : ℝ) :
    Integrable (fun z : ℝ ↦ f (w0 + z * s)) (gaussianReal 0 1) := by
  refine ((integrable_const (|f 0| + |w0|)).add
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |s|)).mono'
    (hf.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; exact abs_lip_affine_le hlip w0 s z

private lemma integrable_exp_linear_gaussianReal {f : ℝ → ℝ} (hf : Continuous f)
    (hlip : ∀ x y, |f x - f y| ≤ |x - y|) {α : ℝ} (hα : 0 ≤ α) (w0 s : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (α * f (w0 + z * s))) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal (α * |s|)).const_mul
    (Real.exp (α * (|f 0| + |w0|)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul (hf.comp (by fun_prop)))).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : f (w0 + z * s) ≤ |f 0| + |w0| + |s| * |z| :=
    (le_abs_self _).trans (abs_lip_affine_le hlip w0 s z)
  nlinarith [mul_le_mul_of_nonneg_left hle hα]

private lemma parisiDyadicBackward_lipschitz (w : ℕ → ℝ) (ζ : ParisiMeasure)
    (n m : ℕ) (x y : ℝ) :
    |parisiDyadicBackward w ζ n m x - parisiDyadicBackward w ζ n m y| ≤ |x - y| := by
  induction m generalizing x y with
  | zero =>
    rw [parisiDyadicBackward_zero]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_parisiTerminal z).hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact abs_tanh_le_one z)
      convex_univ (Set.mem_univ x) (Set.mem_univ y)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_sub_comm, abs_sub_comm y x] at hlip
  | succ m ih =>
    by_cases hm : m < 2 ^ n
    · rw [parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      set r : ℕ := 2 ^ n - 1 - m
      set α : ℝ := parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)
      set v : ℝ := pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n)
      set f := parisiDyadicBackward w ζ n m
      have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
        Metric.continuousAt_iff.mpr fun e he ↦
          ⟨e, he, fun u hu ↦ (ih u t).trans_lt (by simpa [Real.dist_eq] using hu)⟩
      by_cases hα : 0 < α
      · have hexp (w0 : ℝ) := integrable_exp_linear_gaussianReal hcont ih hα.le w0 (Real.sqrt v)
        have hstep (u₁ u₂ : ℝ) : parisiStepOp α v f u₁ ≤ parisiStepOp α v f u₂ + |u₁ - u₂| := by
          simp only [parisiStepOp_def, hα, ↓reduceIte]
          have hpt : ∀ z, f (u₁ + z * Real.sqrt v) ≤ f (u₂ + z * Real.sqrt v) + |u₁ - u₂| :=
            fun z ↦ by
              have h1 := ih (u₁ + z * Real.sqrt v) (u₂ + z * Real.sqrt v)
              rw [show (u₁ + z * Real.sqrt v) - (u₂ + z * Real.sqrt v) = u₁ - u₂ by ring] at h1
              linarith [(abs_le.mp h1).2]
          have hint_shift : Integrable
              (fun z : ℝ ↦ Real.exp (α * (f (u₂ + z * Real.sqrt v) + |u₁ - u₂|)))
              (gaussianReal 0 1) := by
            simpa only [mul_add, Real.exp_add, mul_comm (Real.exp (α * f _))] using
              (hexp u₂).const_mul (Real.exp (α * |u₁ - u₂|))
          have hm := parisiLogMoment_mono_ae hα (Eventually.of_forall hpt) (hexp u₁) hint_shift
          rwa [parisiLogMoment_add_const hα.ne' (hexp u₂) |u₁ - u₂|] at hm
        have h1 := hstep x y; have h2 := hstep y x; rw [abs_sub_comm y x] at h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [parisiStepOp_def, hα, ↓reduceIte]
        have hx := integrable_linear_gaussianReal hcont ih x (Real.sqrt v)
        have hy := integrable_linear_gaussianReal hcont ih y (Real.sqrt v)
        rw [← integral_sub hx hy]
        have hm := integral_mono (hx.sub hy).abs (integrable_const |x - y|) fun z ↦ by
          have hsub := ih (x + z * Real.sqrt v) (y + z * Real.sqrt v)
          rwa [show (x + z * Real.sqrt v) - (y + z * Real.sqrt v) = x - y by ring] at hsub
        exact (abs_integral_le_integral_abs
          (f := fun z : ℝ ↦ f (x + z * Real.sqrt v) - f (y + z * Real.sqrt v))
          (μ := gaussianReal 0 1)).trans (hm.trans_eq (by simp))
    · rw [parisiDyadicBackward_succ, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]; exact ih x y

private lemma parisiDyadicBackward_nonneg (w : ℕ → ℝ) (ζ : ParisiMeasure) (n m : ℕ) (x : ℝ) :
    0 ≤ parisiDyadicBackward w ζ n m x := by
  induction m generalizing x with
  | zero =>
    rw [parisiDyadicBackward_zero, parisiTerminal_def]
    exact Real.log_nonneg (by linarith [Real.one_le_cosh x])
  | succ m ih =>
    by_cases hm : m < 2 ^ n
    · rw [parisiDyadicBackward_succ, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      set r : ℕ := 2 ^ n - 1 - m
      set α : ℝ := parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)
      set v : ℝ := pSpinCovDeriv w (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv w ((r : ℝ) / (2 : ℝ) ^ n)
      set f := parisiDyadicBackward w ζ n m
      have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
        Metric.continuousAt_iff.mpr fun e he ↦
          ⟨e, he, fun u hu ↦ (parisiDyadicBackward_lipschitz w ζ n m u t).trans_lt
            (by simpa [Real.dist_eq] using hu)⟩
      by_cases hα : 0 < α
      · simp only [parisiStepOp_def, hα, ↓reduceIte, parisiLogMoment_def]
        have hint_exp := integrable_exp_linear_gaussianReal hcont
          (parisiDyadicBackward_lipschitz w ζ n m) hα.le x (Real.sqrt v)
        have h1 : (1 : ℝ) ≤ ∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) ∂gaussianReal 0 1 := by
          rw [← show ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 by simp]
          exact integral_mono (integrable_const 1) hint_exp fun _ ↦
            Real.one_le_exp (mul_nonneg hα.le (ih _))
        exact mul_nonneg (inv_nonneg.mpr hα.le) (Real.log_nonneg h1)
      · simp only [parisiStepOp_def, hα, ↓reduceIte]; exact integral_nonneg fun _ ↦ ih _
    · rw [parisiDyadicBackward_succ, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]; exact ih x

private lemma bddBelow_paperParisiFunctional {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) : BddBelow (Set.range (paperParisiFunctional c β h)) := by
  let w := scaledPSpinWeight c β
  let c₀ : ℝ := min 0 (Classical.choice (inferInstance : Nonempty ℝ))
  refine ⟨c₀ - (1 / 2) * (xiDeriv c β 1 - xi c β 1) - Real.log 2, ?_⟩
  rintro _ ⟨ζ, rfl⟩
  rw [paperParisiFunctional_def, parisiFunctional_def]
  have hinit : c₀ ≤ parisiInit w ζ h := by
    rw [parisiInit_def]
    by_cases hlim : ∃ L, Tendsto (fun n : ℕ ↦ parisiDyadicInit w ζ n h) atTop (𝓝 L)
    · exact (min_le_left _ _).trans (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_nhds_limUnder hlim) (Eventually.of_forall fun n ↦ by
          simpa only [parisiDyadicInit_def] using parisiDyadicBackward_nonneg w ζ n (2 ^ n) h))
    · rw [limUnder_of_not_tendsto hlim]; exact min_le_right _ _
  have hcdf1 (t : ℝ) : parisiCDF ζ t ≤ 1 := by
    rw [parisiCDF_def]
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hint2 : IntegrableOn (fun t ↦ t * xiSecondDeriv c β t) (Set.Icc (0 : ℝ) 1) :=
    (continuous_id.mul (continuous_xiSecondDeriv hc β)).continuousOn.integrableOn_Icc
  have hint1 :
      IntegrableOn (fun t ↦ t * xiSecondDeriv c β t * parisiCDF ζ t) (Set.Icc (0 : ℝ) 1) := by
    have hm : Measurable (parisiCDF ζ) := Monotone.measurable fun a b hab ↦ by
      rw [parisiCDF_def, parisiCDF_def]
      exact MeasureTheory.measureReal_mono fun _ hu ↦ hu.trans hab
    refine Integrable.mono hint2 ((continuous_id.mul (continuous_xiSecondDeriv hc β)).measurable.mul
      hm |>.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    have hcdf0 : 0 ≤ parisiCDF ζ t := by simp [parisiCDF_def, Measure.real]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcdf0]
    exact mul_le_of_le_one_right (abs_nonneg (t * xiSecondDeriv c β t)) (hcdf1 t)
  have hm := setIntegral_mono_on hint1 hint2 measurableSet_Icc fun t ht ↦
    mul_le_of_le_one_right (mul_nonneg ht.1 (xiSecondDeriv_nonneg ht.1)) (hcdf1 t)
  rw [integral_mul_xiSecondDeriv_Icc hc β zero_le_one,
    xi_zero_right, zero_mul, sub_zero, one_mul, sub_zero] at hm
  have hpen : ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv w t * parisiCDF ζ t ≤
      xiDeriv c β 1 - xi c β 1 := by simpa only [xiSecondDeriv_def] using hm
  linarith

private lemma not_isUniqueMinimizer_of_scaledPSpinWeight_eq_zero {c : ℕ → ℝ} {β h : ℝ}
    (hw0 : scaledPSpinWeight c β = 0) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (huniq : IsUniqueMinimizer (paperParisiFunctional c β h) (parisiDirac q hq)) : False := by
  have hconst : ∀ ζ : ParisiMeasure, paperParisiFunctional c β h ζ = Real.log (Real.cosh h) := by
    intro ζ
    rw [paperParisiFunctional_def, hw0, parisiFunctional_zero_weights, parisiTerminal_def,
      Real.log_mul two_ne_zero (Real.cosh_pos h).ne']
    ring
  have hsInf : sInf (Set.range (paperParisiFunctional c β h)) = Real.log (Real.cosh h) := by
    have hrange : Set.range (paperParisiFunctional c β h) = {Real.log (Real.cosh h)} := by
      ext y; simp [hconst, eq_comm]
    rw [hrange, csInf_singleton]
  have h0 := huniq.2 parisiDiracZero (by rw [hsInf, hconst])
  have h1 := huniq.2 parisiDiracOne (by rw [hsInf, hconst])
  exact parisiDiracZero_ne_parisiDiracOne (h0.trans h1.symm)

/-- Every point $(\beta, h)$ in the replica-symmetric phase $\mathrm{RS}$ satisfies the
generalized de Almeida–Thouless stability condition $\alpha(\beta, h) \le 1$, establishing
$\mathrm{RS} \subseteq \mathrm{AT}$ (`The_generalized_AT-line.tex`, lines 247–248, 326–351). -/
theorem rsRegion_subset_atRegion {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    rsRegion c ⊆ atRegion c := by
  rintro ⟨β, h⟩ hrs
  rw [mem_rsRegion_iff] at hrs
  obtain ⟨q, hq_icc, huniq⟩ := hrs
  have hβ_ne : β ≠ 0 := fun hβ0 ↦ by
    subst hβ0
    exact not_isUniqueMinimizer_of_scaledPSpinWeight_eq_zero
      (funext (scaledPSpinWeight_zero c)) hq_icc huniq
  have hxi_pos : 0 < xi0 c 1 := by
    refine lt_of_le_of_ne (xi0_nonneg zero_le_one) fun hxi0 ↦ ?_
    obtain ⟨P, hP⟩ := hc.exists_support_bound
    have hsum0 : ∑ k ∈ Finset.range P, c (k + 2) * (1 : ℝ) ^ (k + 2) = 0 := by
      rw [← xi0_eq_sum hc hP 1, ← hxi0]
    have hall : ∀ k ∈ Finset.range P, c (k + 2) = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hc.nonneg (k + 2)) (by positivity)).mp hsum0
      intro k hk; simpa using hs k hk
    have hc0 : ∀ p : ℕ, c p = 0 := fun p ↦ by
      rcases lt_or_ge p 2 with hp | hp
      · exact hc.eq_zero_of_lt_two hp
      · by_cases hlt : p - 2 < P
        · have := hall (p - 2) (Finset.mem_range.mpr hlt); rwa [Nat.sub_add_cancel hp] at this
        · exact hP p (by omega)
    exact not_isUniqueMinimizer_of_scaledPSpinWeight_eq_zero
      (funext fun p ↦ by simp [scaledPSpinWeight_def, hc0 p]) hq_icc huniq
  have hbdd : BddBelow (Set.range (paperParisiFunctional c β h)) :=
    bddBelow_paperParisiFunctional hc β h
  have hglobal : ∀ μ : ParisiMeasure,
      paperParisiFunctional c β h (parisiDirac q hq_icc) ≤ paperParisiFunctional c β h μ :=
    fun μ ↦ by rw [huniq.1]; exact csInf_le hbdd (mem_range_self μ)
  have hrs_min : IsMinOn (fun r ↦ rsFreeEnergy c r β h) (Set.Icc 0 1) q := fun r hr ↦ by
    change rsFreeEnergy c q β h ≤ rsFreeEnergy c r β h
    rw [← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hq_icc β h,
      ← paperParisiFunctional_parisiDirac_eq_rsFreeEnergy hc hr β h]
    exact hglobal (parisiDirac r hr)
  have hq_fp : q ∈ atFixedPoints c β h :=
    isMinOn_rsFreeEnergy_mem_atFixedPoints hc hxi_pos hβ_ne h hq_icc hrs_min
  have hat_le : atCoeff c q β h ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨q₂, hq₂, m, hm0, hm1, _, hlt⟩ :=
      not_isMinimizer_parisiDirac_of_one_lt_atCoeff hc hxi_pos hβ_ne h hq_fp hgt
    exact absurd hlt (not_lt_of_ge (hglobal (twoAtomParisiMeasure q q₂ hq_icc hq₂ m hm0 hm1)))
  rw [mem_atRegion_iff]
  exact (atInf_le_of_mem hq_fp).trans hat_le

end MainInclusion

end Papers.arxiv_2602_04383
