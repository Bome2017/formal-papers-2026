module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_28518.Curvature

import Papers.arxiv_2609_28518.PoissonMedian

/-!
# Varentropy Mixing Windows and Heat-Kernel Logarithmic Gradient Estimates

Quantitative varentropy mixing-window bounds, local concentration under non-negative Bakry–Émery
curvature, adjoint and heat-kernel inverse transition bounds, and logarithmic gradient and
varentropy estimates for continuous-time heat kernels of finite irreducible Markov chains without
symmetric transition support.

## Main declarations

* `Papers.arxiv_2609_28518.ctmcMixingTime_sub_le_two_div_sq_relaxationTime`.
* `Papers.arxiv_2609_28518.poissonSemigroup_sq_sub_sq_le_mul_sq_graphLipNorm`,
  `Papers.arxiv_2609_28518.supNorm_poissonSemigroup_sq_sub_sq_le`,
  `Papers.arxiv_2609_28518.supNorm_mulVec_exp_sq_sub_sq_le`.
* `Papers.arxiv_2609_28518.ctmcDensity`, `Papers.arxiv_2609_28518.ctmcDensity_pos`,
  `Papers.arxiv_2609_28518.exp_smul_rateOneGenerator_pos`,
  `Papers.arxiv_2609_28518.sum_timeReversed_mul_ctmcDensity_div_le`,
  `Papers.arxiv_2609_28518.graphLipNorm_log_ctmcDensity_le`.
* `Papers.arxiv_2609_28518.invMinOffDiag_timeReversed_le`,
  `Papers.arxiv_2609_28518.invMinPosEntry_exp_smul_rateOneGenerator_le`.
* `Papers.arxiv_2609_28518.graphLipNorm_log_ctmcDensity_le_explicit`,
  `Papers.arxiv_2609_28518.graphLipNorm_log_ctmcDensity_le_mul_sq`,
  `Papers.arxiv_2609_28518.ctmcMaxRelVarentropy_le_mul_sq`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 2.1
  (`\label{subsec:varentropy}`, lines 249–482):
  * `\label{thm:Thm5Salez}`: `ctmcMixingTime_sub_le_two_div_sq_relaxationTime`.
  * `\label{lem:semigroup}`: `poissonSemigroup_sq_sub_sq_le_mul_sq_graphLipNorm`,
    `supNorm_poissonSemigroup_sq_sub_sq_le`, `supNorm_mulVec_exp_sq_sub_sq_le`.
  * `\label{lem:log-Pt-Lip}`: `ctmcDensity`, `exp_smul_rateOneGenerator_pos`,
    `sum_timeReversed_mul_ctmcDensity_div_le`, `graphLipNorm_log_ctmcDensity_le`.
  * `\label{lem:delta-star}`: `invMinOffDiag_timeReversed_le`.
  * `\label{lem:Pt-upper}`: `invMinPosEntry_exp_smul_rateOneGenerator_le`.
  * `\label{thm:3.14}`: `graphLipNorm_log_ctmcDensity_le_explicit`,
    `graphLipNorm_log_ctmcDensity_le_mul_sq`, `ctmcMaxRelVarentropy_le_mul_sq`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. Salez's varentropy mixing-window bound in relaxation-time form -/
section SalezMixingWindow
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
  [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Non-reversible varentropy mixing-window bound in terms of `relaxationTime` (`0 < ε < 1 / 2`):
$t_{\mathrm{mix}}(\varepsilon) - t_{\mathrm{mix}}(1 - \varepsilon) \le
(2 / \varepsilon^2)\,t_{\mathrm{rel}}\,(1 + \sqrt{V_{\mathrm{KL}}^*(t_{\mathrm{mix}}(1 -
\varepsilon))})$. -/
theorem ctmcMixingTime_sub_le_two_div_sq_relaxationTime {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) ε -
        (rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε) ≤
      (2 / ε ^ 2) * relaxationTime κ π *
        (1 + Real.sqrt (ctmcMaxRelVarentropy (rateOneGenerator κ) π
          ((rateOneGenerator κ).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε)))) := by
  simpa only [one_div, relaxationTime_eq_inv_spectralGap hπ] using
    ctmcMixingTime_sub_le_two_div_sq_of_ctmcMaxRelVarentropy hπ
      (real_singleton_pos_of_isIrreducible hπ) (spectralGap_pos_of_isIrreducible hπ) hε₀ hε₁

end SalezMixingWindow

/-! ### 2. Local concentration inequality under non-negative Bakry–Émery curvature -/

section LocalConcentration
variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

omit [Fintype X] in
private lemma isBoundedMeasurable_of_finite_obs [Finite X] (f : X → ℝ) : IsBoundedMeasurable f :=
  ⟨measurable_of_countable f, supNorm f, abs_le_supNorm_of_finite f⟩

omit [Fintype X] in
private lemma poissonSemigroup_sq_sub_sq_nonneg [Finite X] (κ : Kernel X X) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ) (x : X) :
    0 ≤ poissonSemigroup κ t (fun y ↦ (f y) ^ 2) x - (poissonSemigroup κ t f x) ^ 2 := by
  rw [poissonSemigroup_sq_sub_sq_eq_integral κ (isBoundedMeasurable_of_finite_obs f) t x]
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ mul_nonneg zero_le_two ?_
  exact poissonSemigroup_nonneg κ hs.1
    (fun y ↦ markovCarreDuChamp_self_nonneg κ Integrable.of_finite Integrable.of_finite) x

/-- Pointwise local concentration inequality: if `0 ≤ bakryEmeryCurvature κ` and `0 ≤ t`, then
$(\mathscr{P}_t(f^2))(x) - ((\mathscr{P}_t f)(x))^2 \le t\,\|f\|_{\mathrm{Lip}}^2$. -/
theorem poissonSemigroup_sq_sub_sq_le_mul_sq_graphLipNorm (κ : Kernel X X) [IsMarkovKernel κ]
    (hBE : 0 ≤ bakryEmeryCurvature κ) {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ) (x : X) :
    poissonSemigroup κ t (fun y ↦ (f y) ^ 2) x - (poissonSemigroup κ t f x) ^ 2 ≤
      t * (graphLipNorm κ f) ^ 2 := by
  have hiter := (bakryEmeryCurvature_nonneg_iff κ).mp hBE
  have hloc := poissonSemigroup_sq_sub_sq_le_of_iter_bound κ (isBoundedMeasurable_of_finite_obs f)
    ht (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 t))
    (fun s _ y ↦ by simpa only [zero_mul] using hiter (poissonSemigroup κ s f) y) x
  have hint : (2 * ∫ s in (0 : ℝ)..t, Real.exp (-2 * ∫ _ in (0 : ℝ)..s, (0 : ℝ))) = 2 * t := by
    simp [intervalIntegral.integral_const]
  rw [hint, mul_comm 2 t, mul_assoc, ← poissonSemigroup_const_mul] at hloc
  refine hloc.trans (mul_le_mul_of_nonneg_left ?_ ht)
  simpa only [poissonSemigroup_const] using poissonSemigroup_mono κ ht
    (isBoundedMeasurable_of_finite_obs fun y ↦ 2 * markovCarreDuChamp κ f f y)
    (isBoundedMeasurable_const ((graphLipNorm κ f) ^ 2))
    (fun y ↦ two_mul_markovCarreDuChamp_le_sq_graphLipNorm κ f y) x

/-- Supremum-norm local concentration inequality under non-negative Bakry–Émery curvature:
$\|\mathscr{P}_t(f^2) - (\mathscr{P}_t f)^2\|_\infty \le t\,\|f\|_{\mathrm{Lip}}^2$. -/
theorem supNorm_poissonSemigroup_sq_sub_sq_le (κ : Kernel X X) [IsMarkovKernel κ]
    (hBE : 0 ≤ bakryEmeryCurvature κ) {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ) :
    supNorm (fun x ↦ poissonSemigroup κ t (fun y ↦ (f y) ^ 2) x -
      (poissonSemigroup κ t f x) ^ 2) ≤ t * (graphLipNorm κ f) ^ 2 := by
  rw [supNorm_le_iff (mul_nonneg ht (sq_nonneg _))]; intro x
  rw [abs_of_nonneg (poissonSemigroup_sq_sub_sq_nonneg κ ht f x)]
  exact poissonSemigroup_sq_sub_sq_le_mul_sq_graphLipNorm κ hBE ht f x

/-- Matrix-exponential form of the local concentration inequality under non-negative Bakry–Émery
curvature. -/
theorem supNorm_mulVec_exp_sq_sub_sq_le [DecidableEq X] (κ : Kernel X X) [IsMarkovKernel κ]
    (hBE : 0 ≤ bakryEmeryCurvature κ) {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ) :
    supNorm (fun x ↦
      (NormedSpace.exp (t • rateOneGenerator κ)).mulVec (fun y ↦ (f y) ^ 2) x -
        ((NormedSpace.exp (t • rateOneGenerator κ)).mulVec f x) ^ 2) ≤
      t * (graphLipNorm κ f) ^ 2 := by
  simpa only [← poissonSemigroup_eq_mulVec_exp] using
    supNorm_poissonSemigroup_sq_sub_sq_le κ hBE ht f

end LocalConcentration

/-! ### 3. Heat-kernel density ratio and preliminary log-gradient estimate -/

section DensityDef
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]

/-- Heat-kernel density ratio $f_o(y) = \mathscr{P}_t(o, y) / \pi_{\mathbb{R}}(\{y\})$. -/
def ctmcDensity (κ : Kernel X X) (π : Measure X) (t : ℝ) (o y : X) : ℝ :=
  NormedSpace.exp (t • rateOneGenerator κ) o y / π.real {y}

/-- Definitional unfolding of `ctmcDensity`. -/
lemma ctmcDensity_def (κ : Kernel X X) (π : Measure X) (t : ℝ) (o y : X) :
    ctmcDensity κ π t o y = NormedSpace.exp (t • rateOneGenerator κ) o y / π.real {y} := by rfl

@[simp, grind =]
lemma ctmcDensity_apply (κ : Kernel X X) (π : Measure X) (t : ℝ) (o y : X) :
    ctmcDensity κ π t o y = NormedSpace.exp (t • rateOneGenerator κ) o y / π.real {y} := by rfl
end DensityDef

section PreliminaryBounds
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

omit [Fintype X] [DecidableEq X] in
private lemma measureReal_mul_timeReversed_singleton [Countable X]
    {κ : Kernel X X} {π : Measure X} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (x y : X) :
    π.real {x} * ((κ.timeReversed π) x).real {y} = π.real {y} * (κ y).real {x} := by
  simpa only [Measure.real_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (hπ.mul_timeReversed_apply_singleton x y)

private lemma uniformizedChain_rateOne_pow_eq (κ : Kernel X X) [IsFiniteKernel κ]
    (n : ℕ) (x y : X) :
    (Matrix.uniformizedChain (rateOneGenerator κ) 1 ^ n) x y = ((κ ^ n) x).real {y} := by
  have hunif : Matrix.uniformizedChain (rateOneGenerator κ) 1 = κ.toMatrix.map NNReal.toReal := by
    ext i j
    rw [Matrix.uniformizedChain_apply, rateOneGenerator_apply, Matrix.map_apply, toMatrix_apply]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, inv_one, one_mul, add_sub_cancel, Measure.real_def]; rfl
    · rw [Matrix.one_apply_ne hij, sub_zero, zero_add, inv_one, one_mul, Measure.real_def]; rfl
  have hmap_pow : (κ.toMatrix.map NNReal.toReal) ^ n = (κ.toMatrix ^ n).map NNReal.toReal := by
    induction n with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
  rw [hunif, hmap_pow, Matrix.map_apply, ← pow_real_singleton_eq_toMatrix_pow κ n x y]

/-- Exact Poisson series representation of `NormedSpace.exp (t • rateOneGenerator κ) o y`. -/
theorem hasSum_exp_smul_rateOneGenerator_apply (κ : Kernel X X) [IsFiniteKernel κ]
    (t : ℝ) (o y : X) :
    HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((κ ^ n) o).real {y})
      (NormedSpace.exp (t • rateOneGenerator κ) o y) := by
  refine (Matrix.hasSum_exp_smul_uniformizedChain_apply (rateOneGenerator κ) one_ne_zero t o
    y).congr_fun fun n ↦ ?_
  rw [one_mul, uniformizedChain_rateOne_pow_eq κ n o y]

/-- Strict positivity of `NormedSpace.exp (t • rateOneGenerator κ) o y` for `t > 0` on a finite
irreducible chain. -/
theorem exp_smul_rateOneGenerator_pos (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {t : ℝ} (ht : 0 < t) (o y : X) :
    0 < NormedSpace.exp (t • rateOneGenerator κ) o y := by
  have hsum := hasSum_exp_smul_rateOneGenerator_apply κ t o y
  set m := directedDist κ o y
  have hm_pos : 0 < Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) * ((κ ^ m) o).real {y} :=
    mul_pos (mul_pos (Real.exp_pos _) (div_pos (pow_pos ht m) (Nat.cast_pos.mpr m.factorial_pos)))
      (pow_real_singleton_pos_of_directedDist κ o y)
  have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * ((κ ^ n) o).real {y} :=
    fun n ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg ht.le n) (Nat.cast_nonneg _))) measureReal_nonneg
  exact hm_pos.trans_le (by simpa using sum_le_hasSum ({m} : Finset ℕ) (fun n _ ↦ hnn n) hsum)

/-- Strict positivity of `ctmcDensity κ π t o y` for `t > 0` on a finite irreducible chain. -/
theorem ctmcDensity_pos {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {t : ℝ} (ht : 0 < t) (o y : X) :
    0 < ctmcDensity κ π t o y :=
  div_pos (exp_smul_rateOneGenerator_pos κ ht o y) (real_singleton_pos_of_isIrreducible hπ y)

/-- Adjoint one-step ratio inequality for $f(y) = \mathscr{P}_t(o, y) / \pi(y)$ (`t > 0`):
$\sum_y P^*(x, y)\,(f(y) / f(x)) \le e - 1 + (1 / t)\,\log(1 / \mathscr{P}_t(o, x))$. -/
theorem sum_timeReversed_mul_ctmcDensity_div_le {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {t : ℝ} (ht : 0 < t) (o x : X) :
    ∑ y : X, ((κ.timeReversed π) x).real {y} * (ctmcDensity κ π t o y / ctmcDensity κ π t o x) ≤
      Real.exp 1 - 1 +
        (1 / t) * Real.log (1 / NormedSpace.exp (t • rateOneGenerator κ) o x) := by
  let P_t := NormedSpace.exp (t • rateOneGenerator κ)
  let f := ctmcDensity κ π t o
  have hPt_pos : 0 < P_t o x := exp_smul_rateOneGenerator_pos κ ht o x
  have hπ_pos : ∀ z : X, 0 < π.real {z} := real_singleton_pos_of_isIrreducible hπ
  have hterm_eq : ∀ y : X, P_t o x * (((κ.timeReversed π) x).real {y} * (f y / f x)) =
      P_t o y * (κ y).real {x} := fun y ↦ by
    have hfx : f x = P_t o x / π.real {x} := ctmcDensity_apply κ π t o x
    have hfy : f y = P_t o y / π.real {y} := ctmcDensity_apply κ π t o y
    rw [hfx, hfy]; field_simp [(hπ_pos x).ne', (hπ_pos y).ne', hPt_pos.ne']
    linear_combination P_t o y * measureReal_mul_timeReversed_singleton hπ x y
  let p : ℕ → ℝ := fun m ↦ Real.exp (-t) * (t ^ m / (m.factorial : ℝ))
  let w : ℕ → ℝ := fun m ↦ p m * ((κ ^ m) o).real {x}
  have hp_pos : ∀ m : ℕ, 0 < p m := fun m ↦
    mul_pos (Real.exp_pos _) (div_pos (pow_pos ht m) (Nat.cast_pos.mpr m.factorial_pos))
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m ↦ mul_nonneg (hp_pos m).le measureReal_nonneg
  have hw_le_p : ∀ m : ℕ, w m ≤ p m := fun m ↦
    mul_le_of_le_one_right (hp_pos m).le
      ((measureReal_mono (Set.subset_univ {x})).trans_eq probReal_univ)
  have hw_sum : HasSum w (P_t o x) := hasSum_exp_smul_rateOneGenerator_apply κ t o x
  have hstep_pow : ∀ n : ℕ, ∑ y : X, ((κ ^ n) o).real {y} * (κ y).real {x} =
      ((κ ^ (n + 1)) o).real {x} := fun n ↦ by
    have h1 : ∀ y : X, (κ y).real {x} = (κ.toMatrix y x : ℝ) := fun y ↦ by
      rw [toMatrix_apply, Measure.real_def]; rfl
    simp_rw [pow_real_singleton_eq_toMatrix_pow κ n, h1]
    rw [pow_real_singleton_eq_toMatrix_pow κ (n + 1) o x, pow_succ, Matrix.mul_apply,
      NNReal.coe_sum]
    exact Finset.sum_congr rfl fun y _ ↦ (NNReal.coe_mul ..).symm
  have hshift_sum : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * w (n + 1))
      (t * (P_t o x * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x))) := by
    have hy_sum : ∀ y : X, HasSum (fun n : ℕ ↦ p n * (((κ ^ n) o).real {y} * (κ y).real {x}))
        (P_t o y * (κ y).real {x}) := fun y ↦
      ((hasSum_exp_smul_rateOneGenerator_apply κ t o y).mul_right ((κ y).real {x})).congr_fun
        fun n ↦ by dsimp only [p]; ring
    have htot : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * w (n + 1))
        (t * ∑ y : X, P_t o y * (κ y).real {x}) :=
      ((hasSum_sum fun y (_ : y ∈ Finset.univ) ↦ hy_sum y).mul_left t).congr_fun fun n ↦ by
        rw [← Finset.mul_sum, hstep_pow n]; dsimp only [w, p]
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; push_cast
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne, Nat.factorial_ne_zero]
    rwa [show ∑ y : X, P_t o y * (κ y).real {x} =
      P_t o x * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ (hterm_eq y).symm] at htot
  have hmw_sum : HasSum (fun m : ℕ ↦ (m : ℝ) * w m)
      (t * (P_t o x * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x))) := by
    rw [← hasSum_nat_add_iff' 1]; simpa using hshift_sum
  let ν : ℕ → ℝ := fun m ↦ w m / P_t o x
  let q : ℕ → ℝ := fun m ↦
    Real.exp (-(Real.exp 1 * t)) * ((Real.exp 1 * t) ^ m / (m.factorial : ℝ))
  have hν_sum : HasSum ν 1 := by
    simpa only [div_self hPt_pos.ne'] using hw_sum.div_const (P_t o x)
  have hmν_sum : HasSum (fun m : ℕ ↦ (m : ℝ) * ν m)
      (t * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x)) := by
    have h1 := (hmw_sum.div_const (P_t o x)).congr_fun fun m ↦
      (mul_div_assoc (m : ℝ) (w m) (P_t o x)).symm
    rwa [show t * (P_t o x * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x)) / P_t o x =
      t * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x) by field_simp [hPt_pos.ne']] at h1
  have hq_sum : HasSum q 1 := hasSum_poisson_pmf (Real.exp 1 * t)
  have hq_eq : ∀ m : ℕ, q m = Real.exp ((m : ℝ) - (Real.exp 1 - 1) * t) * p m := fun m ↦ by
    dsimp only [q, p]
    rw [mul_pow, show (Real.exp 1) ^ m = Real.exp (m : ℝ) by rw [← Real.exp_nat_mul, mul_one]]
    calc Real.exp (-(Real.exp 1 * t)) * (Real.exp (m : ℝ) * t ^ m / (m.factorial : ℝ))
        = (Real.exp (-(Real.exp 1 * t)) * Real.exp (m : ℝ)) * (t ^ m / (m.factorial : ℝ)) := by ring
      _ = (Real.exp ((m : ℝ) - (Real.exp 1 - 1) * t) * Real.exp (-t)) *
            (t ^ m / (m.factorial : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ = Real.exp ((m : ℝ) - (Real.exp 1 - 1) * t) * (Real.exp (-t) *
            (t ^ m / (m.factorial : ℝ))) := by ring
  set C : ℝ := (Real.exp 1 - 1) * t + Real.log (1 / P_t o x)
  have hpt_kl : ∀ m : ℕ, ν m * ((m : ℝ) - C) ≤ q m - ν m := fun m ↦ by
    have hνm_nn : 0 ≤ ν m := div_nonneg (hw_nn m) hPt_pos.le
    rcases eq_or_lt_of_le hνm_nn with h0 | hνm_pos
    · rw [← h0, zero_mul, sub_zero, hq_eq m]; exact mul_nonneg (Real.exp_nonneg _) (hp_pos m).le
    · have hν_le : ν m ≤ Real.exp (Real.log (1 / P_t o x)) * p m := by
        rw [Real.exp_log (one_div_pos.mpr hPt_pos), one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hw_le_p m) hPt_pos.le
      have hexp_le_div : Real.exp ((m : ℝ) - C) ≤ q m / ν m := by
        rw [le_div_iff₀ hνm_pos, hq_eq m]
        refine (mul_le_mul_of_nonneg_left hν_le (Real.exp_nonneg _)).trans_eq ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [C]; ring
      have hqm_pos : 0 < q m := by rw [hq_eq m]; exact mul_pos (Real.exp_pos _) (hp_pos m)
      have hlog_le : (m : ℝ) - C ≤ q m / ν m - 1 :=
        (Real.log_exp ((m : ℝ) - C)).symm.trans_le
          ((Real.log_le_log (Real.exp_pos _) hexp_le_div).trans
            (Real.log_le_sub_one_of_pos (div_pos hqm_pos hνm_pos)))
      calc ν m * ((m : ℝ) - C)
          ≤ ν m * (q m / ν m - 1) := mul_le_mul_of_nonneg_left hlog_le hνm_pos.le
        _ = q m - ν m := by field_simp [hνm_pos.ne']
  have hlhs_sum : HasSum (fun m : ℕ ↦ ν m * ((m : ℝ) - C))
      ((t * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x)) - C) := by
    rw [show (t * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x)) - C =
        (t * ∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x)) - C * 1 by ring]
    exact (hmν_sum.sub (hν_sum.mul_left C)).congr_fun fun m ↦ by ring
  have hrhs_sum : HasSum (fun m : ℕ ↦ q m - ν m) 0 := by
    simpa only [sub_self] using hq_sum.sub hν_sum
  have hineq := hasSum_le hpt_kl hlhs_sum hrhs_sum
  have ht_mul_le : t * (∑ y : X, ((κ.timeReversed π) x).real {y} * (f y / f x)) ≤ C := by linarith
  refine ((le_div_iff₀' ht).mpr ht_mul_le).trans_eq ?_
  dsimp only [C, P_t]; field_simp [ht.ne']

/-- Preliminary logarithmic gradient estimate for the continuous-time heat-kernel density (`t > 0`):
$\|\log(\mathscr{P}_t(o, \cdot) / \pi(\cdot))\|_{\mathrm{Lip}} \le
k_{(\mathcal{X}, P)}(\log \Delta(P^*) + \log(e - 1 + (\log \widetilde{\Delta}(\mathscr{P}_t)) /
t))$. -/
theorem graphLipNorm_log_ctmcDensity_le {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {t : ℝ} (ht : 0 < t) (o : X) :
    graphLipNorm κ (fun y ↦ Real.log (ctmcDensity κ π t o y)) ≤
      (returnPathBound κ : ℝ) *
        (Real.log (invMinOffDiag (κ.timeReversed π)) +
          Real.log (Real.exp 1 - 1 +
            Real.log (invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ))) / t)) := by
  let P_t := NormedSpace.exp (t • rateOneGenerator κ)
  let f := ctmcDensity κ π t o; let g : X → ℝ := fun y ↦ Real.log (f y)
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hk0 : returnPathBound κ = 0 := by
      rw [returnPathBound_def]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun p _ ↦ by
        rw [Subsingleton.elim p.2 p.1, directedDist_self])
    rw [hk0, Nat.cast_zero, zero_mul, graphLipNorm_le_iff le_rfl]
    intro u v _; rw [Subsingleton.elim u v, sub_self, abs_zero]
  · have := hπ.isMarkovKernel_timeReversed
    have hP_stoch : IsStochasticMatrix P_t :=
      Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_toMatrix_sub_one κ) ht.le
    have hΔstar_ge : 1 ≤ invMinOffDiag (κ.timeReversed π) := one_le_invMinOffDiag _
    have hΔtilde_ge : 1 ≤ invMinPosEntry P_t := one_le_invMinPosEntry hP_stoch
    have he1_ge : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_tilde_nn : 0 ≤ Real.log (invMinPosEntry P_t) / t :=
      div_nonneg (Real.log_nonneg hΔtilde_ge) ht.le
    set A : ℝ := Real.exp 1 - 1 + Real.log (invMinPosEntry P_t) / t
    have hA_ge : 1 ≤ A := by dsimp only [A]; linarith
    set B : ℝ := Real.log (invMinOffDiag (κ.timeReversed π)) + Real.log A
    have hB_nn : 0 ≤ B := add_nonneg (Real.log_nonneg hΔstar_ge) (Real.log_nonneg hA_ge)
    have hstep_rev : ∀ y x : X, directedDist κ y x = 1 → g y - g x ≤ B := fun y x hyx ↦ by
      obtain ⟨hyx_ne, hyx_pos⟩ := (directedDist_eq_one_iff κ y x).mp hyx
      have hπ_pos := real_singleton_pos_of_isIrreducible hπ
      have hflux := measureReal_mul_timeReversed_singleton hπ x y
      have hpstar_pos : 0 < ((κ.timeReversed π) x).real {y} := by
        by_contra hle
        rw [le_antisymm (not_lt.mp hle) measureReal_nonneg, mul_zero] at hflux
        exact (mul_pos (hπ_pos y) hyx_pos).ne' hflux.symm
      have hfy_pos : 0 < f y := ctmcDensity_pos hπ ht o y
      have hfx_pos : 0 < f x := ctmcDensity_pos hπ ht o x
      have hPtx_pos : 0 < P_t o x := exp_smul_rateOneGenerator_pos κ ht o x
      have hsingle_le : ((κ.timeReversed π) x).real {y} * (f y / f x) ≤
          ∑ z : X, ((κ.timeReversed π) x).real {z} * (f z / f x) :=
        Finset.single_le_sum (f := fun z : X ↦ ((κ.timeReversed π) x).real {z} * (f z / f x))
          (fun z _ ↦ mul_nonneg measureReal_nonneg
            (div_nonneg (ctmcDensity_pos hπ ht o z).le hfx_pos.le)) (Finset.mem_univ y)
      have hsum_le : ∑ z : X, ((κ.timeReversed π) x).real {z} * (f z / f x) ≤ A := by
        refine (sum_timeReversed_mul_ctmcDensity_div_le hπ ht o x).trans ?_
        have hlog_le : Real.log (1 / P_t o x) ≤ Real.log (invMinPosEntry P_t) :=
          Real.log_le_log (one_div_pos.mpr hPtx_pos)
            (by rw [one_div]; exact inv_le_invMinPosEntry hPtx_pos)
        dsimp only [A, P_t] at hlog_le ⊢
        rw [one_div_mul_eq_div]; linarith [div_le_div_of_nonneg_right hlog_le ht.le]
      have hratio_le : f y / f x ≤ invMinOffDiag (κ.timeReversed π) * A := by
        rw [← inv_mul_cancel_left₀ hpstar_pos.ne' (f y / f x)]
        exact mul_le_mul (inv_le_invMinOffDiag hyx_ne.symm hpstar_pos) (hsingle_le.trans hsum_le)
          (mul_nonneg measureReal_nonneg (div_nonneg hfy_pos.le hfx_pos.le)) (by linarith)
      have hlog_ratio := Real.log_le_log (div_pos hfy_pos hfx_pos) hratio_le
      rwa [Real.log_div hfy_pos.ne' hfx_pos.ne',
        Real.log_mul (by linarith) (by linarith)] at hlog_ratio
    have hpath_diff : ∀ (n : ℕ) (p : Fin (n + 1) → X),
        (∀ i : Fin n, directedDist κ (p i.castSucc) (p i.succ) = 1) →
          g (p 0) - g (p (Fin.last n)) ≤ (n : ℝ) * B := by
      intro n; induction n with
      | zero => intro p _; simp [Fin.last_zero]
      | succ m ih =>
        intro p hp
        have hprev := ih (fun j : Fin (m + 1) ↦ p j.castSucc) (fun j ↦ by
          simpa only [Fin.succ_castSucc] using hp j.castSucc)
        simp only [Fin.castSucc_zero] at hprev
        have hlast := hstep_rev _ _ (by simpa only [Fin.succ_last] using hp (Fin.last m))
        push_cast; linarith
    refine graphLipNorm_le_of_forall_directedDist_eq_one
      (mul_nonneg (Nat.cast_nonneg _) hB_nn) fun u v huv ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hk1 : (1 : ℝ) ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
      exact (hstep_rev u v huv).trans (by nlinarith)
    · obtain ⟨p, hp0, hpl, hpstep⟩ := exists_directedPath_of_directedDist κ v u
      have hle_k : (directedDist κ v u : ℝ) ≤ (returnPathBound κ : ℝ) := by
        exact_mod_cast directedDist_symm_le_returnPathBound huv
      have htele := hpath_diff (directedDist κ v u) p hpstep
      rw [hp0, hpl] at htele; exact htele.trans (mul_le_mul_of_nonneg_right hle_k hB_nn)
end PreliminaryBounds

/-! ### 4. Adjoint and heat-kernel inverse minimum bounds -/
section AdjointBound
variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Adjoint inverse minimum bound: $\Delta(P^*) \le \Delta(P)^{k_{(\mathcal{X}, P)} + 1}$. -/
theorem invMinOffDiag_timeReversed_le {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    invMinOffDiag (κ.timeReversed π) ≤ invMinOffDiag κ ^ (returnPathBound κ + 1) := by
  classical
  have := hπ.isMarkovKernel_timeReversed
  have hΔ_ge : 1 ≤ invMinOffDiag κ := one_le_invMinOffDiag κ
  have hΔ_pos : 0 < invMinOffDiag κ := by linarith
  refine invMinOffDiag_le_of_forall (one_le_pow₀ hΔ_ge) fun x y hxy hpstar_pos ↦ ?_
  have hπ_pos := real_singleton_pos_of_isIrreducible hπ
  have hflux1 : π.real {x} * ((κ.timeReversed π) x).real {y} = π.real {y} * (κ y).real {x} := by
    simpa only [Measure.real_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (hπ.mul_timeReversed_apply_singleton x y)
  have hyx_pos : 0 < (κ y).real {x} := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) measureReal_nonneg, mul_zero] at hflux1
    exact (mul_pos (hπ_pos x) hpstar_pos).ne' hflux1
  have hyx_dist : directedDist κ y x = 1 :=
    (directedDist_eq_one_iff κ y x).mpr ⟨hxy.symm, hyx_pos⟩
  set ℓ := directedDist κ x y
  have hℓ_le : ℓ ≤ returnPathBound κ := directedDist_symm_le_returnPathBound hyx_dist
  obtain ⟨p, hp0, hpl, hpstep⟩ := exists_directedPath_of_directedDist κ x y
  have hprod_ge : ((invMinOffDiag κ)⁻¹) ^ ℓ ≤ ((κ ^ ℓ) x).real {y} := by
    have hpath_le := prod_apply_le_pow_real_singleton κ p
    rw [hp0, hpl] at hpath_le
    rw [show ((invMinOffDiag κ)⁻¹) ^ ℓ = ∏ _i : Fin ℓ, (invMinOffDiag κ)⁻¹ by simp]
    have hprod_step : ∏ _i : Fin ℓ, (invMinOffDiag κ)⁻¹ ≤
        ∏ i : Fin ℓ, (κ (p i.castSucc)).real {p i.succ} := by
      gcongr with i
      obtain ⟨hne_i, hpos_i⟩ := (directedDist_eq_one_iff κ _ _).mp (hpstep i)
      exact (inv_le_comm₀ hpos_i hΔ_pos).mp (inv_le_invMinOffDiag hne_i hpos_i)
    exact hprod_step.trans hpath_le
  have hyx_ge : (invMinOffDiag κ)⁻¹ ≤ (κ y).real {x} :=
    (inv_le_comm₀ hyx_pos hΔ_pos).mp (inv_le_invMinOffDiag hxy.symm hyx_pos)
  have hflux_ℓ : π.real {y} * (((κ.timeReversed π) ^ ℓ) y).real {x} =
      π.real {x} * ((κ ^ ℓ) x).real {y} := by
    rw [pow_real_singleton_eq_toMatrix_pow (κ.timeReversed π) ℓ y x,
      pow_real_singleton_eq_toMatrix_pow κ ℓ x y]
    exact hπ.mul_toMatrix_pow_timeReversed ℓ x y
  have hprod_eq : ((κ.timeReversed π) x).real {y} * (((κ.timeReversed π) ^ ℓ) y).real {x} =
      (κ y).real {x} * ((κ ^ ℓ) x).real {y} := by
    apply mul_left_cancel₀ (mul_ne_zero (hπ_pos x).ne' (hπ_pos y).ne')
    calc (π.real {x} * π.real {y}) *
            (((κ.timeReversed π) x).real {y} * (((κ.timeReversed π) ^ ℓ) y).real {x})
        = (π.real {x} * ((κ.timeReversed π) x).real {y}) *
            (π.real {y} * (((κ.timeReversed π) ^ ℓ) y).real {x}) := by ring
      _ = (π.real {y} * (κ y).real {x}) * (π.real {x} * ((κ ^ ℓ) x).real {y}) := by
          rw [hflux1, hflux_ℓ]
      _ = (π.real {x} * π.real {y}) * ((κ y).real {x} * ((κ ^ ℓ) x).real {y}) := by ring
  have hrev_pow_le1 : (((κ.timeReversed π) ^ ℓ) y).real {x} ≤ 1 :=
    (measureReal_mono (Set.subset_univ {x})).trans_eq probReal_univ
  have hpstar_ge : ((invMinOffDiag κ)⁻¹) ^ (ℓ + 1) ≤ ((κ.timeReversed π) x).real {y} := calc
    ((invMinOffDiag κ)⁻¹) ^ (ℓ + 1)
        = (invMinOffDiag κ)⁻¹ * ((invMinOffDiag κ)⁻¹) ^ ℓ := pow_succ' _ ℓ
    _ ≤ (κ y).real {x} * ((κ ^ ℓ) x).real {y} :=
        mul_le_mul hyx_ge hprod_ge (pow_nonneg (inv_nonneg.mpr hΔ_pos.le) ℓ) measureReal_nonneg
    _ = ((κ.timeReversed π) x).real {y} * (((κ.timeReversed π) ^ ℓ) y).real {x} := hprod_eq.symm
    _ ≤ ((κ.timeReversed π) x).real {y} := mul_le_of_le_one_right hpstar_pos.le hrev_pow_le1
  have hinv_le : (((κ.timeReversed π) x).real {y})⁻¹ ≤ invMinOffDiag κ ^ (ℓ + 1) := by
    have h1 := (inv_le_inv₀ hpstar_pos (pow_pos (inv_pos.mpr hΔ_pos) (ℓ + 1))).mpr hpstar_ge
    rwa [inv_pow, inv_inv] at h1
  exact hinv_le.trans (pow_le_pow_right₀ hΔ_ge (Nat.add_le_add_right hℓ_le 1))

end AdjointBound

section HeatKernelBound
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Pointwise heat-kernel lower bound: for `0 < θ ≤ 1 / 2` and `θ * (directedDiam κ : ℝ) ≤ t`,
every entry of `NormedSpace.exp (t • rateOneGenerator κ)` is strictly greater than
`(1 / 2) * (θ / invMinOffDiag κ) ^ directedDiam κ`. -/
theorem one_half_mul_pow_lt_exp_smul_rateOneGenerator (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {θ t : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1 / 2)
    (ht : θ * (directedDiam κ : ℝ) ≤ t) (x y : X) :
    (1 / 2 : ℝ) * (θ / invMinOffDiag κ) ^ directedDiam κ <
      NormedSpace.exp (t • rateOneGenerator κ) x y := by
  let Q := rateOneGenerator κ
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_toMatrix_sub_one κ
  have hΔ_ge : 1 ≤ invMinOffDiag κ := one_le_invMinOffDiag κ
  have hΔ_pos : 0 < invMinOffDiag κ := by linarith
  set D := directedDiam κ; set Δ := invMinOffDiag κ
  let P_hat := Matrix.uniformizedChain Q θ⁻¹
  have hΛ_pos : 0 < θ⁻¹ := inv_pos.mpr hθ₀
  have hdep_le : ∀ i : X, Matrix.departureRate Q i ≤ θ⁻¹ := fun i ↦ by
    have h1 : Matrix.departureRate Q i = 1 - (κ i).real {i} := by
      rw [hQ.departureRate_eq_neg_diag]; dsimp only [Q]
      rw [rateOneGenerator_apply, Matrix.one_apply_eq]; ring
    have hle1 : Matrix.departureRate Q i ≤ 1 := by
      rw [h1]; linarith [@measureReal_nonneg X _ (κ i) {i}]
    have h2le : (2 : ℝ) ≤ θ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hθ₀]; norm_num; exact hθ₁
    linarith
  have hP_hat_stoch : ∀ k : ℕ, IsStochasticMatrix (P_hat ^ k) :=
    Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ_pos hdep_le
  have hP_hat_nn : ∀ u v : X, 0 ≤ P_hat u v := fun u v ↦ by
    simpa only [pow_one] using (hP_hat_stoch 1).nonneg u v
  have hP_hat_step : ∀ u v : X, directedDist κ u v = 1 → θ / Δ ≤ P_hat u v := fun u v huv ↦ by
    obtain ⟨hne, hpos⟩ := (directedDist_eq_one_iff κ u v).mp huv
    have hval : P_hat u v = θ * (κ u).real {v} := by
      dsimp only [P_hat, Q]
      rw [Matrix.uniformizedChain_apply, rateOneGenerator_apply, Matrix.one_apply_ne hne,
        inv_inv, sub_zero, zero_add]
    rw [hval, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_comm₀ hpos hΔ_pos).mp (inv_le_invMinOffDiag hne hpos)) hθ₀.le
  have hP_hat_diag : ∀ z : X, θ / Δ ≤ P_hat z z := fun z ↦ by
    have hval : P_hat z z = (1 - θ) + θ * (κ z).real {z} := by
      dsimp only [P_hat, Q]
      rw [Matrix.uniformizedChain_apply, rateOneGenerator_apply, Matrix.one_apply_eq, inv_inv]
      ring
    rw [hval]
    linarith [div_le_self hθ₀.le hΔ_ge,
      mul_nonneg hθ₀.le (measureReal_nonneg (μ := κ z) (s := {z}))]
  have hpath_pow : ∀ (m : ℕ) (p : Fin (m + 1) → X),
      (∀ i : Fin m, directedDist κ (p i.castSucc) (p i.succ) = 1) →
        (θ / Δ) ^ m ≤ (P_hat ^ m) (p 0) (p (Fin.last m)) := by
    intro m; induction m with
    | zero => intro p _; simp [Fin.last_zero]
    | succ k ih =>
      intro p hp
      have hprev := ih (fun j : Fin (k + 1) ↦ p j.castSucc) (fun j ↦ by
        simpa only [Fin.succ_castSucc] using hp j.castSucc)
      simp only [Fin.castSucc_zero] at hprev
      have hlast := hP_hat_step _ _ (by simpa only [Fin.succ_last] using hp (Fin.last k))
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      exact (mul_le_mul hprev hlast (by positivity) ((hP_hat_stoch k).nonneg _ _)).trans
        (Finset.single_le_sum
          (f := fun z : X ↦ (P_hat ^ k) (p 0) z * P_hat z (p (Fin.last (k + 1))))
          (fun z _ ↦ mul_nonneg ((hP_hat_stoch k).nonneg _ _) (hP_hat_nn _ _))
          (Finset.mem_univ (p (Fin.last k).castSucc)))
  have hdiag_pow : ∀ (r : ℕ) (z : X), (θ / Δ) ^ r ≤ (P_hat ^ r) z z := by
    intro r z; induction r with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      exact (mul_le_mul ih (hP_hat_diag z) (by positivity) ((hP_hat_stoch k).nonneg _ _)).trans
        (Finset.single_le_sum (f := fun w : X ↦ (P_hat ^ k) z w * P_hat w z)
          (fun w _ ↦ mul_nonneg ((hP_hat_stoch k).nonneg _ _) (hP_hat_nn _ _)) (Finset.mem_univ z))
  have hD_pow : ∀ u v : X, (θ / Δ) ^ D ≤ (P_hat ^ D) u v := fun u v ↦ by
    set ℓ := directedDist κ u v
    have hℓ_le : ℓ ≤ D := directedDist_le_directedDiam κ u v
    obtain ⟨p, hp0, hpl, hpstep⟩ := exists_directedPath_of_directedDist κ u v
    have h1 : (θ / Δ) ^ ℓ ≤ (P_hat ^ ℓ) u v := by
      have hp_pow := hpath_pow ℓ p hpstep; rwa [hp0, hpl] at hp_pow
    have hsplit : D = ℓ + (D - ℓ) := (Nat.add_sub_of_le hℓ_le).symm
    rw [hsplit, _root_.pow_add, _root_.pow_add, Matrix.mul_apply]
    exact (mul_le_mul h1 (hdiag_pow (D - ℓ) v) (by positivity)
      ((hP_hat_stoch ℓ).nonneg _ _)).trans
      (Finset.single_le_sum (f := fun w : X ↦ (P_hat ^ ℓ) u w * (P_hat ^ (D - ℓ)) w v)
        (fun w _ ↦ mul_nonneg ((hP_hat_stoch ℓ).nonneg _ _) ((hP_hat_stoch (D - ℓ)).nonneg _ _))
        (Finset.mem_univ v))
  have hj_pow : ∀ j : ℕ, D ≤ j → (θ / Δ) ^ D ≤ (P_hat ^ j) x y := fun j hj ↦ by
    rw [(Nat.sub_add_cancel hj).symm, _root_.pow_add, Matrix.mul_apply]
    calc (θ / Δ) ^ D = (∑ z : X, (P_hat ^ (j - D)) x z) * (θ / Δ) ^ D := by
          rw [(hP_hat_stoch (j - D)).row_sum x, one_mul]
      _ = ∑ z : X, (P_hat ^ (j - D)) x z * (θ / Δ) ^ D := Finset.sum_mul ..
      _ ≤ ∑ z : X, (P_hat ^ (j - D)) x z * (P_hat ^ D) z y := Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (hD_pow z y) ((hP_hat_stoch (j - D)).nonneg x z)
  set μ : ℝ := θ⁻¹ * t
  have hμ_ge : (D : ℝ) ≤ μ := (le_inv_mul_iff₀ hθ₀).mpr ht
  have hμ_nn : 0 ≤ μ := (Nat.cast_nonneg D).trans hμ_ge
  have hsum_upper := Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ_pos.ne' t x y
  have htail_sum : Summable (fun j : ℕ ↦
      if D ≤ j then Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ)) else 0) :=
    Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; positivity]) (hasSum_poisson_pmf μ).summable
  have hle_tsum : (∑' j : ℕ,
        if D ≤ j then Real.exp (-μ) * (μ ^ j / (j.factorial : ℝ)) else 0) * (θ / Δ) ^ D ≤
      NormedSpace.exp (t • Q) x y := by
    rw [← tsum_mul_right, ← hsum_upper.tsum_eq]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (htail_sum.mul_right _) hsum_upper.summable
    split_ifs with hj
    · exact mul_le_mul_of_nonneg_left (hj_pow j hj) (by positivity)
    · rw [zero_mul]; exact mul_nonneg (by positivity) ((hP_hat_stoch j).nonneg x y)
  exact (mul_lt_mul_of_pos_right (one_half_lt_tsum_poisson_ge D hμ_ge)
    (pow_pos (div_pos hθ₀ hΔ_pos) D)).trans_le hle_tsum

/-- Heat-kernel inverse minimum bound for `0 < θ ≤ 1 / 2` and `θ * (directedDiam κ : ℝ) ≤ t`:
$\widetilde{\Delta}(\mathscr{P}_t) \le
2\,(\Delta(\kappa) / \theta)^{\mathrm{diam}(\mathcal{X})}$. -/
theorem invMinPosEntry_exp_smul_rateOneGenerator_le (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {θ t : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1 / 2)
    (ht : θ * (directedDiam κ : ℝ) ≤ t) :
    invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ)) ≤
      2 * (invMinOffDiag κ / θ) ^ directedDiam κ := by
  have hΔ_ge : 1 ≤ invMinOffDiag κ := one_le_invMinOffDiag κ
  have hΔ_pos : 0 < invMinOffDiag κ := by linarith
  have hC_ge : 1 ≤ 2 * (invMinOffDiag κ / θ) ^ directedDiam κ := by
    have := one_le_pow₀ ((one_le_div hθ₀).mpr (by linarith)) (n := directedDiam κ); linarith
  refine invMinPosEntry_le_of_forall hC_ge fun x y hpos ↦ ?_
  have hlt := one_half_mul_pow_lt_exp_smul_rateOneGenerator κ hθ₀ hθ₁ ht x y
  have hlo_pos : 0 < (1 / 2 : ℝ) * (θ / invMinOffDiag κ) ^ directedDiam κ :=
    mul_pos (by norm_num) (pow_pos (div_pos hθ₀ hΔ_pos) _)
  exact ((inv_le_inv₀ hpos hlo_pos).mpr hlt.le).trans_eq
    (by rw [mul_inv, one_div, inv_inv, ← inv_pow, inv_div])
end HeatKernelBound

/-! ### 5. Explicit logarithmic gradient and worst-case varentropy bounds -/
section ExplicitLogGradientAndVarentropy
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
  [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Sharp logarithmic gradient estimate for $t \ge \mathrm{diam}(\mathcal{X}) /
(k_{(\mathcal{X}, P)} + 3)$. -/
theorem graphLipNorm_log_ctmcDensity_le_explicit {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {t : ℝ}
    (ht : (directedDiam κ : ℝ) / ((returnPathBound κ : ℝ) + 3) ≤ t) (o : X) :
    graphLipNorm κ (fun y ↦ Real.log (ctmcDensity κ π t o y)) ≤
      (returnPathBound κ : ℝ) * ((returnPathBound κ : ℝ) + 1) * Real.log (invMinOffDiag κ) +
        (returnPathBound κ : ℝ) *
          Real.log (Real.exp 1 - 1 +
            ((returnPathBound κ : ℝ) + 3) *
              Real.log (2 * ((returnPathBound κ : ℝ) + 3) * invMinOffDiag κ)) := by
  set k := returnPathBound κ; set D := directedDiam κ; set Δ := invMinOffDiag κ
  have hk_ge : 1 ≤ (k : ℝ) := by exact_mod_cast one_le_returnPathBound κ
  have hD_ge : 1 ≤ (D : ℝ) := by exact_mod_cast one_le_directedDiam κ
  have hΔ_ge : 1 ≤ Δ := one_le_invMinOffDiag κ
  have hk3_pos : 0 < (k : ℝ) + 3 := by linarith
  have ht_pos : 0 < t := (div_pos (by linarith) hk3_pos).trans_le ht
  set θ : ℝ := 1 / ((k : ℝ) + 3)
  have hθ₀ : 0 < θ := one_div_pos.mpr hk3_pos
  have hθ₁ : θ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθD_le : θ * (D : ℝ) ≤ t := by simpa only [θ, one_div_mul_eq_div] using ht
  have hPt_le : invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ)) ≤
      2 * (((k : ℝ) + 3) * Δ) ^ D := by
    refine (invMinPosEntry_exp_smul_rateOneGenerator_le κ hθ₀ hθ₁ hθD_le).trans_eq ?_
    dsimp only [θ, Δ, D]; congr 2; field_simp [hk3_pos.ne']
  have hPt_pos : 0 < invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ)) :=
    lt_of_lt_of_le zero_lt_one (one_le_invMinPosEntry
      (Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_toMatrix_sub_one κ) ht_pos.le))
  have hinv_t : t⁻¹ ≤ (k : ℝ) + 3 :=
    (show t⁻¹ ≤ ((k : ℝ) + 3) / (D : ℝ) by
      simpa only [one_div, inv_div] using
        one_div_le_one_div_of_le (div_pos (by linarith) hk3_pos) ht).trans
      (div_le_self hk3_pos.le hD_ge)
  have hDt_le : (D : ℝ) / t ≤ (k : ℝ) + 3 :=
    (div_le_iff₀ ht_pos).mpr (by linarith [(div_le_iff₀ hk3_pos).mp ht])
  have hlog_Pt_div_t :
      Real.log (invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ))) / t ≤
        ((k : ℝ) + 3) * Real.log (2 * ((k : ℝ) + 3) * Δ) := by
    have hlog1 := Real.log_le_log hPt_pos hPt_le
    rw [Real.log_mul two_ne_zero (pow_ne_zero D (by positivity)), Real.log_pow] at hlog1
    calc Real.log (invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ))) / t
        ≤ (Real.log 2 + (D : ℝ) * Real.log (((k : ℝ) + 3) * Δ)) / t :=
          div_le_div_of_nonneg_right hlog1 ht_pos.le
      _ = t⁻¹ * Real.log 2 + ((D : ℝ) / t) * Real.log (((k : ℝ) + 3) * Δ) := by ring
      _ ≤ ((k : ℝ) + 3) * Real.log 2 + ((k : ℝ) + 3) * Real.log (((k : ℝ) + 3) * Δ) :=
          add_le_add (mul_le_mul_of_nonneg_right hinv_t (Real.log_nonneg one_le_two))
            (mul_le_mul_of_nonneg_right hDt_le (Real.log_nonneg (by nlinarith)))
      _ = ((k : ℝ) + 3) * Real.log (2 * ((k : ℝ) + 3) * Δ) := by
          rw [← mul_add, ← Real.log_mul two_ne_zero (by positivity), mul_assoc]
  have hlog_star : Real.log (invMinOffDiag (κ.timeReversed π)) ≤ ((k : ℝ) + 1) * Real.log Δ := by
    have := hπ.isMarkovKernel_timeReversed
    have h1 := Real.log_le_log
      (lt_of_lt_of_le zero_lt_one (one_le_invMinOffDiag (κ.timeReversed π)))
      (invMinOffDiag_timeReversed_le hπ)
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
  have he1_ge : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have harg_pos : 0 < Real.exp 1 - 1 +
      Real.log (invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ))) / t := by
    have hnn := div_nonneg (Real.log_nonneg (one_le_invMinPosEntry
      (Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_toMatrix_sub_one κ) ht_pos.le)))
      ht_pos.le
    linarith
  refine (graphLipNorm_log_ctmcDensity_le hπ ht_pos o).trans ?_
  have hsum_le : Real.log (invMinOffDiag (κ.timeReversed π)) +
      Real.log (Real.exp 1 - 1 +
        Real.log (invMinPosEntry (NormedSpace.exp (t • rateOneGenerator κ))) / t) ≤
      ((k : ℝ) + 1) * Real.log Δ +
        Real.log (Real.exp 1 - 1 + ((k : ℝ) + 3) * Real.log (2 * ((k : ℝ) + 3) * Δ)) :=
    add_le_add hlog_star (Real.log_le_log harg_pos (by linarith))
  exact (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg k)).trans_eq (by ring)

/-- Simplified quadratic-$k$ logarithmic gradient estimate for
$t \ge \mathrm{diam}(\mathcal{X}) / (k_{(\mathcal{X}, P)} + 3)$:
$\|\log(\mathscr{P}_t(o, \cdot) / \pi(\cdot))\|_{\mathrm{Lip}} \le 3\,k_{(\mathcal{X}, P)}^2\,(\log
\Delta(\kappa) + 4)$. -/
theorem graphLipNorm_log_ctmcDensity_le_mul_sq {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {t : ℝ}
    (ht : (directedDiam κ : ℝ) / ((returnPathBound κ : ℝ) + 3) ≤ t) (o : X) :
    graphLipNorm κ (fun y ↦ Real.log (ctmcDensity κ π t o y)) ≤
      3 * (returnPathBound κ : ℝ) ^ 2 * (Real.log (invMinOffDiag κ) + 4) := by
  have hexpl := graphLipNorm_log_ctmcDensity_le_explicit hπ ht o
  have hK_ge_raw : (1 : ℝ) ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
  set K : ℝ := (returnPathBound κ : ℝ); set Δ : ℝ := invMinOffDiag κ
  have hK_ge : 1 ≤ K := hK_ge_raw; have hΔ_ge : 1 ≤ Δ := one_le_invMinOffDiag κ
  have hlogΔ_nn : 0 ≤ Real.log Δ := Real.log_nonneg hΔ_ge
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hexp1_le_four : Real.exp 1 ≤ 4 :=
    (Real.exp_le_exp.mpr hlog4).trans_eq (Real.exp_log (by norm_num))
  have he1_ge : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set a : ℝ := Real.exp 1 - 1 + (K + 3) * Real.log (2 * (K + 3)); set b : ℝ := (K + 3) * Real.log Δ
  have hb_nn : 0 ≤ b := mul_nonneg (by linarith) hlogΔ_nn
  have hlog_2K3_ge_one : 1 ≤ Real.log (2 * (K + 3)) :=
    hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have ha_ge : K + 3 ≤ a := by dsimp only [a]; nlinarith
  have ha_pos : 0 < a := by linarith
  have hab_eq : Real.exp 1 - 1 + (K + 3) * Real.log (2 * (K + 3) * Δ) = a + b := by
    dsimp only [a, b]; rw [Real.log_mul (by positivity) (by linarith)]; ring
  have hlog_ab : Real.log (a + b) ≤ Real.log a + Real.log Δ := by
    have h1ba_pos : 0 < 1 + b / a :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hb_nn ha_pos.le)
    rw [show a + b = a * (1 + b / a) by field_simp [ha_pos.ne'],
      Real.log_mul ha_pos.ne' h1ba_pos.ne']
    have hdiv_le : b / a ≤ Real.log Δ := by
      dsimp only [b]; rw [mul_div_right_comm]
      exact mul_le_of_le_one_left hlogΔ_nn ((div_le_one ha_pos).mpr ha_ge)
    linarith [Real.log_le_sub_one_of_pos h1ba_pos]
  have ha_le : a ≤ 2 * (K + 3) ^ 2 := by
    dsimp only [a]
    nlinarith [mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * (K + 3))) (by linarith : 0 ≤ K + 3)]
  have hlog_a_le : Real.log a ≤ 12 * K := by
    have h1 := Real.log_le_log ha_pos ha_le
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at h1; push_cast at h1
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2),
      Real.log_le_sub_one_of_pos (by linarith : 0 < K + 3)]
  rw [hab_eq] at hexpl
  have hmul_ab : K * Real.log (a + b) ≤ K * (Real.log a + Real.log Δ) :=
    mul_le_mul_of_nonneg_left hlog_ab (by linarith)
  calc graphLipNorm κ (fun y ↦ Real.log (ctmcDensity κ π t o y))
      ≤ K * (K + 1) * Real.log Δ + K * (Real.log a + Real.log Δ) := by linarith
    _ = K * ((K + 2) * Real.log Δ + Real.log a) := by ring
    _ ≤ K * (3 * K * Real.log Δ + 12 * K) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hlogΔ_nn) hlog_a_le) (by linarith)
    _ = 3 * K ^ 2 * (Real.log Δ + 4) := by ring

omit [Nontrivial X] in
private lemma relVarentropy_ctmcRowMeasure_eq_poissonSemigroup_sq_sub_sq
    {κ : Kernel X X} [IsMarkovKernel κ] (π : Measure X) {t : ℝ} (ht : 0 ≤ t) (o : X) :
    let g : X → ℝ := fun y ↦ Real.log (ctmcDensity κ π t o y)
    InformationTheory.relVarentropy (ctmcRowMeasure (rateOneGenerator κ) o t) π =
      poissonSemigroup κ t (fun y ↦ (g y) ^ 2) o - (poissonSemigroup κ t g o) ^ 2 := by
  intro g; let Q := rateOneGenerator κ; let μ := ctmcRowMeasure Q o t
  have hQ : Q.IsMarkovGenerator := isMarkovGenerator_toMatrix_sub_one κ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_ctmcRowMeasure hQ o ht
  have hreal : ∀ y : X, μ.real {y} = NormedSpace.exp (t • Q) o y :=
    ctmcRowMeasure_real_singleton hQ o ht
  have hvar : InformationTheory.relVarentropy μ π = Var[g; μ] := by
    rw [InformationTheory.relVarentropy_def]
    exact variance_congr (ae_of_all _ fun y ↦ by simp [g, ctmcDensity_apply, hreal y, Q])
  have hint_eq : ∀ u : X → ℝ, ∫ y, u y ∂μ = poissonSemigroup κ t u o := fun u ↦ by
    rw [integral_fintype Integrable.of_finite, poissonSemigroup_eq_mulVec_exp κ t u,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, hreal y]
  rw [hvar, variance_eq_sub MemLp.of_discrete, Pi.pow_def, hint_eq (fun y ↦ (g y) ^ 2), hint_eq g]

/-- Worst-case relative varentropy bound under non-negative Bakry–Émery curvature for
$t \ge \mathrm{diam}(\mathcal{X}) / (k_{(\mathcal{X}, P)} + 3)$:
$V_{\mathrm{KL}}^*(t) \le t\,(3\,k_{(\mathcal{X}, P)}^2\,(\log \Delta(\kappa) + 4))^2$. -/
theorem ctmcMaxRelVarentropy_le_mul_sq {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hBE : 0 ≤ bakryEmeryCurvature κ) {t : ℝ}
    (ht : (directedDiam κ : ℝ) / ((returnPathBound κ : ℝ) + 3) ≤ t) :
    ctmcMaxRelVarentropy (rateOneGenerator κ) π t ≤
      t * (3 * (returnPathBound κ : ℝ) ^ 2 * (Real.log (invMinOffDiag κ) + 4)) ^ 2 := by
  have hk3_pos : 0 < (returnPathBound κ : ℝ) + 3 := by
    have : (1 : ℝ) ≤ (returnPathBound κ : ℝ) := by exact_mod_cast one_le_returnPathBound κ
    linarith
  have ht_nn : 0 ≤ t := (div_nonneg (Nat.cast_nonneg _) hk3_pos.le).trans ht
  rw [ctmcMaxRelVarentropy_eq_sup']
  refine Finset.sup'_le _ _ fun o _ ↦ ?_
  rw [relVarentropy_ctmcRowMeasure_eq_poissonSemigroup_sq_sub_sq π ht_nn o]
  set g : X → ℝ := fun y ↦ Real.log (ctmcDensity κ π t o y)
  refine (poissonSemigroup_sq_sub_sq_le_mul_sq_graphLipNorm κ hBE ht_nn g o).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (graphLipNorm_nonneg κ g)
      (graphLipNorm_log_ctmcDensity_le_mul_sq hπ ht o) 2) ht_nn
end ExplicitLogGradientAndVarentropy
end Papers.arxiv_2609_28518
end
