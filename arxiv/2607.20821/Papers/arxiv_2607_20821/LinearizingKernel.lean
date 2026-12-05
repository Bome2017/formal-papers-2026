module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Rezapour, Vahed Maroufy,
   "Ball-Codifference Screening for Heavy-Tailed Predictors", arXiv:2607.20821 (v1),
   https://arxiv.org/abs/2607.20821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic
public import Papers.arxiv_2607_20821.InverseStability
public import Papers.arxiv_2607_20821.VFunctionalCLT

/-!
# Smooth Combination Map and Order-3 Linearizing Kernel for Ball-Codifference

Lean 4 formalization (under standard Lean axioms) of the Appendix B
smooth combination map $\psi(u) = (u_0 - u_1 u_2)^2 (u_3 / u_0 - u_4 u_5 / u_0^2)$,
its quadratic Taylor remainder bound and Fréchet derivative, the population/empirical/atomic
$6$-vectors, and the order-$3$ linearizing $V$-kernel and asymptotic variance
$\sigma_{\mathrm{BCodif}}^2$ from Mohsen Rezapour and Vahed Maroufy, *Ball-Codifference Screening
for Heavy-Tailed Predictors* (`arXiv:2607.20821v1`), inside `namespace Papers.arxiv_2607_20821`.

## Main declarations

* `Papers.arxiv_2607_20821.psiBallCodiff`, `Papers.arxiv_2607_20821.gradPsiBallCodiff`,
  `Papers.arxiv_2607_20821.abs_psiBallCodiff_le`,
  `Papers.arxiv_2607_20821.abs_gradPsiBallCodiff_le`,
  `Papers.arxiv_2607_20821.abs_psiBallCodiff_sub_linear_le`,
  `Papers.arxiv_2607_20821.hasFDerivAt_psiBallCodiff`: smooth combination map, explicit gradient,
  uniform bounds away from $u_0 = 0$, quadratic Taylor remainder bound, and Fréchet derivative.
* `Papers.arxiv_2607_20821.popBallVec`, `Papers.arxiv_2607_20821.empBallVec`,
  `Papers.arxiv_2607_20821.atomBallVec`,
  `Papers.arxiv_2607_20821.empBallCodiffSq_eq_avg_psiBallCodiff`,
  `Papers.arxiv_2607_20821.ballCodiffSq_eq_integral_psiBallCodiff`,
  `Papers.arxiv_2607_20821.ballCodiffLinearKernel`,
  `Papers.arxiv_2607_20821.ballCodiffSymmKernel`,
  `Papers.arxiv_2607_20821.ballCodiffAsymptoticVar`,
  `Papers.arxiv_2607_20821.vFunctional_ballCodiffLinearKernel_eq`,
  `Papers.arxiv_2607_20821.uStatMean_ballCodiffSymmKernel_eq`: population, empirical, and atomic
  $6$-vectors, order-$3$ linearizing $V$-kernel, symmetrized kernel, and asymptotic variance.

## Source correspondence

* `ball_codifference.tex`: Section 4
  (`\label{thm:asymptotic_normality}`, `\eqref{eq:asymptotic_normality}`) and Appendix B
  (`\label{app:proof_clt}`, Steps 1–2, `\eqref{eq:kappa_G_app}`, `\eqref{eq:Phi_functional}`,
  `\eqref{eq:Hoeffding_app}`).

## Formalization Notes

Linearizing `psiBallCodiff` around the local population vector `popBallVec F` resolves the random
local-denominator step via the distribution-intrinsic order-$3$ kernel `ballCodiffLinearKernel`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2607_20821

/-! ### 1. Smooth Finite-Dimensional Combination Map and Quadratic Taylor Bound -/

section SmoothCombinationMap

@[elab_as_elim]
private lemma fin_six_cases {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (c : Fin 6) : P c := by
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _, hlt⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · omega

private lemma sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ c : Fin 6, f c = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [← add_assoc]; rfl

/-- Smooth combination map
$\psi(u_0, \dots, u_5) = (u_0 - u_1 u_2)^2 (u_3 / u_0 - u_4 u_5 / u_0^2)$. -/
noncomputable def psiBallCodiff (u : Fin 6 → ℝ) : ℝ :=
  (u 0 - u 1 * u 2) ^ 2 * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2)

lemma psiBallCodiff_def (u : Fin 6 → ℝ) :
    psiBallCodiff u = (u 0 - u 1 * u 2) ^ 2 * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) := by
  rfl

/-- Explicit gradient $\nabla \psi(u) \in \mathbb{R}^6$ of `psiBallCodiff` on $u_0 \ne 0$. -/
noncomputable def gradPsiBallCodiff (u : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![2 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) +
      (u 0 - u 1 * u 2) ^ 2 * (-(u 3) / (u 0) ^ 2 + 2 * u 4 * u 5 / (u 0) ^ 3),
    -2 * u 2 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2),
    -2 * u 1 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2),
    (u 0 - u 1 * u 2) ^ 2 / u 0,
    -((u 0 - u 1 * u 2) ^ 2 * u 5) / (u 0) ^ 2,
    -((u 0 - u 1 * u 2) ^ 2 * u 4) / (u 0) ^ 2]

@[simp] lemma gradPsiBallCodiff_zero (u : Fin 6 → ℝ) : gradPsiBallCodiff u 0 =
    2 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) +
      (u 0 - u 1 * u 2) ^ 2 * (-(u 3) / (u 0) ^ 2 + 2 * u 4 * u 5 / (u 0) ^ 3) := by rfl
@[simp] lemma gradPsiBallCodiff_one (u : Fin 6 → ℝ) : gradPsiBallCodiff u 1 =
    -2 * u 2 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) := by rfl
@[simp] lemma gradPsiBallCodiff_two (u : Fin 6 → ℝ) : gradPsiBallCodiff u 2 =
    -2 * u 1 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) := by rfl
@[simp] lemma gradPsiBallCodiff_three (u : Fin 6 → ℝ) :
    gradPsiBallCodiff u 3 = (u 0 - u 1 * u 2) ^ 2 / u 0 := by rfl
@[simp] lemma gradPsiBallCodiff_four (u : Fin 6 → ℝ) :
    gradPsiBallCodiff u 4 = -((u 0 - u 1 * u 2) ^ 2 * u 5) / (u 0) ^ 2 := by rfl
@[simp] lemma gradPsiBallCodiff_five (u : Fin 6 → ℝ) :
    gradPsiBallCodiff u 5 = -((u 0 - u 1 * u 2) ^ 2 * u 4) / (u 0) ^ 2 := by rfl

/-- Borel measurability of `psiBallCodiff`. -/
theorem measurable_psiBallCodiff : Measurable psiBallCodiff := by
  have hc (c : Fin 6) : Measurable fun u : Fin 6 → ℝ ↦ u c := measurable_pi_apply c
  exact (((hc 0).sub ((hc 1).mul (hc 2))).pow_const 2).mul
    (((hc 3).div (hc 0)).sub (((hc 4).mul (hc 5)).div ((hc 0).pow_const 2)))

/-- Borel measurability of each partial derivative coordinate `gradPsiBallCodiff · c`. -/
theorem measurable_gradPsiBallCodiff (c : Fin 6) :
    Measurable fun u : Fin 6 → ℝ ↦ gradPsiBallCodiff u c := by
  have hc (i : Fin 6) : Measurable fun u : Fin 6 → ℝ ↦ u i := measurable_pi_apply i
  have hA := (hc 0).sub ((hc 1).mul (hc 2))
  have hB := ((hc 3).div (hc 0)).sub (((hc 4).mul (hc 5)).div ((hc 0).pow_const 2))
  refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c
  · simp only [gradPsiBallCodiff_zero]
    exact ((measurable_const.mul hA).mul hB).add ((hA.pow_const 2).mul
      (((hc 3).neg.div ((hc 0).pow_const 2)).add
        (((measurable_const.mul (hc 4)).mul (hc 5)).div ((hc 0).pow_const 3))))
  · simp only [gradPsiBallCodiff_one]; exact ((measurable_const.mul (hc 2)).mul hA).mul hB
  · simp only [gradPsiBallCodiff_two]; exact ((measurable_const.mul (hc 1)).mul hA).mul hB
  · simp only [gradPsiBallCodiff_three]; exact (hA.pow_const 2).div (hc 0)
  · simp only [gradPsiBallCodiff_four]
    exact ((hA.pow_const 2).mul (hc 5)).neg.div ((hc 0).pow_const 2)
  · simp only [gradPsiBallCodiff_five]
    exact ((hA.pow_const 2).mul (hc 4)).neg.div ((hc 0).pow_const 2)

private lemma abs_sub_mul_le_two {u : Fin 6 → ℝ} (hu : ∀ c, |u c| ≤ 1) :
    |u 0 - u 1 * u 2| ≤ 2 := by
  have := mul_le_mul (hu 1) (hu 2) (abs_nonneg _) zero_le_one
  exact (abs_sub _ _).trans (by rw [abs_mul]; linarith [hu 0])

private lemma sq_sub_mul_le_four {u : Fin 6 → ℝ} (hu : ∀ c, |u c| ≤ 1) :
    (u 0 - u 1 * u 2) ^ 2 ≤ 4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_mul_le_two hu) 2
  rw [sq_abs] at h; exact h.trans_eq (by norm_num)

private lemma inv_pow_le_of_ge {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) (k : ℕ) :
    (x ^ k)⁻¹ ≤ η⁻¹ ^ k := by
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hη hx).le) (inv_anti₀ hη hx) k

private lemma abs_codiff_factor_le {η : ℝ} {u : Fin 6 → ℝ} (hη : 0 < η) (hu0 : η ≤ u 0)
    (hu : ∀ c, |u c| ≤ 1) : |u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2| ≤ 2 * η⁻¹ ^ 2 := by
  have hu0_pos : 0 < u 0 := lt_of_lt_of_le hη hu0
  have hinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (hu0.trans ((le_abs_self _).trans (hu 0)))
  have ht1 : |u 3 / u 0| ≤ η⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hu0_pos)]
    have h1 := mul_le_mul (hu 3) (inv_anti₀ hη hu0) (inv_nonneg.mpr hu0_pos.le) zero_le_one
    have h2 : η⁻¹ ≤ η⁻¹ ^ 2 := by simpa using pow_le_pow_right₀ hinv1 (by omega : 1 ≤ 2)
    linarith
  have ht2 : |(u 4 * u 5) / (u 0) ^ 2| ≤ η⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0_pos))]
    have h45 : |u 4| * |u 5| ≤ 1 := by nlinarith [hu 4, hu 5, abs_nonneg (u 4), abs_nonneg (u 5)]
    have := mul_le_mul h45 (inv_pow_le_of_ge hη hu0 2) (by positivity) zero_le_one; linarith
  exact (abs_sub _ _).trans (by linarith)

/-- Uniform bound on `psiBallCodiff` on $|u_c| \le 1$ with $u_0 \ge \eta > 0$. -/
theorem abs_psiBallCodiff_le {η : ℝ} {u : Fin 6 → ℝ} (hη : 0 < η) (hu0 : η ≤ u 0)
    (hu : ∀ c, |u c| ≤ 1) : |psiBallCodiff u| ≤ 8 * η⁻¹ ^ 2 := by
  rw [psiBallCodiff_def, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul (sq_sub_mul_le_four hu) (abs_codiff_factor_le hη hu0 hu)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform bound on every partial derivative in `gradPsiBallCodiff` on $|u_c| \le 1$ with
$u_0 \ge \eta > 0$ (`\label{app:proof_clt}` Step 1). -/
theorem abs_gradPsiBallCodiff_le {η : ℝ} {u : Fin 6 → ℝ} (hη : 0 < η) (hu0 : η ≤ u 0)
    (hu : ∀ c, |u c| ≤ 1) (c : Fin 6) : |gradPsiBallCodiff u c| ≤ 24 * η⁻¹ ^ 3 := by
  have hu0_pos : 0 < u 0 := lt_of_lt_of_le hη hu0
  have hinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (hu0.trans ((le_abs_self _).trans (hu 0)))
  have hη13 : η⁻¹ ≤ η⁻¹ ^ 3 := by simpa using pow_le_pow_right₀ hinv1 (by omega : 1 ≤ 3)
  have hη23 : η⁻¹ ^ 2 ≤ η⁻¹ ^ 3 := pow_le_pow_right₀ hinv1 (by omega : 2 ≤ 3)
  have hA := abs_sub_mul_le_two hu; have hAsq := sq_sub_mul_le_four hu
  have hB := abs_codiff_factor_le hη hu0 hu
  have hinv2 := inv_pow_le_of_ge hη hu0 2; have hinv3 := inv_pow_le_of_ge hη hu0 3
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _, hlt⟩
  · change |gradPsiBallCodiff u 0| ≤ _; rw [gradPsiBallCodiff_zero]
    have hp1 : |2 * (u 0 - u 1 * u 2) * (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2)| ≤ 8 * η⁻¹ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      nlinarith [abs_nonneg (u 0 - u 1 * u 2), abs_nonneg (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2)]
    have hq1 : |-(u 3) / (u 0) ^ 2| ≤ η⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0_pos))]
      nlinarith [hu 3, abs_nonneg (u 3), inv_nonneg.mpr (sq_nonneg (u 0))]
    have hq2 : |2 * u 4 * u 5 / (u 0) ^ 3| ≤ 2 * η⁻¹ ^ 3 := by
      rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos (inv_pos.mpr (pow_pos hu0_pos 3))]
      have h45 : |u 4| * |u 5| ≤ 1 := by nlinarith [hu 4, hu 5, abs_nonneg (u 4), abs_nonneg (u 5)]
      nlinarith [inv_nonneg.mpr (pow_nonneg hu0_pos.le 3)]
    have hp2_in : |-(u 3) / (u 0) ^ 2 + 2 * u 4 * u 5 / (u 0) ^ 3| ≤ 3 * η⁻¹ ^ 3 :=
      (abs_add_le (-(u 3) / (u 0) ^ 2) (2 * u 4 * u 5 / (u 0) ^ 3)).trans (by linarith)
    have hp2 : |(u 0 - u 1 * u 2) ^ 2 * (-(u 3) / (u 0) ^ 2 + 2 * u 4 * u 5 / (u 0) ^ 3)| ≤
        12 * η⁻¹ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (u 0 - u 1 * u 2),
        abs_nonneg (-(u 3) / (u 0) ^ 2 + 2 * u 4 * u 5 / (u 0) ^ 3)]
    exact (abs_add_le _ _).trans (by linarith)
  · change |gradPsiBallCodiff u 1| ≤ _
    rw [gradPsiBallCodiff_one, abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h2 : 2 * |u 2| * |u 0 - u 1 * u 2| ≤ 4 := by
      nlinarith [hu 2, abs_nonneg (u 2), abs_nonneg (u 0 - u 1 * u 2)]
    nlinarith [abs_nonneg (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2)]
  · change |gradPsiBallCodiff u 2| ≤ _
    rw [gradPsiBallCodiff_two, abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have h1 : 2 * |u 1| * |u 0 - u 1 * u 2| ≤ 4 := by
      nlinarith [hu 1, abs_nonneg (u 1), abs_nonneg (u 0 - u 1 * u 2)]
    nlinarith [abs_nonneg (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2)]
  · change |gradPsiBallCodiff u 3| ≤ _
    rw [gradPsiBallCodiff_three, div_eq_mul_inv, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (inv_pos.mpr hu0_pos)]
    nlinarith [inv_anti₀ hη hu0, sq_nonneg (u 0 - u 1 * u 2), inv_nonneg.mpr hu0_pos.le]
  · change |gradPsiBallCodiff u 4| ≤ _
    rw [gradPsiBallCodiff_four, div_eq_mul_inv, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0_pos))]
    have h5 : (u 0 - u 1 * u 2) ^ 2 * |u 5| ≤ 4 := by
      nlinarith [hu 5, abs_nonneg (u 5), sq_nonneg (u 0 - u 1 * u 2)]
    nlinarith [inv_nonneg.mpr (sq_nonneg (u 0))]
  · change |gradPsiBallCodiff u 5| ≤ _
    rw [gradPsiBallCodiff_five, div_eq_mul_inv, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0_pos))]
    have h4 : (u 0 - u 1 * u 2) ^ 2 * |u 4| ≤ 4 := by
      nlinarith [hu 4, abs_nonneg (u 4), sq_nonneg (u 0 - u 1 * u 2)]
    nlinarith [inv_nonneg.mpr (sq_nonneg (u 0))]
  · omega

private lemma abs_mul_le_sum_sq_fin_six (d : Fin 6 → ℝ) (c₁ c₂ : Fin 6) :
    |d c₁| * |d c₂| ≤ ∑ c : Fin 6, (d c) ^ 2 := by
  have h1 := Finset.single_le_sum (f := fun c : Fin 6 ↦ (d c) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c₁)
  have h2 := Finset.single_le_sum (f := fun c : Fin 6 ↦ (d c) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c₂)
  nlinarith [sq_nonneg (|d c₁| - |d c₂|), sq_abs (d c₁), sq_abs (d c₂)]

private lemma abs_codiff_ratio_taylor_rem_le {η : ℝ} {u v : Fin 6 → ℝ} (hη : 0 < η)
    (hu0 : η ≤ u 0) (hv0 : η ≤ v 0) (hu : ∀ c, |u c| ≤ 1) (hv : ∀ c, |v c| ≤ 1) :
    let d : Fin 6 → ℝ := fun c ↦ u c - v c
    |(u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) - (v 3 / v 0 - (v 4 * v 5) / (v 0) ^ 2) -
        ((-(v 3) / (v 0) ^ 2 + 2 * v 4 * v 5 / (v 0) ^ 3) * d 0 +
          (1 / v 0) * d 3 - (v 5 / (v 0) ^ 2) * d 4 - (v 4 / (v 0) ^ 2) * d 5)| ≤
      10 * η⁻¹ ^ 5 * ∑ c : Fin 6, (d c) ^ 2 := by
  intro d; let S : ℝ := ∑ c : Fin 6, (d c) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul (c₁ c₂ : Fin 6) : |d c₁| * |d c₂| ≤ S := abs_mul_le_sum_sq_fin_six d c₁ c₂
  have hu0_pos : 0 < u 0 := lt_of_lt_of_le hη hu0; have hv0_pos : 0 < v 0 := lt_of_lt_of_le hη hv0
  have hinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (hv0.trans ((le_abs_self _).trans (hv 0)))
  have hη35 : η⁻¹ ^ 3 ≤ η⁻¹ ^ 5 := pow_le_pow_right₀ hinv1 (by omega : 3 ≤ 5)
  have hu_eq (c : Fin 6) : u c = v c + d c := by dsimp [d]; ring
  let Q₁ : ℝ := u 3 / u 0 - v 3 / v 0 - (-(v 3) / (v 0) ^ 2 * d 0 + (1 / v 0) * d 3)
  let Q₂ : ℝ := -((u 4 * u 5) / (u 0) ^ 2) + (v 4 * v 5) / (v 0) ^ 2 -
    ((2 * v 4 * v 5 / (v 0) ^ 3) * d 0 - (v 5 / (v 0) ^ 2) * d 4 - (v 4 / (v 0) ^ 2) * d 5)
  have hQ₁ : |Q₁| ≤ 2 * η⁻¹ ^ 5 * S := by
    rw [show Q₁ = (v 3 * (d 0) ^ 2 - d 0 * d 3 * v 0) / (u 0 * (v 0) ^ 2) by
      dsimp only [Q₁]; field_simp [hu0_pos.ne', hv0_pos.ne']; rw [hu_eq 0, hu_eq 3]; ring,
      div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hu0_pos (sq_pos_of_pos hv0_pos)))]
    have hnum : |v 3 * (d 0) ^ 2 - d 0 * d 3 * v 0| ≤ 2 * S := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (d 0)), abs_mul, abs_mul]
      have h00 : (d 0) ^ 2 ≤ S := by simpa [sq, sq_abs] using hmul 0 0
      nlinarith [hv 3, hv 0, hmul 0 3, sq_nonneg (d 0), abs_nonneg (v 3), abs_nonneg (v 0),
        abs_nonneg (d 0), abs_nonneg (d 3)]
    have hden : (u 0 * (v 0) ^ 2)⁻¹ ≤ η⁻¹ ^ 3 := by
      rw [mul_inv]; nlinarith [inv_anti₀ hη hu0, inv_pow_le_of_ge hη hv0 2,
        inv_nonneg.mpr hu0_pos.le, inv_nonneg.mpr (sq_nonneg (v 0))]
    nlinarith [hden.trans hη35, inv_nonneg.mpr (mul_nonneg hu0_pos.le (sq_nonneg (v 0)))]
  have hQ₂ : |Q₂| ≤ 8 * η⁻¹ ^ 5 * S := by
    rw [show Q₂ = (-v 4 * v 5 * (d 0) ^ 2 * (2 * u 0 + v 0) +
        (v 5 * d 4 + v 4 * d 5) * d 0 * (u 0 + v 0) * v 0 -
        d 4 * d 5 * (v 0) ^ 3) / ((u 0) ^ 2 * (v 0) ^ 3) by
      dsimp only [Q₂]; field_simp [hu0_pos.ne', hv0_pos.ne']
      rw [hu_eq 0, hu_eq 4, hu_eq 5]; ring,
      div_eq_mul_inv, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos (sq_pos_of_pos hu0_pos) (pow_pos hv0_pos 3)))]
    have h45 : |v 4| * |v 5| ≤ 1 := by
      nlinarith [hv 4, hv 5, abs_nonneg (v 4), abs_nonneg (v 5)]
    have hn1 : |-v 4 * v 5 * (d 0) ^ 2 * (2 * u 0 + v 0)| ≤ 3 * S := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (d 0))]
      have h00 : (d 0) ^ 2 ≤ S := by simpa [sq, sq_abs] using hmul 0 0
      have h2uv : |2 * u 0 + v 0| ≤ 3 :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hu 0, hv 0])
      have hm1 : |v 4| * |v 5| * (d 0) ^ 2 ≤ S := by
        nlinarith [sq_nonneg (d 0), abs_nonneg (v 4), abs_nonneg (v 5)]
      nlinarith [abs_nonneg (2 * u 0 + v 0)]
    have hn2 : |(v 5 * d 4 + v 4 * d 5) * d 0 * (u 0 + v 0) * v 0| ≤ 4 * S := by
      have h40 : |(v 5 * d 4 + v 4 * d 5) * d 0| ≤ 2 * S := by
        rw [add_mul]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul, abs_mul]
        nlinarith [hv 5, hv 4, hmul 4 0, hmul 5 0, abs_nonneg (v 4), abs_nonneg (v 5),
          abs_nonneg (d 0), abs_nonneg (d 4), abs_nonneg (d 5)]
      rw [abs_mul, abs_mul]
      have huv : |u 0 + v 0| ≤ 2 := (abs_add_le _ _).trans (by linarith [hu 0, hv 0])
      have hm1 : |(v 5 * d 4 + v 4 * d 5) * d 0| * |u 0 + v 0| ≤ 4 * S := by
        nlinarith [abs_nonneg ((v 5 * d 4 + v 4 * d 5) * d 0), abs_nonneg (u 0 + v 0)]
      nlinarith [hv 0, abs_nonneg (v 0)]
    have hn3 : |d 4 * d 5 * (v 0) ^ 3| ≤ S := by
      rw [abs_mul, abs_mul, abs_pow]
      nlinarith [hmul 4 5, pow_le_one₀ (abs_nonneg (v 0)) (hv 0) (n := 3),
        pow_nonneg (abs_nonneg (v 0)) 3]
    have hnum : |-v 4 * v 5 * (d 0) ^ 2 * (2 * u 0 + v 0) +
        (v 5 * d 4 + v 4 * d 5) * d 0 * (u 0 + v 0) * v 0 - d 4 * d 5 * (v 0) ^ 3| ≤ 8 * S := by
      have := abs_add_le (-v 4 * v 5 * (d 0) ^ 2 * (2 * u 0 + v 0))
        ((v 5 * d 4 + v 4 * d 5) * d 0 * (u 0 + v 0) * v 0)
      exact (abs_sub _ _).trans (by linarith)
    have hden : ((u 0) ^ 2 * (v 0) ^ 3)⁻¹ ≤ η⁻¹ ^ 5 := by
      rw [mul_inv]
      exact (mul_le_mul (inv_pow_le_of_ge hη hu0 2) (inv_pow_le_of_ge hη hv0 3)
        (by positivity) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hnum hden (by positivity) (by positivity)).trans_eq (by ring)
  rw [show (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) - (v 3 / v 0 - (v 4 * v 5) / (v 0) ^ 2) -
      ((-(v 3) / (v 0) ^ 2 + 2 * v 4 * v 5 / (v 0) ^ 3) * d 0 +
        (1 / v 0) * d 3 - (v 5 / (v 0) ^ 2) * d 4 - (v 4 / (v 0) ^ 2) * d 5) = Q₁ + Q₂ by
    dsimp only [Q₁, Q₂]; ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_codiff_ratio_sub_le {η : ℝ} {u v : Fin 6 → ℝ} (hη : 0 < η)
    (hu0 : η ≤ u 0) (hv0 : η ≤ v 0) (hu : ∀ c, |u c| ≤ 1) (hv : ∀ c, |v c| ≤ 1) :
    let d : Fin 6 → ℝ := fun c ↦ u c - v c
    |(u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) - (v 3 / v 0 - (v 4 * v 5) / (v 0) ^ 2)| ≤
      (3 * |d 0| + |d 3| + |d 4| + |d 5|) * η⁻¹ ^ 4 := by
  intro d
  have hu0_pos : 0 < u 0 := lt_of_lt_of_le hη hu0; have hv0_pos : 0 < v 0 := lt_of_lt_of_le hη hv0
  have hinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (hv0.trans ((le_abs_self _).trans (hv 0)))
  have hη24 : η⁻¹ ^ 2 ≤ η⁻¹ ^ 4 := pow_le_pow_right₀ hinv1 (by omega : 2 ≤ 4)
  have hu_eq (c : Fin 6) : u c = v c + d c := by dsimp [d]; ring
  have hdB1 : |u 3 / u 0 - v 3 / v 0| ≤ (|d 0| + |d 3|) * η⁻¹ ^ 4 := by
    rw [show u 3 / u 0 - v 3 / v 0 = (d 3 * u 0 - u 3 * d 0) / (u 0 * v 0) by
      field_simp [hu0_pos.ne', hv0_pos.ne']; rw [hu_eq 0, hu_eq 3]; ring,
      div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hu0_pos hv0_pos))]
    have hn : |d 3 * u 0 - u 3 * d 0| ≤ |d 0| + |d 3| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      nlinarith [hu 0, hu 3, abs_nonneg (d 0), abs_nonneg (d 3)]
    have hd : (u 0 * v 0)⁻¹ ≤ η⁻¹ ^ 4 := by
      rw [mul_inv]; nlinarith [inv_anti₀ hη hu0, inv_anti₀ hη hv0, inv_nonneg.mpr hu0_pos.le,
        inv_nonneg.mpr hv0_pos.le]
    exact mul_le_mul hn hd (by positivity) (by positivity)
  have hdB2 : |(u 4 * u 5) / (u 0) ^ 2 - (v 4 * v 5) / (v 0) ^ 2| ≤
      (2 * |d 0| + |d 4| + |d 5|) * η⁻¹ ^ 4 := by
    rw [show (u 4 * u 5) / (u 0) ^ 2 - (v 4 * v 5) / (v 0) ^ 2 =
        ((u 4 * d 5 + d 4 * v 5) * (v 0) ^ 2 - v 4 * v 5 * (u 0 + v 0) * d 0) /
          ((u 0) ^ 2 * (v 0) ^ 2) by
      field_simp [hu0_pos.ne', hv0_pos.ne']; rw [hu_eq 0, hu_eq 4, hu_eq 5]; ring,
      div_eq_mul_inv, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos (sq_pos_of_pos hu0_pos) (sq_pos_of_pos hv0_pos)))]
    have hn : |(u 4 * d 5 + d 4 * v 5) * (v 0) ^ 2 - v 4 * v 5 * (u 0 + v 0) * d 0| ≤
        2 * |d 0| + |d 4| + |d 5| := by
      refine (abs_sub _ _).trans ?_
      have hp1 : |(u 4 * d 5 + d 4 * v 5) * (v 0) ^ 2| ≤ |d 4| + |d 5| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (v 0))]
        have hsum : |u 4 * d 5 + d 4 * v 5| ≤ |d 4| + |d 5| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
          nlinarith [hu 4, hv 5, abs_nonneg (d 4), abs_nonneg (d 5)]
        have hv0_sq : (v 0) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_one₀ (abs_nonneg (v 0)) (hv 0) (n := 2)
        nlinarith [sq_nonneg (v 0), abs_nonneg (u 4 * d 5 + d 4 * v 5)]
      have hp2 : |v 4 * v 5 * (u 0 + v 0) * d 0| ≤ 2 * |d 0| := by
        rw [abs_mul, abs_mul, abs_mul]
        have h45 : |v 4| * |v 5| ≤ 1 := by
          nlinarith [hv 4, hv 5, abs_nonneg (v 4), abs_nonneg (v 5)]
        have huv : |u 0 + v 0| ≤ 2 := (abs_add_le _ _).trans (by linarith [hu 0, hv 0])
        have hm : |v 4| * |v 5| * |u 0 + v 0| ≤ 2 := by
          nlinarith [abs_nonneg (u 0 + v 0), abs_nonneg (v 4), abs_nonneg (v 5)]
        nlinarith [abs_nonneg (d 0)]
      linarith
    have hd : ((u 0) ^ 2 * (v 0) ^ 2)⁻¹ ≤ η⁻¹ ^ 4 := by
      rw [mul_inv]
      exact (mul_le_mul (inv_pow_le_of_ge hη hu0 2) (inv_pow_le_of_ge hη hv0 2)
        (by positivity) (by positivity)).trans_eq (by ring)
    exact mul_le_mul hn hd (by positivity) (by positivity)
  rw [show (u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2) - (v 3 / v 0 - (v 4 * v 5) / (v 0) ^ 2) =
      (u 3 / u 0 - v 3 / v 0) - ((u 4 * u 5) / (u 0) ^ 2 - (v 4 * v 5) / (v 0) ^ 2) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- **Quadratic Taylor remainder bound** for `psiBallCodiff`: on $|u_c|, |v_c| \le 1$ with
$u_0, v_0 \ge \eta > 0$,
$|\psi(u) - \psi(v) - \sum_{c=0}^5 \partial_c \psi(v) (u_c - v_c)| \le
128 \eta^{-5} \sum_{c=0}^5 (u_c - v_c)^2$. -/
theorem abs_psiBallCodiff_sub_linear_le {η : ℝ} {u v : Fin 6 → ℝ} (hη : 0 < η)
    (hu0 : η ≤ u 0) (hv0 : η ≤ v 0) (hu : ∀ c, |u c| ≤ 1) (hv : ∀ c, |v c| ≤ 1) :
    |psiBallCodiff u - psiBallCodiff v -
        ∑ c : Fin 6, gradPsiBallCodiff v c * (u c - v c)| ≤
      128 * η⁻¹ ^ 5 * ∑ c : Fin 6, (u c - v c) ^ 2 := by
  let d : Fin 6 → ℝ := fun c ↦ u c - v c; let S : ℝ := ∑ c : Fin 6, (d c) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul (c₁ c₂ : Fin 6) : |d c₁| * |d c₂| ≤ S := abs_mul_le_sum_sq_fin_six d c₁ c₂
  have hinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr (hv0.trans ((le_abs_self _).trans (hv 0)))
  have hη25 : η⁻¹ ^ 2 ≤ η⁻¹ ^ 5 := pow_le_pow_right₀ hinv1 (by omega : 2 ≤ 5)
  have hη45 : η⁻¹ ^ 4 ≤ η⁻¹ ^ 5 := pow_le_pow_right₀ hinv1 (by omega : 4 ≤ 5)
  let A_u := u 0 - u 1 * u 2; let A_v := v 0 - v 1 * v 2
  let B_u := u 3 / u 0 - (u 4 * u 5) / (u 0) ^ 2; let B_v := v 3 / v 0 - (v 4 * v 5) / (v 0) ^ 2
  let L_A := d 0 - v 2 * d 1 - v 1 * d 2
  let L_B := (-(v 3) / (v 0) ^ 2 + 2 * v 4 * v 5 / (v 0) ^ 3) * d 0 +
    (1 / v 0) * d 3 - (v 5 / (v 0) ^ 2) * d 4 - (v 4 / (v 0) ^ 2) * d 5
  let dA := A_u - A_v; let dB := B_u - B_v; let Q_A := dA - L_A; let Q_B := dB - L_B
  have hdecomp : psiBallCodiff u - psiBallCodiff v - ∑ c : Fin 6, gradPsiBallCodiff v c * d c =
      2 * A_v * B_v * Q_A + A_v ^ 2 * Q_B + dA ^ 2 * B_u + 2 * A_v * dA * dB := by
    have hlin : ∑ c : Fin 6, gradPsiBallCodiff v c * d c = 2 * A_v * B_v * L_A + A_v ^ 2 * L_B := by
      rw [sum_fin_six]
      simp only [gradPsiBallCodiff_zero, gradPsiBallCodiff_one, gradPsiBallCodiff_two,
        gradPsiBallCodiff_three, gradPsiBallCodiff_four, gradPsiBallCodiff_five, A_v, B_v, L_A, L_B]
      ring
    rw [hlin, psiBallCodiff_def, psiBallCodiff_def]
    change A_u ^ 2 * B_u - A_v ^ 2 * B_v - (2 * A_v * B_v * L_A + A_v ^ 2 * L_B) = _
    dsimp only [Q_A, Q_B, dA, dB]; ring
  have hQA : |Q_A| ≤ S := by
    rw [show Q_A = -(d 1 * d 2) by dsimp [Q_A, dA, A_u, A_v, L_A, d]; ring, abs_neg, abs_mul]
    exact hmul 1 2
  have hdA_le : |dA| ≤ |d 0| + |d 1| + |d 2| := by
    rw [show dA = d 0 - u 1 * d 2 - v 2 * d 1 by dsimp [dA, A_u, A_v, d]; ring]
    have h1 := abs_sub (d 0 - u 1 * d 2) (v 2 * d 1); have h2 := abs_sub (d 0) (u 1 * d 2)
    rw [abs_mul] at h1 h2; nlinarith [hu 1, hv 2, abs_nonneg (d 1), abs_nonneg (d 2)]
  have hdA_sq : dA ^ 2 ≤ 3 * S := by
    have hsq1 : dA ^ 2 ≤ (|d 0| + |d 1| + |d 2|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg dA) hdA_le 2
    have hid : (|d 0| + |d 1| + |d 2|) ^ 2 =
        3 * (|d 0| ^ 2 + |d 1| ^ 2 + |d 2| ^ 2) -
          (|d 0| - |d 1|) ^ 2 - (|d 0| - |d 2|) ^ 2 - (|d 1| - |d 2|) ^ 2 := by ring
    rw [sq_abs, sq_abs, sq_abs] at hid
    have hsub : (d 0) ^ 2 + (d 1) ^ 2 + (d 2) ^ 2 ≤ S := by
      dsimp only [S]; rw [sum_fin_six]
      linarith [sq_nonneg (d 3), sq_nonneg (d 4), sq_nonneg (d 5)]
    linarith [sq_nonneg (|d 0| - |d 1|), sq_nonneg (|d 0| - |d 2|), sq_nonneg (|d 1| - |d 2|)]
  have hQB : |Q_B| ≤ 10 * η⁻¹ ^ 5 * S := abs_codiff_ratio_taylor_rem_le hη hu0 hv0 hu hv
  have hdAdB : |dA * dB| ≤ 18 * η⁻¹ ^ 5 * S := by
    rw [abs_mul]
    have hprod12 : (|d 0| + |d 1| + |d 2|) * (3 * |d 0| + |d 3| + |d 4| + |d 5|) ≤ 18 * S := by
      have hexp : (|d 0| + |d 1| + |d 2|) * (3 * |d 0| + |d 3| + |d 4| + |d 5|) =
          3 * (|d 0| * |d 0|) + |d 0| * |d 3| + |d 0| * |d 4| + |d 0| * |d 5| +
            3 * (|d 1| * |d 0|) + |d 1| * |d 3| + |d 1| * |d 4| + |d 1| * |d 5| +
            3 * (|d 2| * |d 0|) + |d 2| * |d 3| + |d 2| * |d 4| + |d 2| * |d 5| := by ring
      linarith [hmul 0 0, hmul 0 3, hmul 0 4, hmul 0 5, hmul 1 0, hmul 1 3, hmul 1 4, hmul 1 5,
        hmul 2 0, hmul 2 3, hmul 2 4, hmul 2 5]
    calc |dA| * |dB|
        ≤ (|d 0| + |d 1| + |d 2|) * ((3 * |d 0| + |d 3| + |d 4| + |d 5|) * η⁻¹ ^ 4) :=
          mul_le_mul hdA_le (abs_codiff_ratio_sub_le hη hu0 hv0 hu hv) (abs_nonneg _)
            (by positivity)
      _ = ((|d 0| + |d 1| + |d 2|) * (3 * |d 0| + |d 3| + |d 4| + |d 5|)) * η⁻¹ ^ 4 := by ring
      _ ≤ (18 * S) * η⁻¹ ^ 5 := mul_le_mul hprod12 hη45 (by positivity) (by positivity)
      _ = 18 * η⁻¹ ^ 5 * S := by ring
  have hAv := abs_sub_mul_le_two hv; have hAv_sq := sq_sub_mul_le_four hv
  have hBu : |B_u| ≤ 2 * η⁻¹ ^ 5 := (abs_codiff_factor_le hη hu0 hu).trans (by linarith)
  have hBv : |B_v| ≤ 2 * η⁻¹ ^ 5 := (abs_codiff_factor_le hη hv0 hv).trans (by linarith)
  have ht1 : |2 * A_v * B_v * Q_A| ≤ 8 * η⁻¹ ^ 5 * S := by
    rw [show 2 * A_v * B_v * Q_A = 2 * (A_v * (B_v * Q_A)) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have hBQ : |B_v| * |Q_A| ≤ (2 * η⁻¹ ^ 5) * S :=
      mul_le_mul hBv hQA (abs_nonneg _) (by positivity)
    have hABQ : |A_v| * (|B_v| * |Q_A|) ≤ 2 * ((2 * η⁻¹ ^ 5) * S) :=
      mul_le_mul hAv hBQ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_two
    linarith
  have ht2 : |A_v ^ 2 * Q_B| ≤ 40 * η⁻¹ ^ 5 * S := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hAv_sq hQB (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht3 : |dA ^ 2 * B_u| ≤ 6 * η⁻¹ ^ 5 * S := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hdA_sq hBu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4 : |2 * A_v * dA * dB| ≤ 72 * η⁻¹ ^ 5 * S := by
    rw [show 2 * A_v * dA * dB = 2 * (A_v * (dA * dB)) by ring,
      abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have h1 : |A_v| * |dA * dB| ≤ 2 * (18 * η⁻¹ ^ 5 * S) :=
      mul_le_mul hAv hdAdB (abs_nonneg _) zero_le_two
    linarith
  change |psiBallCodiff u - psiBallCodiff v - ∑ c : Fin 6, gradPsiBallCodiff v c * d c| ≤
    128 * η⁻¹ ^ 5 * S
  rw [hdecomp]
  have htri1 := abs_add_le (2 * A_v * B_v * Q_A) (A_v ^ 2 * Q_B)
  have htri2 := abs_add_le (2 * A_v * B_v * Q_A + A_v ^ 2 * Q_B) (dA ^ 2 * B_u)
  have htri3 := abs_add_le (2 * A_v * B_v * Q_A + A_v ^ 2 * Q_B + dA ^ 2 * B_u) (2 * A_v * dA * dB)
  have hpos : 0 ≤ η⁻¹ ^ 5 * S := by positivity
  linarith

private lemma hasFDerivAt_inv_apply_zero {u : Fin 6 → ℝ} (hu0 : u 0 ≠ 0) :
    HasFDerivAt (fun w : Fin 6 → ℝ ↦ (w 0)⁻¹)
      ((-(u 0) ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) 0) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hu0_pos : 0 < |u 0| := abs_pos.mpr hu0
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 6 → ℝ)
    (lt_min (by positivity : 0 < |u 0| / 2) (by positivity : 0 < c * |u 0| ^ 3 / 2))] with h hh
  have hh_lt : ‖h‖ < min (|u 0| / 2) (c * |u 0| ^ 3 / 2) := by
    simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
  have hh0_lt1 : |h 0| < |u 0| / 2 := hh0.trans_lt (hh_lt.trans_le (min_le_left _ _))
  have hh0_lt2 : |h 0| < c * |u 0| ^ 3 / 2 := hh0.trans_lt (hh_lt.trans_le (min_le_right _ _))
  have hden_ge : |u 0| / 2 ≤ |u 0 + h 0| := by
    have := abs_sub_abs_le_abs_sub (u 0) (-(h 0)); simp only [sub_neg_eq_add, abs_neg] at this
    linarith
  have hden_ne : u 0 + h 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at hden_ge; linarith
  have hrem : (u 0 + h 0)⁻¹ - (u 0)⁻¹ - (-(u 0) ^ 2)⁻¹ * h 0 =
      (h 0) ^ 2 / ((u 0 + h 0) * (u 0) ^ 2) := by field_simp [hu0, hden_ne]; ring
  simp only [Pi.add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Real.norm_eq_abs, hrem, abs_div, abs_pow, abs_mul]
  rw [div_le_iff₀ (mul_pos (abs_pos.mpr hden_ne) (by positivity))]
  have hsq : |h 0| ^ 2 ≤ (c * |u 0| ^ 3 / 2) * ‖h‖ := by
    rw [sq]; exact mul_le_mul hh0_lt2.le hh0 (abs_nonneg _) (by positivity)
  nlinarith [sq_nonneg |u 0|, mul_nonneg hc.le (norm_nonneg h)]

/-- Fréchet derivative certificate: at every `u : Fin 6 → ℝ` with `u 0 ≠ 0`, `psiBallCodiff` is
Fréchet-differentiable with partial derivatives `gradPsiBallCodiff u c`. -/
theorem hasFDerivAt_psiBallCodiff {u : Fin 6 → ℝ} (hu0 : u 0 ≠ 0) :
    HasFDerivAt psiBallCodiff
      (∑ c : Fin 6, gradPsiBallCodiff u c •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ) c) u := by
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 6) (φ := fun _ ↦ ℝ)
  have hd (c : Fin 6) : HasFDerivAt (fun w : Fin 6 → ℝ ↦ w c) (p c) u := (p c).hasFDerivAt
  have hinv := hasFDerivAt_inv_apply_zero hu0
  have hfn : psiBallCodiff = fun w : Fin 6 → ℝ ↦
      (w 0 - w 1 * w 2) ^ 2 * (w 3 * (w 0)⁻¹ - w 4 * w 5 * ((w 0)⁻¹ * (w 0)⁻¹)) :=
    funext fun w ↦ by rw [psiBallCodiff_def, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, sq (w 0)⁻¹]
  rw [hfn]
  refine ((((hd 0).sub ((hd 1).mul (hd 2))).pow 2).mul
    (((hd 3).mul hinv).sub (((hd 4).mul (hd 5)).mul (hinv.mul hinv)))).congr_fderiv ?_
  ext h; rw [sum_fin_six]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat, Pi.sub_apply, Pi.mul_apply, gradPsiBallCodiff_zero,
    gradPsiBallCodiff_one, gradPsiBallCodiff_two, gradPsiBallCodiff_three, gradPsiBallCodiff_four,
    gradPsiBallCodiff_five, p]
  field_simp [hu0]; ring

end SmoothCombinationMap

/-! ### 2. Population, Empirical, and Atomic 6-Vectors and Order-3 Linearizing Kernel -/

section LinearizingKernel

/-- Population $6$-vector $(p_F, p^X_F, p^Y_F, a_{1, F}, a_{2, F}, a_{3, F})$. -/
noncomputable def popBallVec (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) : Fin 6 → ℝ :=
  ![piBall F w₁ w₂, piBallX F w₁.1 w₂.1, piBallY F w₁.2 w₂.2,
    ∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂F,
    ∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂F,
    ∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂F]

@[simp] lemma popBallVec_zero (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    popBallVec F w₁ w₂ 0 = piBall F w₁ w₂ := by rfl
@[simp] lemma popBallVec_one (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    popBallVec F w₁ w₂ 1 = piBallX F w₁.1 w₂.1 := by rfl
@[simp] lemma popBallVec_two (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    popBallVec F w₁ w₂ 2 = piBallY F w₁.2 w₂.2 := by rfl
@[simp] lemma popBallVec_three (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    popBallVec F w₁ w₂ 3 = ∫ w in prodMetricBall w₁ w₂, Real.cos (w.1 - w.2) ∂F := by rfl
@[simp] lemma popBallVec_four (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    popBallVec F w₁ w₂ 4 = ∫ w in prodMetricBall w₁ w₂, Real.cos w.1 ∂F := by rfl
@[simp] lemma popBallVec_five (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    popBallVec F w₁ w₂ 5 = ∫ w in prodMetricBall w₁ w₂, Real.cos w.2 ∂F := by rfl

/-- Empirical $6$-vector $(\Delta^{XY}_{ij}, \Delta^X_{ij}, \Delta^Y_{ij}, C^{(1)}_{ij},
C^{(2)}_{ij}, C^{(3)}_{ij})$ at center pair $(i, j)$. -/
noncomputable def empBallVec {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : Fin 6 → ℝ :=
  ![empDeltaXY x y i j, empDeltaX x i j, empDeltaY y i j,
    empC1 x y i j, empC2 x y i j, empC3 x y i j]

@[simp] lemma empBallVec_zero {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    empBallVec x y i j 0 = empDeltaXY x y i j := by rfl
@[simp] lemma empBallVec_one {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    empBallVec x y i j 1 = empDeltaX x i j := by rfl
@[simp] lemma empBallVec_two {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    empBallVec x y i j 2 = empDeltaY y i j := by rfl
@[simp] lemma empBallVec_three {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    empBallVec x y i j 3 = empC1 x y i j := by rfl
@[simp] lemma empBallVec_four {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    empBallVec x y i j 4 = empC2 x y i j := by rfl
@[simp] lemma empBallVec_five {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) :
    empBallVec x y i j 5 = empC3 x y i j := by rfl

/-- Single-observation atomic $6$-vector at $(w_1, w_2, w)$ whose expectation in $w$ under $F$
equals `popBallVec F w₁ w₂` and whose empirical average equals `empBallVec x y i j`. -/
noncomputable def atomBallVec (w₁ w₂ w : ℝ × ℝ) : Fin 6 → ℝ :=
  ![(prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w,
    (closedMetricBall w₁.1 w₂.1).indicator (fun _ ↦ (1 : ℝ)) w.1,
    (closedMetricBall w₁.2 w₂.2).indicator (fun _ ↦ (1 : ℝ)) w.2,
    (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * Real.cos (w.1 - w.2),
    (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * Real.cos w.1,
    (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * Real.cos w.2]

@[simp] lemma atomBallVec_zero (w₁ w₂ w : ℝ × ℝ) :
    atomBallVec w₁ w₂ w 0 = (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w := by rfl
@[simp] lemma atomBallVec_one (w₁ w₂ w : ℝ × ℝ) :
    atomBallVec w₁ w₂ w 1 = (closedMetricBall w₁.1 w₂.1).indicator (fun _ ↦ (1 : ℝ)) w.1 := by rfl
@[simp] lemma atomBallVec_two (w₁ w₂ w : ℝ × ℝ) :
    atomBallVec w₁ w₂ w 2 = (closedMetricBall w₁.2 w₂.2).indicator (fun _ ↦ (1 : ℝ)) w.2 := by rfl
@[simp] lemma atomBallVec_three (w₁ w₂ w : ℝ × ℝ) :
    atomBallVec w₁ w₂ w 3 =
      (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * Real.cos (w.1 - w.2) := by rfl
@[simp] lemma atomBallVec_four (w₁ w₂ w : ℝ × ℝ) :
    atomBallVec w₁ w₂ w 4 =
      (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * Real.cos w.1 := by rfl
@[simp] lemma atomBallVec_five (w₁ w₂ w : ℝ × ℝ) :
    atomBallVec w₁ w₂ w 5 =
      (prodMetricBall w₁ w₂).indicator (fun _ ↦ (1 : ℝ)) w * Real.cos w.2 := by rfl

private lemma indicator_one_mul_eq (s : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    (fun w ↦ s.indicator (fun _ ↦ (1 : ℝ)) w * g w) = s.indicator g := by
  ext w; by_cases hw : w ∈ s <;> simp [hw]

private lemma abs_setIntegral_prodMetricBall_cos_le_one (F : Measure (ℝ × ℝ))
    [IsProbabilityMeasure F] (w₁ w₂ : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ w, |g w| ≤ 1) : |∫ w in prodMetricBall w₁ w₂, g w ∂F| ≤ 1 := by
  have hA := measurableSet_prodMetricBall w₁ w₂
  have hint : Integrable ((prodMetricBall w₁ w₂).indicator g) F := by
    rw [← indicator_one_mul_eq]
    refine Integrable.of_bound ((measurable_one.indicator hA).mul hg_meas).aestronglyMeasurable 1
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hw : w ∈ prodMetricBall w₁ w₂ <;> simp [hw, hg_bd w]
  rw [← integral_indicator hA]
  refine abs_integral_le_integral_abs.trans ((integral_mono hint.abs (integrable_const (1 : ℝ))
    fun w ↦ by by_cases hw : w ∈ prodMetricBall w₁ w₂ <;> simp [hw, hg_bd w]).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))

/-- Every coordinate of `popBallVec F w₁ w₂` lies in `[-1, 1]` for any probability measure `F`. -/
theorem abs_popBallVec_le_one (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    (w₁ w₂ : ℝ × ℝ) (c : Fin 6) : |popBallVec F w₁ w₂ c| ≤ 1 := by
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _, hlt⟩
  · change |piBall F w₁ w₂| ≤ 1
    rw [abs_of_nonneg (piBall_nonneg F w₁ w₂)]; exact piBall_le_one F w₁ w₂
  · change |piBallX F w₁.1 w₂.1| ≤ 1
    rw [abs_of_nonneg (piBallX_nonneg F w₁.1 w₂.1)]; exact piBallX_le_one F w₁.1 w₂.1
  · change |piBallY F w₁.2 w₂.2| ≤ 1
    rw [abs_of_nonneg (piBallY_nonneg F w₁.2 w₂.2)]; exact piBallY_le_one F w₁.2 w₂.2
  · exact abs_setIntegral_prodMetricBall_cos_le_one F w₁ w₂ (by fun_prop)
      fun _ ↦ Real.abs_cos_le_one _
  · exact abs_setIntegral_prodMetricBall_cos_le_one F w₁ w₂ (by fun_prop)
      fun _ ↦ Real.abs_cos_le_one _
  · exact abs_setIntegral_prodMetricBall_cos_le_one F w₁ w₂ (by fun_prop)
      fun _ ↦ Real.abs_cos_le_one _
  · omega

/-- Every coordinate of `empBallVec x y i j` lies in `[-1, 1]`. -/
theorem abs_empBallVec_le_one {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) (c : Fin 6) :
    |empBallVec x y i j c| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have havg {f : Fin n → ℝ} (h0 : ∀ k, 0 ≤ f k) (h1 : ∀ k, f k ≤ 1) :
      |(n : ℝ)⁻¹ * ∑ k : Fin n, f k| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ h0 k))]
    have hs : ∑ k : Fin n, f k ≤ n := (Finset.sum_le_sum fun k _ ↦ h1 k).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')
  rcases c with ⟨_ | _ | _ | _ | _ | _ | _, hlt⟩
  · change |empDeltaXY x y i j| ≤ 1; rw [empDeltaXY_def]
    exact havg
      (fun k ↦ by rw [deltaXY_eq_indicator]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun k ↦ by rw [deltaXY_eq_indicator]; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
  · change |empDeltaX x i j| ≤ 1; rw [empDeltaX_def]
    exact havg (fun k ↦ by rw [deltaX_def]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun k ↦ by rw [deltaX_def]; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
  · change |empDeltaY y i j| ≤ 1; rw [empDeltaY_def]
    exact havg (fun k ↦ by rw [deltaY_def]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun k ↦ by rw [deltaY_def]; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
  · exact abs_empC1_le_one x y i j
  · exact abs_empC2_le_one x y i j
  · exact abs_empC3_le_one x y i j
  · omega

/-- Every coordinate of `atomBallVec w₁ w₂ w` lies in `[-1, 1]`. -/
theorem abs_atomBallVec_le_one (w₁ w₂ w : ℝ × ℝ) (c : Fin 6) : |atomBallVec w₁ w₂ w c| ≤ 1 := by
  refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c
  · simp only [atomBallVec_zero]; by_cases h : w ∈ prodMetricBall w₁ w₂ <;> simp [h]
  · simp only [atomBallVec_one]; by_cases h : w.1 ∈ closedMetricBall w₁.1 w₂.1 <;> simp [h]
  · simp only [atomBallVec_two]; by_cases h : w.2 ∈ closedMetricBall w₁.2 w₂.2 <;> simp [h]
  · simp only [atomBallVec_three, abs_mul]
    by_cases h : w ∈ prodMetricBall w₁ w₂ <;> simp [h, Real.abs_cos_le_one]
  · simp only [atomBallVec_four, abs_mul]
    by_cases h : w ∈ prodMetricBall w₁ w₂ <;> simp [h, Real.abs_cos_le_one]
  · simp only [atomBallVec_five, abs_mul]
    by_cases h : w ∈ prodMetricBall w₁ w₂ <;> simp [h, Real.abs_cos_le_one]

/-- Empirical average of `atomBallVec` over `k : Fin n` equals `empBallVec x y i j`. -/
theorem avg_atomBallVec_eq_empBallVec {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) (c : Fin 6) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, atomBallVec (x i, y i) (x j, y j) (x k, y k) c =
      empBallVec x y i j c := by
  refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c
  · simp only [atomBallVec_zero, empBallVec_zero, empDeltaXY_def]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (deltaXY_eq_indicator x y i j k).symm
  · rfl
  · rfl
  · simp only [atomBallVec_three, empBallVec_three, empC1_def]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [deltaXY_eq_indicator]
  · simp only [atomBallVec_four, empBallVec_four, empC2_def]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [deltaXY_eq_indicator]
  · simp only [atomBallVec_five, empBallVec_five, empC3_def]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [deltaXY_eq_indicator]

/-- Expectation of `atomBallVec w₁ w₂ w` in `w` under `F` equals `popBallVec F w₁ w₂`. -/
theorem integral_atomBallVec_eq_popBallVec (F : Measure (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) (c : Fin 6) :
    ∫ w, atomBallVec w₁ w₂ w c ∂F = popBallVec F w₁ w₂ c := by
  have hA := measurableSet_prodMetricBall w₁ w₂
  refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c
  · simp only [atomBallVec_zero, popBallVec_zero]; exact (piBall_eq_integral F w₁ w₂).symm
  · simp only [atomBallVec_one, popBallVec_one, piBallX_def]
    have hs := measurableSet_closedMetricBall w₁.1 w₂.1
    have hm : Measurable ((closedMetricBall w₁.1 w₂.1).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator hs
    have hmap := integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable (μ := F)
    rw [← Measure.fst, integral_indicator_one hs] at hmap
    exact hmap.symm
  · simp only [atomBallVec_two, popBallVec_two, piBallY_def]
    have hs := measurableSet_closedMetricBall w₁.2 w₂.2
    have hm : Measurable ((closedMetricBall w₁.2 w₂.2).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator hs
    have hmap := integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable (μ := F)
    rw [← Measure.snd, integral_indicator_one hs] at hmap
    exact hmap.symm
  · simp only [atomBallVec_three, popBallVec_three]
    rw [indicator_one_mul_eq, integral_indicator hA]
  · simp only [atomBallVec_four, popBallVec_four]
    rw [indicator_one_mul_eq, integral_indicator hA]
  · simp only [atomBallVec_five, popBallVec_five]
    rw [indicator_one_mul_eq, integral_indicator hA]

/-- Representation of `empBallCodiffSq` via `psiBallCodiff` and `empBallVec`
(`\eqref{eq:Phi_functional}`). -/
theorem empBallCodiffSq_eq_avg_psiBallCodiff {n : ℕ} (x y : Fin n → ℝ) :
    empBallCodiffSq x y =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, psiBallCodiff (empBallVec x y i j) := by
  rw [empBallCodiffSq_eq_denominator_expanded]; rfl

/-- Representation of `ballCodiffSq F` as the integral of `psiBallCodiff (popBallVec F p.1 p.2)`
whenever `0 < piBall F p.1 p.2` holds `F.prod F`-a.e. (`\eqref{eq:Phi_functional}`). -/
theorem ballCodiffSq_eq_integral_psiBallCodiff (F : Measure (ℝ × ℝ))
    (hae : ∀ᵐ p ∂(F.prod F), 0 < piBall F p.1 p.2) :
    ballCodiffSq F = ∫ p, psiBallCodiff (popBallVec F p.1 p.2) ∂(F.prod F) := by
  rw [ballCodiffSq_def]
  refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
  have hne : F.real (prodMetricBall p.1 p.2) ≠ 0 := by simpa [piBall_def] using hp.ne'
  dsimp only; rw [ballDiscrepancy_def, localCodiffWeight_def, ite_eq_right hne, psiBallCodiff_def]
  simp only [popBallVec_zero, popBallVec_one, popBallVec_two, popBallVec_three, popBallVec_four,
    popBallVec_five, piBall_def, piBallX_def, piBallY_def]; ring

/-- Distribution-intrinsic order-$3$ linearizing $V$-kernel
$g_F(w_0, w_1, w_2) = \psi(u(w_0, w_1)) + \langle \nabla \psi(u(w_0, w_1)),
\xi(w_0, w_1, w_2) - u(w_0, w_1) \rangle$ when $p_F(w_0, w_1) > 0$, and $0$ otherwise. -/
noncomputable def ballCodiffLinearKernel (F : Measure (ℝ × ℝ)) (w : Fin 3 → ℝ × ℝ) : ℝ :=
  if piBall F (w 0) (w 1) = 0 then 0
  else psiBallCodiff (popBallVec F (w 0) (w 1)) +
    ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (w 0) (w 1)) c *
      (atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c)

lemma ballCodiffLinearKernel_def (F : Measure (ℝ × ℝ)) (w : Fin 3 → ℝ × ℝ) :
    ballCodiffLinearKernel F w =
      if piBall F (w 0) (w 1) = 0 then 0
      else psiBallCodiff (popBallVec F (w 0) (w 1)) +
        ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (w 0) (w 1)) c *
          (atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c) := by rfl

/-- Symmetrized order-$3$ linearizing kernel $h_F = \overline{g_F}$ (`\eqref{eq:Hoeffding_app}`). -/
noncomputable def ballCodiffSymmKernel (F : Measure (ℝ × ℝ)) : (Fin 3 → ℝ × ℝ) → ℝ :=
  symmetrizeKernel (ballCodiffLinearKernel F)

lemma ballCodiffSymmKernel_def (F : Measure (ℝ × ℝ)) :
    ballCodiffSymmKernel F = symmetrizeKernel (ballCodiffLinearKernel F) := by rfl

/-- Asymptotic variance $\sigma_{\mathrm{BCodif}}^2(F) = 9\,\mathrm{Var}_F(h_{1, F})$ in
`\label{thm:asymptotic_normality}` (`\eqref{eq:asymptotic_normality}`). -/
noncomputable def ballCodiffAsymptoticVar (F : Measure (ℝ × ℝ)) : ℝ :=
  9 * Var[uStatProj1 F (ballCodiffSymmKernel F); F]

lemma ballCodiffAsymptoticVar_def (F : Measure (ℝ × ℝ)) :
    ballCodiffAsymptoticVar F = 9 * Var[uStatProj1 F (ballCodiffSymmKernel F); F] := by rfl

/-- Nonnegativity of `ballCodiffAsymptoticVar F`. -/
theorem ballCodiffAsymptoticVar_nonneg (F : Measure (ℝ × ℝ)) : 0 ≤ ballCodiffAsymptoticVar F := by
  rw [ballCodiffAsymptoticVar_def]; exact mul_nonneg (by norm_num) (variance_nonneg _ _)

/-- Joint Borel measurability of each coordinate of `popBallVec F`. -/
theorem measurable_popBallVec_apply (F : Measure (ℝ × ℝ)) [IsFiniteMeasure F] (c : Fin 6) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2 c := by
  have hm_set {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
      Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, g w ∂F := by
    have hproj : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) ↦ (q.1.1, (q.1.2, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hind := ((measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp hproj).mul
      (hg.comp measurable_snd)
    have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ∫ w in prodMetricBall p.1 p.2, g w ∂F) =
        fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ∫ w, (prodMetricBall p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) w * g w ∂F :=
      funext fun p ↦ by
        rw [← integral_indicator (measurableSet_prodMetricBall p.1 p.2), indicator_one_mul_eq]
    rw [heq]; exact hind.stronglyMeasurable.integral_prod_right'.measurable
  refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c
  · simp only [popBallVec_zero]; exact measurable_piBall F
  · simp only [popBallVec_one]
    exact (measurable_piBallX F).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · simp only [popBallVec_two]
    exact (measurable_piBallY F).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  · simp only [popBallVec_three]
    exact hm_set (Real.continuous_cos.comp (continuous_fst.sub continuous_snd)).measurable
  · simp only [popBallVec_four]
    exact hm_set (Real.continuous_cos.comp continuous_fst).measurable
  · simp only [popBallVec_five]
    exact hm_set (Real.continuous_cos.comp continuous_snd).measurable

/-- Joint Borel measurability of `popBallVec F`. -/
theorem measurable_popBallVec (F : Measure (ℝ × ℝ)) [IsFiniteMeasure F] :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2 :=
  measurable_pi_iff.mpr fun c ↦ measurable_popBallVec_apply F c

/-- Measurability of `a ↦ atomBallVec (f₀ a) (f₁ a) (f₂ a) c` for measurable `f₀, f₁, f₂`. -/
theorem measurable_atomBallVec_comp {α : Type*} [MeasurableSpace α]
    {f₀ f₁ f₂ : α → ℝ × ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (c : Fin 6) : Measurable fun a : α ↦ atomBallVec (f₀ a) (f₁ a) (f₂ a) c := by
  have hind_xy : Measurable fun a : α ↦
      (prodMetricBall (f₀ a) (f₁ a)).indicator (fun _ ↦ (1 : ℝ)) (f₂ a) :=
    (measurable_prodMetricBall_indicator (𝓧 := ℝ) (𝓨 := ℝ)).comp (hf₀.prodMk (hf₁.prodMk hf₂))
  have hcoord {proj : (ℝ × ℝ) → ℝ} (hproj : Continuous proj) :
      Measurable fun a : α ↦
        (closedMetricBall (proj (f₀ a)) (proj (f₁ a))).indicator
          (fun _ ↦ (1 : ℝ)) (proj (f₂ a)) := by
    let S : Set α := {a | dist (proj (f₂ a)) (proj (f₀ a)) ≤ dist (proj (f₁ a)) (proj (f₀ a))}
    have hS : MeasurableSet S := measurableSet_le
      (continuous_dist.measurable.comp
        ((hproj.measurable.comp hf₂).prodMk (hproj.measurable.comp hf₀)))
      (continuous_dist.measurable.comp
        ((hproj.measurable.comp hf₁).prodMk (hproj.measurable.comp hf₀)))
    have heq : (fun a : α ↦
          (closedMetricBall (proj (f₀ a)) (proj (f₁ a))).indicator
            (fun _ ↦ (1 : ℝ)) (proj (f₂ a))) = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext a; by_cases ha : a ∈ S
      · simp [ha, show proj (f₂ a) ∈ closedMetricBall (proj (f₀ a)) (proj (f₁ a)) by
          simpa [S, mem_closedMetricBall] using ha]
      · simp [ha, show proj (f₂ a) ∉ closedMetricBall (proj (f₀ a)) (proj (f₁ a)) by
          simpa [S, mem_closedMetricBall] using ha]
    rw [heq]; exact measurable_const.indicator hS
  refine fin_six_cases ?_ ?_ ?_ ?_ ?_ ?_ c
  · simp only [atomBallVec_zero]; exact hind_xy
  · simp only [atomBallVec_one]; exact hcoord continuous_fst
  · simp only [atomBallVec_two]; exact hcoord continuous_snd
  · simp only [atomBallVec_three]
    exact hind_xy.mul (Real.continuous_cos.measurable.comp
      ((measurable_fst.comp hf₂).sub (measurable_snd.comp hf₂)))
  · simp only [atomBallVec_four]
    exact hind_xy.mul (Real.continuous_cos.measurable.comp (measurable_fst.comp hf₂))
  · simp only [atomBallVec_five]
    exact hind_xy.mul (Real.continuous_cos.measurable.comp (measurable_snd.comp hf₂))

/-- Truncated order-$3$ linearizing kernel gated on `π₀ ≤ piBall F (w 0) (w 1)`. -/
noncomputable def truncBallLinearKernel (F : Measure (ℝ × ℝ)) (π₀ : ℝ)
    (w : Fin 3 → ℝ × ℝ) : ℝ :=
  if π₀ ≤ piBall F (w 0) (w 1) then
    psiBallCodiff (popBallVec F (w 0) (w 1)) +
      ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (w 0) (w 1)) c *
        (atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c)
  else 0

lemma truncBallLinearKernel_def (F : Measure (ℝ × ℝ)) (π₀ : ℝ) (w : Fin 3 → ℝ × ℝ) :
    truncBallLinearKernel F π₀ w =
      if π₀ ≤ piBall F (w 0) (w 1) then
        psiBallCodiff (popBallVec F (w 0) (w 1)) +
          ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (w 0) (w 1)) c *
            (atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c)
      else 0 := by rfl

/-- Measurability of `truncBallLinearKernel F π₀`. -/
theorem measurable_truncBallLinearKernel (F : Measure (ℝ × ℝ)) [IsFiniteMeasure F]
    (π₀ : ℝ) : Measurable (truncBallLinearKernel F π₀) := by
  let p01 : (Fin 3 → ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun w ↦ (w 0, w 1)
  have hp01 : Measurable p01 := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hu_c (c : Fin 6) :
      Measurable ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2 c) ∘ p01) :=
    (measurable_popBallVec_apply F c).comp hp01
  have hu : Measurable ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2) ∘ p01) :=
    measurable_pi_iff.mpr fun c ↦ by simpa only [Function.comp_def] using hu_c c
  let term (c : Fin 6) : (Fin 3 → ℝ × ℝ) → ℝ :=
    ((fun u ↦ gradPsiBallCodiff u c) ∘
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2) ∘ p01) *
      ((fun w : Fin 3 → ℝ × ℝ ↦ atomBallVec (w 0) (w 1) (w 2) c) -
        ((fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2 c) ∘ p01))
  have hterm (c : Fin 6) : Measurable (term c) :=
    ((measurable_gradPsiBallCodiff c).comp hu).mul
      ((measurable_atomBallVec_comp (measurable_pi_apply 0) (measurable_pi_apply 1)
        (measurable_pi_apply 2) c).sub (hu_c c))
  have hsum : Measurable fun w : Fin 3 → ℝ × ℝ ↦ ∑ c : Fin 6, term c w :=
    Finset.measurable_sum Finset.univ fun c _ ↦ hterm c
  let S : Set (Fin 3 → ℝ × ℝ) := {w | (fun _ ↦ π₀) w ≤ ((fun p ↦ piBall F p.1 p.2) ∘ p01) w}
  have hS : MeasurableSet S := measurableSet_le measurable_const ((measurable_piBall F).comp hp01)
  have hbody : Measurable
      ((psiBallCodiff ∘ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2) ∘ p01) +
        fun w : Fin 3 → ℝ × ℝ ↦ ∑ c : Fin 6, term c w) :=
    (measurable_psiBallCodiff.comp hu).add hsum
  have heq : truncBallLinearKernel F π₀ =
      S.indicator ((psiBallCodiff ∘ (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ popBallVec F p.1 p.2) ∘ p01) +
        fun w : Fin 3 → ℝ × ℝ ↦ ∑ c : Fin 6, term c w) := by
    ext w; rw [truncBallLinearKernel_def]
    by_cases hw : π₀ ≤ piBall F (w 0) (w 1)
    · have hwS : w ∈ S := hw
      rw [ite_eq_left hw, Set.indicator_of_mem hwS]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, term, p01]
    · have hwS : w ∉ S := hw
      rw [ite_eq_right hw, Set.indicator_of_notMem hwS]
  rw [heq]; exact hbody.indicator hS

/-- Uniform bound on `truncBallLinearKernel F π₀` when `0 < π₀`. -/
theorem abs_truncBallLinearKernel_le (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (w : Fin 3 → ℝ × ℝ) :
    |truncBallLinearKernel F π₀ w| ≤ 8 * π₀⁻¹ ^ 2 + 288 * π₀⁻¹ ^ 3 := by
  rw [truncBallLinearKernel_def]; split_ifs with hpi
  · have hu := abs_popBallVec_le_one F (w 0) (w 1)
    have hx := abs_atomBallVec_le_one (w 0) (w 1) (w 2)
    have hterm (c : Fin 6) : |gradPsiBallCodiff (popBallVec F (w 0) (w 1)) c *
        (atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c)| ≤ 48 * π₀⁻¹ ^ 3 := by
      rw [abs_mul]
      have hd : |atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hx c, hu c])
      exact (mul_le_mul (abs_gradPsiBallCodiff_le hπ₀ hpi hu c) hd (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hsum : |∑ c : Fin 6, gradPsiBallCodiff (popBallVec F (w 0) (w 1)) c *
        (atomBallVec (w 0) (w 1) (w 2) c - popBallVec F (w 0) (w 1) c)| ≤ 288 * π₀⁻¹ ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ ↦ hterm c).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    exact (abs_add_le _ _).trans (by linarith [abs_psiBallCodiff_le hπ₀ hpi hu])
  · simp only [abs_zero]; positivity

/-- Agreement of `truncBallLinearKernel F π₀` and `ballCodiffLinearKernel F` when `w 0, w 1` lie
in `F.support`. -/
theorem truncBallLinearKernel_eq_of_mem_support (F : Measure (ℝ × ℝ))
    [IsProbabilityMeasure F] {π₀ : ℝ} (hπ₀ : 0 < π₀)
    (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) {w : Fin 3 → ℝ × ℝ}
    (hw0 : w 0 ∈ F.support) (hw1 : w 1 ∈ F.support) :
    truncBallLinearKernel F π₀ w = ballCodiffLinearKernel F w := by
  have hge := support_piBall_ge_of_ae_prod F hae (w 0) hw0 (w 1) hw1
  rw [truncBallLinearKernel_def, ite_eq_left hge, ballCodiffLinearKernel_def,
    ite_eq_right (lt_of_lt_of_le hπ₀ hge).ne']

/-- Under `F^{\otimes m}`, almost every tuple lies coordinatewise in `F.support`. -/
theorem ae_forall_mem_support_pi {α : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (F : Measure α) [IsProbabilityMeasure F]
    (m : ℕ) : ∀ᵐ w ∂(Measure.pi fun _ : Fin m ↦ F), ∀ i : Fin m, w i ∈ F.support := by
  rw [ae_all_iff]; intro i; refine ae_iff.mpr ?_
  change (Measure.pi fun _ : Fin m ↦ F) ((fun w : Fin m → α ↦ w i) ⁻¹' (F.support)ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply i) Measure.isOpen_compl_support.measurableSet,
    (measurePreserving_eval (fun _ : Fin m ↦ F) i).map_eq]
  exact Measure.measure_compl_support

/-- Almost-everywhere agreement of `ballCodiffLinearKernel F` and `truncBallLinearKernel F π₀`
under `F^{\otimes 3}`. -/
theorem ae_eq_truncBallLinearKernel (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    ballCodiffLinearKernel F =ᵐ[Measure.pi fun _ : Fin 3 ↦ F] truncBallLinearKernel F π₀ := by
  filter_upwards [ae_forall_mem_support_pi F 3] with w hw
  exact (truncBallLinearKernel_eq_of_mem_support F hπ₀ hae (hw 0) (hw 1)).symm

/-- Canonical measurable equivalence `(Fin 3 → α) ≃ᵐ (α × α) × α`. -/
def finThreeProdMeasEquiv (α : Type*) [MeasurableSpace α] :
    (Fin 3 → α) ≃ᵐ (α × α) × α where
  toFun w := ((w 0, w 1), w 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv w := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_snd

@[simp] lemma finThreeProdMeasEquiv_apply {α : Type*} [MeasurableSpace α] (w : Fin 3 → α) :
    finThreeProdMeasEquiv α w = ((w 0, w 1), w 2) := by rfl

@[simp] lemma finThreeProdMeasEquiv_symm_apply {α : Type*} [MeasurableSpace α]
    (p : (α × α) × α) : (finThreeProdMeasEquiv α).symm p = ![p.1.1, p.1.2, p.2] := by rfl

/-- `finThreeProdMeasEquiv α` is measure-preserving between `F^{\otimes 3}` and `(F × F) × F`. -/
theorem measurePreserving_finThreeProdMeasEquiv {α : Type*} [MeasurableSpace α]
    (F : Measure α) [IsProbabilityMeasure F] :
    MeasurePreserving (finThreeProdMeasEquiv α) (Measure.pi fun _ : Fin 3 ↦ F)
      ((F.prod F).prod F) := by
  have hsymm : MeasurePreserving (finThreeProdMeasEquiv α).symm ((F.prod F).prod F)
      (Measure.pi fun _ : Fin 3 ↦ F) := by
    refine ⟨(finThreeProdMeasEquiv α).symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (finThreeProdMeasEquiv α).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (finThreeProdMeasEquiv α).symm ⁻¹' (Set.univ.pi s) = (s 0 ×ˢ s 1) ×ˢ s 2 := by
      ext ⟨⟨x₀, x₁⟩, x₂⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
        finThreeProdMeasEquiv_symm_apply]
      exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ i ↦ by fin_cases i <;> assumption⟩
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  exact hsymm.symm

/-- The order-$3$ linearizing $V$-functional equals `ballCodiffSq F` whenever `piBall F` is
bounded away from zero almost surely (`\label{app:proof_clt}` Step 2). -/
theorem vFunctional_ballCodiffLinearKernel_eq (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    vFunctional 3 (ballCodiffLinearKernel F) F = ballCodiffSq F := by
  let g_t := truncBallLinearKernel F π₀
  let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    if π₀ ≤ piBall F p.1 p.2 then psiBallCodiff (popBallVec F p.1 p.2) else 0
  let Ψ : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → ℝ := g_t ∘ (finThreeProdMeasEquiv (ℝ × ℝ)).symm
  have hΨ_int : Integrable Ψ ((F.prod F).prod F) :=
    Integrable.of_bound ((measurable_truncBallLinearKernel F π₀).comp
      (finThreeProdMeasEquiv (ℝ × ℝ)).symm.measurable).aestronglyMeasurable
      (8 * π₀⁻¹ ^ 2 + 288 * π₀⁻¹ ^ 3)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_truncBallLinearKernel_le F hπ₀ _)
  have hinner (p : (ℝ × ℝ) × (ℝ × ℝ)) : ∫ w₂, Ψ (p, w₂) ∂F = Φ p := by
    have hψ (w₂ : ℝ × ℝ) : Ψ (p, w₂) =
        if π₀ ≤ piBall F p.1 p.2 then
          psiBallCodiff (popBallVec F p.1 p.2) +
            ∑ c : Fin 6, gradPsiBallCodiff (popBallVec F p.1 p.2) c *
              (atomBallVec p.1 p.2 w₂ c - popBallVec F p.1 p.2 c)
        else 0 := by
      dsimp only [Ψ, g_t, Function.comp_apply]
      rw [finThreeProdMeasEquiv_symm_apply, truncBallLinearKernel_def]
      have h0 : (![p.1, p.2, w₂] : Fin 3 → ℝ × ℝ) 0 = p.1 := rfl
      have h1 : (![p.1, p.2, w₂] : Fin 3 → ℝ × ℝ) 1 = p.2 := rfl
      have h2 : (![p.1, p.2, w₂] : Fin 3 → ℝ × ℝ) 2 = w₂ := rfl
      rw [h0, h1, h2]
    simp_rw [hψ]; dsimp only [Φ]
    split_ifs with hpi
    · have hatom (c : Fin 6) : Integrable (fun w₂ : ℝ × ℝ ↦ atomBallVec p.1 p.2 w₂ c) F :=
        Integrable.of_bound
          (measurable_atomBallVec_comp measurable_const measurable_const measurable_id
            c).aestronglyMeasurable 1
          (ae_of_all _ fun w₂ ↦ by rw [Real.norm_eq_abs]; exact abs_atomBallVec_le_one p.1 p.2 w₂ c)
      have hterm_int (c : Fin 6) : Integrable (fun w₂ : ℝ × ℝ ↦
          gradPsiBallCodiff (popBallVec F p.1 p.2) c *
            (atomBallVec p.1 p.2 w₂ c - popBallVec F p.1 p.2 c)) F :=
        ((hatom c).sub (integrable_const _)).const_mul _
      rw [integral_add (integrable_const _)
          (integrable_finsetSum Finset.univ fun c _ ↦ hterm_int c),
        integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun c _ ↦ hterm_int c,
        Finset.sum_eq_zero fun c _ ↦ by
          rw [integral_const_mul, integral_sub (hatom c) (integrable_const _), integral_const,
            probReal_univ, one_smul, integral_atomBallVec_eq_popBallVec, sub_self, mul_zero],
        add_zero]
    · simp
  have hv_eq : vFunctional 3 (ballCodiffLinearKernel F) F = ∫ p, Φ p ∂(F.prod F) := by
    rw [vFunctional_def, integral_congr_ae (ae_eq_truncBallLinearKernel F hπ₀ hae)]
    have hcomp : ∫ w, g_t w ∂(Measure.pi fun _ : Fin 3 ↦ F) =
        ∫ w, Ψ (finThreeProdMeasEquiv (ℝ × ℝ) w) ∂(Measure.pi fun _ : Fin 3 ↦ F) :=
      integral_congr_ae (ae_of_all _ fun w ↦ by
        dsimp only [Ψ, Function.comp_apply]; rw [(finThreeProdMeasEquiv (ℝ × ℝ)).symm_apply_apply])
    rw [hcomp, (measurePreserving_finThreeProdMeasEquiv F).integral_comp' (g := Ψ),
      integral_prod _ hΨ_int]
    simp_rw [hinner]
  rw [hv_eq, ballCodiffSq_eq_integral_psiBallCodiff F (hae.mono fun p hp ↦ lt_of_lt_of_le hπ₀ hp)]
  exact integral_congr_ae (hae.mono fun p hp ↦ ite_eq_left hp)

private lemma ballCodiffSymmKernel_ae_eq_trunc (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    ballCodiffSymmKernel F =ᵐ[Measure.pi fun _ : Fin 3 ↦ F]
      symmetrizeKernel (truncBallLinearKernel F π₀) := by
  filter_upwards [ae_forall_mem_support_pi F 3] with w hw
  rw [ballCodiffSymmKernel_def, symmetrizeKernel_def, symmetrizeKernel_def]; congr 1
  exact Finset.sum_congr rfl fun σ _ ↦
    (truncBallLinearKernel_eq_of_mem_support F hπ₀ hae (hw (σ 0)) (hw (σ 1))).symm

/-- The mean of the symmetrized linearizing kernel `ballCodiffSymmKernel F` under `F^{\otimes 3}`
equals `ballCodiffSq F`. -/
theorem uStatMean_ballCodiffSymmKernel_eq (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    uStatMean F (ballCodiffSymmKernel F) = ballCodiffSq F := by
  have hg_int : Integrable (truncBallLinearKernel F π₀) (Measure.pi fun _ : Fin 3 ↦ F) :=
    Integrable.of_bound (measurable_truncBallLinearKernel F π₀).aestronglyMeasurable
      (8 * π₀⁻¹ ^ 2 + 288 * π₀⁻¹ ^ 3)
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact abs_truncBallLinearKernel_le F hπ₀ w)
  rw [uStatMean_def, integral_congr_ae (ballCodiffSymmKernel_ae_eq_trunc F hπ₀ hae),
    ← vFunctional_def, vFunctional_symmetrizeKernel hg_int, vFunctional_def,
    ← integral_congr_ae (ae_eq_truncBallLinearKernel F hπ₀ hae), ← vFunctional_def]
  exact vFunctional_ballCodiffLinearKernel_eq F hπ₀ hae

/-- Agreement of the first Hoeffding projections of `ballCodiffSymmKernel F` and
`symmetrizeKernel (truncBallLinearKernel F π₀)` on `F.support`. -/
theorem uStatProj1_ballCodiffSymmKernel_eq_trunc (F : Measure (ℝ × ℝ))
    [IsProbabilityMeasure F] {π₀ : ℝ} (hπ₀ : 0 < π₀)
    (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) {x : ℝ × ℝ} (hx : x ∈ F.support) :
    uStatProj1 F (ballCodiffSymmKernel F) x =
      uStatProj1 F (symmetrizeKernel (truncBallLinearKernel F π₀)) x := by
  have hae_upd : (fun y : Fin 3 → ℝ × ℝ ↦ ballCodiffSymmKernel F (Function.update y 0 x))
      =ᵐ[Measure.pi fun _ : Fin 3 ↦ F]
      fun y : Fin 3 → ℝ × ℝ ↦
        symmetrizeKernel (truncBallLinearKernel F π₀) (Function.update y 0 x) := by
    filter_upwards [ae_forall_mem_support_pi F 3] with y hy
    have hsupp (i : Fin 3) : Function.update y 0 x i ∈ F.support := by
      by_cases hi : i = 0 <;> simp [hi, hx, hy i]
    rw [ballCodiffSymmKernel_def, symmetrizeKernel_def, symmetrizeKernel_def]; congr 1
    exact Finset.sum_congr rfl fun σ _ ↦
      (truncBallLinearKernel_eq_of_mem_support F hπ₀ hae (hsupp (σ 0)) (hsupp (σ 1))).symm
  rw [uStatProj1_def, uStatProj1_def, integral_congr_ae hae_upd, uStatMean_def, uStatMean_def,
    integral_congr_ae (ballCodiffSymmKernel_ae_eq_trunc F hπ₀ hae)]

/-- Representation of `ballCodiffAsymptoticVar F` via the truncated bounded kernel. -/
theorem ballCodiffAsymptoticVar_eq_trunc (F : Measure (ℝ × ℝ)) [IsProbabilityMeasure F]
    {π₀ : ℝ} (hπ₀ : 0 < π₀) (hae : ∀ᵐ p ∂(F.prod F), π₀ ≤ piBall F p.1 p.2) :
    ballCodiffAsymptoticVar F =
      9 * Var[uStatProj1 F (symmetrizeKernel (truncBallLinearKernel F π₀)); F] := by
  rw [ballCodiffAsymptoticVar_def]; congr 1
  exact variance_congr ((ae_iff.mpr Measure.measure_compl_support).mono fun _ hx ↦
    uStatProj1_ballCodiffSymmKernel_eq_trunc F hπ₀ hae hx)

end LinearizingKernel

end Papers.arxiv_2607_20821
