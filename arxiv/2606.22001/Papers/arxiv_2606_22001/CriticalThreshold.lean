module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2606_22001.GeometricExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unimodality and Critical Threshold Theorem in the Geometric Reproductive Regime

This module formalizes the second part of Section 4.3 of Buescu, Elaydi, and Oliveira
(`arXiv:2606.22001v1`): uniqueness and strict global/local maximality of any critical point of
$H(x)$ on $[1, \infty)$ (Theorem 4.10), initial growth $H'(1) > 0$ (Lemma 4.11), the asymptotic
entropy limit $H(x) \to H_\infty$ and its identity with `infGeomEntropyFormula` (Lemma 4.12), the
asymptotic sign criterion $F_\infty \lessgtr 0 \iff q^A \lessgtr 1 - q$ (Lemma 4.13), the critical
threshold theorem separating strict monotone growth ($q < q_c(A)$) from unique interior entropy
maximization ($q > q_c(A)$) across the unique root $q_c(A) \in (0, 1)$ of $q^A + q - 1 = 0$
(Theorem 4.14), closed-form intended-domain evaluations $q_c(1) = 1/2$ and
$q_c(2) = (\sqrt{5} - 1)/2$, and the resulting discrete monotonicity and adjacent-integer
optimization theorems for `intervalEvolEntropy`.

## Main declarations

* `Papers.arxiv_2606_22001.geomEntropyExt_critical_unique`,
  `Papers.arxiv_2606_22001.geomEntropyExt_lt_of_deriv_eq_zero`,
  `Papers.arxiv_2606_22001.isStrictLocalMax_of_deriv_geomEntropyExt_eq_zero`,
  `Papers.arxiv_2606_22001.gt_one_of_deriv_geomEntropyExt_eq_zero`,
  `Papers.arxiv_2606_22001.isLocalMax_of_deriv_geomEntropyExt_eq_zero`: uniqueness, strict
  interiority ($x^\ast > 1$), and strict global/local optimality of any critical point on
  $[1, \infty)$.
* `Papers.arxiv_2606_22001.deriv_geomEntropyExt_one_pos`: initial growth $H'(1) > 0$.
* `Papers.arxiv_2606_22001.geomEntropyLimit`,
  `Papers.arxiv_2606_22001.geomEntropyLimit_eq_infGeomEntropyFormula`,
  `Papers.arxiv_2606_22001.tendsto_geomEntropyExt_atTop`,
  `Papers.arxiv_2606_22001.geomAuxFLimit`,
  `Papers.arxiv_2606_22001.geomAuxFLimit_lt_zero_iff`,
  `Papers.arxiv_2606_22001.geomAuxFLimit_gt_zero_iff`: asymptotic limits $H_\infty$ and
  $F_\infty$ and sign criterion.
* `Papers.arxiv_2606_22001.critPolyFun`, `Papers.arxiv_2606_22001.existsUnique_critThreshold`,
  `Papers.arxiv_2606_22001.critThreshold`, `Papers.arxiv_2606_22001.critThreshold_one`,
  `Papers.arxiv_2606_22001.critThreshold_two`,
  `Papers.arxiv_2606_22001.strictMonoOn_geomEntropyExt_of_le_critThreshold`,
  `Papers.arxiv_2606_22001.strictMonoOn_geomEntropyExt_of_lt_critThreshold`,
  `Papers.arxiv_2606_22001.existsUnique_critical_of_critThreshold_lt`: critical threshold
  $q_c(A)$ and the regime transition theorem.
* `Papers.arxiv_2606_22001.strictMonoOn_intervalEvolEntropy_of_geom_le_critThreshold`,
  `Papers.arxiv_2606_22001.exists_mem_adjacent_isMaxOn_intervalEvolEntropy_of_geom`: discrete
  Leslie consequences for `intervalEvolEntropy`.

## Source correspondence

* Section 4.3 (Theorem 4.10 `\label{Unimodal}`,
  Lemma 4.11 `\label{eq:typeII_initial_growth}`,
  Lemma 4.12 `\label{lem:typeII_Hinfty}`,
  Lemma 4.13 `\label{eq:typeII_negative_condition}`,
  Theorem 4.14 `\label{thm_boundary}`): `hasDerivAt_geomAuxG` through
  `exists_mem_adjacent_isMaxOn_intervalEvolEntropy_of_geom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22001

open Filter Topology

noncomputable section

/-! ### Uniqueness and optimality of the Type II critical point -/

/-- Differential equation $G'(x) = \Phi'(x) - \frac{T'(x)}{T(x)} G(x)$ for $A > 0$, $0 < q < 1$,
and $x \ge 1$. -/
theorem hasDerivAt_geomAuxG {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    HasDerivAt (geomAuxG A q)
      (deriv (geomAuxPhi q) x -
        (deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) * geomAuxG A q x) x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hPhi : HasDerivAt (geomAuxPhi q) (deriv (geomAuxPhi q) x) x := by
    rw [deriv_geomAuxPhi hq0 hq1 hx0]; exact hasDerivAt_geomAuxPhi hq0 hq1 hx0
  have hfn : geomAuxG A q = geomAuxPhi q - geomAuxF A q := funext (geomAuxG_def A q)
  rw [hfn, Pi.sub_apply]
  exact hPhi.sub (hasDerivAt_geomAuxF hA hq0 hq1 hx)

/-- Value of `deriv (geomAuxG A q) x` for $A > 0$, $0 < q < 1$, and $x \ge 1$. -/
theorem deriv_geomAuxG {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    deriv (geomAuxG A q) x =
      deriv (geomAuxPhi q) x -
        (deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x) * geomAuxG A q x :=
  (hasDerivAt_geomAuxG hA hq0 hq1 hx).deriv

/-- Critical points of $H(x)$ on $[1, \infty)$ coincide with zeros of $G(x)$. -/
theorem deriv_geomEntropyExt_eq_zero_iff {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    deriv (geomEntropyExt A q) x = 0 ↔ geomAuxG A q x = 0 := by
  rw [deriv_geomEntropyExt hA hq0 hq1 hx, mul_eq_zero]
  have hratio : deriv (geomGenTimeExt A q) x / geomGenTimeExt A q x ≠ 0 :=
    (div_pos (deriv_geomGenTimeExt_pos A hq0 hq1 (lt_of_lt_of_le zero_lt_one hx))
      (geomGenTimeExt_pos hA hq0 hq1 hx)).ne'
  exact or_iff_right hratio

/-- At any zero $x^\ast \ge 1$ of $G$, $G'(x^\ast) = \Phi'(x^\ast) < 0$. -/
theorem deriv_geomAuxG_neg_of_eq_zero {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) (hG : geomAuxG A q x = 0) :
    deriv (geomAuxG A q) x < 0 := by
  rw [deriv_geomAuxG hA hq0 hq1 hx, hG, mul_zero, sub_zero]
  exact deriv_geomAuxPhi_neg hq0 hq1 (lt_of_lt_of_le zero_lt_one hx)

/-- The weighted product $T(x) G(x)$ satisfies $(T \cdot G)'(x) = T(x) \Phi'(x)$. -/
theorem hasDerivAt_geomGenTimeExt_mul_geomAuxG {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hx : 1 ≤ x) :
    HasDerivAt (fun t ↦ geomGenTimeExt A q t * geomAuxG A q t)
      (geomGenTimeExt A q x * deriv (geomAuxPhi q) x) x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hT : HasDerivAt (geomGenTimeExt A q) (deriv (geomGenTimeExt A q) x) x := by
    rw [deriv_geomGenTimeExt A hq0 hq1 hx0]; exact hasDerivAt_geomGenTimeExt A hq0 hq1 hx0
  have hT_ne : geomGenTimeExt A q x ≠ 0 := (geomGenTimeExt_pos hA hq0 hq1 hx).ne'
  convert hT.mul (hasDerivAt_geomAuxG hA hq0 hq1 hx) using 1
  field_simp [hT_ne]; ring

/-- The product $x \mapsto T(x) G(x)$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_geomGenTimeExt_mul_geomAuxG {A q : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (fun t ↦ geomGenTimeExt A q t * geomAuxG A q t) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (fun x hx ↦
    (hasDerivAt_geomGenTimeExt_mul_geomAuxG hA hq0 hq1 hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [(hasDerivAt_geomGenTimeExt_mul_geomAuxG hA hq0 hq1 hx.le).deriv]
  exact mul_neg_of_pos_of_neg (geomGenTimeExt_pos hA hq0 hq1 hx.le)
    (deriv_geomAuxPhi_neg hq0 hq1 (lt_of_lt_of_le zero_lt_one hx.le))

/-- To the left of any zero $x^\ast \ge 1$ of $G$, $G(x) > 0$ for all $x \in [1, x^\ast)$. -/
theorem geomAuxG_pos_of_lt_zero {A q x x_star : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hx1 : 1 ≤ x) (hxx : x < x_star) (hG : geomAuxG A q x_star = 0) :
    0 < geomAuxG A q x := by
  have hlt : geomGenTimeExt A q x_star * geomAuxG A q x_star <
      geomGenTimeExt A q x * geomAuxG A q x :=
    strictAntiOn_geomGenTimeExt_mul_geomAuxG hA hq0 hq1 hx1 (hx1.trans hxx.le) hxx
  rw [hG, mul_zero] at hlt
  exact pos_of_mul_pos_right hlt (geomGenTimeExt_pos hA hq0 hq1 hx1).le

/-- To the right of any zero $x^\ast \ge 1$ of $G$, $G(x) < 0$ for all $x > x^\ast$. -/
theorem geomAuxG_neg_of_zero_lt {A q x x_star : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs1 : 1 ≤ x_star) (hxx : x_star < x) (hG : geomAuxG A q x_star = 0) :
    geomAuxG A q x < 0 := by
  have hx1 : 1 ≤ x := hxs1.trans hxx.le
  have hlt : geomGenTimeExt A q x * geomAuxG A q x <
      geomGenTimeExt A q x_star * geomAuxG A q x_star :=
    strictAntiOn_geomGenTimeExt_mul_geomAuxG hA hq0 hq1 hxs1 hx1 hxx
  rw [hG, mul_zero] at hlt
  exact neg_of_mul_neg_right hlt (geomGenTimeExt_pos hA hq0 hq1 hx1).le

/-- To the left of a critical point $x^\ast \ge 1$, $H'(x) > 0$ for all $x \in [1, x^\ast)$. -/
theorem deriv_geomEntropyExt_pos_of_lt_crit {A q x x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hx1 : 1 ≤ x) (hxx : x < x_star) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    0 < deriv (geomEntropyExt A q) x := by
  have hG := (deriv_geomEntropyExt_eq_zero_iff hA hq0 hq1 (hx1.trans hxx.le)).mp hcrit
  rw [deriv_geomEntropyExt hA hq0 hq1 hx1]
  exact mul_pos (div_pos (deriv_geomGenTimeExt_pos A hq0 hq1 (lt_of_lt_of_le zero_lt_one hx1))
    (geomGenTimeExt_pos hA hq0 hq1 hx1)) (geomAuxG_pos_of_lt_zero hA hq0 hq1 hx1 hxx hG)

/-- To the right of a critical point $x^\ast \ge 1$, $H'(x) < 0$ for all $x > x^\ast$. -/
theorem deriv_geomEntropyExt_neg_of_crit_lt {A q x x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs1 : 1 ≤ x_star) (hxx : x_star < x) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    deriv (geomEntropyExt A q) x < 0 := by
  have hx1 : 1 ≤ x := hxs1.trans hxx.le
  have hG := (deriv_geomEntropyExt_eq_zero_iff hA hq0 hq1 hxs1).mp hcrit
  rw [deriv_geomEntropyExt hA hq0 hq1 hx1]
  exact mul_neg_of_pos_of_neg
    (div_pos (deriv_geomGenTimeExt_pos A hq0 hq1 (lt_of_lt_of_le zero_lt_one hx1))
      (geomGenTimeExt_pos hA hq0 hq1 hx1))
    (geomAuxG_neg_of_zero_lt hA hq0 hq1 hxs1 hxx hG)

/-- The continuous evolutionary entropy $H(x)$ possesses at most one critical point on
$[1, \infty)$ for $A > 0$ and $0 < q < 1$. -/
theorem geomEntropyExt_critical_unique {A q x₁ x₂ : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hx₁ : x₁ ∈ Set.Ici (1 : ℝ)) (hx₂ : x₂ ∈ Set.Ici (1 : ℝ))
    (hcrit₁ : deriv (geomEntropyExt A q) x₁ = 0) (hcrit₂ : deriv (geomEntropyExt A q) x₂ = 0) :
    x₁ = x₂ := by
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · linarith [deriv_geomEntropyExt_pos_of_lt_crit hA hq0 hq1 hx₁ hlt hcrit₂]
  · rfl
  · linarith [deriv_geomEntropyExt_pos_of_lt_crit hA hq0 hq1 hx₂ hgt hcrit₁]

/-- If $x^\ast$ is a critical point of $H$, then $H$ is strictly increasing on $[1, x^\ast]$. -/
theorem strictMonoOn_geomEntropyExt_Icc_of_deriv_eq_zero {A q x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    StrictMonoOn (geomEntropyExt A q) (Set.Icc 1 x_star) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 x_star)
    (fun x hx ↦ (hasDerivAt_geomEntropyExt hA hq0 hq1 hx.1).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  exact deriv_geomEntropyExt_pos_of_lt_crit hA hq0 hq1 hx.1.le hx.2 hcrit

/-- If $x^\ast \ge 1$ is a critical point of $H$, then $H$ is strictly decreasing on
$[x^\ast, \infty)$. -/
theorem strictAntiOn_geomEntropyExt_Ici_of_deriv_eq_zero {A q x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs : x_star ∈ Set.Ici (1 : ℝ)) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    StrictAntiOn (geomEntropyExt A q) (Set.Ici x_star) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici x_star)
    (fun x hx ↦ (hasDerivAt_geomEntropyExt hA hq0 hq1
      ((Set.mem_Ici.mp hxs).trans hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact deriv_geomEntropyExt_neg_of_crit_lt hA hq0 hq1 hxs hx hcrit

/-- Any critical point $x^\ast \ge 1$ of $H$ is the unique strict global maximum of $H$ on
$[1, \infty)$. -/
theorem geomEntropyExt_lt_of_deriv_eq_zero {A q x x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs : x_star ∈ Set.Ici (1 : ℝ)) (hcrit : deriv (geomEntropyExt A q) x_star = 0)
    (hx : x ∈ Set.Ici (1 : ℝ)) (hne : x ≠ x_star) :
    geomEntropyExt A q x < geomEntropyExt A q x_star := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact strictMonoOn_geomEntropyExt_Icc_of_deriv_eq_zero hA hq0 hq1 hcrit
      ⟨hx, hlt.le⟩ ⟨hxs, le_rfl⟩ hlt
  · exact strictAntiOn_geomEntropyExt_Ici_of_deriv_eq_zero hA hq0 hq1 hxs hcrit le_rfl hgt.le hgt

/-- Any critical point $x^\ast \ge 1$ of $H$ is both a local maximum and the unique strict global
maximum on $[1, \infty)$. -/
theorem isStrictLocalMax_of_deriv_geomEntropyExt_eq_zero {A q x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs : x_star ∈ Set.Ici (1 : ℝ)) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    IsLocalMaxOn (geomEntropyExt A q) (Set.Ici 1) x_star ∧
      ∀ x ∈ Set.Ici (1 : ℝ), x ≠ x_star → geomEntropyExt A q x < geomEntropyExt A q x_star := by
  refine ⟨?_, fun x hx hne ↦ geomEntropyExt_lt_of_deriv_eq_zero hA hq0 hq1 hxs hcrit hx hne⟩
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
  refine Eventually.of_forall fun x hx ↦ ?_
  by_cases hne : x = x_star
  · rw [hne]
  · exact (geomEntropyExt_lt_of_deriv_eq_zero hA hq0 hq1 hxs hcrit hx hne).le

/-! ### Initial growth, asymptotic limits, and the critical threshold -/

@[simp, grind =] theorem geomEntropyExt_one (A : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    geomEntropyExt A q 1 = 0 := by
  rw [geomEntropyExt_def, geomMeanExt_one hq0 hq1, geomZExt_one hq0 hq1, Real.log_one,
    mul_zero, add_zero, zero_div]

@[simp, grind =]
theorem geomAuxF_one {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    geomAuxF A q 1 = -geomBeta q := by
  rw [geomAuxF_def, geomZExt_one hq0 hq1, Real.log_one, zero_sub,
    geomGenTimeExt_one A hq0 hq1, neg_div, mul_div_cancel_right₀ _ hA.ne']

/-- Value $\Phi(1) = \frac{\beta(1 - q)}{\beta - 1 + q}$ for $q > 0$. -/
theorem geomAuxPhi_one {q : ℝ} (hq0 : 0 < q) :
    geomAuxPhi q 1 = geomBeta q * (1 - q) / (geomBeta q - 1 + q) := by
  rw [geomAuxPhi_def, mul_one, mul_one, exp_neg_geomBeta hq0]

/-- Strict positivity $G(1) > 0$ for $A > 0$ and $0 < q < 1$. -/
theorem geomAuxG_one_pos {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < geomAuxG A q 1 := by
  rw [geomAuxG_def, geomAuxF_one hA hq0 hq1, sub_neg_eq_add]
  exact add_pos (geomAuxPhi_pos hq0 hq1 zero_lt_one) (geomBeta_pos hq0 hq1)

/-- Initial growth of evolutionary entropy: for $A > 0$ and $0 < q < 1$, $H'(1) > 0$. -/
theorem deriv_geomEntropyExt_one_pos {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < deriv (geomEntropyExt A q) 1 := by
  rw [deriv_geomEntropyExt hA hq0 hq1 le_rfl]
  exact mul_pos (div_pos (deriv_geomGenTimeExt_pos A hq0 hq1 zero_lt_one)
    (geomGenTimeExt_pos hA hq0 hq1 le_rfl)) (geomAuxG_one_pos hA hq0 hq1)

/-- Any critical point $x^\ast \ge 1$ of $H$ satisfies $1 < x^\ast$ strictly, since $H'(1) > 0$. -/
theorem gt_one_of_deriv_geomEntropyExt_eq_zero {A q x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs : x_star ∈ Set.Ici (1 : ℝ)) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    1 < x_star := by
  refine lt_of_le_of_ne hxs ?_
  rintro rfl
  linarith [deriv_geomEntropyExt_one_pos hA hq0 hq1]

/-- Any critical point $x^\ast \ge 1$ of $H$ is an unrestricted strict local maximum in
$\mathbb{R}$ (since $x^\ast > 1$). -/
theorem isLocalMax_of_deriv_geomEntropyExt_eq_zero {A q x_star : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hxs : x_star ∈ Set.Ici (1 : ℝ)) (hcrit : deriv (geomEntropyExt A q) x_star = 0) :
    IsLocalMax (geomEntropyExt A q) x_star ∧
      ∀ x ∈ Set.Ici (1 : ℝ), x ≠ x_star → geomEntropyExt A q x < geomEntropyExt A q x_star := by
  have hgt : 1 < x_star := gt_one_of_deriv_geomEntropyExt_eq_zero hA hq0 hq1 hxs hcrit
  have hmem : Set.Ici (1 : ℝ) ∈ 𝓝 x_star := Ioi_mem_nhds hgt |> Filter.mem_of_superset <|
    Set.Ioi_subset_Ici_self
  have hloc := (isStrictLocalMax_of_deriv_geomEntropyExt_eq_zero hA hq0 hq1 hxs hcrit).1
  exact ⟨hloc.isLocalMax hmem,
    fun x hx hne ↦ geomEntropyExt_lt_of_deriv_eq_zero hA hq0 hq1 hxs hcrit hx hne⟩

/-- Asymptotic limit $H_\infty = -\frac{q \log q + (1 - q) \log (1 - q)}{A(1 - q) + q}$ of the
continuous geometric evolutionary entropy as $x \to \infty$. -/
def geomEntropyLimit (A q : ℝ) : ℝ :=
  -(q * Real.log q + (1 - q) * Real.log (1 - q)) / (A * (1 - q) + q)

theorem geomEntropyLimit_def (A q : ℝ) :
    geomEntropyLimit A q =
      -(q * Real.log q + (1 - q) * Real.log (1 - q)) / (A * (1 - q) + q) := by rfl

/-- Exact agreement between `geomEntropyLimit A q` and `infGeomEntropyFormula A q`. -/
@[simp, grind =]
theorem geomEntropyLimit_eq_infGeomEntropyFormula (A q : ℝ) :
    geomEntropyLimit A q = infGeomEntropyFormula A q := by
  rw [geomEntropyLimit_def, infGeomEntropyFormula_def]; ring

private lemma tendsto_exp_neg_geomBeta_mul_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun x ↦ Real.exp (-geomBeta q * x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (geomBeta_pos hq0 hq1)) tendsto_id)

private lemma tendsto_mul_exp_neg_geomBeta_mul_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun x ↦ x * Real.exp (-geomBeta q * x)) atTop (𝓝 0) := by
  have hb : 0 < geomBeta q := geomBeta_pos hq0 hq1
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h3 := (h1.comp (Tendsto.const_mul_atTop hb tendsto_id)).const_mul (geomBeta q)⁻¹
  rw [mul_zero] at h3
  refine h3.congr fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [← neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- As $x \to \infty$, $Z(x) \to \frac{1}{1 - q}$. -/
theorem tendsto_geomZExt_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomZExt q) atTop (𝓝 (1 / (1 - q))) := by
  have h : Tendsto (fun x ↦ (1 - Real.exp (-geomBeta q * x)) / (1 - q))
      atTop (𝓝 ((1 - 0) / (1 - q))) :=
    (tendsto_const_nhds.sub (tendsto_exp_neg_geomBeta_mul_atTop hq0 hq1)).div_const (1 - q)
  rw [sub_zero] at h; exact h.congr fun x ↦ (geomZExt_def q x).symm

/-- As $x \to \infty$, $m(x) \to \frac{q}{1 - q}$. -/
theorem tendsto_geomMeanExt_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomMeanExt q) atTop (𝓝 (q / (1 - q))) := by
  have hden : Tendsto (fun x ↦ 1 - Real.exp (-geomBeta q * x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_exp_neg_geomBeta_mul_atTop hq0 hq1)
  rw [sub_zero] at hden
  have hquot : Tendsto
      (fun x ↦ x * Real.exp (-geomBeta q * x) / (1 - Real.exp (-geomBeta q * x)))
      atTop (𝓝 (0 / 1)) :=
    (tendsto_mul_exp_neg_geomBeta_mul_atTop hq0 hq1).div hden one_ne_zero
  have hsub : Tendsto
      (fun x ↦ q / (1 - q) - x * Real.exp (-geomBeta q * x) / (1 - Real.exp (-geomBeta q * x)))
      atTop (𝓝 (q / (1 - q))) := by
    simpa using tendsto_const_nhds.sub hquot
  exact hsub.congr fun x ↦ (geomMeanExt_def q x).symm

/-- As $x \to \infty$, $T(x) \to A + \frac{q}{1 - q}$. -/
theorem tendsto_geomGenTimeExt_atTop (A : ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomGenTimeExt A q) atTop (𝓝 (A + q / (1 - q))) :=
  (tendsto_const_nhds.add (tendsto_geomMeanExt_atTop hq0 hq1)).congr
    fun x ↦ (geomGenTimeExt_def A q x).symm

/-- As $x \to \infty$, $\Phi(x) \to 0$. -/
theorem tendsto_geomAuxPhi_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomAuxPhi q) atTop (𝓝 0) := by
  have hnum : Tendsto (fun x ↦ geomBeta q * (1 - Real.exp (-geomBeta q * x)))
      atTop (𝓝 (geomBeta q * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_exp_neg_geomBeta_mul_atTop hq0 hq1))
  have hden : Tendsto (fun x ↦ geomBeta q * x - 1 + Real.exp (-geomBeta q * x)) atTop atTop :=
    ((Tendsto.const_mul_atTop (geomBeta_pos hq0 hq1) tendsto_id).atTop_add
      tendsto_const_nhds).atTop_add (tendsto_exp_neg_geomBeta_mul_atTop hq0 hq1)
  exact (hnum.div_atTop hden).congr fun x ↦ (geomAuxPhi_def q x).symm

/-- Asymptotic convergence of continuous geometric evolutionary entropy: for $A > 0$ and
$0 < q < 1$, $H(x) \to H_\infty$ as $x \to \infty$. -/
theorem tendsto_geomEntropyExt_atTop {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomEntropyExt A q) atTop (𝓝 (geomEntropyLimit A q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlogZ : Tendsto (fun x ↦ Real.log (geomZExt q x)) atTop (𝓝 (Real.log (1 / (1 - q)))) :=
    (Real.continuousAt_log (one_div_pos.mpr h1q).ne').tendsto.comp
      (tendsto_geomZExt_atTop hq0 hq1)
  have hnum : Tendsto (fun x ↦ geomBeta q * geomMeanExt q x + Real.log (geomZExt q x))
      atTop (𝓝 (geomBeta q * (q / (1 - q)) + Real.log (1 / (1 - q)))) :=
    (tendsto_const_nhds.mul (tendsto_geomMeanExt_atTop hq0 hq1)).add hlogZ
  have hT_pos : 0 < A + q / (1 - q) := add_pos hA (div_pos hq0 h1q)
  have hquot := hnum.div (tendsto_geomGenTimeExt_atTop A hq0 hq1) hT_pos.ne'
  have hlim_eq : (geomBeta q * (q / (1 - q)) + Real.log (1 / (1 - q))) / (A + q / (1 - q)) =
      geomEntropyLimit A q := by
    rw [geomEntropyLimit_def, geomBeta_def, one_div, Real.log_inv]
    have hden2 : A * (1 - q) + q ≠ 0 := by nlinarith
    field_simp [h1q.ne', hT_pos.ne', hden2]; ring
  rw [hlim_eq] at hquot
  exact hquot.congr fun x ↦ (geomEntropyExt_def A q x).symm

/-- Asymptotic limit $F_\infty = \frac{-\log(1 - q) + A \log q}{A + q / (1 - q)}$ of $F(x)$. -/
def geomAuxFLimit (A q : ℝ) : ℝ := (-Real.log (1 - q) + A * Real.log q) / (A + q / (1 - q))

theorem geomAuxFLimit_def (A q : ℝ) :
    geomAuxFLimit A q = (-Real.log (1 - q) + A * Real.log q) / (A + q / (1 - q)) := by rfl

/-- As $x \to \infty$, $F(x) \to F_\infty$. -/
theorem tendsto_geomAuxF_atTop {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomAuxF A q) atTop (𝓝 (geomAuxFLimit A q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlogZ : Tendsto (fun x ↦ Real.log (geomZExt q x)) atTop (𝓝 (Real.log (1 / (1 - q)))) :=
    (Real.continuousAt_log (one_div_pos.mpr h1q).ne').tendsto.comp
      (tendsto_geomZExt_atTop hq0 hq1)
  have hnum := hlogZ.sub (tendsto_const_nhds (x := geomBeta q * A))
  have hT_pos : 0 < A + q / (1 - q) := add_pos hA (div_pos hq0 h1q)
  have hquot := hnum.div (tendsto_geomGenTimeExt_atTop A hq0 hq1) hT_pos.ne'
  have hlim_eq : (Real.log (1 / (1 - q)) - geomBeta q * A) / (A + q / (1 - q)) =
      geomAuxFLimit A q := by
    rw [geomAuxFLimit_def, geomBeta_def, one_div, Real.log_inv]; ring
  rw [hlim_eq] at hquot
  exact hquot.congr fun x ↦ (geomAuxF_def A q x).symm

/-- As $x \to \infty$, $G(x) = \Phi(x) - F(x) \to -F_\infty$. -/
theorem tendsto_geomAuxG_atTop {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (geomAuxG A q) atTop (𝓝 (-geomAuxFLimit A q)) := by
  have h := (tendsto_geomAuxPhi_atTop hq0 hq1).sub (tendsto_geomAuxF_atTop hA hq0 hq1)
  rw [zero_sub] at h
  exact h.congr fun x ↦ (geomAuxG_def A q x).symm

/-- Asymptotic negative sign criterion: for $A > 0$ and $0 < q < 1$,
$F_\infty < 0 \iff q^A < 1 - q$. -/
theorem geomAuxFLimit_lt_zero_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    geomAuxFLimit A q < 0 ↔ q ^ A < 1 - q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 0 < A + q / (1 - q) := add_pos hA (div_pos hq0 h1q)
  rw [geomAuxFLimit_def, div_lt_iff₀ hden, zero_mul, ← Real.log_rpow hq0, add_comm,
    ← sub_eq_add_neg, sub_lt_zero, Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 A) h1q]

/-- Asymptotic positive sign criterion: for $A > 0$ and $0 < q < 1$,
$F_\infty > 0 \iff 1 - q < q^A$. -/
theorem geomAuxFLimit_gt_zero_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < geomAuxFLimit A q ↔ 1 - q < q ^ A := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 0 < A + q / (1 - q) := add_pos hA (div_pos hq0 h1q)
  rw [geomAuxFLimit_def, div_pos_iff_of_pos_right hden, ← Real.log_rpow hq0, add_comm,
    ← sub_eq_add_neg, sub_pos, Real.log_lt_log_iff h1q (Real.rpow_pos_of_pos hq0 A)]

/-- Asymptotic boundary sign criterion: for $A > 0$ and $0 < q < 1$,
$F_\infty = 0 \iff q^A = 1 - q$. -/
theorem geomAuxFLimit_eq_zero_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    geomAuxFLimit A q = 0 ↔ q ^ A = 1 - q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hden : 0 < A + q / (1 - q) := add_pos hA (div_pos hq0 h1q)
  rw [geomAuxFLimit_def, div_eq_zero_iff, or_iff_left hden.ne', ← Real.log_rpow hq0, add_comm,
    ← sub_eq_add_neg, sub_eq_zero]
  exact ⟨fun h ↦ Real.log_injOn_pos (Real.rpow_pos_of_pos hq0 A) h1q h, fun h ↦ h ▸ rfl⟩

/-- Threshold function $f_A(q) = q^A + q - 1$ whose unique root on $(0, 1)$ is $q_c(A)$. -/
def critPolyFun (A q : ℝ) : ℝ := q ^ A + q - 1

theorem critPolyFun_def (A q : ℝ) : critPolyFun A q = q ^ A + q - 1 := by rfl

@[simp, grind =] theorem critPolyFun_zero {A : ℝ} (hA : 0 < A) : critPolyFun A 0 = -1 := by
  rw [critPolyFun, Real.zero_rpow hA.ne']; ring

@[simp, grind =] theorem critPolyFun_one (A : ℝ) : critPolyFun A 1 = 1 := by
  rw [critPolyFun, Real.one_rpow]; ring

/-- For $A > 0$, $f_A(q) = q^A + q - 1$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_critPolyFun {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (critPolyFun A) (Set.Icc 0 1) := by
  intro x hx y _ hxy; rw [critPolyFun, critPolyFun]; linarith [Real.rpow_lt_rpow hx.1 hxy hA]

private lemma continuousOn_critPolyFun {A : ℝ} (hA : 0 < A) :
    ContinuousOn (critPolyFun A) (Set.Icc 0 1) :=
  ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hA.le).add continuousOn_id).sub continuousOn_const

/-- For every $A > 0$, the equation $q^A = 1 - q$ has a unique solution $q_c(A) \in (0, 1)$. -/
theorem existsUnique_critThreshold {A : ℝ} (hA : 0 < A) :
    ∃! qc : ℝ, qc ∈ Set.Ioo 0 1 ∧ qc ^ A = 1 - qc := by
  have hivt : (0 : ℝ) ∈ Set.Ioo (critPolyFun A 0) (critPolyFun A 1) := by
    rw [critPolyFun_zero hA, critPolyFun_one]; exact ⟨by norm_num, by norm_num⟩
  rcases intermediate_value_Ioo zero_le_one (continuousOn_critPolyFun hA) hivt with
    ⟨qc, hqc_mem, hqc_eq⟩
  refine ⟨qc, ⟨hqc_mem, by linarith [critPolyFun_def A qc]⟩, ?_⟩
  rintro q' ⟨hq'_mem, hq'_eq⟩
  have hq'_zero : critPolyFun A q' = 0 := by rw [critPolyFun, hq'_eq]; ring
  exact (strictMonoOn_critPolyFun hA).injOn
    (Set.Ioo_subset_Icc_self hq'_mem) (Set.Ioo_subset_Icc_self hqc_mem)
    (hq'_zero.trans hqc_eq.symm)

/-- Critical threshold $q_c(A) \in (0, 1)$ solving $q^A = 1 - q$ for $A > 0$. -/
def critThreshold (A : ℝ) : ℝ :=
  if hA : 0 < A then Classical.choose (existsUnique_critThreshold hA).exists else 1 / 2

/-- For $A > 0$, `critThreshold A` lies strictly in $(0, 1)$. -/
theorem critThreshold_mem_Ioo {A : ℝ} (hA : 0 < A) : critThreshold A ∈ Set.Ioo 0 1 := by
  simp only [critThreshold, hA, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_critThreshold hA).exists).1

/-- For $A > 0$, `0 < critThreshold A`. -/
theorem critThreshold_pos {A : ℝ} (hA : 0 < A) : 0 < critThreshold A :=
  (critThreshold_mem_Ioo hA).1

/-- For $A > 0$, `critThreshold A < 1`. -/
theorem critThreshold_lt_one {A : ℝ} (hA : 0 < A) : critThreshold A < 1 :=
  (critThreshold_mem_Ioo hA).2

/-- The critical threshold $q_c(A)$ satisfies $q_c(A)^A = 1 - q_c(A)$. -/
@[simp, grind =] theorem critThreshold_rpow_eq {A : ℝ} (hA : 0 < A) :
    (critThreshold A) ^ A = 1 - critThreshold A := by
  simp only [critThreshold, hA, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_critThreshold hA).exists).2

@[simp, grind =] theorem critPolyFun_critThreshold {A : ℝ} (hA : 0 < A) :
    critPolyFun A (critThreshold A) = 0 := by
  rw [critPolyFun, critThreshold_rpow_eq hA]; ring

/-- Closed-form critical threshold at maturity age $A = 1$: $q_c(1) = 1 / 2$. -/
@[simp, grind =] theorem critThreshold_one : critThreshold 1 = 1 / 2 :=
  (existsUnique_critThreshold zero_lt_one).unique
    ⟨critThreshold_mem_Ioo zero_lt_one, critThreshold_rpow_eq zero_lt_one⟩
    ⟨by norm_num, by rw [Real.rpow_one]; norm_num⟩

/-- Closed-form critical threshold at maturity age $A = 2$: $q_c(2) = (\sqrt{5} - 1) / 2$. -/
theorem critThreshold_two : critThreshold 2 = (Real.sqrt 5 - 1) / 2 := by
  have hgt1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlt3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine (existsUnique_critThreshold zero_lt_two).unique
    ⟨critThreshold_mem_Ioo zero_lt_two, critThreshold_rpow_eq zero_lt_two⟩
    ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [Real.rpow_two]
  have hsq : ((Real.sqrt 5 - 1) / 2) ^ 2 = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) / 4 := by ring
  rw [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring

/-- For $q \in (0, 1)$, $q < q_c(A) \iff q^A < 1 - q$. -/
theorem lt_critThreshold_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    q < critThreshold A ↔ q ^ A < 1 - q := by
  have hq_mem : q ∈ Set.Icc 0 1 := ⟨hq0.le, hq1.le⟩
  have hqc_mem := Set.Ioo_subset_Icc_self (critThreshold_mem_Ioo hA)
  rw [← (strictMonoOn_critPolyFun hA).lt_iff_lt hq_mem hqc_mem, critPolyFun_critThreshold hA,
    critPolyFun]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $q \in (0, 1)$, $q \le q_c(A) \iff q^A \le 1 - q$. -/
theorem le_critThreshold_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    q ≤ critThreshold A ↔ q ^ A ≤ 1 - q := by
  have hq_mem : q ∈ Set.Icc 0 1 := ⟨hq0.le, hq1.le⟩
  have hqc_mem := Set.Ioo_subset_Icc_self (critThreshold_mem_Ioo hA)
  rw [← (strictMonoOn_critPolyFun hA).le_iff_le hq_mem hqc_mem, critPolyFun_critThreshold hA,
    critPolyFun]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $q \in (0, 1)$, $q_c(A) < q \iff 1 - q < q^A$. -/
theorem critThreshold_lt_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    critThreshold A < q ↔ 1 - q < q ^ A := by
  have hq_mem : q ∈ Set.Icc 0 1 := ⟨hq0.le, hq1.le⟩
  have hqc_mem := Set.Ioo_subset_Icc_self (critThreshold_mem_Ioo hA)
  rw [← (strictMonoOn_critPolyFun hA).lt_iff_lt hqc_mem hq_mem, critPolyFun_critThreshold hA,
    critPolyFun]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When $q \le q_c(A)$, $F(x) < 0$ for all $x \ge 1$. -/
theorem geomAuxF_neg_of_le_critThreshold {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hqc : q ≤ critThreshold A) (hx : 1 ≤ x) :
    geomAuxF A q x < 0 := by
  have hq1 : q < 1 := lt_of_le_of_lt hqc (critThreshold_lt_one hA)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrpow : q ^ A ≤ 1 - q := (le_critThreshold_iff hA hq0 hq1).mp hqc
  have hlog_le : Real.log (q ^ A) ≤ Real.log (1 - q) :=
    Real.log_le_log (Real.rpow_pos_of_pos hq0 A) hrpow
  rw [Real.log_rpow hq0] at hlog_le
  have hlogZ : Real.log (geomZExt q x) < -Real.log (1 - q) := by
    have hlt := Real.log_lt_log (geomZExt_pos hq0 hq1 hx0) (geomZExt_lt_one_div_one_sub hq1)
    rwa [one_div, Real.log_inv] at hlt
  have hnum : Real.log (geomZExt q x) - geomBeta q * A < 0 := by rw [geomBeta_def]; linarith
  rw [geomAuxF_def]
  exact div_neg_of_neg_of_pos hnum (geomGenTimeExt_pos hA hq0 hq1 hx)

/-- When $q \le q_c(A)$, $H'(x) > 0$ for all $x \ge 1$. -/
theorem deriv_geomEntropyExt_pos_of_le_critThreshold {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hqc : q ≤ critThreshold A) (hx : 1 ≤ x) :
    0 < deriv (geomEntropyExt A q) x := by
  have hq1 : q < 1 := lt_of_le_of_lt hqc (critThreshold_lt_one hA)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [deriv_geomEntropyExt hA hq0 hq1 hx, geomAuxG_def]
  have hG : 0 < geomAuxPhi q x - geomAuxF A q x := by
    linarith [geomAuxPhi_pos hq0 hq1 hx0, geomAuxF_neg_of_le_critThreshold hA hq0 hqc hx]
  exact mul_pos
    (div_pos (deriv_geomGenTimeExt_pos A hq0 hq1 hx0) (geomGenTimeExt_pos hA hq0 hq1 hx)) hG

/-- When $q < q_c(A)$, $H'(x) > 0$ for all $x \ge 1$. -/
theorem deriv_geomEntropyExt_pos_of_lt_critThreshold {A q x : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hqc : q < critThreshold A) (hx : 1 ≤ x) :
    0 < deriv (geomEntropyExt A q) x :=
  deriv_geomEntropyExt_pos_of_le_critThreshold hA hq0 hqc.le hx

/-- If $0 < q \le q_c(A)$ (including the boundary case $q = q_c(A)$), then $H(x)$ is strictly
increasing on $[1, \infty)$. -/
theorem strictMonoOn_geomEntropyExt_of_le_critThreshold {A q : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hqc : q ≤ critThreshold A) :
    StrictMonoOn (geomEntropyExt A q) (Set.Ici 1) := by
  have hq1 : q < 1 := lt_of_le_of_lt hqc (critThreshold_lt_one hA)
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x hx ↦ (hasDerivAt_geomEntropyExt hA hq0 hq1 hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact deriv_geomEntropyExt_pos_of_le_critThreshold hA hq0 hqc hx.le

/-- Subcritical monotone regime: if $0 < q < q_c(A)$, then $H(x)$ is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_geomEntropyExt_of_lt_critThreshold {A q : ℝ}
    (hA : 0 < A) (hq0 : 0 < q) (hqc : q < critThreshold A) :
    StrictMonoOn (geomEntropyExt A q) (Set.Ici 1) :=
  strictMonoOn_geomEntropyExt_of_le_critThreshold hA hq0 hqc.le

/-- Supercritical interior-maximum regime: if $q_c(A) < q < 1$, then $H(x)$ possesses a unique
critical point $x^\ast \in (1, \infty)$, which is the unique strict global maximum of $H$ on
$[1, \infty)$ (with $H$ strictly increasing on $[1, x^\ast]$ and strictly decreasing on
$[x^\ast, \infty)$). -/
theorem existsUnique_critical_of_critThreshold_lt {A q : ℝ}
    (hA : 0 < A) (hqc : critThreshold A < q) (hq1 : q < 1) :
    ∃! x_star : ℝ, x_star ∈ Set.Ioi (1 : ℝ) ∧
      deriv (geomEntropyExt A q) x_star = 0 ∧
      StrictMonoOn (geomEntropyExt A q) (Set.Icc 1 x_star) ∧
      StrictAntiOn (geomEntropyExt A q) (Set.Ici x_star) ∧
      ∀ x ∈ Set.Ici (1 : ℝ), x ≠ x_star → geomEntropyExt A q x < geomEntropyExt A q x_star := by
  have hq0 : 0 < q := (critThreshold_pos hA).trans hqc
  have hrpow : 1 - q < q ^ A := (critThreshold_lt_iff hA hq0 hq1).mp hqc
  have hF_pos : 0 < geomAuxFLimit A q := (geomAuxFLimit_gt_zero_iff hA hq0 hq1).mpr hrpow
  have hev_neg : ∀ᶠ x in atTop, geomAuxG A q x < 0 :=
    (tendsto_geomAuxG_atTop hA hq0 hq1).eventually (gt_mem_nhds (neg_lt_zero.mpr hF_pos))
  rcases (hev_neg.and (eventually_gt_atTop (1 : ℝ))).exists with ⟨x₂, hx₂_neg, hx₂_gt⟩
  have hcont : ContinuousOn (geomAuxG A q) (Set.Icc 1 x₂) := fun x hx ↦
    (hasDerivAt_geomAuxG hA hq0 hq1 hx.1).continuousAt.continuousWithinAt
  have hivt : (0 : ℝ) ∈ Set.Ioo (geomAuxG A q x₂) (geomAuxG A q 1) :=
    ⟨hx₂_neg, geomAuxG_one_pos hA hq0 hq1⟩
  rcases intermediate_value_Ioo' hx₂_gt.le hcont hivt with ⟨x_star, hxs_mem, hxs_zero⟩
  have hxs_gt : 1 < x_star := hxs_mem.1
  have hcrit : deriv (geomEntropyExt A q) x_star = 0 :=
    (deriv_geomEntropyExt_eq_zero_iff hA hq0 hq1 hxs_gt.le).mpr hxs_zero
  refine ⟨x_star,
    ⟨hxs_gt, hcrit,
      strictMonoOn_geomEntropyExt_Icc_of_deriv_eq_zero hA hq0 hq1 hcrit,
      strictAntiOn_geomEntropyExt_Ici_of_deriv_eq_zero hA hq0 hq1 hxs_gt.le hcrit,
      fun x hx hne ↦ geomEntropyExt_lt_of_deriv_eq_zero hA hq0 hq1 hxs_gt.le hcrit hx hne⟩,
    ?_⟩
  rintro y ⟨hy_gt, hy_crit, -⟩
  exact geomEntropyExt_critical_unique hA hq0 hq1 hy_gt.le hxs_gt.le hy_crit hcrit

/-! ### Discrete Leslie consequences for `intervalEvolEntropy` -/

/-- In a geometric post-maturity regime $\ell_{A + k} = c q^k$ ($c > 0$, $A \ge 1$) with
$0 < q \le q_c(A)$, the discrete Leslie evolutionary entropy `intervalEvolEntropy ell A D` is
strictly increasing over all endpoints $D \ge A$. -/
theorem strictMonoOn_intervalEvolEntropy_of_geom_le_critThreshold {ell : ℕ → ℝ} {A : ℕ}
    {c q : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hq0 : 0 < q)
    (hqc : q ≤ critThreshold (A : ℝ)) (hgeom : ∀ k : ℕ, ell (A + k) = c * q ^ k) :
    StrictMonoOn (intervalEvolEntropy ell A) (Set.Ici A) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : q < 1 := lt_of_le_of_lt hqc (critThreshold_lt_one hA_pos)
  intro D₁ hD₁ D₂ hD₂ hlt
  rw [intervalEvolEntropy_eq_geomEntropyExt_of_geom hD₁ hc hq0 hq1 (fun k _ ↦ hgeom k),
    intervalEvolEntropy_eq_geomEntropyExt_of_geom hD₂ hc hq0 hq1 (fun k _ ↦ hgeom k)]
  have hw₁ : (1 : ℝ) ≤ (windowLen A D₁ : ℝ) := Nat.one_le_cast.mpr (windowLen_pos A D₁)
  have hw₂ : (1 : ℝ) ≤ (windowLen A D₂ : ℝ) := Nat.one_le_cast.mpr (windowLen_pos A D₂)
  have hw_lt : (windowLen A D₁ : ℝ) < (windowLen A D₂ : ℝ) := by
    have h1 : A ≤ D₁ := hD₁
    have h2 : A ≤ D₂ := hD₂
    exact Nat.cast_lt.mpr (by rw [windowLen_def, windowLen_def]; omega)
  exact strictMonoOn_geomEntropyExt_of_le_critThreshold hA_pos hq0 hqc hw₁ hw₂ hw_lt

/-- In a geometric post-maturity regime $\ell_{A + k} = c q^k$ ($c > 0$, $A \ge 1$) with
$q_c(A) < q < 1$, the discrete Leslie evolutionary entropy `intervalEvolEntropy ell A D` attains
its global maximum over all $D \ge A$ at one of the two integers
$A + \lfloor x^\ast \rfloor - 1$ or $A + \lceil x^\ast \rceil - 1$ bracketing the unique
continuous critical point $x^\ast > 1$. -/
theorem exists_mem_adjacent_isMaxOn_intervalEvolEntropy_of_geom {ell : ℕ → ℝ} {A : ℕ}
    {c q : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hqc : critThreshold (A : ℝ) < q) (hq1 : q < 1)
    (hgeom : ∀ k : ℕ, ell (A + k) = c * q ^ k) :
    ∃ x_star > (1 : ℝ), deriv (geomEntropyExt (A : ℝ) q) x_star = 0 ∧
      ∃ D_opt : ℕ,
        (D_opt = A + ⌊x_star⌋₊ - 1 ∨ D_opt = A + ⌈x_star⌉₊ - 1) ∧
        A ≤ D_opt ∧
        ∀ D ≥ A, intervalEvolEntropy ell A D ≤ intervalEvolEntropy ell A D_opt := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < q := (critThreshold_pos hA_pos).trans hqc
  rcases (existsUnique_critical_of_critThreshold_lt hA_pos hqc hq1).exists with
    ⟨x_star, hx_gt, hcrit, hmono, hanti, -⟩
  have hx_gt' : (1 : ℝ) < x_star := hx_gt
  refine ⟨x_star, hx_gt', hcrit, ?_⟩
  have hfloor_ge : 1 ≤ ⌊x_star⌋₊ := Nat.le_floor (by simpa using hx_gt'.le)
  have hceil_ge : 1 ≤ ⌈x_star⌉₊ := hfloor_ge.trans (Nat.floor_le_ceil x_star)
  have hfloor_le : (⌊x_star⌋₊ : ℝ) ≤ x_star := Nat.floor_le (by linarith)
  have hle_ceil : x_star ≤ (⌈x_star⌉₊ : ℝ) := Nat.le_ceil x_star
  set D_lo := A + ⌊x_star⌋₊ - 1
  set D_hi := A + ⌈x_star⌉₊ - 1
  have hlo_ge : A ≤ D_lo := by dsimp [D_lo]; omega
  have hhi_ge : A ≤ D_hi := by dsimp [D_hi]; omega
  have hw_lo : windowLen A D_lo = ⌊x_star⌋₊ := by rw [windowLen_def]; dsimp [D_lo]; omega
  have hw_hi : windowLen A D_hi = ⌈x_star⌉₊ := by rw [windowLen_def]; dsimp [D_hi]; omega
  have hbound : ∀ D ≥ A, intervalEvolEntropy ell A D ≤
      max (intervalEvolEntropy ell A D_lo) (intervalEvolEntropy ell A D_hi) := by
    intro D hD
    rw [intervalEvolEntropy_eq_geomEntropyExt_of_geom hD hc hq0 hq1 (fun k _ ↦ hgeom k),
      intervalEvolEntropy_eq_geomEntropyExt_of_geom hlo_ge hc hq0 hq1 (fun k _ ↦ hgeom k),
      intervalEvolEntropy_eq_geomEntropyExt_of_geom hhi_ge hc hq0 hq1 (fun k _ ↦ hgeom k),
      hw_lo, hw_hi]
    set n := windowLen A D
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (windowLen_pos A D)
    by_cases hn_le : n ≤ ⌊x_star⌋₊
    · refine le_trans ?_ (le_max_left _ _)
      exact hmono.monotoneOn ⟨hn_ge, (Nat.cast_le.mpr hn_le).trans hfloor_le⟩
        ⟨Nat.one_le_cast.mpr hfloor_ge, hfloor_le⟩ (Nat.cast_le.mpr hn_le)
    · push Not at hn_le
      have hx_lt_n : x_star < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_succ_floor x_star) (Nat.cast_le.mpr hn_le)
      have hceil_le_n : ⌈x_star⌉₊ ≤ n := Nat.ceil_le.mpr hx_lt_n.le
      refine le_trans ?_ (le_max_right _ _)
      exact hanti.antitoneOn hle_ceil hx_lt_n.le (Nat.cast_le.mpr hceil_le_n)
  by_cases hcmp : intervalEvolEntropy ell A D_hi ≤ intervalEvolEntropy ell A D_lo
  · refine ⟨D_lo, Or.inl rfl, hlo_ge, fun D hD ↦ ?_⟩
    simpa [max_eq_left hcmp] using hbound D hD
  · push Not at hcmp
    refine ⟨D_hi, Or.inr rfl, hhi_ge, fun D hD ↦ ?_⟩
    simpa [max_eq_right hcmp.le] using hbound D hD

end

end Papers.arxiv_2606_22001
