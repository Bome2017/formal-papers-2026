module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26901.CVaRDuality

/-!
# Biased Mean Quadrangle: Subregularity and `x = 0` Mean Quadrangle

This module formalizes Proposition 3.1 and Corollaries 3.2–3.3 of Malandii and Uryasev
(`arXiv:2603.26901v1`), establishing error projection sufficiency, subregularity of the Biased
Mean Quadrangle `(R_x, D_x, V_x, E_x)` with statistic `S_x(X) = x + 𝔼[X]`, and the upper
semideviation and `L¹` norm forms of the Mean Quadrangle at `x = 0`.

## Main declarations

* `Papers.arxiv_2603_26901.isMinOn_bmqError_of_branch_eq`,
  `Papers.arxiv_2603_26901.isGLB_bmqError_sub_const`,
  `Papers.arxiv_2603_26901.isGLB_bmqRegret_sub_const`,
  `Papers.arxiv_2603_26901.bmqStatistic_mem_argmin_bmqError`,
  `isSubregularRiskQuadrangle_bmq`: Proposition 3.1, error projection sufficiency, membership of
  `S_x(X) = x + 𝔼[X]` in the error argmin
  set, and subregularity of `(R_x, D_x, V_x, E_x)` with the full argmin statistic.
* `Papers.arxiv_2603_26901.bmqStatistic_zero`, `Papers.arxiv_2603_26901.bmqDeviation_zero`,
  `Papers.arxiv_2603_26901.bmqRisk_zero`, `Papers.arxiv_2603_26901.bmqError_zero`,
  `Papers.arxiv_2603_26901.bmqRegret_zero`: Corollary 3.2,
  upper semideviation form of the Mean Quadrangle at `x = 0`.
* `Papers.arxiv_2603_26901.l1PosPartMean_sub_l1Mean_eq_l1NegPartMean`,
  `Papers.arxiv_2603_26901.l1PosPartMean_sub_l1Mean_eq_half_norm`,
  `Papers.arxiv_2603_26901.bmqDeviation_zero_eq_half_norm`,
  `Papers.arxiv_2603_26901.bmqRisk_zero_eq_half_norm`,
  `Papers.arxiv_2603_26901.bmqError_zero_eq_half_norm`,
  `bmqRegret_zero_eq_half_norm`: Corollary 3.3, `L¹` norm form of the Mean Quadrangle at `x = 0`.
* `Papers.arxiv_2603_26901.coeFn_sub_l1Const`, `Papers.arxiv_2603_26901.norm_l1Const`,
  `Papers.arxiv_2603_26901.l1Const_eq_smul_one`, `Papers.arxiv_2603_26901.bmqError_zero_val`,
  `Papers.arxiv_2603_26901.bmqError_nonneg`, `Papers.arxiv_2603_26901.bmqError_continuous`,
  `Papers.arxiv_2603_26901.bmqError_convexOn`,
  `Papers.arxiv_2603_26901.bmqDeviation_continuous`,
  `Papers.arxiv_2603_26901.bmqDeviation_convexOn`,
  `Papers.arxiv_2603_26901.bmqDeviation_l1Const`,
  `Papers.arxiv_2603_26901.bmqError_bmqStatistic`: shared BMQ regularity and constant-shift
  lemmas used by downstream BMQ modules.

## Source correspondence

* Proposition 3.1 (`\label{Regularity of BMQ}`, `main.tex:660-694`):
  `isMinOn_bmqError_of_branch_eq`, `isGLB_bmqError_sub_const`, `isGLB_bmqRegret_sub_const`,
  `bmqStatistic_mem_argmin_bmqError`, `isSubregularRiskQuadrangle_bmq`.
* Corollary 3.2 (`\label{cor mean-upp-sem dev}`, `main.tex:696-725`): `bmqStatistic_zero`,
  `bmqDeviation_zero`, `bmqRisk_zero`, `bmqError_zero`, `bmqRegret_zero`.
* Corollary 3.3 (`\label{cor mean-abs dev}`, `main.tex:730-758`):
  `l1PosPartMean_sub_l1Mean_eq_l1NegPartMean`, `l1PosPartMean_sub_l1Mean_eq_half_norm`,
  `bmqDeviation_zero_eq_half_norm`, `bmqRisk_zero_eq_half_norm`, `bmqError_zero_eq_half_norm`,
  `bmqRegret_zero_eq_half_norm`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2603_26901/Counterexamples.lean`:
In Proposition 3.1 (`main.tex:660-694`), equality of the two branches in `E_x(X - C)` is
sufficient for `C` to minimize `E_x(X - C)` (and necessary when `x = 0`), so `S_x(X) = x + 𝔼[X]`
always lies in the error argmin set; however, for `x ≠ 0` the singleton `{S_x(X)}` can be a
proper subset of the argmin set, violating `(Q4)` set equality `{S_x(X)} = argmin_C E_x(X - C)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26901

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-! ### Proposition 3.1: Regularity and Subregularity of the Biased Mean Quadrangle -/

section Proposition31

lemma coeFn_sub_l1Const [IsFiniteMeasure P] (X : Lp ℝ 1 P) (c : ℝ) :
    (fun ω ↦ (X - l1Const P c) ω) =ᵐ[P] fun ω ↦ X ω - c := by
  filter_upwards [Lp.coeFn_sub X (l1Const P c), Lp.coeFn_const 1 P c] with ω h1 h2
  rw [h1, Pi.sub_apply, l1Const_apply, h2, Function.const_apply]

private lemma bmqError_branch_sub [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) (C : ℝ) :
    (l1PosPartMean P (X - l1Const P C) - negPart x) -
      (l1NegPartMean P (X - l1Const P C) - posPart x) =
      bmqStatistic P x X - C := by
  have h1 := l1Mean_eq_posPart_sub_negPart P (X - l1Const P C)
  rw [l1Mean_sub, l1Mean_l1Const] at h1
  have h2 := posPart_sub_negPart x
  rw [bmqStatistic_apply]
  linarith

lemma bmqError_bmqStatistic [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqError P x (X - l1Const P (bmqStatistic P x X)) = bmqDeviation P x X := by
  have hsub := bmqError_branch_sub P x X (bmqStatistic P x X)
  rw [sub_self, sub_eq_zero, bmqStatistic_apply, add_comm x] at hsub
  rw [bmqError_apply, bmqDeviation_apply, bmqStatistic_apply, add_comm x, hsub, max_self, ← hsub]

private lemma bmqError_zero_aux (x : ℝ) :
    max (-max 0 x) (-max 0 (-x)) = 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), neg_zero,
      max_eq_right (neg_nonpos.mpr hx)]
  · rw [max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), neg_zero,
      max_eq_left (neg_le.mpr (by linarith))]

lemma bmqDeviation_le_bmqError_sub_const [IsProbabilityMeasure P]
    (x : ℝ) (X : Lp ℝ 1 P) (C : ℝ) :
    bmqDeviation P x X ≤ bmqError P x (X - l1Const P C) := by
  let S := bmqStatistic P x X
  have hS_eq : l1Mean P X + x = S := by dsimp only [S]; rw [bmqStatistic_apply, add_comm]
  rcases le_total C S with hCS | hSC
  · have hpos_le : l1PosPartMean P (X - l1Const P S) ≤ l1PosPartMean P (X - l1Const P C) := by
      rw [l1PosPartMean_apply, l1PosPartMean_apply]
      refine integral_mono_ae (integrable_posPart_coeFn P (X - l1Const P S))
        (integrable_posPart_coeFn P (X - l1Const P C)) ?_
      filter_upwards [coeFn_sub_l1Const P X S, coeFn_sub_l1Const P X C] with ω h1 h2
      rw [h1, h2, posPart_apply, posPart_apply]
      exact max_le_max_left 0 (by linarith)
    have hdev_eq : bmqDeviation P x X = l1PosPartMean P (X - l1Const P S) - negPart x := by
      rw [bmqDeviation_apply, hS_eq]
    rw [hdev_eq, bmqError_apply]
    exact le_max_of_le_right (by linarith)
  · have hneg_le : l1NegPartMean P (X - l1Const P S) ≤ l1NegPartMean P (X - l1Const P C) := by
      rw [l1NegPartMean_apply, l1NegPartMean_apply]
      refine integral_mono_ae (integrable_negPart_coeFn P (X - l1Const P S))
        (integrable_negPart_coeFn P (X - l1Const P C)) ?_
      filter_upwards [coeFn_sub_l1Const P X S, coeFn_sub_l1Const P X C] with ω h1 h2
      rw [h1, h2, negPart_apply, negPart_apply]
      exact max_le_max_left 0 (by linarith)
    have hbranch := bmqError_branch_sub P x X S
    rw [sub_self, sub_eq_zero] at hbranch
    have hdev_eq : bmqDeviation P x X = l1NegPartMean P (X - l1Const P S) - posPart x := by
      rw [bmqDeviation_apply, hS_eq]
      linarith
    rw [hdev_eq, bmqError_apply]
    exact le_max_of_le_left (by linarith)

/-- **Error projection sufficiency** (Proposition 3.1, `main.tex:681-687`): if the two branches of
`E_x(X - C)` are equal (equivalently `C = S_x(X) = x + 𝔼[X]`), then `C` minimizes `c ↦ E_x(X - c)`
over `ℝ` and `E_x(X - C) = D_x(X)`. -/
theorem isMinOn_bmqError_of_branch_eq [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) (C : ℝ)
    (hbranch : l1NegPartMean P (X - l1Const P C) - posPart x =
      l1PosPartMean P (X - l1Const P C) - negPart x) :
    IsMinOn (fun c : ℝ ↦ bmqError P x (X - l1Const P c)) Set.univ C ∧
      bmqError P x (X - l1Const P C) = bmqDeviation P x X := by
  have hsub := bmqError_branch_sub P x X C
  have hCS : C = bmqStatistic P x X := by linarith
  subst hCS
  refine ⟨?_, bmqError_bmqStatistic P x X⟩
  rw [isMinOn_univ_iff]; intro c; rw [bmqError_bmqStatistic]
  exact bmqDeviation_le_bmqError_sub_const P x X c

/-- **BMQ Error Projection Formula (Q1)** (Proposition 3.1, `main.tex:678-691`):
`D_x(X) = inf_{C ∈ ℝ} E_x(X - C)`. -/
theorem isGLB_bmqError_sub_const [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    IsGLB (Set.range fun C : ℝ ↦ bmqError P x (X - l1Const P C)) (bmqDeviation P x X) := by
  refine ⟨fun _ ⟨C, hC⟩ ↦ hC ▸ bmqDeviation_le_bmqError_sub_const P x X C, fun b hb ↦ ?_⟩
  rw [← bmqError_bmqStatistic P x X]
  exact hb ⟨bmqStatistic P x X, rfl⟩

/-- **BMQ Regret Formula (Q2)** (Proposition 3.1, `main.tex:660-694`):
`R_x(X) = inf_{C ∈ ℝ} (C + V_x(X - C))`. -/
theorem isGLB_bmqRegret_sub_const [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    IsGLB (Set.range fun C : ℝ ↦ C + bmqRegret P x (X - l1Const P C)) (bmqRisk P x X) :=
  ((isRiskQuadrangle_iff P).mp (isRiskQuadrangle_of_proj_center P (isGLB_bmqError_sub_const P x)
    (fun Y ↦ ⟨bmqRisk_apply P x Y, bmqRegret_apply P x Y⟩))).2.1 X

lemma norm_l1Const [IsProbabilityMeasure P] (c : ℝ) : ‖l1Const P c‖ = |c| := by
  rw [l1Const_apply, L1.norm_eq_integral_norm]
  have hae : (fun ω ↦ ‖(Lp.const 1 P c : Lp ℝ 1 P) ω‖) =ᵐ[P] fun _ ↦ |c| := by
    filter_upwards [Lp.coeFn_const 1 P c] with ω hω
    rw [hω, Function.const_apply, Real.norm_eq_abs]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

lemma l1Const_eq_smul_one [IsFiniteMeasure P] (c : ℝ) :
    l1Const P c = c • l1Const P 1 := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_const 1 P c, Lp.coeFn_smul c (l1Const P 1),
    Lp.coeFn_const 1 P (1 : ℝ)] with ω h1 h2 h3
  rw [l1Const_apply, h1, h2, Pi.smul_apply, smul_eq_mul, l1Const_apply, h3,
    Function.const_apply, Function.const_apply, mul_one]

lemma continuous_l1Const [IsFiniteMeasure P] : Continuous (l1Const P) := by
  rw [show l1Const P = fun c : ℝ ↦ c • l1Const P 1 from funext (l1Const_eq_smul_one P)]
  exact continuous_id.smul continuous_const

lemma bmqError_zero_val (x : ℝ) : bmqError P x 0 = 0 := by
  rw [bmqError_apply, l1NegPartMean_zero, l1PosPartMean_zero, zero_sub, zero_sub]
  simp only [posPart_apply, negPart_apply]
  exact bmqError_zero_aux x

lemma bmqError_nonneg (x : ℝ) (X : Lp ℝ 1 P) : 0 ≤ bmqError P x X := by
  have h0 := bmqError_zero_val P x
  rw [bmqError_apply, l1NegPartMean_zero, l1PosPartMean_zero] at h0
  rw [bmqError_apply]
  have hp := l1PosPartMean_nonneg P X
  have hn := l1NegPartMean_nonneg P X
  linarith [show max (0 - posPart x) (0 - negPart x) ≤
      max (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x) from
    max_le_max (by linarith) (by linarith)]

lemma bmqError_continuous (x : ℝ) : Continuous (bmqError P x) := by
  rw [bmqError_def]
  exact ((lipschitzWith_l1NegPartMean P).continuous.sub continuous_const).sup
    ((lipschitzWith_l1PosPartMean P).continuous.sub continuous_const)

lemma bmqError_convexOn (x : ℝ) : ConvexOn ℝ Set.univ (bmqError P x) := by
  rw [bmqError_def]
  exact ((convexOn_l1NegPartMean P).sub (concaveOn_const _ convex_univ)).sup
    ((convexOn_l1PosPartMean P).sub (concaveOn_const _ convex_univ))

private lemma bmqError_pos_of_ne_zero (x : ℝ) {X : Lp ℝ 1 P} (hX : X ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ 0 < bmqError P x (lam • X) := by
  have hnorm : 0 < ‖X‖ := norm_pos_iff.mpr hX
  rw [l1Norm_eq_posPart_add_negPart] at hnorm
  have hcases : 0 < l1PosPartMean P X ∨ 0 < l1NegPartMean P X := by
    by_contra hnot; push Not at hnot; linarith
  rcases hcases with hp | hn
  · refine ⟨(negPart x + 1) / l1PosPartMean P X,
      div_pos (by linarith [negPart_nonneg x]) hp, ?_⟩
    rw [bmqError_apply, l1PosPartMean_smul_of_nonneg P
      (div_nonneg (by linarith [negPart_nonneg x]) hp.le), div_mul_cancel₀ _ hp.ne']
    exact lt_max_of_lt_right (by linarith)
  · refine ⟨(posPart x + 1) / l1NegPartMean P X,
      div_pos (by linarith [posPart_nonneg x]) hn, ?_⟩
    rw [bmqError_apply, l1NegPartMean_smul_of_nonneg P
      (div_nonneg (by linarith [posPart_nonneg x]) hn.le), div_mul_cancel₀ _ hn.ne']
    exact lt_max_of_lt_left (by linarith)

lemma bmqDeviation_continuous [IsFiniteMeasure P] (x : ℝ) :
    Continuous (bmqDeviation P x) := by
  rw [bmqDeviation_def]
  have hlin : Continuous fun X : Lp ℝ 1 P ↦ X - l1Const P (l1Mean P X + x) :=
    continuous_id.sub ((continuous_l1Const P).comp
      ((lipschitzWith_l1Mean P).continuous.add continuous_const))
  exact ((lipschitzWith_l1PosPartMean P).continuous.comp hlin).sub continuous_const

lemma bmqDeviation_convexOn [IsProbabilityMeasure P] (x : ℝ) :
    ConvexOn ℝ Set.univ (bmqDeviation P x) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  have hshift :
      (a • X + b • Y) - l1Const P (l1Mean P (a • X + b • Y) + x) =
        a • (X - l1Const P (l1Mean P X + x)) + b • (Y - l1Const P (l1Mean P Y + x)) := by
    have hmean : l1Mean P (a • X + b • Y) + x =
        a * (l1Mean P X + x) + b * (l1Mean P Y + x) := by
      rw [l1Mean_add, l1Mean_smul, l1Mean_smul]; linear_combination -x * hab
    rw [hmean, l1Const_add, l1Const_eq_smul_one P (a * _), l1Const_eq_smul_one P (b * _),
      l1Const_eq_smul_one P (l1Mean P X + x), l1Const_eq_smul_one P (l1Mean P Y + x)]
    module
  rw [bmqDeviation_apply, bmqDeviation_apply, bmqDeviation_apply, hshift]
  have hconv := (convexOn_l1PosPartMean P).2
    (Set.mem_univ (X - l1Const P (l1Mean P X + x)))
    (Set.mem_univ (Y - l1Const P (l1Mean P Y + x))) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  calc l1PosPartMean P (a • (X - l1Const P (l1Mean P X + x)) +
        b • (Y - l1Const P (l1Mean P Y + x))) - negPart x
      ≤ (a * l1PosPartMean P (X - l1Const P (l1Mean P X + x)) +
          b * l1PosPartMean P (Y - l1Const P (l1Mean P Y + x))) - (a + b) * negPart x := by
        rw [hab, one_mul]; linarith
    _ = a * (l1PosPartMean P (X - l1Const P (l1Mean P X + x)) - negPart x) +
          b * (l1PosPartMean P (Y - l1Const P (l1Mean P Y + x)) - negPart x) := by ring

lemma bmqDeviation_l1Const [IsProbabilityMeasure P] (x C : ℝ) :
    bmqDeviation P x (l1Const P C) = 0 := by
  rw [bmqDeviation_apply, l1Mean_l1Const, l1Const_add, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hae : (fun ω ↦ posPart ((-l1Const P x) ω)) =ᵐ[P] fun _ ↦ negPart x := by
    filter_upwards [Lp.coeFn_neg (l1Const P x), Lp.coeFn_const 1 P x] with ω hneg hc
    rw [hneg, Pi.neg_apply, l1Const_apply, hc, Function.const_apply, posPart_neg]
  rw [l1PosPartMean_apply, integral_congr_ae hae, integral_const, probReal_univ, one_smul,
    sub_self]

private lemma bmqDeviation_pos_of_ne_const [IsProbabilityMeasure P] (x : ℝ) {X : Lp ℝ 1 P}
    (hX : ∀ C : ℝ, X ≠ l1Const P C) :
    ∃ lam : ℝ, 0 < lam ∧ 0 < bmqDeviation P x (lam • X) := by
  let Z := X - l1Const P (l1Mean P X)
  have hZ_ne : Z ≠ 0 := sub_ne_zero.mpr (hX (l1Mean P X))
  have hZ_mean : l1Mean P Z = 0 := by
    dsimp only [Z]; rw [l1Mean_sub, l1Mean_l1Const, sub_self]
  have hZ_eq : l1PosPartMean P Z = l1NegPartMean P Z := by
    linarith [l1Mean_eq_posPart_sub_negPart P Z]
  have hZ_pos : 0 < l1PosPartMean P Z := by
    have hnorm : 0 < ‖Z‖ := norm_pos_iff.mpr hZ_ne
    rw [l1Norm_eq_posPart_add_negPart] at hnorm; linarith
  let lam := (|x| + negPart x + 1) / l1PosPartMean P Z
  have hlam_pos : 0 < lam := div_pos (by linarith [abs_nonneg x, negPart_nonneg x]) hZ_pos
  refine ⟨lam, hlam_pos, ?_⟩
  have hdecomp : lam • X - l1Const P (l1Mean P (lam • X) + x) =
      lam • (Z - l1Const P (x / lam)) := by
    dsimp only [Z]
    rw [l1Mean_smul, l1Const_add, l1Const_eq_smul_one P (lam * l1Mean P X),
      l1Const_eq_smul_one P (l1Mean P X), l1Const_eq_smul_one P x,
      l1Const_eq_smul_one P (x / lam)]
    have hmul : lam * (x / lam) = x := mul_div_cancel₀ x hlam_pos.ne'
    calc lam • X - ((lam * l1Mean P X) • l1Const P 1 + x • l1Const P 1)
        = lam • X - ((lam * l1Mean P X) • l1Const P 1 + (lam * (x / lam)) • l1Const P 1) := by
          rw [hmul]
      _ = lam • (X - l1Mean P X • l1Const P 1 - (x / lam) • l1Const P 1) := by module
  have hlip : l1PosPartMean P Z - l1PosPartMean P (Z - l1Const P (x / lam)) ≤ |x| / lam := by
    have hdist := (lipschitzWith_l1PosPartMean P).dist_le_mul Z (Z - l1Const P (x / lam))
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
      sub_sub_cancel, norm_l1Const, abs_div, abs_of_pos hlam_pos] at hdist
    exact (le_abs_self _).trans hdist
  have hmul_lip : lam * l1PosPartMean P Z - lam * l1PosPartMean P (Z - l1Const P (x / lam)) ≤
      |x| := by
    have h1 := mul_le_mul_of_nonneg_left hlip hlam_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hlam_pos.ne'] at h1; exact h1
  have hlam_prod : lam * l1PosPartMean P Z = |x| + negPart x + 1 := div_mul_cancel₀ _ hZ_pos.ne'
  rw [bmqDeviation_apply, hdecomp, l1PosPartMean_smul_of_nonneg P hlam_pos.le]
  linarith

/-- The biased mean `S_x(X) = x + 𝔼[X]` belongs to the error projection argmin set
`{C | IsMinOn (fun c ↦ E_x(X - c)) Set.univ C}` for every `x : ℝ` and `X : Lp ℝ 1 P`. -/
theorem bmqStatistic_mem_argmin_bmqError [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqStatistic P x X ∈
      {C : ℝ | IsMinOn (fun c : ℝ ↦ bmqError P x (X - l1Const P c)) Set.univ C} := by
  rw [Set.mem_ofPred_eq, isMinOn_univ_iff]; intro c
  rw [bmqError_bmqStatistic]; exact bmqDeviation_le_bmqError_sub_const P x X c

/-- **Subregularity of the Biased Mean Quadrangle** (Proposition 3.1,
`main.tex:660-694`): for any `x : ℝ`, `(R_x, D_x, V_x, E_x)` with the error-argmin statistic set
`{C | IsMinOn (fun c ↦ E_x(X - c)) Set.univ C}` (which always contains `S_x(X) = x + 𝔼[X]` via
`bmqStatistic_mem_argmin_bmqError`) forms a subregular risk quadrangle on `Lp ℝ 1 P`. -/
theorem isSubregularRiskQuadrangle_bmq [IsProbabilityMeasure P] (x : ℝ) :
    IsSubregularRiskQuadrangle P (bmqRisk P x) (bmqDeviation P x) (bmqRegret P x)
      (bmqError P x)
      (fun X ↦ {C : ℝ | IsMinOn (fun c : ℝ ↦ bmqError P x (X - l1Const P c)) Set.univ C}) := by
  have hquad := (isRiskQuadrangle_iff P).mp
    (isRiskQuadrangle_of_proj_center P (isGLB_bmqError_sub_const P x)
      fun X ↦ ⟨bmqRisk_apply P x X, bmqRegret_apply P x X⟩)
  have hmean_lin : ConvexOn ℝ Set.univ (l1Mean P) :=
    ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ by rw [l1Mean_add, l1Mean_smul, l1Mean_smul]; rfl⟩
  rw [isSubregularRiskQuadrangle_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hquad.1, hquad.2.1, hquad.2.2.1, hquad.2.2.2⟩
  · rw [bmqRisk_def]; exact (bmqDeviation_continuous P x).add (lipschitzWith_l1Mean P).continuous
  · rw [bmqRisk_def]; exact (bmqDeviation_convexOn P x).add hmean_lin
  · intro C; rw [bmqRisk_apply, bmqDeviation_l1Const, l1Mean_l1Const, zero_add]
  · intro X; rw [bmqRisk_apply]
    linarith [bmqError_nonneg P x (X - l1Const P (bmqStatistic P x X)),
      bmqError_bmqStatistic P x X]
  · intro X hX; obtain ⟨lam, hlam, hpos⟩ := bmqDeviation_pos_of_ne_const P x hX
    exact ⟨lam, hlam, by rw [bmqRisk_apply]; linarith⟩
  · exact bmqDeviation_continuous P x
  · exact bmqDeviation_convexOn P x
  · exact bmqDeviation_l1Const P x
  · intro X; rw [← bmqError_bmqStatistic P x X]; exact bmqError_nonneg P x _
  · exact fun X hX ↦ bmqDeviation_pos_of_ne_const P x hX
  · rw [bmqRegret_def]; exact (bmqError_continuous P x).add (lipschitzWith_l1Mean P).continuous
  · rw [bmqRegret_def]; exact (bmqError_convexOn P x).add hmean_lin
  · rw [bmqRegret_apply, bmqError_zero_val, l1Mean_zero, add_zero]
  · intro X; rw [bmqRegret_apply]; linarith [bmqError_nonneg P x X]
  · intro X hX; obtain ⟨lam, hlam, hpos⟩ := bmqError_pos_of_ne_zero P x hX
    exact ⟨lam, hlam, by rw [bmqRegret_apply]; linarith⟩
  · exact bmqError_continuous P x
  · exact bmqError_convexOn P x
  · exact bmqError_zero_val P x
  · exact bmqError_nonneg P x
  · exact fun X hX ↦ bmqError_pos_of_ne_zero P x hX

end Proposition31

/-! ### Corollaries 3.2 and 3.3: Mean Quadrangle (`x = 0`) -/

section MeanQuadrangleZero

/-- **Corollary 3.2 (Statistic at `x = 0`)** (`\label{cor mean-upp-sem dev}`, `main.tex:702`):
`S_0(X) = 𝔼[X]`. -/
theorem bmqStatistic_zero (X : Lp ℝ 1 P) : bmqStatistic P 0 X = l1Mean P X := by
  rw [bmqStatistic_apply, zero_add]

/-- **Corollary 3.2 (Upper semideviation at `x = 0`)** (`\label{cor mean-upp-sem dev}`,
`main.tex:710`): `D_0(X) = 𝔼[(X - 𝔼[X])₊]`. -/
theorem bmqDeviation_zero [IsFiniteMeasure P] (X : Lp ℝ 1 P) :
    bmqDeviation P 0 X = l1PosPartMean P (X - l1Const P (l1Mean P X)) := by
  rw [bmqDeviation_apply, add_zero, negPart_zero, sub_zero]

/-- **Corollary 3.2 (Mean-upper-semirisk at `x = 0`)** (`\label{cor mean-upp-sem dev}`,
`main.tex:706`): `R_0(X) = 𝔼[(X - 𝔼[X])₊] + 𝔼[X]`. -/
theorem bmqRisk_zero [IsFiniteMeasure P] (X : Lp ℝ 1 P) :
    bmqRisk P 0 X = l1PosPartMean P (X - l1Const P (l1Mean P X)) + l1Mean P X := by
  rw [bmqRisk_apply, bmqDeviation_zero]

/-- **Corollary 3.2 (Error at `x = 0`)** (`\label{cor mean-upp-sem dev}`, `main.tex:718`):
`E_0(X) = max (𝔼[X₋]) (𝔼[X₊])`. -/
theorem bmqError_zero (X : Lp ℝ 1 P) :
    bmqError P 0 X = max (l1NegPartMean P X) (l1PosPartMean P X) := by
  rw [bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero]

/-- **Corollary 3.2 (Regret at `x = 0`)** (`\label{cor mean-upp-sem dev}`, `main.tex:714`):
`V_0(X) = max (𝔼[X₋]) (𝔼[X₊]) + 𝔼[X]`. -/
theorem bmqRegret_zero (X : Lp ℝ 1 P) :
    bmqRegret P 0 X = max (l1NegPartMean P X) (l1PosPartMean P X) + l1Mean P X := by
  rw [bmqRegret_apply, bmqError_zero]

/-- **Corollary 3.3 (Centered positive and negative partial moments)**
(`\label{cor mean-abs dev}`, `main.tex:731`): `𝔼[(X - 𝔼[X])₊] = 𝔼[(X - 𝔼[X])₋]`. -/
theorem l1PosPartMean_sub_l1Mean_eq_l1NegPartMean [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    l1PosPartMean P (X - l1Const P (l1Mean P X)) =
      l1NegPartMean P (X - l1Const P (l1Mean P X)) := by
  have hmean : l1Mean P (X - l1Const P (l1Mean P X)) = 0 := by
    rw [l1Mean_sub, l1Mean_l1Const, sub_self]
  linarith [l1Mean_eq_posPart_sub_negPart P (X - l1Const P (l1Mean P X))]

/-- **Corollary 3.3 (Half `L¹` central moment)** (`\label{cor mean-abs dev}`, `main.tex:731`):
`𝔼[(X - 𝔼[X])₊] = ‖X - 𝔼[X]‖₁ / 2`. -/
theorem l1PosPartMean_sub_l1Mean_eq_half_norm [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    l1PosPartMean P (X - l1Const P (l1Mean P X)) = ‖X - l1Const P (l1Mean P X)‖ / 2 := by
  linarith [l1Norm_eq_posPart_add_negPart P (X - l1Const P (l1Mean P X)),
    l1PosPartMean_sub_l1Mean_eq_l1NegPartMean P X]

/-- **Corollary 3.3 (`L¹` deviation at `x = 0`)** (`\label{cor mean-abs dev}`, `main.tex:747`):
`D_0(X) = ‖X - 𝔼[X]‖₁ / 2`. -/
theorem bmqDeviation_zero_eq_half_norm [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    bmqDeviation P 0 X = ‖X - l1Const P (l1Mean P X)‖ / 2 := by
  rw [bmqDeviation_zero, l1PosPartMean_sub_l1Mean_eq_half_norm]

/-- **Corollary 3.3 (`L¹` risk at `x = 0`)** (`\label{cor mean-abs dev}`, `main.tex:744`):
`R_0(X) = ‖X - 𝔼[X]‖₁ / 2 + 𝔼[X]`. -/
theorem bmqRisk_zero_eq_half_norm [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    bmqRisk P 0 X = ‖X - l1Const P (l1Mean P X)‖ / 2 + l1Mean P X := by
  rw [bmqRisk_apply, bmqDeviation_zero_eq_half_norm]

/-- **Corollary 3.3 (`L¹` error at `x = 0`)** (`\label{cor mean-abs dev}`, `main.tex:753`):
`E_0(X) = ‖X‖₁ / 2 + |𝔼[X]| / 2`. -/
theorem bmqError_zero_eq_half_norm (X : Lp ℝ 1 P) :
    bmqError P 0 X = ‖X‖ / 2 + |l1Mean P X| / 2 := by
  rw [bmqError_zero, max_eq_half_add_half_abs, l1Norm_eq_posPart_add_negPart,
    l1Mean_eq_posPart_sub_negPart, abs_sub_comm (l1PosPartMean P X) (l1NegPartMean P X)]
  ring

/-- **Corollary 3.3 (`L¹` regret at `x = 0`)** (`\label{cor mean-abs dev}`, `main.tex:750`):
`V_0(X) = ‖X‖₁ / 2 + |𝔼[X]| / 2 + 𝔼[X]`. -/
theorem bmqRegret_zero_eq_half_norm (X : Lp ℝ 1 P) :
    bmqRegret P 0 X = ‖X‖ / 2 + |l1Mean P X| / 2 + l1Mean P X := by
  rw [bmqRegret_apply, bmqError_zero_eq_half_norm]

end MeanQuadrangleZero

end Papers.arxiv_2603_26901
