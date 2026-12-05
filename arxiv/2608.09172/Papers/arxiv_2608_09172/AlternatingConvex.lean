module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, Rakesh Sarkar,
   Sujoy Majumder, and Abhijit Banerjee, "Bohr type inequalities with one parameter for the
   class of self analytic maps on unit disc", arXiv:2608.09172 (v1),
   https://arxiv.org/abs/2608.09172. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BohrInequality.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Alternating-Series and Convex-Combination One-Parameter Bohr Inequalities

Formalization of the one-parameter alternating Bohr inequality and the convex-combination
quadratic Bohr inequality from G. Haldar, R. Sarkar, S. Majumder, and A. Banerjee, *Bohr type
inequalities with one parameter for the class of self analytic maps on unit disc*,
`arXiv:2608.09172v1`, together with the motivating alternating Bohr theorem of
Ali–Barnard–Solynin (2017) surveyed in Section 1.

## Main declarations

* `Complex.bohrAlternatingSum`, `Complex.summable_alternating_norm_taylorCoeffAtZero_mul_pow`,
  `Complex.summable_alternating_norm_taylorCoeffAtZero_succ_mul_pow`: the one-parameter
  alternating Bohr functional $|f(0)| + \lambda \sum_{k=1}^\infty (-1)^k |a_k| r^k$ and its
  radial summability on `Metric.ball (0 : ℂ) 1`.
* `Complex.IsBoundedByOneOnDisc.bohrAlternatingSum_le_one`,
  `Complex.IsUnitDiscSelfMap.bohrAlternatingSum_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_bohrAlternatingSum`: sharp one-sided upper bound
  `bohrAlternatingSum f lam r ≤ 1` for all `0 < lam` and `0 ≤ r ≤ 1 / Real.sqrt (2 * lam + 1)`.
* `Complex.one_lt_abs_bohrAlternatingSum_id_of_one_add_sqrt_two_lt`,
  `Complex.one_lt_abs_bohrAlternatingSum_id_four_one_third`: explicit counterexamples on the
  identity self-map `id : ℂ → ℂ` showing that the two-sided bound
  `|bohrAlternatingSum f lam r| ≤ 1` exceeds `1` at `r = 1 / Real.sqrt (2 * lam + 1)` whenever
  `1 + Real.sqrt 2 < lam`.
* `Complex.IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one`,
  `Complex.IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_abs_bohrAlternatingSum`,
  `Complex.min_inv_sqrt_eq_iff`,
  `Complex.IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two`: sharp
  two-sided alternating Bohr inequality up to radius
  `min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)` for all `0 < lam`, and specialization to
  `1 / Real.sqrt (2 * lam + 1)` on `(0, 1 + Real.sqrt 2]`.
* `Complex.IsBoundedByOneOnDisc.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one`,
  `Complex.IsUnitDiscSelfMap.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one`,
  `Complex.exists_isUnitDiscSelfMap_one_lt_abs_tsum_alternating`: the Ali–Barnard–Solynin (2017)
  sharp alternating Bohr inequality up to `1 / Real.sqrt 3`.
* `Complex.bohrConvexRadius`, `Complex.bohrConvexRadius_mem_Ioo`,
  `Complex.bohrConvexRadius_quad_eq_zero`, `Complex.existsUnique_pos_bohrConvexRadius`,
  `Complex.min_sqrt_bohrConvexRadius_eq`,
  `Complex.IsUnitDiscSelfMap.convex_norm_sq_add_tsum_sq_le_one`,
  `Complex.IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one`,
  `Complex.IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball`: the positive root
  $R_\lambda \in (0, 1)$ of $(9 - 8\lambda) r^2 + 4(1 - \lambda) r - \lambda = 0$ and the
  convex-combination quadratic Bohr inequality.
* `Complex.bohrExtremal_one_half_alternating_convex_benchmark`,
  `Complex.bohrExtremal_one_quarter_alternating_convex_benchmark`: concrete non-constant
  biholomorphic disc automorphisms verifying joint non-vacuity across both regimes of `‖f 0‖`.

## Source correspondence

* `BohrGHRS10.08.26.tex` (`arXiv:2608.09172v1`):
  - Second Theorem F (Ali–Barnard–Solynin, 2017, lines 305–307):
    `Complex.IsBoundedByOneOnDisc.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one`,
    `Complex.IsUnitDiscSelfMap.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_abs_tsum_alternating`.
  - Theorem 1.5 (`\label{t1.7}`, lines 554–556; proof lines 1019–1111):
    `Complex.bohrAlternatingSum`,
    `Complex.IsBoundedByOneOnDisc.bohrAlternatingSum_le_one`,
    `Complex.IsUnitDiscSelfMap.bohrAlternatingSum_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_bohrAlternatingSum`,
    `Complex.one_lt_abs_bohrAlternatingSum_id_of_one_add_sqrt_two_lt`,
    `Complex.one_lt_abs_bohrAlternatingSum_id_four_one_third`,
    `Complex.IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one`,
    `Complex.IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one`,
    `Complex.exists_isUnitDiscSelfMap_one_lt_abs_bohrAlternatingSum`,
    `Complex.min_inv_sqrt_eq_iff`,
    `Complex.IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two`,
    `Complex.IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two`.
  - Theorem 1.7 (`\label{t5}`, lines 570–571; proof lines 1126–1212):
    `Complex.bohrConvexRadius`,
    `Complex.bohrConvexRadius_mem_Ioo`,
    `Complex.bohrConvexRadius_quad_eq_zero`,
    `Complex.existsUnique_pos_bohrConvexRadius`,
    `Complex.bohrConvexRadius_lt_sqrt`,
    `Complex.min_sqrt_bohrConvexRadius_eq`,
    `Complex.IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one`,
    `Complex.IsUnitDiscSelfMap.convex_norm_sq_add_tsum_sq_le_one`,
    `Complex.IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball`.

-/

@[expose] public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2608_09172

/-! ### Section 1: Alternating Bohr Functional and Radial Summability -/

section AlternatingFunctional

/-- The one-parameter alternating Bohr functional
$|f(0)| + \lambda \sum_{k=1}^\infty (-1)^k |a_k| r^k$ of `f : ℂ → ℂ` at parameter `lam` and
radius `r`. -/
noncomputable def bohrAlternatingSum (f : ℂ → ℂ) (lam r : ℝ) : ℝ :=
  ‖f 0‖ + lam * (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1))
/-- Definitional expansion of `Complex.bohrAlternatingSum`. -/
theorem bohrAlternatingSum_def (f : ℂ → ℂ) (lam r : ℝ) :
    bohrAlternatingSum f lam r =
      ‖f 0‖ +
        lam * (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) :=
  rfl
/-- At radius `0`, `bohrAlternatingSum f lam 0 = ‖f 0‖`. -/
@[simp, grind =]
theorem bohrAlternatingSum_zero (f : ℂ → ℂ) (lam : ℝ) : bohrAlternatingSum f lam 0 = ‖f 0‖ := by
  simp [bohrAlternatingSum_def]
/-- Congruence of `bohrAlternatingSum` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem bohrAlternatingSum_congr {f₁ f₂ : ℂ → ℂ} (h : EqOn f₁ f₂ (ball 0 1)) (lam r : ℝ) :
    bohrAlternatingSum f₁ lam r = bohrAlternatingSum f₂ lam r := by
  rw [bohrAlternatingSum_def, bohrAlternatingSum_def, h (mem_ball_self zero_lt_one)]
  simp_rw [taylorCoeffAtZero_congr h]
/-- On the identity map `id : ℂ → ℂ`, `bohrAlternatingSum id lam r = -lam * r`. -/
@[simp, grind =]
theorem bohrAlternatingSum_id (lam r : ℝ) : bohrAlternatingSum id lam r = -lam * r := by
  rw [bohrAlternatingSum_def, show (id : ℂ → ℂ) 0 = 0 from rfl, norm_zero, zero_add]
  have hterm : (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero id (k + 1)‖ * r ^ (k + 1)) =
      fun k : ℕ ↦ if k = 0 then -r else 0 := by
    ext k; rw [taylorCoeffAtZero_id]; rcases k with _ | k <;> simp
  rw [hterm, tsum_ite_eq]; ring
/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and `|r| < 1`, the alternating Maclaurin
series `∑' k, (-1) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k` is summable. -/
theorem summable_alternating_norm_taylorCoeffAtZero_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k :=
  (summable_norm_taylorCoeffAtZero_mul_pow hf (r := -r) (by rwa [abs_neg])).congr fun k ↦ by
    rw [neg_pow]; ring
/-- Shifted (`k + 1`) form of `summable_alternating_norm_taylorCoeffAtZero_mul_pow`. -/
theorem summable_alternating_norm_taylorCoeffAtZero_succ_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) :=
  (summable_nat_add_iff 1).mpr (summable_alternating_norm_taylorCoeffAtZero_mul_pow hf hr)
end AlternatingFunctional

/-! ### Section 2: Sharp Alternating Bohr Inequalities and Parameter Threshold -/

section AlternatingBohr

private lemma taylorCoeffAtZero_eq_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) (k : ℕ) :
    taylorCoeffAtZero f k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) h).mono fun z hz ↦ by
      rw [zero_add]; exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma inv_sqrt_two_mul_add_one_mem_Ioo {lam : ℝ} (hlam : 0 < lam) :
    1 / Real.sqrt (2 * lam + 1) ∈ Ioo 0 1 := by
  have hgt1 : 1 < 2 * lam + 1 := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt (2 * lam + 1) := by simpa using Real.sqrt_lt_sqrt zero_le_one hgt1
  exact ⟨by positivity, (div_lt_one (zero_lt_one.trans hsqrt_gt1)).mpr hsqrt_gt1⟩

private lemma two_mul_add_one_mul_sq_le_one {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / Real.sqrt (2 * lam + 1)) :
    (2 * lam + 1) * r ^ 2 ≤ 1 := by
  have hpos : 0 < 2 * lam + 1 := by positivity
  have hsq : r ^ 2 ≤ (1 / Real.sqrt (2 * lam + 1)) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  rw [div_pow, one_pow, Real.sq_sqrt hpos.le, le_div_iff₀ hpos] at hsq; linarith

/-- **One-sided alternating Bohr upper bound** for `IsBoundedByOneOnDisc`: for every `0 < lam` and
`0 ≤ r ≤ 1 / Real.sqrt (2 * lam + 1)`, `bohrAlternatingSum f lam r ≤ 1`. -/
theorem IsBoundedByOneOnDisc.bohrAlternatingSum_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / Real.sqrt (2 * lam + 1)) :
    bohrAlternatingSum f lam r ≤ 1 := by
  have hr1 : r < 1 := hr.trans_lt (inv_sqrt_two_mul_add_one_mem_Ioo hlam).2
  have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have hr_bound : (2 * lam + 1) * r ^ 2 ≤ 1 := two_mul_add_one_mul_sq_le_one hlam hr0 hr
  set x : ℝ := ‖f 0‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x ≤ 1 := hf.norm_apply_zero_le_one
  let u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)
  let v : ℕ → ℝ := fun k ↦ if Even (k + 1) then (1 - x ^ 2) * r ^ (k + 1) else 0
  have hu_sum : Summable u :=
    summable_alternating_norm_taylorCoeffAtZero_succ_mul_pow hf.1 (by rwa [abs_of_nonneg hr0])
  have hv_even : (fun m : ℕ ↦ v (2 * m)) = fun _ ↦ 0 := by ext m; simp [v]
  have hv_odd : (fun m : ℕ ↦ v (2 * m + 1)) = fun m : ℕ ↦ ((1 - x ^ 2) * r ^ 2) * (r ^ 2) ^ m := by
    ext m
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    simp only [v, hev, ↓reduceIte]
    rw [show 2 * m + 1 + 1 = 2 + 2 * m by omega, pow_add, pow_mul]; ring
  have hv_odd_sum : Summable fun m : ℕ ↦ v (2 * m + 1) :=
    hv_odd ▸ (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left ((1 - x ^ 2) * r ^ 2)
  have hv_even_sum : Summable fun m : ℕ ↦ v (2 * m) := hv_even ▸ summable_zero
  have hv_sum : Summable v := hv_even_sum.even_add_odd hv_odd_sum
  have huv : ∀ k : ℕ, u k ≤ v k := fun k ↦ by
    dsimp only [u, v]
    split_ifs with hev
    · rw [hev.neg_one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right (hf.norm_taylorCoeffAtZero_le (by omega)) (pow_nonneg hr0 _)
    · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow, neg_one_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
  have hv_tsum : ∑' k : ℕ, v k = (1 - x ^ 2) * r ^ 2 / (1 - r ^ 2) := by
    rw [← tsum_even_add_odd hv_even_sum hv_odd_sum, hv_even, hv_odd, tsum_zero, zero_add,
      tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt, div_eq_mul_inv]
  have htsum_le : ∑' k : ℕ, u k ≤ (1 - x ^ 2) * r ^ 2 / (1 - r ^ 2) :=
    hv_tsum ▸ hu_sum.tsum_le_tsum huv hv_sum
  have hden : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_lt
  rw [bohrAlternatingSum_def]
  have hstep1 : x + lam * (∑' k : ℕ, u k) ≤ x + lam * ((1 - x ^ 2) * r ^ 2 / (1 - r ^ 2)) :=
    add_le_add_right (mul_le_mul_of_nonneg_left htsum_le hlam.le) x
  have hident : x + lam * ((1 - x ^ 2) * r ^ 2 / (1 - r ^ 2)) - 1 =
      (1 - x) * (((1 + x) * lam + 1) * r ^ 2 - 1) / (1 - r ^ 2) := by
    field_simp [hden.ne']; ring
  have hfac : ((1 + x) * lam + 1) * r ^ 2 - 1 ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (mul_nonneg hlam.le (sq_nonneg r))]
  have hquot : (1 - x) * (((1 + x) * lam + 1) * r ^ 2 - 1) / (1 - r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) hfac)
      hden.le
  linarith
/-- **One-sided alternating Bohr upper bound** for `IsUnitDiscSelfMap`: for every `0 < lam` and
`0 ≤ r ≤ 1 / Real.sqrt (2 * lam + 1)`, `bohrAlternatingSum f lam r ≤ 1`. -/
theorem IsUnitDiscSelfMap.bohrAlternatingSum_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / Real.sqrt (2 * lam + 1)) :
    bohrAlternatingSum f lam r ≤ 1 :=
  IsBoundedByOneOnDisc.bohrAlternatingSum_le_one hf.isBoundedByOneOnDisc hlam hr0 hr

private lemma isUnitDiscSelfMap_neg {f : ℂ → ℂ} (hf : IsUnitDiscSelfMap f) :
    IsUnitDiscSelfMap (fun z ↦ -f z) := by
  rw [isUnitDiscSelfMap_iff] at hf ⊢
  exact ⟨hf.1.neg, fun z hz ↦ by simpa using hf.2 hz⟩
/-- **Sharpness of `1 / Real.sqrt (2 * lam + 1)` for the upper bound**: for every `0 < lam` and
`1 / Real.sqrt (2 * lam + 1) < r < 1`, there exists a holomorphic unit-disc self-map `f` with
`1 < bohrAlternatingSum f lam r`. -/
theorem exists_isUnitDiscSelfMap_one_lt_bohrAlternatingSum {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 1 / Real.sqrt (2 * lam + 1) < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 < bohrAlternatingSum f lam r := by
  have hinv := inv_sqrt_two_mul_add_one_mem_Ioo hlam
  have hr_pos : 0 < r := hinv.1.trans hr0
  have h2lam_pos : 0 < 2 * lam + 1 := by positivity
  have hr_sq_gt : 1 < (2 * lam + 1) * r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hr0 hinv.1.le two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt h2lam_pos.le, div_lt_iff₀ h2lam_pos] at hsq; linarith
  let P : ℝ → ℝ := fun a ↦ lam * (1 + a) * r ^ 2 - (1 - a * r ^ 2)
  have hP_cont : ContinuousAt P 1 := Continuous.continuousAt (by fun_prop)
  have hP1 : 0 < P 1 := by dsimp only [P]; linarith
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨a, ⟨ha0, ha1⟩, hPa⟩ := hne.nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hP_cont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hP1))
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha0.le]; exact ha1
  let g : ℂ → ℂ := fun z ↦ -bohrExtremal a (z ^ 2)
  have hg_self : IsUnitDiscSelfMap g :=
    isUnitDiscSelfMap_neg ((isUnitDiscSelfMap_bohrExtremal ha_abs).comp_pow (by decide : 1 ≤ 2))
  refine ⟨g, hg_self, ?_⟩
  have hg_coeff : ∀ k : ℕ,
      taylorCoeffAtZero g k =
        if Even k then -taylorCoeffAtZero (bohrExtremal a) (k / 2) else 0 := fun k ↦ by
    refine taylorCoeffAtZero_eq_of_hasSum_ball (f := g)
      (c := fun n ↦ if Even n then -taylorCoeffAtZero (bohrExtremal a) (n / 2) else 0)
      (fun z hz ↦ ?_) k
    have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hsum_sq : HasSum
        (fun m : ℕ ↦ -taylorCoeffAtZero (bohrExtremal a) m * z ^ (2 * m)) (g z) :=
      ((hasSum_taylorCoeffAtZero_mul_pow (isUnitDiscSelfMap_bohrExtremal ha_abs).1 hz2).neg
        ).congr_fun fun m ↦ by rw [pow_mul]; ring
    refine ((mul_right_injective₀ (by decide : 2 ≠ 0)).hasSum_iff ?_).mp
      (hsum_sq.congr_fun fun m ↦ ?_)
    · intro j hj
      have hnot : ¬ Even j := fun ⟨m, hm⟩ ↦ hj ⟨m, by dsimp only; omega⟩
      simp [hnot]
    · have hev : Even (2 * m) := ⟨m, by omega⟩
      simp [hev]
  have hg0 : ‖g 0‖ = a := by
    simp only [g, zero_pow two_ne_zero, bohrExtremal_apply_zero, norm_neg,
      Complex.norm_of_nonneg ha0.le]
  let w : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero g (k + 1)‖ * r ^ (k + 1)
  have hw_even : (fun m : ℕ ↦ w (2 * m)) = fun _ ↦ 0 := by
    ext m; have hnot : ¬ Even (2 * m + 1) := by simp
    simp [w, hg_coeff, hnot]
  have hw_odd : (fun m : ℕ ↦ w (2 * m + 1)) =
      fun m : ℕ ↦ ((1 - a ^ 2) * r ^ 2) * (a * r ^ 2) ^ m := by
    ext m
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp only [w, hg_coeff, hev, ↓reduceIte, hdiv, hev.neg_one_pow, one_mul, norm_neg,
      norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩ m]
    rw [show 2 * m + 1 + 1 = 2 + 2 * m by omega, pow_add, pow_mul, mul_pow]; ring
  have har2_lt : a * r ^ 2 < 1 :=
    (mul_le_of_le_one_right ha0.le (pow_lt_one₀ hr_pos.le hr1 two_ne_zero).le).trans_lt ha1
  have hw_even_sum : Summable fun m : ℕ ↦ w (2 * m) := hw_even ▸ summable_zero
  have hw_odd_sum : Summable fun m : ℕ ↦ w (2 * m + 1) :=
    hw_odd ▸ (summable_geometric_of_lt_one (mul_nonneg ha0.le (sq_nonneg r)) har2_lt).mul_left
      ((1 - a ^ 2) * r ^ 2)
  have hw_tsum : ∑' k : ℕ, w k = (1 - a ^ 2) * r ^ 2 / (1 - a * r ^ 2) := by
    rw [← tsum_even_add_odd hw_even_sum hw_odd_sum, hw_even, hw_odd, tsum_zero, zero_add,
      tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha0.le (sq_nonneg r)) har2_lt,
      div_eq_mul_inv]
  rw [bohrAlternatingSum_def, hg0, show (∑' k : ℕ,
      (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero g (k + 1)‖ * r ^ (k + 1)) = ∑' k : ℕ, w k from rfl,
    hw_tsum]
  have hden : 0 < 1 - a * r ^ 2 := sub_pos.mpr har2_lt
  have hident : a + lam * ((1 - a ^ 2) * r ^ 2 / (1 - a * r ^ 2)) - 1 =
      (1 - a) * P a / (1 - a * r ^ 2) := by
    dsimp only [P]; field_simp [hden.ne']; ring
  linarith [div_pos (mul_pos (sub_pos.mpr ha1) hPa) hden]

/-- **Counterexample on `(1 + Real.sqrt 2, ∞)`**: for every `lam > 1 + Real.sqrt 2`, the identity
disc self-map `id : ℂ → ℂ` satisfies `1 < |bohrAlternatingSum id lam (1 / Real.sqrt (2 * lam + 1))|`
at the radius `1 / Real.sqrt (2 * lam + 1) ∈ (0, 1)`. -/
theorem one_lt_abs_bohrAlternatingSum_id_of_one_add_sqrt_two_lt {lam : ℝ}
    (hlam : 1 + Real.sqrt 2 < lam) :
    IsUnitDiscSelfMap id ∧ 1 / Real.sqrt (2 * lam + 1) ∈ Ioo 0 1 ∧
      1 < |bohrAlternatingSum id lam (1 / Real.sqrt (2 * lam + 1))| := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hlam_pos : 0 < lam := by linarith
  have hinv := inv_sqrt_two_mul_add_one_mem_Ioo hlam_pos
  refine ⟨isUnitDiscSelfMap_id, hinv, ?_⟩
  rw [bohrAlternatingSum_id, neg_mul, abs_neg,
    abs_of_pos (mul_pos hlam_pos hinv.1), mul_one_div]
  have hsqrt_pos : 0 < Real.sqrt (2 * lam + 1) := by positivity
  rw [one_lt_div hsqrt_pos, ← sq_lt_sq₀ hsqrt_pos.le hlam_pos.le, Real.sq_sqrt (by positivity)]
  have hsq : (Real.sqrt 2) ^ 2 < (lam - 1) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) hs2_pos.le two_ne_zero
  rw [Real.sq_sqrt zero_le_two] at hsq; linarith
/-- Concrete counterexample at `lam = 4` and `r = 1 / 3 = 1 / Real.sqrt (2 * 4 + 1)`: the identity
disc self-map `id : ℂ → ℂ` gives `|bohrAlternatingSum id 4 (1 / 3)| = 4 / 3 > 1`. -/
theorem one_lt_abs_bohrAlternatingSum_id_four_one_third :
    IsUnitDiscSelfMap id ∧ 1 / Real.sqrt (2 * 4 + 1) = (1 / 3 : ℝ) ∧
      |bohrAlternatingSum id 4 (1 / 3)| = 4 / 3 ∧ 1 < |bohrAlternatingSum id 4 (1 / 3)| := by
  have hsqrt9 : Real.sqrt (2 * 4 + 1) = 3 := by
    rw [show (2 * 4 + 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have habs : |bohrAlternatingSum id 4 (1 / 3)| = 4 / 3 := by rw [bohrAlternatingSum_id]; norm_num
  exact ⟨isUnitDiscSelfMap_id, by rw [hsqrt9], habs, by linarith⟩

private lemma tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hsa : Summable fun k ↦ a k ^ 2) (hsb : Summable fun k ↦ b k ^ 2) :
    ∑' k : ℕ, a k * b k ≤ Real.sqrt (∑' k : ℕ, a k ^ 2) * Real.sqrt (∑' k : ℕ, b k ^ 2) := by
  have hfin : ∀ s : Finset ℕ,
      ∑ k ∈ s, a k * b k ≤ Real.sqrt (∑' k : ℕ, a k ^ 2) * Real.sqrt (∑' k : ℕ, b k ^ 2) :=
    fun s ↦ (Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans <|
      mul_le_mul (hsa.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
        (hsb.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _)).trans_eq
      (Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _) _)
  exact (summable_of_sum_le (fun k ↦ mul_nonneg (ha k) (hb k)) hfin).tsum_le_of_sum_le hfin

private lemma tsum_odd_norm_taylorCoeffAtZero_mul_pow_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) :
    ∑' m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ * u ^ m ≤ 1 := by
  have hc_le : ∀ m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ ≤ 1 := fun m ↦
    (hf.norm_taylorCoeffAtZero_le (by omega)).trans (sub_le_self 1 (sq_nonneg _))
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun m ↦ taylorCoeffAtZero f (2 * m + 1)
  have hrad : (1 : ENNReal) ≤ p.radius := by
    exact_mod_cast p.le_radius_of_bound 1 (r := 1) fun m ↦ by simp [p, hc_le m]
  have hp : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have heball : Metric.eball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext w
    rw [Metric.mem_eball, edist_dist, dist_zero_right, mem_ball_zero_iff,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  let H : ℂ → ℂ := p.sum
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := heball ▸ hp.analyticOnNhd.differentiableOn
  have hH_hasSum : ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ taylorCoeffAtZero f (2 * m + 1) * w ^ m) (H w) := fun w hw ↦ by
    simpa [H, p, zero_add, smul_eq_mul, mul_comm] using hp.hasSum (heball.symm ▸ hw)
  have hH_coeff : ∀ m : ℕ, taylorCoeffAtZero H m = taylorCoeffAtZero f (2 * m + 1) :=
    taylorCoeffAtZero_eq_of_hasSum_ball hH_hasSum
  let g : ℂ → ℂ := fun z ↦ 2⁻¹ * (f z - f (-z))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (hf.1.sub
      (hf.1.comp differentiable_neg.differentiableOn fun z hz ↦ by simpa using hz)).const_mul 2⁻¹
  have hg0 : g 0 = 0 := by simp [g]
  have hg_maps : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun z hz ↦ by
    rw [hg0, mem_closedBall_zero_iff, norm_mul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num]
    have h1 := hf.norm_le_one hz
    have h2 := hf.norm_le_one (show -z ∈ ball 0 1 by simpa using hz)
    linarith [norm_sub_le (f z) (f (-z))]
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1, z * H (z ^ 2) = g z := fun z hz ↦ by
    have hz2 : z ^ 2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hlhs : HasSum (fun m : ℕ ↦ taylorCoeffAtZero f (2 * m + 1) * z ^ (2 * m + 1))
        (z * H (z ^ 2)) :=
      ((hH_hasSum (z ^ 2) hz2).mul_left z).congr_fun fun m ↦ by
        rw [ ← pow_mul, pow_succ']; ring
    have hrhs_all : HasSum
        (fun k : ℕ ↦ 2⁻¹ * (taylorCoeffAtZero f k * z ^ k - taylorCoeffAtZero f k * (-z) ^ k))
        (g z) :=
      ((hasSum_taylorCoeffAtZero_mul_pow hf.1 hz).sub
        (hasSum_taylorCoeffAtZero_mul_pow hf.1 (by simpa using hz))).mul_left 2⁻¹
    have hinj : Function.Injective fun m : ℕ ↦ 2 * m + 1 := fun m₁ m₂ h ↦ by dsimp only at h; omega
    have hrhs : HasSum (fun m : ℕ ↦ taylorCoeffAtZero f (2 * m + 1) * z ^ (2 * m + 1)) (g z) := by
      refine (hinj.hasSum_iff ?_).mpr hrhs_all |>.congr_fun fun m ↦ ?_
      · intro k hk
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have hev : Even (2 * m) := ⟨m, by omega⟩
          rw [hev.neg_pow, sub_self, mul_zero]
        · exact absurd ⟨m, rfl⟩ hk
      · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
        dsimp only [Function.comp_apply]
        rw [hodd.neg_pow]; ring
    exact hlhs.unique hrhs
  have hH_maps : MapsTo H (ball 0 1) (closedBall 0 1) := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    by_cases hw0 : w = 0
    · rw [hw0, ← taylorCoeffAtZero_zero H, hH_coeff 0]; exact hc_le 0
    · have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      let z : ℂ := Complex.exp (Complex.log w / 2)
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hz2 : z ^ 2 = w := by
        rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hw0]
      have hz_mem : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_exp, ← Complex.ofReal_ofNat, Complex.div_ofReal_re,
          Complex.log_re, Real.exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr hw0) hw_lt) zero_lt_two
      have hdslope : z * dslope g 0 z = g z := by simpa [hg0] using sub_smul_dslope g 0 z
      have hHz : H w = dslope g 0 z :=
        mul_left_cancel₀ hz_ne (by rw [← hz2, hg_eq z hz_mem, hdslope])
      rw [hHz]
      exact (Complex.norm_dslope_le_div_of_mapsTo_ball hg_diff hg_maps hz_mem).trans_eq (div_one 1)
  have hH_bohr : IsBoundedByOneOnDisc H := isBoundedByOneOnDisc_iff.mpr ⟨hH_diff, hH_maps⟩
  have hmaj := hH_bohr.bohrMajorant_le_one hu0 hu3
  rwa [bohrMajorant_def, show (fun m : ℕ ↦ ‖taylorCoeffAtZero H m‖ * u ^ m) =
    fun m : ℕ ↦ ‖taylorCoeffAtZero f (2 * m + 1)‖ * u ^ m from funext fun m ↦ by rw [hH_coeff]]
    at hmaj

private lemma mul_tsum_odd_le_one {f : ℂ → ℂ} (hf : IsBoundedByOneOnDisc f) {lam r : ℝ}
    (hlam : 0 < lam) (hr0 : 0 ≤ r) (hr : r ≤ min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)) :
    lam * (∑' m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ * r ^ (2 * m + 1)) ≤ 1 := by
  have hr_sqrt : r ≤ 1 / Real.sqrt (2 * lam + 1) := hr.trans (min_le_left _ _)
  have hr_inv : r ≤ 1 / lam := hr.trans (min_le_right _ _)
  have hr1 : r < 1 := hr_sqrt.trans_lt (inv_sqrt_two_mul_add_one_mem_Ioo hlam).2
  have hr_bound : (2 * lam + 1) * r ^ 2 ≤ 1 := two_mul_add_one_mul_sq_le_one hlam hr0 hr_sqrt
  rcases le_or_gt lam 1 with hlam1 | hlam1
  · have hr4_lt : r ^ 4 < 1 := pow_lt_one₀ hr0 hr1 (by decide)
    have hinj : Function.Injective fun m : ℕ ↦ 2 * m + 1 := fun m₁ m₂ h ↦ by dsimp only at h; omega
    have hsa : Summable fun m : ℕ ↦ ‖taylorCoeffAtZero f (2 * m + 1)‖ ^ 2 :=
      hf.summable_norm_taylorCoeffAtZero_sq.comp_injective hinj
    have hsa_le : ∑' m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ ^ 2 ≤ 1 :=
      (hsa.tsum_le_of_sum_le fun s ↦ by
        rw [← Finset.sum_image (f := fun k ↦ ‖taylorCoeffAtZero f k‖ ^ 2)
          (fun m₁ _ m₂ _ h ↦ hinj h)]
        exact hf.summable_norm_taylorCoeffAtZero_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans
        hf.tsum_norm_taylorCoeffAtZero_sq_le_one
    have hsb_eq : (fun m : ℕ ↦ (r ^ (2 * m + 1)) ^ 2) = fun m : ℕ ↦ r ^ 2 * (r ^ 4) ^ m := by
      ext m; rw [← pow_mul, show (2 * m + 1) * 2 = 2 + 4 * m by omega, pow_add, pow_mul]
    have hsb : Summable fun m : ℕ ↦ (r ^ (2 * m + 1)) ^ 2 :=
      hsb_eq.symm ▸ (summable_geometric_of_lt_one (by positivity) hr4_lt).mul_left (r ^ 2)
    have hcs := tsum_mul_le_sqrt_tsum_sq_mul_sqrt_tsum_sq (fun _ ↦ norm_nonneg _)
      (fun _ ↦ pow_nonneg hr0 _) hsa hsb
    rw [hsb_eq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr4_lt,
      ← div_eq_mul_inv] at hcs
    have hsqrt1 : Real.sqrt (∑' m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr hsa_le
    have hprod_le : ∑' m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ * r ^ (2 * m + 1) ≤
        Real.sqrt (r ^ 2 / (1 - r ^ 4)) :=
      hcs.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt1).trans_eq (by ring))
    have hden4 : 0 < 1 - r ^ 4 := sub_pos.mpr hr4_lt
    have hquad : lam ^ 2 * r ^ 2 ≤ 1 - r ^ 4 := by
      have hr2_le1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1.le
      nlinarith [mul_nonneg hlam.le (sub_nonneg.mpr hlam1),
        mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr2_le1)]
    have hlam_sqrt : lam * Real.sqrt (r ^ 2 / (1 - r ^ 4)) ≤ 1 := by
      rw [← Real.sqrt_sq hlam.le, ← Real.sqrt_mul (sq_nonneg lam), Real.sqrt_le_one,
        mul_div_assoc', div_le_one hden4]
      exact hquad
    exact (mul_le_mul_of_nonneg_left hprod_le hlam.le).trans hlam_sqrt
  · have hr2_le : r ^ 2 ≤ 1 / 3 := by nlinarith
    have hlamr : lam * r ≤ 1 := (le_div_iff₀' hlam).mp hr_inv
    have hrew : (fun m : ℕ ↦ ‖taylorCoeffAtZero f (2 * m + 1)‖ * r ^ (2 * m + 1)) =
        fun m : ℕ ↦ r * (‖taylorCoeffAtZero f (2 * m + 1)‖ * (r ^ 2) ^ m) := by
      ext m; rw [← pow_mul, pow_succ']; ring
    rw [hrew, tsum_mul_left, ← mul_assoc]
    have hodd := tsum_odd_norm_taylorCoeffAtZero_mul_pow_le_one hf (sq_nonneg r) hr2_le
    exact (mul_le_of_le_one_right (mul_nonneg hlam.le hr0) hodd).trans hlamr

/-- **Sharp two-sided alternating Bohr inequality** for `IsBoundedByOneOnDisc`: for every
`0 < lam` and `0 ≤ r ≤ min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)`,
`|bohrAlternatingSum f lam r| ≤ 1`. -/
theorem IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr : r ≤ min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)) :
    |bohrAlternatingSum f lam r| ≤ 1 := by
  refine abs_le.mpr
    ⟨?_, IsBoundedByOneOnDisc.bohrAlternatingSum_le_one hf hlam hr0 (hr.trans (min_le_left _ _))⟩
  have hr1 : r < 1 :=
    (hr.trans (min_le_left _ _)).trans_lt (inv_sqrt_two_mul_add_one_mem_Ioo hlam).2
  let u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * ‖taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)
  have hu_sum : Summable u :=
    summable_alternating_norm_taylorCoeffAtZero_succ_mul_pow hf.1 (by rwa [abs_of_nonneg hr0])
  have hu_even_sum : Summable fun m : ℕ ↦ u (2 * m) :=
    hu_sum.comp_injective fun m₁ m₂ h ↦ by omega
  have hu_odd_sum : Summable fun m : ℕ ↦ u (2 * m + 1) :=
    hu_sum.comp_injective fun m₁ m₂ h ↦ by omega
  have hu_even_eq : (fun m : ℕ ↦ u (2 * m)) =
      fun m : ℕ ↦ -(‖taylorCoeffAtZero f (2 * m + 1)‖ * r ^ (2 * m + 1)) := by
    ext m; have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [u, hodd.neg_one_pow]; ring
  have hu_odd_nonneg : 0 ≤ ∑' m : ℕ, u (2 * m + 1) :=
    tsum_nonneg fun m ↦ by
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp only [u, hev.neg_one_pow, one_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  have htsum_ge : -(∑' m : ℕ, ‖taylorCoeffAtZero f (2 * m + 1)‖ * r ^ (2 * m + 1)) ≤
      ∑' k : ℕ, u k := by
    rw [← tsum_even_add_odd hu_even_sum hu_odd_sum, hu_even_eq, tsum_neg]; linarith
  have hmul_ge : -1 ≤ lam * (∑' k : ℕ, u k) := by
    linarith [mul_le_mul_of_nonneg_left htsum_ge hlam.le, mul_tsum_odd_le_one hf hlam hr0 hr]
  rw [bohrAlternatingSum_def]; linarith [norm_nonneg (f 0)]
/-- **Sharp two-sided alternating Bohr inequality** for `IsUnitDiscSelfMap`: for every `0 < lam`
and `0 ≤ r ≤ min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)`, `|bohrAlternatingSum f lam r| ≤ 1`. -/
theorem IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 ≤ r)
    (hr : r ≤ min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)) :
    |bohrAlternatingSum f lam r| ≤ 1 :=
  IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one hf.isBoundedByOneOnDisc hlam hr0 hr
/-- **Sharpness of `min (1 / Real.sqrt (2 * lam + 1)) (1 / lam)`** for every `0 < lam`: whenever
`min (1 / Real.sqrt (2 * lam + 1)) (1 / lam) < r < 1`, there exists a holomorphic unit-disc
self-map `f` with `1 < |bohrAlternatingSum f lam r|`. -/
theorem exists_isUnitDiscSelfMap_one_lt_abs_bohrAlternatingSum {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : min (1 / Real.sqrt (2 * lam + 1)) (1 / lam) < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧ 1 < |bohrAlternatingSum f lam r| := by
  rcases le_total (1 / Real.sqrt (2 * lam + 1)) (1 / lam) with hle | hle
  · rw [min_eq_left hle] at hr0
    obtain ⟨f, hf, hlt⟩ := exists_isUnitDiscSelfMap_one_lt_bohrAlternatingSum hlam hr0 hr1
    exact ⟨f, hf, hlt.trans_le (le_abs_self _)⟩
  · rw [min_eq_right hle] at hr0
    have hr_pos : 0 < r := (div_pos zero_lt_one hlam).trans hr0
    have hgt : 1 < lam * r := by linarith [(div_lt_iff₀ hlam).mp hr0]
    refine ⟨id, isUnitDiscSelfMap_id, ?_⟩
    rw [bohrAlternatingSum_id, neg_mul, abs_neg, abs_of_pos (mul_pos hlam hr_pos)]; exact hgt
/-- For `0 < lam`, `min (1 / Real.sqrt (2 * lam + 1)) (1 / lam) = 1 / Real.sqrt (2 * lam + 1)`
holds if and only if `lam ≤ 1 + Real.sqrt 2`. -/
theorem min_inv_sqrt_eq_iff {lam : ℝ} (hlam : 0 < lam) :
    min (1 / Real.sqrt (2 * lam + 1)) (1 / lam) = 1 / Real.sqrt (2 * lam + 1) ↔
      lam ≤ 1 + Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt (2 * lam + 1) := by positivity
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [min_eq_left_iff, one_div_le_one_div hsqrt_pos hlam,
    ← sq_le_sq₀ hlam.le hsqrt_pos.le, Real.sq_sqrt (by positivity)]
  constructor
  · intro hsq
    by_contra hgt; push Not at hgt
    have hsq2 : (Real.sqrt 2) ^ 2 < (lam - 1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hs2_pos.le two_ne_zero
    rw [Real.sq_sqrt zero_le_two] at hsq2; linarith
  · intro hle
    have hs2_gt1 : 1 < Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have habs : |lam - 1| ≤ Real.sqrt 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq2 : (lam - 1) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [← sq_abs (lam - 1)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.sq_sqrt zero_le_two] at hsq2; linarith
/-- Specialization of the two-sided alternating Bohr inequality to `0 < lam ≤ 1 + Real.sqrt 2` for
`IsBoundedByOneOnDisc`, where the sharp radius simplifies to `1 / Real.sqrt (2 * lam + 1)`. -/
theorem IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam r : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ≤ 1 + Real.sqrt 2) (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt (2 * lam + 1)) :
    |bohrAlternatingSum f lam r| ≤ 1 :=
  IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one hf hlam0 hr0
    (by rwa [(min_inv_sqrt_eq_iff hlam0).mpr hlam])
/-- Specialization of the two-sided alternating Bohr inequality to `0 < lam ≤ 1 + Real.sqrt 2` for
`IsUnitDiscSelfMap`, where the sharp radius simplifies to `1 / Real.sqrt (2 * lam + 1)`. -/
theorem IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam r : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ≤ 1 + Real.sqrt 2) (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt (2 * lam + 1)) :
    |bohrAlternatingSum f lam r| ≤ 1 :=
  IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two
    hf.isBoundedByOneOnDisc hlam0 hlam hr0 hr
/-- **Ali–Barnard–Solynin alternating Bohr inequality (2017)** for `IsBoundedByOneOnDisc`: for
`0 ≤ r ≤ 1 / Real.sqrt 3`, `|∑' k, (-1) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k| ≤ 1`. -/
theorem IsBoundedByOneOnDisc.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt 3) :
    |∑' k : ℕ, (-1 : ℝ) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k| ≤ 1 := by
  have hr_alt : r ≤ 1 / Real.sqrt (2 * 1 + 1) := by
    simpa only [show (2 * 1 + 1 : ℝ) = 3 by norm_num] using hr
  have hr1 : r < 1 := hr_alt.trans_lt (inv_sqrt_two_mul_add_one_mem_Ioo zero_lt_one).2
  have hs := summable_alternating_norm_taylorCoeffAtZero_mul_pow hf.1 (by rwa [abs_of_nonneg hr0])
  rw [hs.tsum_eq_zero_add]
  simpa [bohrAlternatingSum_def] using
    IsBoundedByOneOnDisc.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two hf zero_lt_one
      (by linarith [Real.sqrt_nonneg 2]) hr0 hr_alt
/-- **Ali–Barnard–Solynin alternating Bohr inequality (2017)** for `IsUnitDiscSelfMap`: for
`0 ≤ r ≤ 1 / Real.sqrt 3`, `|∑' k, (-1) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k| ≤ 1`. -/
theorem IsUnitDiscSelfMap.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / Real.sqrt 3) :
    |∑' k : ℕ, (-1 : ℝ) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k| ≤ 1 :=
  IsBoundedByOneOnDisc.abs_tsum_alternating_norm_taylorCoeffAtZero_le_one
    hf.isBoundedByOneOnDisc hr0 hr
/-- **Sharpness of `1 / Real.sqrt 3` in the Ali–Barnard–Solynin alternating Bohr inequality**: for
every `1 / Real.sqrt 3 < r < 1`, there exists a holomorphic unit-disc self-map `f` with
`1 < |∑' k, (-1) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k|`. -/
theorem exists_isUnitDiscSelfMap_one_lt_abs_tsum_alternating {r : ℝ}
    (hr0 : 1 / Real.sqrt 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsUnitDiscSelfMap f ∧
      1 < |∑' k : ℕ, (-1 : ℝ) ^ k * ‖taylorCoeffAtZero f k‖ * r ^ k| := by
  have hmin : min (1 / Real.sqrt (2 * (1 : ℝ) + 1)) (1 / 1) = 1 / Real.sqrt 3 := by
    rw [(min_inv_sqrt_eq_iff zero_lt_one).mpr (by linarith [Real.sqrt_nonneg 2])]; norm_num
  obtain ⟨f, hf, hlt⟩ :=
    exists_isUnitDiscSelfMap_one_lt_abs_bohrAlternatingSum zero_lt_one (hmin.symm ▸ hr0) hr1
  have hr_pos : 0 < r := (by positivity : (0 : ℝ) < 1 / Real.sqrt 3).trans hr0
  have hs := summable_alternating_norm_taylorCoeffAtZero_mul_pow hf.1
    (by rw [abs_of_pos hr_pos]; exact hr1)
  refine ⟨f, hf, ?_⟩; rw [hs.tsum_eq_zero_add]; simpa [bohrAlternatingSum_def] using hlt
end AlternatingBohr

/-! ### Section 3: Convex-Combination Quadratic Bohr Inequality -/

section ConvexBohr

/-- The positive root $R_\lambda = \frac{-2(1 - \lambda) + \sqrt{4 + \lambda - 4\lambda^2}}
{9 - 8\lambda}$ of the quadratic $(9 - 8\lambda) r^2 + 4(1 - \lambda) r - \lambda = 0$. -/
noncomputable def bohrConvexRadius (lam : ℝ) : ℝ :=
  (-2 * (1 - lam) + Real.sqrt (4 + lam - 4 * lam ^ 2)) / (9 - 8 * lam)
/-- Definitional expansion of `Complex.bohrConvexRadius`. -/
theorem bohrConvexRadius_def (lam : ℝ) :
    bohrConvexRadius lam =
      (-2 * (1 - lam) + Real.sqrt (4 + lam - 4 * lam ^ 2)) / (9 - 8 * lam) := rfl
/-- At `lam = 1 / 4`, `bohrConvexRadius (1 / 4) = 1 / 14`. -/
theorem bohrConvexRadius_one_quarter : bohrConvexRadius (1 / 4) = 1 / 14 := by
  rw [bohrConvexRadius_def, show (4 + (1 / 4 : ℝ) - 4 * (1 / 4) ^ 2) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]; norm_num
/-- For `lam ∈ (0, 1)`, `bohrConvexRadius lam ∈ (0, 1)`. -/
theorem bohrConvexRadius_mem_Ioo {lam : ℝ} (hlam : lam ∈ Ioo 0 1) :
    bohrConvexRadius lam ∈ Ioo 0 1 := by
  rcases hlam with ⟨hlam0, hlam1⟩
  have hden : 0 < 9 - 8 * lam := by linarith
  have hdisc_ident : 4 + lam - 4 * lam ^ 2 = (2 * (1 - lam)) ^ 2 + lam * (9 - 8 * lam) := by ring
  have hdisc_pos : 0 < 4 + lam - 4 * lam ^ 2 := by rw [hdisc_ident]; positivity
  have h2_lt : 2 * (1 - lam) < Real.sqrt (4 + lam - 4 * lam ^ 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (1 - lam))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hdisc_ident]; linarith [mul_pos hlam0 hden])
  have hupper_sq : 4 + lam - 4 * lam ^ 2 < (11 - 10 * lam) ^ 2 := by
    have hdiff : (11 - 10 * lam) ^ 2 - (4 + lam - 4 * lam ^ 2) =
        13 * (1 - lam) * (9 - 8 * lam) := by ring
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 13) (sub_pos.mpr hlam1)) hden]
  have hupper_sqrt : Real.sqrt (4 + lam - 4 * lam ^ 2) < 11 - 10 * lam :=
    (Real.sqrt_lt_sqrt hdisc_pos.le hupper_sq).trans_eq (Real.sqrt_sq (by linarith))
  rw [bohrConvexRadius_def]
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
/-- For `lam ∈ (0, 1)`, `bohrConvexRadius lam` satisfies
`(9 - 8 * lam) * (bohrConvexRadius lam) ^ 2 + 4 * (1 - lam) * bohrConvexRadius lam - lam = 0`. -/
theorem bohrConvexRadius_quad_eq_zero {lam : ℝ} (hlam : lam ∈ Ioo 0 1) :
    (9 - 8 * lam) * (bohrConvexRadius lam) ^ 2 +
      4 * (1 - lam) * bohrConvexRadius lam - lam = 0 := by
  rcases hlam with ⟨hlam0, hlam1⟩
  have hden : 0 < 9 - 8 * lam := by linarith
  have hdisc_nonneg : 0 ≤ 4 + lam - 4 * lam ^ 2 := by
    have hident : 4 + lam - 4 * lam ^ 2 = (2 * (1 - lam)) ^ 2 + lam * (9 - 8 * lam) := by ring
    rw [hident]; positivity
  set s : ℝ := Real.sqrt (4 + lam - 4 * lam ^ 2)
  have hs_sq : s ^ 2 = 4 + lam - 4 * lam ^ 2 := Real.sq_sqrt hdisc_nonneg
  rw [bohrConvexRadius_def]
  change (9 - 8 * lam) * ((-2 * (1 - lam) + s) / (9 - 8 * lam)) ^ 2 +
      4 * (1 - lam) * ((-2 * (1 - lam) + s) / (9 - 8 * lam)) - lam = 0
  field_simp [hden.ne']; linear_combination hs_sq
/-- For `lam ∈ (0, 1)`, `bohrConvexRadius lam` is the unique positive root of
`(9 - 8 * lam) * r ^ 2 + 4 * (1 - lam) * r - lam = 0`. -/
theorem existsUnique_pos_bohrConvexRadius {lam : ℝ} (hlam : lam ∈ Ioo 0 1) :
    ∃! r : ℝ, 0 < r ∧ (9 - 8 * lam) * r ^ 2 + 4 * (1 - lam) * r - lam = 0 := by
  have hr₀_pos : 0 < bohrConvexRadius lam := (bohrConvexRadius_mem_Ioo hlam).1
  have hr₀_eq := bohrConvexRadius_quad_eq_zero hlam
  refine ⟨bohrConvexRadius lam, ⟨hr₀_pos, hr₀_eq⟩, fun r ⟨hr_pos, hr_eq⟩ ↦ ?_⟩
  have hfac : ((9 - 8 * lam) * (r + bohrConvexRadius lam) + 4 * (1 - lam)) *
      (r - bohrConvexRadius lam) = 0 := by linear_combination hr_eq - hr₀_eq
  have hpos : 0 < (9 - 8 * lam) * (r + bohrConvexRadius lam) + 4 * (1 - lam) := by
    have hden : 0 < 9 - 8 * lam := by linarith [hlam.2]
    have h1 : 0 < 4 * (1 - lam) := by linarith [hlam.2]
    positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos.ne')
/-- For every `lam ∈ (0, 1 / 2)`, `bohrConvexRadius lam < Real.sqrt (lam / (1 - 2 * lam))`. -/
theorem bohrConvexRadius_lt_sqrt {lam : ℝ} (hlam : lam ∈ Ioo 0 (1 / 2)) :
    bohrConvexRadius lam < Real.sqrt (lam / (1 - 2 * lam)) := by
  rcases hlam with ⟨hlam0, hlam2⟩
  have hlam_Ioo : lam ∈ Ioo 0 1 := ⟨hlam0, by linarith⟩
  have hden2 : 0 < 1 - 2 * lam := by linarith
  set s : ℝ := Real.sqrt (lam / (1 - 2 * lam))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hlam0 hden2)
  have hs_sq : s ^ 2 = lam / (1 - 2 * lam) := Real.sq_sqrt (div_nonneg hlam0.le hden2.le)
  have hr₀_pos : 0 < bohrConvexRadius lam := (bohrConvexRadius_mem_Ioo hlam_Ioo).1
  have hr₀_eq := bohrConvexRadius_quad_eq_zero hlam_Ioo
  have hs_gt_lam : lam < s ^ 2 := by rw [hs_sq, lt_div_iff₀ hden2]; nlinarith
  have hψs : 0 < (9 - 8 * lam) * s ^ 2 + 4 * (1 - lam) * s - lam := by
    have h98 : 1 < 9 - 8 * lam := by linarith
    have h4 : 0 < 4 * (1 - lam) * s := mul_pos (by linarith) hs_pos
    nlinarith
  by_contra hge; push Not at hge
  have h98_pos : 0 < 9 - 8 * lam := by linarith
  have hsq_le : s ^ 2 ≤ (bohrConvexRadius lam) ^ 2 := pow_le_pow_left₀ hs_pos.le hge 2
  nlinarith
/-- On `lam ∈ (0, 1 / 3)`, `min (Real.sqrt (lam / (1 - 2 * lam))) (bohrConvexRadius lam)` equals
`bohrConvexRadius lam`, matching the two branches of `R_λ` across `(0, 1 / 3)` and
`(1 / 3, 1 / 2)`. -/
theorem min_sqrt_bohrConvexRadius_eq {lam : ℝ} (hlam : lam ∈ Ioo 0 (1 / 3)) :
    min (Real.sqrt (lam / (1 - 2 * lam))) (bohrConvexRadius lam) = bohrConvexRadius lam :=
  min_eq_right (bohrConvexRadius_lt_sqrt ⟨hlam.1, by linarith [hlam.2]⟩).le
/-- **Disc-wide convex-combination quadratic Bohr inequality** for `IsBoundedByOneOnDisc`: for all
`lam ∈ [0, 1]` and `z ∈ Metric.ball (0 : ℂ) 1`,
`lam * ‖f z‖ ^ 2 + (1 - lam) * ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1)) ≤ 1`.
-/
theorem IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam : ℝ} (hlam : lam ∈ Icc 0 1) {z : ℂ}
    (hz : z ∈ ball 0 1) :
    lam * ‖f z‖ ^ 2 +
      (1 - lam) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 := by
  rcases hlam with ⟨hlam0, hlam1⟩
  have hfz_sq : ‖f z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hf.norm_le_one hz)
  have hz2_le : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le
  have htsum_le : (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 := by
    have hrew : (fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) =
        fun k : ℕ ↦ ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * (‖z‖ ^ 2) ^ (k + 1) :=
      funext fun k ↦ by rw [pow_mul]
    rw [hrew]
    exact ((hf.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow (sq_nonneg _) hz2_le).tsum_le_tsum
      (fun k ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) hz2_le))
      ((summable_nat_add_iff 1).mpr hf.summable_norm_taylorCoeffAtZero_sq)).trans
      (hf.tsum_norm_taylorCoeffAtZero_succ_sq_le.trans (sub_le_self 1 (sq_nonneg _)))
  nlinarith
/-- **Disc-wide convex-combination quadratic Bohr inequality** for `IsUnitDiscSelfMap` on
`lam ∈ [0, 1]` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsUnitDiscSelfMap.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : lam ∈ Icc 0 1) {z : ℂ}
    (hz : z ∈ ball 0 1) :
    lam * ‖f z‖ ^ 2 +
      (1 - lam) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 :=
  IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball
    hf.isBoundedByOneOnDisc hlam hz
/-- **Convex-combination quadratic Bohr inequality** for `IsBoundedByOneOnDisc`: for `lam ∈ (0, 1)`
and `‖z‖ ≤ bohrConvexRadius lam`,
`lam * ‖f z‖ ^ 2 + (1 - lam) * ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1)) ≤ 1`.
-/
theorem IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one {f : ℂ → ℂ}
    (hf : IsBoundedByOneOnDisc f) {lam : ℝ} (hlam : lam ∈ Ioo 0 1) {z : ℂ}
    (hr : ‖z‖ ≤ bohrConvexRadius lam) :
    lam * ‖f z‖ ^ 2 +
      (1 - lam) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 :=
  IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one_of_mem_ball hf ⟨hlam.1.le, hlam.2.le⟩
    (mem_ball_zero_iff.mpr (hr.trans_lt (bohrConvexRadius_mem_Ioo hlam).2))
/-- **Convex-combination quadratic Bohr inequality** for `IsUnitDiscSelfMap`: for `lam ∈ (0, 1)`
and `‖z‖ ≤ bohrConvexRadius lam`,
`lam * ‖f z‖ ^ 2 + (1 - lam) * ∑' k, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1)) ≤ 1`.
-/
theorem IsUnitDiscSelfMap.convex_norm_sq_add_tsum_sq_le_one {f : ℂ → ℂ}
    (hf : IsUnitDiscSelfMap f) {lam : ℝ} (hlam : lam ∈ Ioo 0 1) {z : ℂ}
    (hr : ‖z‖ ≤ bohrConvexRadius lam) :
    lam * ‖f z‖ ^ 2 +
      (1 - lam) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 * ‖z‖ ^ (2 * (k + 1))) ≤ 1 :=
  IsBoundedByOneOnDisc.convex_norm_sq_add_tsum_sq_le_one hf.isBoundedByOneOnDisc hlam hr
end ConvexBohr

/-! ### Section 4: Intended-Domain Non-Vacuity Benchmarks -/

section Benchmarks

private lemma bijOn_bohrExtremal {a : ℝ} (ha : |a| < 1) :
    BijOn (bohrExtremal a) (ball 0 1) (ball 0 1) := by
  have hself := isUnitDiscSelfMap_bohrExtremal ha
  have hinv : InvOn (bohrExtremal a) (bohrExtremal a) (ball 0 1) (ball 0 1) := by
    have hleft : LeftInvOn (bohrExtremal a) (bohrExtremal a) (ball 0 1) := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have haz_lt : ‖(a : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg a) hz1.le).trans_lt ha
      have hden1 : 1 - (a : ℂ) * z ≠ 0 := fun h ↦ by simp [(sub_eq_zero.mp h).symm] at haz_lt
      have hw_lt : ‖bohrExtremal a z‖ < 1 := hself.norm_lt_one hz
      have haw_lt : ‖(a : ℂ) * bohrExtremal a z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg a) hw_lt.le).trans_lt ha
      have hden2 : 1 - (a : ℂ) * bohrExtremal a z ≠ 0 := fun h ↦ by
        rw [(sub_eq_zero.mp h).symm, norm_one] at haw_lt; exact lt_irrefl 1 haw_lt
      rw [bohrExtremal_apply, div_eq_iff hden2, bohrExtremal_apply]
      field_simp [hden1]; ring
    exact ⟨hleft, hleft⟩
  exact hinv.bijOn hself.mapsTo hself.mapsTo

private lemma deriv_bohrExtremal_zero_ne_zero {a : ℝ} (ha : |a| < 1) :
    deriv (bohrExtremal a) 0 ≠ 0 := by
  rw [← taylorCoeffAtZero_one, taylorCoeffAtZero_bohrExtremal_succ ha 0, pow_zero, mul_one,
    neg_ne_zero, Complex.ofReal_ne_zero]
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero
  linarith

private lemma not_const_bohrExtremal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ ∃ c : ℂ, EqOn (bohrExtremal a) (Function.const ℂ c) (ball 0 1) := by
  rintro ⟨c, hc⟩
  have h0 : bohrExtremal a 0 = c := hc (mem_ball_self zero_lt_one)
  have ha_mem : (a : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ha0.le]; exact ha1
  have ha_val : bohrExtremal a (a : ℂ) = c := hc ha_mem
  rw [bohrExtremal_apply_zero] at h0
  rw [bohrExtremal_apply, sub_self, zero_div] at ha_val
  have heq : (a : ℂ) = 0 := h0.trans ha_val.symm
  exact ha0.ne' (Complex.ofReal_eq_zero.mp heq)

/-- Intended-domain non-vacuity benchmark on the biholomorphic disc automorphism
`bohrExtremal (1 / 2)` (`1 / 3 ≤ ‖bohrExtremal (1 / 2) 0‖ < 1`), jointly instantiating the
two-sided alternating and convex-combination Bohr inequalities. -/
theorem bohrExtremal_one_half_alternating_convex_benchmark :
    let f := bohrExtremal (1 / 2)
    IsUnitDiscSelfMap f ∧ BijOn f (ball 0 1) (ball 0 1) ∧
      (1 / 3 : ℝ) ≤ ‖f 0‖ ∧ ‖f 0‖ < 1 ∧ deriv f 0 ≠ 0 ∧
      (¬ ∃ c : ℂ, EqOn f (Function.const ℂ c) (ball 0 1)) ∧
      |bohrAlternatingSum f 1 (1 / Real.sqrt 3)| ≤ 1 ∧
      (1 / 4 : ℝ) * ‖f (1 / 14 : ℂ)‖ ^ 2 +
        (1 - 1 / 4) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 *
          ‖(1 / 14 : ℂ)‖ ^ (2 * (k + 1))) ≤ 1 := by
  intro f
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hf : IsUnitDiscSelfMap f := isUnitDiscSelfMap_bohrExtremal ha
  have hf0 : ‖f 0‖ = 1 / 2 := by
    change ‖bohrExtremal (1 / 2) 0‖ = 1 / 2
    rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg (by norm_num)]
  have halt : |bohrAlternatingSum f 1 (1 / Real.sqrt 3)| ≤ 1 :=
    IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two hf zero_lt_one
      (by linarith [Real.sqrt_nonneg 2]) (by positivity) (by norm_num)
  have hconv : (1 / 4 : ℝ) * ‖f (1 / 14 : ℂ)‖ ^ 2 +
      (1 - 1 / 4) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 *
        ‖(1 / 14 : ℂ)‖ ^ (2 * (k + 1))) ≤ 1 :=
    IsUnitDiscSelfMap.convex_norm_sq_add_tsum_sq_le_one hf ⟨by norm_num, by norm_num⟩
      (by rw [bohrConvexRadius_one_quarter]; norm_num)
  exact ⟨hf, bijOn_bohrExtremal ha, by linarith, by linarith, deriv_bohrExtremal_zero_ne_zero ha,
    not_const_bohrExtremal (by norm_num) (by norm_num), halt, hconv⟩
/-- Intended-domain non-vacuity benchmark on the biholomorphic disc automorphism
`bohrExtremal (1 / 4)` (`0 < ‖bohrExtremal (1 / 4) 0‖ < 1 / 3`), jointly instantiating the
two-sided alternating and convex-combination Bohr inequalities. -/
theorem bohrExtremal_one_quarter_alternating_convex_benchmark :
    let f := bohrExtremal (1 / 4)
    IsUnitDiscSelfMap f ∧ BijOn f (ball 0 1) (ball 0 1) ∧
      0 < ‖f 0‖ ∧ ‖f 0‖ < 1 / 3 ∧ deriv f 0 ≠ 0 ∧
      (¬ ∃ c : ℂ, EqOn f (Function.const ℂ c) (ball 0 1)) ∧
      |bohrAlternatingSum f 2 (1 / Real.sqrt 5)| ≤ 1 ∧
      (1 / 4 : ℝ) * ‖f (1 / 20 : ℂ)‖ ^ 2 +
        (1 - 1 / 4) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 *
          ‖(1 / 20 : ℂ)‖ ^ (2 * (k + 1))) ≤ 1 := by
  intro f
  have ha : |(1 / 4 : ℝ)| < 1 := by norm_num
  have hf : IsUnitDiscSelfMap f := isUnitDiscSelfMap_bohrExtremal ha
  have hf0 : ‖f 0‖ = 1 / 4 := by
    change ‖bohrExtremal (1 / 4) 0‖ = 1 / 4
    rw [bohrExtremal_apply_zero, Complex.norm_of_nonneg (by norm_num)]
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have halt : |bohrAlternatingSum f 2 (1 / Real.sqrt 5)| ≤ 1 :=
    IsUnitDiscSelfMap.abs_bohrAlternatingSum_le_one_of_le_one_add_sqrt_two hf zero_lt_two
      (by linarith) (by positivity) (by norm_num)
  have hconv : (1 / 4 : ℝ) * ‖f (1 / 20 : ℂ)‖ ^ 2 +
      (1 - 1 / 4) * (∑' k : ℕ, ‖taylorCoeffAtZero f (k + 1)‖ ^ 2 *
        ‖(1 / 20 : ℂ)‖ ^ (2 * (k + 1))) ≤ 1 :=
    IsUnitDiscSelfMap.convex_norm_sq_add_tsum_sq_le_one hf ⟨by norm_num, by norm_num⟩
      (by rw [bohrConvexRadius_one_quarter]; norm_num)
  exact ⟨hf, bijOn_bohrExtremal ha, by linarith, by linarith, deriv_bohrExtremal_zero_ne_zero ha,
    not_const_bohrExtremal (by norm_num) (by norm_num), halt, hconv⟩
end Benchmarks
end Papers.arxiv_2608_09172
