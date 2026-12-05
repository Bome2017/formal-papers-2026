module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Jun Im, Jeong Min Jeon, Byeong U.
   Park, "A note on a local entropy condition in the Wasserstein space", arXiv:2609.08403,
   https://arxiv.org/abs/2609.08403. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08403.WassersteinSetup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Second Counterexample: Divergence of Condition A on Two-Sided Lipschitz Subspaces

Formalizes Section 3 of Im, Jeon, and Park (`arXiv:2609.08403`), proving Condition A fails on
$\mathcal{W}_{L, U}$ of laws on `[0, 1]` satisfying $L|u-v| \le |F(u)-F(v)| \le U|u-v|$
($0 < L < U$).

## Main declarations

* `Papers.«arxiv-2609.08403».twoSidedLipschitzSet`,
  `Papers.«arxiv-2609.08403».twoSidedLipschitzSet_def`,
  `Papers.«arxiv-2609.08403».mem_twoSidedLipschitzSet_iff`,
  `Papers.«arxiv-2609.08403».WassersteinLip`, `Papers.«arxiv-2609.08403».WassersteinLip.mk`,
  `Papers.«arxiv-2609.08403».WassersteinLip.toWassersteinUnit`,
  `Papers.«arxiv-2609.08403».WassersteinLip.ext`,
  `Papers.«arxiv-2609.08403».WassersteinLip.coe_mk`,
  `Papers.«arxiv-2609.08403».WassersteinLip.mem`,
  `Papers.«arxiv-2609.08403».WassersteinLip.instMetricSpace`,
  `Papers.«arxiv-2609.08403».WassersteinLip.dist_def`,
  `Papers.«arxiv-2609.08403».WassersteinLip.isometry_toWassersteinUnit`,
  `Papers.«arxiv-2609.08403».totallyBounded_univ_wassersteinLip`,
  `Papers.«arxiv-2609.08403».strictMonoOn_cdf_of_mem_twoSidedLipschitzSet`,
  `Papers.«arxiv-2609.08403».absolutelyContinuousOnInterval_cdf_of_mem_twoSidedLipschitzSet`,
  `Papers.«arxiv-2609.08403».entropyIntegralHLU`,
  `Papers.«arxiv-2609.08403».entropyIntegralHLU_def`,
  `Papers.«arxiv-2609.08403».entropyIntegralHLU_nonneg`,
  `Papers.«arxiv-2609.08403».intervalIntegrable_entropyIntegralHLU`: subspace $\mathcal{W}_{L, U}$
  and $H_{L, U}(F, \delta)$.
* `Papers.«arxiv-2609.08403».secondGridPt`, `Papers.«arxiv-2609.08403».secondSplitPt`,
  `Papers.«arxiv-2609.08403».secondGridCount`, `Papers.«arxiv-2609.08403».lt_secondSplitPt`,
  `Papers.«arxiv-2609.08403».secondSplitPt_lt`, `Papers.«arxiv-2609.08403».secondPerturbCdf`,
  `Papers.«arxiv-2609.08403».isCdf_secondPerturbCdf`,
  `Papers.«arxiv-2609.08403».secondPerturb_mem_twoSidedLipschitzSet`,
  `Papers.«arxiv-2609.08403».secondPerturb`,
  `Papers.«arxiv-2609.08403».secondPerturb_quantile_left`,
  `Papers.«arxiv-2609.08403».secondPerturb_quantile_right`,
  `Papers.«arxiv-2609.08403».secondPerturb_quantile_outside`,
  `Papers.«arxiv-2609.08403».dist_secondPerturb_lt`, `Papers.«arxiv-2609.08403».secondEpsZero`,
  `Papers.«arxiv-2609.08403».secondPerturb_integral_gt`,
  `Papers.«arxiv-2609.08403».secondGridPerturb`,
  `Papers.«arxiv-2609.08403».dist_secondPerturb_family_ge`: perturbation family and separation
  bounds.
* `Papers.«arxiv-2609.08403».prop_second_lower_bound`, `Papers.«arxiv-2609.08403».prop_second`,
  `Papers.«arxiv-2609.08403».not_conditionA_wassersteinLip`,
  `Papers.«arxiv-2609.08403».uniformWassersteinLip`,
  `Papers.«arxiv-2609.08403».tendsto_entropyIntegralHLU_uniformWassersteinLip`,
  `Papers.«arxiv-2609.08403».not_conditionA_uniformWassersteinLip`,
  `Papers.«arxiv-2609.08403».quadraticWitness`,
  `Papers.«arxiv-2609.08403».tendsto_entropyIntegralHLU_quadraticWitness`,
  `Papers.«arxiv-2609.08403».not_conditionA_quadraticWitness`: divergence and witnesses.

## Source correspondence

* `A_note_on_a_local_entropy_condition_in_the_Wasserstein_space.tex`
  (`arXiv:2609.08403`), Section 3: lines 221–225 and Proposition (`\label{thm:second}`,
  lines 228–329, `\label{diff bound}`, `\label{some bounds}`, `\label{eq:7.33_2}`,
  `\label{eq:7.33_3}`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2609_08403

/-! ### 1. The Regular Subspace $\mathcal{W}_{L, U}$ and $H_{L, U}(F, \delta)$ -/

section Subspace

/-- The two-sided Lipschitz subset $\mathcal{W}_{L, U}$ of `WassersteinUnit`. -/
def twoSidedLipschitzSet (L U : ℝ) : Set WassersteinUnit :=
  {F | ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    L * |u - v| ≤ |F.cdf u - F.cdf v| ∧ |F.cdf u - F.cdf v| ≤ U * |u - v|}

lemma twoSidedLipschitzSet_def (L U : ℝ) : twoSidedLipschitzSet L U =
    {F : WassersteinUnit | ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      L * |u - v| ≤ |F.cdf u - F.cdf v| ∧ |F.cdf u - F.cdf v| ≤ U * |u - v|} := rfl

@[simp, grind =] theorem mem_twoSidedLipschitzSet_iff {L U : ℝ} {F : WassersteinUnit} :
    F ∈ twoSidedLipschitzSet L U ↔ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      L * |u - v| ≤ |F.cdf u - F.cdf v| ∧ |F.cdf u - F.cdf v| ≤ U * |u - v| := Iff.rfl

/-- The regular quadratic Wasserstein subspace $\mathcal{W}_{L, U}$. -/
def WassersteinLip (L U : ℝ) : Type := {F : WassersteinUnit // F ∈ twoSidedLipschitzSet L U}

namespace WassersteinLip
/-- Construct an element of `WassersteinLip L U`. -/
def mk {L U : ℝ} (F : WassersteinUnit) (hF : F ∈ twoSidedLipschitzSet L U) :
    WassersteinLip L U := ⟨F, hF⟩
/-- Underlying element of `WassersteinUnit`. -/
@[coe] def toWassersteinUnit {L U : ℝ} (F : WassersteinLip L U) : WassersteinUnit := F.1
/-- Coercion from `WassersteinLip L U` to `WassersteinUnit`. -/
instance {L U : ℝ} : CoeOut (WassersteinLip L U) WassersteinUnit := ⟨toWassersteinUnit⟩
@[ext] theorem ext {L U : ℝ} {F G : WassersteinLip L U} (h : F.val = G.val) : F = G :=
  Subtype.ext h
@[simp, grind =] theorem coe_mk {L U : ℝ} (F : WassersteinUnit)
    (hF : F ∈ twoSidedLipschitzSet L U) : (mk F hF).val = F := rfl
/-- Every element of `WassersteinLip L U` belongs to `twoSidedLipschitzSet L U`. -/
theorem mem {L U : ℝ} (F : WassersteinLip L U) : F.val ∈ twoSidedLipschitzSet L U := F.2
/-- Metric space structure on `WassersteinLip L U` inherited from `WassersteinUnit`. -/
@[instance_reducible] noncomputable instance instMetricSpace {L U : ℝ} :
    MetricSpace (WassersteinLip L U) := Subtype.metricSpace
@[simp, grind =] theorem dist_def {L U : ℝ} (F G : WassersteinLip L U) :
    dist F G = dist F.val G.val := rfl
/-- The inclusion `WassersteinLip.toWassersteinUnit` is an isometric embedding. -/
theorem isometry_toWassersteinUnit {L U : ℝ} :
    Isometry (toWassersteinUnit : WassersteinLip L U → WassersteinUnit) := isometry_subtype_coe
end WassersteinLip

/-- Every subspace `WassersteinLip L U` is totally bounded. -/
theorem totallyBounded_univ_wassersteinLip (L U : ℝ) :
    TotallyBounded (Set.univ : Set (WassersteinLip L U)) := by
  rw [Metric.totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top]; intro ρ hρ
  rw [← WassersteinLip.isometry_toWassersteinUnit.internalOpenCoveringNumber_image Set.univ ρ,
    show WassersteinLip.toWassersteinUnit '' (Set.univ : Set (WassersteinLip L U)) =
      twoSidedLipschitzSet L U from Set.ext fun F ↦ by
        simp only [Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun ⟨G, hG⟩ ↦ hG ▸ G.mem, fun hF ↦ ⟨WassersteinLip.mk F hF, rfl⟩⟩]
  exact Metric.totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp
    (MeasureTheory.totallyBounded_of_wassersteinIcc (twoSidedLipschitzSet L U)) ρ hρ

/-- For `0 < L`, every CDF in `twoSidedLipschitzSet L U` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_cdf_of_mem_twoSidedLipschitzSet {L U : ℝ} (hL : 0 < L)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) :
    StrictMonoOn F.cdf (Set.Icc 0 1) := fun u hu v hv huv ↦ by
  have hb := (mem_twoSidedLipschitzSet_iff.mp hF u hu v hv).1
  rw [abs_of_neg (sub_neg.mpr huv), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr (F.isCdf_cdf.monotone huv.le)), neg_sub] at hb
  linarith [mul_pos hL (sub_pos.mpr huv)]

/-- Every CDF in `twoSidedLipschitzSet L U` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_cdf_of_mem_twoSidedLipschitzSet {L U : ℝ}
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) :
    AbsolutelyContinuousOnInterval F.cdf 0 1 := by
  have h01 := (mem_twoSidedLipschitzSet_iff.mp hF 0
    (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one)).2
  let K : ℝ≥0 := ⟨U, by simpa using (abs_nonneg _).trans h01⟩
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
  rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv
  rw [Set.uIcc_of_le zero_le_one] at hu hv; rw [Real.dist_eq, Real.dist_eq]
  change |F.cdf u - F.cdf v| ≤ U * |u - v|; exact (mem_twoSidedLipschitzSet_iff.mp hF u hu v hv).2

/-- The local metric entropy integral $H_{L, U}(F, \delta)$ inside `WassersteinLip L U`. -/
noncomputable def entropyIntegralHLU {L U : ℝ} (F : WassersteinLip L U) (δ : ℝ) : ℝ :=
  Metric.localEntropyIntegral F δ
lemma entropyIntegralHLU_def {L U : ℝ} (F : WassersteinLip L U) (δ : ℝ) :
    entropyIntegralHLU F δ = Metric.localEntropyIntegral F δ := rfl
/-- Nonnegativity of `entropyIntegralHLU`. -/
theorem entropyIntegralHLU_nonneg {L U : ℝ} (F : WassersteinLip L U) (δ : ℝ) :
    0 ≤ entropyIntegralHLU F δ := Metric.localEntropyIntegral_nonneg F δ
/-- For any `F : WassersteinLip L U` and `0 < δ`, the local entropy integrand is interval
integrable on `[0, 1]`. -/
theorem intervalIntegrable_entropyIntegralHLU {L U : ℝ} (F : WassersteinLip L U) {δ : ℝ}
    (hδ : 0 < δ) : IntervalIntegrable
      (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε)) volume 0 1 := by
  rw [show (fun ε ↦ Metric.localEntropyIntegrand (Metric.ball F δ) (δ * ε)) =
    fun ε ↦ Metric.localEntropyIntegrand
      (WassersteinLip.toWassersteinUnit '' Metric.ball F δ) (δ * ε) from funext fun ε ↦ by
      simp only [Metric.localEntropyIntegrand_apply,
        WassersteinLip.isometry_toWassersteinUnit.internalOpenCoveringNumber_image]]
  exact MeasureTheory.intervalIntegrable_localEntropyIntegrand_wassersteinIcc _ hδ

end Subspace

/-! ### 2. Piecewise Linear Perturbation Family inside $\mathcal{W}_{L, U}$ -/

section PerturbationFamily

/-- Grid points `a_l(δ) = (27 * δ ^ 2 / (16 * U)) ^ (1 / 3) * l`. -/
noncomputable def secondGridPt (U δ : ℝ) (l : ℕ) : ℝ := (27 * δ ^ 2 / (16 * U)) ^ (1 / 3 : ℝ) * l
/-- Interior split point `s` of `[a, b]` matching slopes `L` and `U`. -/
noncomputable def secondSplitPt (L U : ℝ) (F : WassersteinUnit) (a b : ℝ) : ℝ :=
  (U * b - L * a + F.cdf a - F.cdf b) / (U - L)
/-- Maximum grid index `K(δ) = ⌊(16 * U / (27 * δ ^ 2)) ^ (1 / 3)⌋` with `a_K ≤ 1`. -/
noncomputable def secondGridCount (U δ : ℝ) : ℕ :=
  Nat.floor ((16 * U / (27 * δ ^ 2)) ^ (1 / 3 : ℝ))

/-- Adjacent grid increment `secondGridPt U δ l - secondGridPt U δ (l - 1)` for `1 ≤ l`. -/
theorem secondGridPt_sub_prev {U δ : ℝ} (l : ℕ) (hl : 1 ≤ l) :
    secondGridPt U δ l - secondGridPt U δ (l - 1) = (27 * δ ^ 2 / (16 * U)) ^ (1 / 3 : ℝ) := by
  simp only [secondGridPt, Nat.cast_sub hl, Nat.cast_one]; ring

/-- Strict monotonicity across adjacent grid points `secondGridPt U δ (l - 1) < secondGridPt U δ l`
when `0 < U`, `0 < δ`, and `1 ≤ l`. -/
theorem secondGridPt_lt_next {U δ : ℝ} (hU : 0 < U) (hδ : 0 < δ) {l : ℕ} (hl : 1 ≤ l) :
    secondGridPt U δ (l - 1) < secondGridPt U δ l := by
  have hd := secondGridPt_sub_prev (U := U) (δ := δ) l hl
  linarith [Real.rpow_pos_of_pos (by positivity : 0 < 27 * δ ^ 2 / (16 * U)) (1 / 3 : ℝ)]

/-- Nonnegativity of `secondGridPt U δ l` when `0 ≤ U`. -/
theorem secondGridPt_nonneg {U δ : ℝ} (hU : 0 ≤ U) (l : ℕ) : 0 ≤ secondGridPt U δ l :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg l)

/-- Upper bound `secondGridPt U δ l ≤ 1` for `l ≤ secondGridCount U δ`. -/
theorem secondGridPt_le_one {U δ : ℝ} (hU : 0 < U) (hδ : 0 < δ) {l : ℕ}
    (hl : l ≤ secondGridCount U δ) : secondGridPt U δ l ≤ 1 := by
  have hpos : 0 < 16 * U / (27 * δ ^ 2) := by positivity
  have hinv : (27 * δ ^ 2 / (16 * U)) ^ (1 / 3 : ℝ) * (16 * U / (27 * δ ^ 2)) ^ (1 / 3 : ℝ) =
      1 := by
    rw [← Real.mul_rpow (by positivity) hpos.le,
      show 27 * δ ^ 2 / (16 * U) * (16 * U / (27 * δ ^ 2)) = 1 by field_simp [hU.ne', hδ.ne'],
      Real.one_rpow]
  exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hl).trans
    (Nat.floor_le (Real.rpow_nonneg hpos.le _))) (Real.rpow_nonneg (by positivity) _)).trans_eq hinv

private lemma secondGridPt_sub_cube {U δ : ℝ} (hU : 0 ≤ U) (l : ℕ) (hl : 1 ≤ l) :
    (secondGridPt U δ l - secondGridPt U δ (l - 1)) ^ 3 = 27 * δ ^ 2 / (16 * U) := by
  rw [secondGridPt_sub_prev l hl, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

private lemma cdf_sub_bounds_of_twoSided {c₀ c₁ : ℝ} {F : WassersteinUnit}
    (hF : F ∈ twoSidedLipschitzSet c₀ c₁) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    c₀ * (b - a) ≤ F.cdf b - F.cdf a ∧ F.cdf b - F.cdf a ≤ c₁ * (b - a) := by
  have hb := mem_twoSidedLipschitzSet_iff.mp hF a ⟨ha0, hab.trans hb1⟩ b ⟨ha0.trans hab, hb1⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr (F.isCdf_cdf.monotone hab)), neg_sub] at hb; exact hb

/-- Under `c₁ < U` and `L < U`, `a < secondSplitPt L U F a b`. -/
theorem lt_secondSplitPt {L U c₀ c₁ : ℝ} (hLU : L < U) (hc₁ : c₁ < U) {F : WassersteinUnit}
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.cdf u - F.cdf v| ∧ |F.cdf u - F.cdf v| ≤ c₁ * |u - v|)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) : a < secondSplitPt L U F a b := by
  have hlt := (cdf_sub_bounds_of_twoSided (mem_twoSidedLipschitzSet_iff.mpr hF)
    ha0 hab.le hb1).2.trans_lt (mul_lt_mul_of_pos_right hc₁ (sub_pos.mpr hab))
  rw [secondSplitPt, lt_div_iff₀ (sub_pos.mpr hLU)]; linarith

/-- Under `L < c₀` and `L < U`, `secondSplitPt L U F a b < b`. -/
theorem secondSplitPt_lt {L U c₀ c₁ : ℝ} (hLU : L < U) (hc₀ : L < c₀) {F : WassersteinUnit}
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.cdf u - F.cdf v| ∧ |F.cdf u - F.cdf v| ≤ c₁ * |u - v|)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) : secondSplitPt L U F a b < b := by
  have hlt := (mul_lt_mul_of_pos_right hc₀ (sub_pos.mpr hab)).trans_le
    (cdf_sub_bounds_of_twoSided (mem_twoSidedLipschitzSet_iff.mpr hF) ha0 hab.le hb1).1
  rw [secondSplitPt, div_lt_iff₀ (sub_pos.mpr hLU)]; linarith

private lemma secondSplitPt_join_eq {L U : ℝ} (hLU : L < U) (F : WassersteinUnit) (a b : ℝ) :
    let s := secondSplitPt L U F a b; L * (s - a) + F.cdf a = U * (s - b) + F.cdf b := by
  intro s; have hs := div_mul_cancel₀ (U * b - L * a + F.cdf a - F.cdf b) (sub_pos.mpr hLU).ne'
  change s * (U - L) = _ at hs; linarith

/-- Piecewise linear perturbation of `F.cdf` on `[a, b)` with slope `L` on `[a, s)` and slope `U`
on `[s, b)`. -/
noncomputable def secondPerturbCdf (L U : ℝ) (F : WassersteinUnit) (a b u : ℝ) : ℝ :=
  let s := secondSplitPt L U F a b
  if a ≤ u ∧ u < s then L * (u - a) + F.cdf a
  else if s ≤ u ∧ u < b then U * (u - b) + F.cdf b else F.cdf u

lemma secondPerturbCdf_def (L U : ℝ) (F : WassersteinUnit) (a b u : ℝ) :
    secondPerturbCdf L U F a b u = let s := secondSplitPt L U F a b
      if a ≤ u ∧ u < s then L * (u - a) + F.cdf a
      else if s ≤ u ∧ u < b then U * (u - b) + F.cdf b else F.cdf u := rfl

/-- Below `a`, `secondPerturbCdf L U F a b` agrees with `F.cdf`. -/
lemma secondPerturbCdf_of_lt {L U : ℝ} {F : WassersteinUnit} {a b : ℝ}
    (has : a ≤ secondSplitPt L U F a b) {u : ℝ} (hu : u < a) :
    secondPerturbCdf L U F a b u = F.cdf u := by
  simp only [secondPerturbCdf_def]; rw [ite_eq_right (fun h ↦ absurd h.1 hu.not_ge),
    ite_eq_right (fun h ↦ absurd (has.trans h.1) hu.not_ge)]

/-- From `b` onward, `secondPerturbCdf L U F a b` agrees with `F.cdf`. -/
lemma secondPerturbCdf_of_ge {L U : ℝ} {F : WassersteinUnit} {a b : ℝ}
    (hsb : secondSplitPt L U F a b ≤ b) {u : ℝ} (hu : b ≤ u) :
    secondPerturbCdf L U F a b u = F.cdf u := by
  simp only [secondPerturbCdf_def]; rw [ite_eq_right (fun h ↦ absurd h.2 (hsb.trans hu).not_gt),
    ite_eq_right (fun h ↦ absurd h.2 hu.not_gt)]

private lemma secondPerturbCdf_left {L U : ℝ} (hLU : L < U) {F : WassersteinUnit} {a b : ℝ}
    (hsb : secondSplitPt L U F a b < b) {u : ℝ} (hu : u ∈ Set.Icc a (secondSplitPt L U F a b)) :
    secondPerturbCdf L U F a b u = L * (u - a) + F.cdf a := by
  simp only [secondPerturbCdf_def]; rcases lt_or_eq_of_le hu.2 with hus | rfl
  · exact ite_eq_left ⟨hu.1, hus⟩
  · rw [ite_eq_right (fun h ↦ lt_irrefl _ h.2), ite_eq_left ⟨le_rfl, hsb⟩]
    exact (secondSplitPt_join_eq hLU F a b).symm

private lemma secondPerturbCdf_right {L U : ℝ} {F : WassersteinUnit} {a b : ℝ}
    (has : a ≤ secondSplitPt L U F a b) {u : ℝ} (hu : u ∈ Set.Icc (secondSplitPt L U F a b) b) :
    secondPerturbCdf L U F a b u = U * (u - b) + F.cdf b := by
  simp only [secondPerturbCdf_def]; rw [ite_eq_right fun h ↦ h.2.not_ge hu.1]
  rcases lt_or_eq_of_le hu.2 with hub | rfl
  · exact ite_eq_left ⟨hu.1, hub⟩
  · rw [ite_eq_right fun h ↦ lt_irrefl _ h.2]; ring

/-- The piecewise linear perturbation `secondPerturbCdf L U F a b` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_secondPerturbCdf {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U) {F : WassersteinUnit}
    {a b : ℝ} (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) :
    ProbabilityTheory.IsCdf (secondPerturbCdf L U F a b) := by
  let G := secondPerturbCdf L U F a b; let s := secondSplitPt L U F a b; have hU := hL.trans hLU.le
  have hmono : MonotoneOn G (Set.Icc a b) := fun u hu v hv huv ↦ by
    dsimp only [G]; rcases le_or_gt v s with hvs | hsv
    · rw [secondPerturbCdf_left hLU hsb ⟨hu.1, huv.trans hvs⟩,
        secondPerturbCdf_left hLU hsb ⟨hu.1.trans huv, hvs⟩]
      linarith [mul_le_mul_of_nonneg_left huv hL]
    · rcases le_or_gt s u with hsu | hus
      · rw [secondPerturbCdf_right has.le ⟨hsu, hu.2⟩,
          secondPerturbCdf_right has.le ⟨hsu.trans huv, hv.2⟩]
        linarith [mul_le_mul_of_nonneg_left huv hU]
      · have h1 : secondPerturbCdf L U F a b u ≤ secondPerturbCdf L U F a b s := by
          rw [secondPerturbCdf_left hLU hsb ⟨hu.1, hus.le⟩,
            secondPerturbCdf_left hLU hsb ⟨has.le, le_rfl⟩]
          linarith [mul_le_mul_of_nonneg_left hus.le hL]
        have h2 : secondPerturbCdf L U F a b s ≤ secondPerturbCdf L U F a b v := by
          rw [secondPerturbCdf_right has.le ⟨le_rfl, hsb.le⟩,
            secondPerturbCdf_right has.le ⟨hsv.le, hv.2⟩]
          linarith [mul_le_mul_of_nonneg_left hsv.le hU]
        exact h1.trans h2
  refine isCdf_piecewisePatch F.isCdf_cdf (fun _ hu ↦ secondPerturbCdf_of_lt has.le hu)
    (fun _ hu ↦ secondPerturbCdf_of_ge hsb.le hu) (hmono.mono Set.Ico_subset_Icc_self)
    (fun u hu ↦ ⟨(by dsimp only [G]; rw [secondPerturbCdf_left hLU hsb ⟨le_rfl, has.le⟩]; ring :
      F.cdf a = G a) ▸ hmono ⟨le_rfl, (has.trans hsb).le⟩ (Set.Ico_subset_Icc_self hu) hu.1,
      (by dsimp only [G]; rw [secondPerturbCdf_right has.le ⟨hsb.le, le_rfl⟩]; ring :
      F.cdf b = G b) ▸ hmono (Set.Ico_subset_Icc_self hu) ⟨(has.trans hsb).le, le_rfl⟩ hu.2.le⟩)
    fun u hu ↦ ?_
  rcases lt_or_ge u s with hus | hsu
  · refine (by fun_prop : Continuous fun v : ℝ ↦ L * (v - a) + F.cdf a).continuousWithinAt
      |>.congr_of_eventuallyEq ?_ (secondPerturbCdf_left hLU hsb ⟨hu.1, hus.le⟩)
    filter_upwards [Ico_mem_nhdsGE hus] with v hv
    exact secondPerturbCdf_left hLU hsb ⟨hu.1.trans hv.1, hv.2.le⟩
  · refine (by fun_prop : Continuous fun v : ℝ ↦ U * (v - b) + F.cdf b).continuousWithinAt
      |>.congr_of_eventuallyEq ?_ (secondPerturbCdf_right has.le ⟨hsu, hu.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE hu.2] with v hv
    exact secondPerturbCdf_right has.le ⟨hsu.trans hv.1, hv.2.le⟩

private lemma twoSided_mono_glue {L U : ℝ} {g : ℝ → ℝ} (p q r : ℝ)
    (hpq : ∀ u ∈ Set.Icc p q, ∀ v ∈ Set.Icc p q, u ≤ v →
      L * (v - u) ≤ g v - g u ∧ g v - g u ≤ U * (v - u))
    (hqr : ∀ u ∈ Set.Icc q r, ∀ v ∈ Set.Icc q r, u ≤ v →
      L * (v - u) ≤ g v - g u ∧ g v - g u ≤ U * (v - u)) :
    ∀ u ∈ Set.Icc p r, ∀ v ∈ Set.Icc p r, u ≤ v →
      L * (v - u) ≤ g v - g u ∧ g v - g u ≤ U * (v - u) := fun u hu v hv huv ↦ by
  rcases le_or_gt v q with hvq | hqv
  · exact hpq u ⟨hu.1, huv.trans hvq⟩ v ⟨hu.1.trans huv, hvq⟩ huv
  · rcases le_or_gt q u with hqu | huq
    · exact hqr u ⟨hqu, hu.2⟩ v ⟨hqu.trans huv, hv.2⟩ huv
    · have h1 := hpq u ⟨hu.1, huq.le⟩ q ⟨hu.1.trans huq.le, le_rfl⟩ huq.le
      have h2 := hqr q ⟨le_rfl, hqv.le.trans hv.2⟩ v ⟨hqv.le, hv.2⟩ hqv.le
      exact ⟨by linarith, by linarith⟩

/-- The perturbed `WassersteinUnit` distribution belongs to `twoSidedLipschitzSet L U`. -/
theorem secondPerturb_mem_twoSidedLipschitzSet {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) :
    WassersteinIcc.ofIsCdf (isCdf_secondPerturbCdf hL hLU has hsb)
      (fun _ hu ↦ (secondPerturbCdf_of_lt has.le (hu.trans_le ha0)).trans
        (F.cdf_eq_zero_of_lt hu))
      ((secondPerturbCdf_of_ge hsb.le hb1).trans F.cdf_right_eq_one) ∈
      twoSidedLipschitzSet L U := by
  let s := secondSplitPt L U F a b
  have hmono : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, u ≤ v →
      L * (v - u) ≤ secondPerturbCdf L U F a b v - secondPerturbCdf L U F a b u ∧
        secondPerturbCdf L U F a b v - secondPerturbCdf L U F a b u ≤ U * (v - u) := by
    refine twoSided_mono_glue 0 b 1
      (twoSided_mono_glue 0 s b (twoSided_mono_glue 0 a s ?_ ?_) ?_) ?_
    · intro u hu v hv huv
      have heq : ∀ x ∈ Set.Icc 0 a, secondPerturbCdf L U F a b x = F.cdf x := fun x hx ↦ by
        rcases lt_or_eq_of_le hx.2 with hxa | rfl
        · exact secondPerturbCdf_of_lt has.le hxa
        · rw [secondPerturbCdf_left hLU hsb ⟨le_rfl, has.le⟩]; ring
      rw [heq u hu, heq v hv]
      exact cdf_sub_bounds_of_twoSided hF hu.1 huv (hv.2.trans ((has.trans hsb).le.trans hb1))
    · intro u hu v hv huv
      rw [secondPerturbCdf_left hLU hsb hu, secondPerturbCdf_left hLU hsb hv,
        show L * (v - a) + F.cdf a - (L * (u - a) + F.cdf a) = L * (v - u) by ring]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right hLU.le (sub_nonneg.mpr huv)⟩
    · intro u hu v hv huv
      rw [secondPerturbCdf_right has.le hu, secondPerturbCdf_right has.le hv,
        show U * (v - b) + F.cdf b - (U * (u - b) + F.cdf b) = U * (v - u) by ring]
      exact ⟨mul_le_mul_of_nonneg_right hLU.le (sub_nonneg.mpr huv), le_rfl⟩
    · intro u hu v hv huv
      rw [secondPerturbCdf_of_ge hsb.le hu.1, secondPerturbCdf_of_ge hsb.le hv.1]
      exact cdf_sub_bounds_of_twoSided hF (ha0.trans ((has.trans hsb).le.trans hu.1)) huv hv.2
  rw [mem_twoSidedLipschitzSet_iff]; intro u hu v hv; rw [WassersteinIcc.cdf_ofIsCdf]
  rcases le_total u v with huv | hvu
  · have h := hmono u hu v hv huv
    rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, abs_sub_comm (secondPerturbCdf L U F a b u),
      abs_of_nonneg ((mul_nonneg hL (sub_nonneg.mpr huv)).trans h.1)]; exact h
  · have h := hmono v hv u hu hvu
    rw [abs_of_nonneg (sub_nonneg.mpr hvu),
      abs_of_nonneg ((mul_nonneg hL (sub_nonneg.mpr hvu)).trans h.1)]; exact h

/-- The piecewise linear perturbation `F_{a, b}` inside `WassersteinLip L U`. -/
noncomputable def secondPerturb {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) :
    WassersteinLip L U :=
  WassersteinLip.mk (WassersteinIcc.ofIsCdf (isCdf_secondPerturbCdf hL hLU has hsb)
    (fun _ hu ↦ (secondPerturbCdf_of_lt has.le (hu.trans_le ha0)).trans (F.cdf_eq_zero_of_lt hu))
    ((secondPerturbCdf_of_ge hsb.le hb1).trans F.cdf_right_eq_one))
    (secondPerturb_mem_twoSidedLipschitzSet hL hLU hF ha0 hb1 has hsb)

/-- Cumulative distribution function of `secondPerturb`. -/
@[simp] theorem secondPerturb_cdf_eq {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) :
    (secondPerturb hL hLU hF ha0 hb1 has hsb).val.cdf = secondPerturbCdf L U F a b := by
  dsimp only [secondPerturb]; rw [WassersteinLip.coe_mk, WassersteinIcc.cdf_ofIsCdf]

private lemma secondPerturb_cdf_at_splitPt {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) :
    let G := (secondPerturb hL hLU hF ha0 hb1 has hsb).val; let s := secondSplitPt L U F a b
    G.cdf s = L * (s - a) + F.cdf a ∧ G.cdf s = U * (s - b) + F.cdf b ∧
      G.cdf a = F.cdf a ∧ G.cdf b = F.cdf b := by
  intro G s; have heq := congrFun (secondPerturb_cdf_eq hL hLU hF ha0 hb1 has hsb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq s]; exact secondPerturbCdf_left hLU hsb ⟨has.le, le_rfl⟩
  · rw [heq s]; exact secondPerturbCdf_right has.le ⟨le_rfl, hsb.le⟩
  · rw [heq a, secondPerturbCdf_left hLU hsb ⟨le_rfl, has.le⟩]; ring
  · rw [heq b, secondPerturbCdf_right has.le ⟨hsb.le, le_rfl⟩]; ring

private lemma secondPerturb_q_of_cdf {L U : ℝ} (hL : 0 < L) {G : WassersteinLip L U} {x t : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hGx : G.val.cdf x = t) : G.val.quantile t = x :=
  hGx ▸ quantile_cdf_eq_of_strictMonoOn G.val
    (strictMonoOn_cdf_of_mem_twoSidedLipschitzSet hL G.mem) hx

/-- Left-branch quantile formula for `secondPerturb` on `(F.cdf a, G.cdf s]`. -/
theorem secondPerturb_quantile_left {L U : ℝ} (hL : 0 < L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) {t : ℝ}
    (ht1 : F.cdf a < t) (ht2 : t ≤ (secondPerturb hL.le hLU hF ha0 hb1 has hsb).val.cdf
      (secondSplitPt L U F a b)) :
    (secondPerturb hL.le hLU hF ha0 hb1 has hsb).val.quantile t = (t - F.cdf a) / L + a := by
  let G := secondPerturb hL.le hLU hF ha0 hb1 has hsb; let s := secondSplitPt L U F a b
  have hGs := (secondPerturb_cdf_at_splitPt hL.le hLU hF ha0 hb1 has hsb).1
  let x : ℝ := (t - F.cdf a) / L + a
  have hx_seg : x ∈ Set.Icc a s := ⟨by linarith [div_pos (sub_pos.mpr ht1) hL],
    by rw [hGs] at ht2; linarith [(div_le_iff₀ hL).mpr (by linarith : t - F.cdf a ≤ (s - a) * L)]⟩
  refine secondPerturb_q_of_cdf hL ⟨ha0.trans hx_seg.1, hx_seg.2.trans (hsb.le.trans hb1)⟩ ?_
  rw [congrFun (secondPerturb_cdf_eq hL.le hLU hF ha0 hb1 has hsb) x,
    secondPerturbCdf_left hLU hsb hx_seg]
  dsimp only [x]; field_simp [hL.ne']; ring

/-- Right-branch quantile formula for `secondPerturb` on `(G.cdf s, F.cdf b]`. -/
theorem secondPerturb_quantile_right {L U : ℝ} (hL : 0 < L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b) {t : ℝ}
    (ht1 : (secondPerturb hL.le hLU hF ha0 hb1 has hsb).val.cdf (secondSplitPt L U F a b) < t)
    (ht2 : t ≤ F.cdf b) :
    (secondPerturb hL.le hLU hF ha0 hb1 has hsb).val.quantile t = (t - F.cdf b) / U + b := by
  let G := secondPerturb hL.le hLU hF ha0 hb1 has hsb; let s := secondSplitPt L U F a b
  have hU := hL.trans hLU
  have hGs := (secondPerturb_cdf_at_splitPt hL.le hLU hF ha0 hb1 has hsb).2.1
  let x : ℝ := (t - F.cdf b) / U + b
  have hx_seg : x ∈ Set.Icc s b :=
    ⟨by rw [hGs] at ht1; linarith [(lt_div_iff₀ hU).mpr (by linarith : (s - b) * U < t - F.cdf b)],
      by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht2) hU.le]⟩
  refine secondPerturb_q_of_cdf hL ⟨ha0.trans (has.le.trans hx_seg.1), hx_seg.2.trans hb1⟩ ?_
  rw [congrFun (secondPerturb_cdf_eq hL.le hLU hF ha0 hb1 has hsb) x,
    secondPerturbCdf_right has.le hx_seg]
  dsimp only [x]; field_simp [hU.ne']; ring

/-- Outside `(F.cdf a, F.cdf b]`, `secondPerturb` has the exact same quantile as `F`. -/
theorem secondPerturb_quantile_outside {L U : ℝ} (hL : 0 ≤ L) (hLU : L < U)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet L U) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b)
    {t : ℝ} (ht : t ∉ Set.Ioc (F.cdf a) (F.cdf b)) :
    (secondPerturb hL hLU hF ha0 hb1 has hsb).val.quantile t = F.quantile t := by
  let G := secondPerturb hL hLU hF ha0 hb1 has hsb
  have hcdf_eq := secondPerturb_cdf_eq hL hLU hF ha0 hb1 has hsb
  obtain ⟨_, _, hGa, hGb⟩ := secondPerturb_cdf_at_splitPt hL hLU hF ha0 hb1 has hsb
  rw [WassersteinIcc.quantile_apply, WassersteinIcc.quantile_apply]
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  rw [← WassersteinIcc.cdf_apply, ← WassersteinIcc.cdf_apply]
  simp only [Set.mem_Ioc, not_and, not_le] at ht
  rcases le_or_gt t (F.cdf a) with hta | hta
  · rcases lt_or_ge x a with hxa | hxa
    · rw [hcdf_eq, secondPerturbCdf_of_lt has.le hxa]
    · exact iff_of_true (hta.trans (hGa ▸ G.val.isCdf_cdf.monotone hxa))
        (hta.trans (F.isCdf_cdf.monotone hxa))
  · have htb : F.cdf b < t := ht hta; rcases le_or_gt b x with hbx | hbx
    · rw [hcdf_eq, secondPerturbCdf_of_ge hsb.le hbx]
    · exact iff_of_false (not_le_of_gt ((G.val.isCdf_cdf.monotone hbx.le).trans_lt (hGb ▸ htb)))
        (not_le_of_gt ((F.isCdf_cdf.monotone hbx.le).trans_lt htb))

end PerturbationFamily

/-! ### 3. Upper Distance Bound, Separation Bound, and Divergence (`prop_second`) -/

section BoundsAndMain

private lemma F_quantile_mem_Ioc {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) {F : WassersteinUnit}
    (hF : F ∈ twoSidedLipschitzSet c₀ c₁) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Ioc (F.cdf a) (F.cdf b)) :
    F.quantile t ∈ Set.Ioc a b ∧ F.cdf (F.quantile t) = t := by
  have hcont : ContinuousOn F.cdf (Set.Icc a b) :=
    (absolutelyContinuousOnInterval_cdf_of_mem_twoSidedLipschitzSet hF).continuousOn.mono
      (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc ha0 hb1)
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc hab.le hcont ⟨ht.1.le, ht.2⟩
  have hqu : F.quantile t = u := hut ▸ quantile_cdf_eq_of_strictMonoOn F
    (strictMonoOn_cdf_of_mem_twoSidedLipschitzSet hc₀ hF) ⟨ha0.trans hu.1, hu.2.trans hb1⟩
  exact ⟨hqu ▸ ⟨lt_of_le_of_ne hu.1 fun h ↦ ht.1.ne (h ▸ hut), hu.2⟩, hqu ▸ hut⟩

private lemma sub_sq_int {G₁ G₂ : WassersteinUnit} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 1) : IntervalIntegrable (fun t ↦ (G₁.quantile t - G₂.quantile t) ^ 2) volume p q :=
  (WassersteinIcc.intervalIntegrable_quantile_sub_sq G₁ G₂).mono_set (by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hpq]; exact Set.Icc_subset_Icc hp hq)

private lemma dist_sq_split_two_disjoint {F G₁ G₂ : WassersteinUnit} {p₁ q₁ p₂ q₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (hpq₁ : p₁ ≤ q₁) (hq₁p₂ : q₁ ≤ p₂) (hpq₂ : p₂ ≤ q₂) (hq₂ : q₂ ≤ 1)
    (h1 : ∀ t ∉ Set.Ioc p₁ q₁, G₁.quantile t = F.quantile t)
    (h2 : ∀ t ∉ Set.Ioc p₂ q₂, G₂.quantile t = F.quantile t) :
    dist G₁ G₂ ^ 2 = (∫ t in p₁..q₁, (F.quantile t - G₁.quantile t) ^ 2) +
      (∫ t in p₂..q₂, (F.quantile t - G₂.quantile t) ^ 2) := by
  have hq : ∀ {p q : ℝ}, p ≤ q → (∀ t ∈ Set.Ioo p q, G₁.quantile t = F.quantile t) →
      (∀ t ∈ Set.Ioo p q, G₂.quantile t = F.quantile t) →
      ∫ t in p..q, (G₁.quantile t - G₂.quantile t) ^ 2 = 0 := fun hpq ha hb ↦ by
    rw [intervalIntegral.integral_of_le hpq, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [ha t ht, hb t ht, sub_self, zero_pow two_ne_zero]
  have h12 : ∫ t in p₁..q₁, (G₁.quantile t - G₂.quantile t) ^ 2 =
      ∫ t in p₁..q₁, (F.quantile t - G₁.quantile t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hpq₁, intervalIntegral.integral_of_le hpq₁]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [h2 t fun h ↦ (ht.2.trans hq₁p₂).not_gt h.1]; ring
  have h34 : ∫ t in p₂..q₂, (G₁.quantile t - G₂.quantile t) ^ 2 =
      ∫ t in p₂..q₂, (F.quantile t - G₂.quantile t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hpq₂, intervalIntegral.integral_of_le hpq₂]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [h1 t fun h ↦ (h.2.trans hq₁p₂).not_gt ht.1]
  have i1 := sub_sq_int (G₁ := G₁) (G₂ := G₂) le_rfl hp₁ (hpq₁.trans (hq₁p₂.trans (hpq₂.trans hq₂)))
  have i2 := sub_sq_int (G₁ := G₁) (G₂ := G₂) hp₁ hpq₁ (hq₁p₂.trans (hpq₂.trans hq₂))
  have i3 := sub_sq_int (G₁ := G₁) (G₂ := G₂) (hp₁.trans hpq₁) hq₁p₂ (hpq₂.trans hq₂)
  have i4 := sub_sq_int (G₁ := G₁) (G₂ := G₂) (hp₁.trans (hpq₁.trans hq₁p₂)) hpq₂ hq₂
  have i5 := sub_sq_int (G₁ := G₁) (G₂ := G₂) (hp₁.trans (hpq₁.trans (hq₁p₂.trans hpq₂))) hq₂ le_rfl
  rw [WassersteinIcc.dist_sq_eq_intervalIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans (i3.trans (i4.trans i5))),
    ← intervalIntegral.integral_add_adjacent_intervals i2 (i3.trans (i4.trans i5)),
    ← intervalIntegral.integral_add_adjacent_intervals i3 (i4.trans i5),
    ← intervalIntegral.integral_add_adjacent_intervals i4 i5,
    hq hp₁ (fun _ ht ↦ h1 _ fun h ↦ ht.2.not_ge h.1.le)
      (fun _ ht ↦ h2 _ fun h ↦ ht.2.not_ge ((hpq₁.trans hq₁p₂).trans h.1.le)),
    hq hq₁p₂ (fun _ ht ↦ h1 _ fun h ↦ ht.1.not_ge h.2) (fun _ ht ↦ h2 _ fun h ↦ ht.2.not_ge h.1.le),
    hq hq₂ (fun _ ht ↦ h1 _ fun h ↦ ht.1.not_ge (h.2.trans (hq₁p₂.trans hpq₂)))
      (fun _ ht ↦ h2 _ fun h ↦ ht.1.not_ge h.2), h12, h34]; ring

private lemma secondPerturb_diff_lt {L U c₀ c₁ : ℝ} (hL : 0 < L) (hLU : L < U) (hc₀ : L < c₀)
    (hc₁ : c₁ < U) {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet c₀ c₁) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (has : a < secondSplitPt L U F a b)
    (hsb : secondSplitPt L U F a b < b) (hFLU : F ∈ twoSidedLipschitzSet L U)
    {t : ℝ} (ht : t ∈ Set.Ioc (F.cdf a) (F.cdf b)) :
    let G := (secondPerturb hL.le hLU hFLU ha0 hb1 has hsb).val
    |F.quantile t - G.quantile t| < (b - a) - (F.cdf b - F.cdf a) / U := by
  intro G; have hU := hL.trans hLU
  have hc₁_pos : 0 < c₁ := by
    have := cdf_sub_bounds_of_twoSided hF ha0 hab.le hb1; nlinarith [sub_pos.mpr hab, hL.trans hc₀]
  obtain ⟨hu, hFu⟩ := F_quantile_mem_Ioc (hL.trans hc₀) hF ha0 hab hb1 ht
  have hca := (cdf_sub_bounds_of_twoSided hF ha0 hu.1.le (hu.2.trans hb1)).2
  have hcb := (cdf_sub_bounds_of_twoSided hF (ha0.trans hu.1.le) hu.2 hb1).2; rw [hFu] at hca hcb
  have hlo : (t - F.cdf a) / U + a < F.quantile t := by
    linarith [(div_le_iff₀ hc₁_pos).mpr (by linarith : t - F.cdf a ≤ (F.quantile t - a) * c₁),
      div_lt_div_of_pos_left (sub_pos.mpr ht.1) hc₁_pos hc₁]
  have hhi : F.quantile t ≤ (t - F.cdf b) / U + b := by
    have h2 : (t - F.cdf b) / c₁ ≤ (t - F.cdf b) / U := by
      rw [show (t - F.cdf b) / c₁ = -((F.cdf b - t) / c₁) by ring,
        show (t - F.cdf b) / U = -((F.cdf b - t) / U) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) hc₁_pos hc₁.le
    linarith [(le_div_iff₀ hc₁_pos).mpr (by linarith : (F.quantile t - b) * c₁ ≤ t - F.cdf b)]
  have hG : (t - F.cdf a) / U + a < G.quantile t ∧ G.quantile t ≤ (t - F.cdf b) / U + b := by
    let s := secondSplitPt L U F a b; rcases le_or_gt t (G.cdf s) with hts | hts
    · rw [secondPerturb_quantile_left hL hLU hFLU ha0 hb1 has hsb ht.1 hts]
      obtain ⟨h1, h2, _⟩ := secondPerturb_cdf_at_splitPt hL.le hLU hFLU ha0 hb1 has hsb
      have hba : b - a = (G.cdf s - F.cdf a) / L - (G.cdf s - F.cdf b) / U := by
        have hs1 : s - a = (G.cdf s - F.cdf a) / L := by rw [h1]; field_simp [hL.ne']; ring
        have hs2 : s - b = (G.cdf s - F.cdf b) / U := by rw [h2]; field_simp [hU.ne']; ring
        linarith
      have hdiff : (t - F.cdf b) / U + b - ((t - F.cdf a) / L + a) =
          (G.cdf s - t) * (1 / L - 1 / U) := by
        rw [show (t - F.cdf b) / U + b - ((t - F.cdf a) / L + a) =
          (t - F.cdf b) / U - (t - F.cdf a) / L + (b - a) by ring, hba]; ring
      have hm := mul_nonneg (sub_nonneg.mpr hts)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hL hLU.le))
      exact ⟨by linarith [div_lt_div_of_pos_left (sub_pos.mpr ht.1) hL hLU], by linarith⟩
    · rw [secondPerturb_quantile_right hL hLU hFLU ha0 hb1 has hsb hts ht.2]
      have hst := (cdf_sub_bounds_of_twoSided hF ha0 hab.le hb1).2.trans_lt
        (mul_lt_mul_of_pos_right hc₁ (sub_pos.mpr hab))
      have heq : (t - F.cdf b) / U + b - ((t - F.cdf a) / U + a) =
          (U * (b - a) - (F.cdf b - F.cdf a)) / U := by field_simp [hU.ne']; ring
      exact ⟨by linarith [div_pos (sub_pos.mpr hst) hU], le_rfl⟩
  rw [abs_lt]; constructor <;> linarith [show (t - F.cdf b) / U + b - ((t - F.cdf a) / U + a) =
    (b - a) - (F.cdf b - F.cdf a) / U by ring]

/-- Upper distance bound `dist F.val (secondPerturb ...).val < δ / 2` when
`(b - a) ^ 3 = 27 * δ ^ 2 / (16 * U)`. -/
theorem dist_secondPerturb_lt {L U c₀ c₁ δ : ℝ} (hL : 0 < L) (hLU : L < U) (hc₀ : L < c₀)
    (hc₁ : c₁ < U) (hδ : 0 < δ) {F : WassersteinUnit}
    (hF : F ∈ twoSidedLipschitzSet c₀ c₁) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hcube : (b - a) ^ 3 = 27 * δ ^ 2 / (16 * U))
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b)
    (hFLU : F ∈ twoSidedLipschitzSet L U) :
    dist F (secondPerturb hL.le hLU hFLU ha0 hb1 has hsb).val < δ / 2 := by
  let G := (secondPerturb hL.le hLU hFLU ha0 hb1 has hsb).val; have hU := hL.trans hLU
  have hFa_Fb := strictMonoOn_cdf_of_mem_twoSidedLipschitzSet (hL.trans hc₀) hF
    ⟨ha0, hab.le.trans hb1⟩ ⟨ha0.trans hab.le, hb1⟩ hab
  let C : ℝ := (b - a) - (F.cdf b - F.cdf a) / U
  have hC_pos : 0 < C := sub_pos.mpr <| (div_lt_iff₀ hU).mpr <| by
    linarith [(cdf_sub_bounds_of_twoSided hF ha0 hab.le hb1).2.trans_lt
      (mul_lt_mul_of_pos_right hc₁ (sub_pos.mpr hab))]
  have hint_sub := sub_sq_int (G₁ := F) (G₂ := G)
    (F.isCdf_cdf.nonneg a) hFa_Fb.le (F.isCdf_cdf.le_one b)
  have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_const.sub hint_sub) (fun t ht ↦ sub_pos.mpr <| by
      rw [← sq_abs (F.quantile t - G.quantile t)]
      exact pow_lt_pow_left₀ (secondPerturb_diff_lt hL hLU hc₀ hc₁ hF ha0 hab hb1 has hsb hFLU
        ⟨ht.1, ht.2.le⟩) (abs_nonneg _) two_ne_zero) hFa_Fb
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sub,
    intervalIntegral.integral_const, smul_eq_mul] at hint_pos
  have hdist_eq :
      dist F G ^ 2 = ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - G.quantile t) ^ 2 := by
    have h2 := dist_sq_split_two_disjoint (F := F) (G₁ := G) (G₂ := F) (F.isCdf_cdf.nonneg a)
      hFa_Fb.le le_rfl le_rfl (F.isCdf_cdf.le_one b)
      (fun _ ht ↦ secondPerturb_quantile_outside hL.le hLU hFLU ha0 hb1 has hsb ht) (fun _ _ ↦ rfl)
    rw [dist_comm] at h2; simpa [sub_self, zero_pow two_ne_zero] using h2
  let x : ℝ := U * (b - a) - (F.cdf b - F.cdf a); let y : ℝ := 2 * (F.cdf b - F.cdf a)
  have hx_nn : 0 ≤ x := by
    have hCU : C * U = x := by dsimp only [C, x]; field_simp [hU.ne']
    linarith [mul_pos hC_pos hU]
  have ham : C ^ 2 * (F.cdf b - F.cdf a) ≤ δ ^ 2 / 4 := by
    have ham_alg : x ^ 2 * y ≤ (2 * U * (b - a) / 3) ^ 3 := by
      have h0 : 0 ≤ (x - y) ^ 2 * (8 * x + y) / 27 := by
        have : 0 ≤ y := by dsimp only [y]; linarith
        positivity
      linarith [show (2 * U * (b - a) / 3) ^ 3 - x ^ 2 * y = (x - y) ^ 2 * (8 * x + y) / 27 by
        dsimp only [x, y]; ring]
    have h2 : (1 / (2 * U ^ 2)) * (2 * U * (b - a) / 3) ^ 3 = δ ^ 2 / 4 := by
      rw [show (1 / (2 * U ^ 2)) * (2 * U * (b - a) / 3) ^ 3 = (4 * U / 27) * (b - a) ^ 3 by
        field_simp [hU.ne']; ring, hcube]; field_simp [hU.ne']; norm_num
    exact (show C ^ 2 * (F.cdf b - F.cdf a) = (1 / (2 * U ^ 2)) * (x ^ 2 * y) by
      dsimp only [C, x, y]; field_simp [hU.ne']) ▸
      (mul_le_mul_of_nonneg_left ham_alg (by positivity)).trans_eq h2
  exact lt_of_pow_lt_pow_left₀ 2 (half_pos hδ).le
    (by rw [hdist_eq]; linarith [show δ ^ 2 / 4 = (δ / 2) ^ 2 by ring])

/-- Relative radius threshold
`min ((9 * L ^ 3 / (128 * U)) ^ (1 / 2) * min (1 / L - 1 / c₀) (1 / c₁ - 1 / U)) (1 / 2)`
controlling pairwise $W_2$-separation of two-slope perturbations inside `WassersteinLip L U`. -/
noncomputable def secondEpsZero (L U c₀ c₁ : ℝ) : ℝ :=
  min ((9 * L ^ 3 / (128 * U)) ^ (1 / 2 : ℝ) * min (1 / L - 1 / c₀) (1 / c₁ - 1 / U)) (1 / 2)

/-- Positivity of `secondEpsZero` under `0 < L < c₀ < c₁ < U`. -/
theorem secondEpsZero_pos {L U c₀ c₁ : ℝ} (hL : 0 < L) (hc₀ : L < c₀) (hc₀₁ : c₀ < c₁)
    (hc₁ : c₁ < U) : 0 < secondEpsZero L U c₀ c₁ := by
  have hc₀_pos := hL.trans hc₀; have hc₁_pos := hc₀_pos.trans hc₀₁; have hU_pos := hc₁_pos.trans hc₁
  exact lt_min (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (lt_min (sub_pos.mpr (one_div_lt_one_div_of_lt hL hc₀))
      (sub_pos.mpr (one_div_lt_one_div_of_lt hc₁_pos hc₁)))) (by norm_num)

/-- Upper bound `secondEpsZero L U c₀ c₁ ≤ 1 / 2`. -/
theorem secondEpsZero_le_half (L U c₀ c₁ : ℝ) : secondEpsZero L U c₀ c₁ ≤ 1 / 2 := min_le_right _ _

private lemma integral_sub_sq_lower {f : ℝ → ℝ} {p q c : ℝ} (α : ℝ) (hpq : p ≤ q)
    (hf : IntervalIntegrable f volume p q)
    (hpt : ∀ t ∈ Set.Ioc p q, α ^ 2 * (t - c) ^ 2 ≤ f t) :
    (α ^ 2 / 3) * ((q - c) ^ 3 - (p - c) ^ 3) ≤ ∫ t in p..q, f t := by
  have hci : IntervalIntegrable (fun t ↦ α ^ 2 * (t - c) ^ 2) volume p q :=
    (by fun_prop : Continuous fun t : ℝ ↦ α ^ 2 * (t - c) ^ 2).intervalIntegrable p q
  have hm := MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp hci)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp hf) measurableSet_Ioc hpt
  rw [← intervalIntegral.integral_of_le hpq, ← intervalIntegral.integral_of_le hpq,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) c, integral_pow] at hm
  linarith [show α ^ 2 * (((q - c) ^ (2 + 1) - (p - c) ^ (2 + 1)) / ((2 : ℕ) + 1 : ℝ)) =
    (α ^ 2 / 3) * ((q - c) ^ 3 - (p - c) ^ 3) by norm_num; ring]

private lemma F_quantile_upper_bounds {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    {F : WassersteinUnit} (hF : F ∈ twoSidedLipschitzSet c₀ c₁) {a b : ℝ} (ha0 : 0 ≤ a)
    (hab : a < b) (hb1 : b ≤ 1) {t : ℝ} (ht : t ∈ Set.Ioc (F.cdf a) (F.cdf b)) :
    F.quantile t ≤ (t - F.cdf a) / c₀ + a ∧ F.quantile t ≤ (t - F.cdf b) / c₁ + b := by
  obtain ⟨hu, hFu⟩ := F_quantile_mem_Ioc hc₀ hF ha0 hab hb1 ht
  have hca := (cdf_sub_bounds_of_twoSided hF ha0 hu.1.le (hu.2.trans hb1)).1
  have hcb := (cdf_sub_bounds_of_twoSided hF (ha0.trans hu.1.le) hu.2 hb1).2; rw [hFu] at hca hcb
  exact ⟨by linarith [(le_div_iff₀ hc₀).mpr (by linarith : (F.quantile t - a) * c₀ ≤ t - F.cdf a)],
    by linarith [(le_div_iff₀ hc₁).mpr (by linarith : (F.quantile t - b) * c₁ ≤ t - F.cdf b)]⟩

/-- Lower integral separation estimate on `(F.cdf a)..(F.cdf b)`. -/
theorem secondPerturb_integral_gt {L U c₀ c₁ δ : ℝ} (hL : 0 < L) (hLU : L < U) (hc₀ : L < c₀)
    (hc₀₁ : c₀ < c₁) (hc₁ : c₁ < U) (hδ : 0 < δ) {F : WassersteinUnit}
    (hF : F ∈ twoSidedLipschitzSet c₀ c₁) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hcube : (b - a) ^ 3 = 27 * δ ^ 2 / (16 * U))
    (has : a < secondSplitPt L U F a b) (hsb : secondSplitPt L U F a b < b)
    (hFLU : F ∈ twoSidedLipschitzSet L U) :
    2 * δ ^ 2 * (secondEpsZero L U c₀ c₁) ^ 2 <
      ∫ t in (F.cdf a)..(F.cdf b),
        (F.quantile t - (secondPerturb hL.le hLU hFLU ha0 hb1 has hsb).val.quantile t) ^ 2 := by
  let G := (secondPerturb hL.le hLU hFLU ha0 hb1 has hsb).val; let s := secondSplitPt L U F a b
  have hc₀_pos := hL.trans hc₀; have hc₁_pos := hc₀_pos.trans hc₀₁; have hU := hL.trans hLU
  obtain ⟨hGs1, hGs2, _⟩ := secondPerturb_cdf_at_splitPt hL.le hLU hFLU ha0 hb1 has hsb
  have hFa_Gs : F.cdf a < G.cdf s := by rw [hGs1]; linarith [mul_pos hL (sub_pos.mpr has)]
  have hGs_Fb : G.cdf s < F.cdf b := by rw [hGs2]; linarith [mul_pos hU (sub_pos.mpr hsb)]
  have hint_l : ((1 / L - 1 / c₀) ^ 2 / 3) * (G.cdf s - F.cdf a) ^ 3 ≤
      ∫ t in (F.cdf a)..(G.cdf s), (F.quantile t - G.quantile t) ^ 2 := by
    have h0 := integral_sub_sq_lower (1 / L - 1 / c₀) hFa_Gs.le (sub_sq_int (F.isCdf_cdf.nonneg a)
      hFa_Gs.le (hGs_Fb.le.trans (F.isCdf_cdf.le_one b))) fun t ht ↦ by
      have hFu_ub := (F_quantile_upper_bounds hc₀_pos hc₁_pos hF ha0 hab hb1
        ⟨ht.1, ht.2.trans hGs_Fb.le⟩).1
      have hGq := secondPerturb_quantile_left hL hLU hFLU ha0 hb1 has hsb ht.1 ht.2
      rw [show (F.quantile t - G.quantile t) ^ 2 = (G.quantile t - F.quantile t) ^ 2 by ring,
        ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hL hc₀.le))
        (sub_nonneg.mpr ht.1.le)) (by linarith [show (t - F.cdf a) / L + a -
          ((t - F.cdf a) / c₀ + a) = (1 / L - 1 / c₀) * (t - F.cdf a) by ring]) 2
    rw [sub_self, zero_pow (Nat.succ_ne_zero 2), sub_zero] at h0; exact h0
  have hint_r : ((1 / c₁ - 1 / U) ^ 2 / 3) * (F.cdf b - G.cdf s) ^ 3 ≤
      ∫ t in (G.cdf s)..(F.cdf b), (F.quantile t - G.quantile t) ^ 2 := by
    have h0 := integral_sub_sq_lower (1 / c₁ - 1 / U) hGs_Fb.le (sub_sq_int
      ((F.isCdf_cdf.nonneg a).trans hFa_Gs.le) hGs_Fb.le (F.isCdf_cdf.le_one b)) fun t ht ↦ by
      have hFu_ub := (F_quantile_upper_bounds hc₀_pos hc₁_pos hF ha0 hab hb1
        ⟨hFa_Gs.trans ht.1, ht.2⟩).2
      have hGq := secondPerturb_quantile_right hL hLU hFLU ha0 hb1 has hsb ht.1 ht.2
      rw [show (F.quantile t - G.quantile t) ^ 2 = (G.quantile t - F.quantile t) ^ 2 by ring,
        ← show ((1 / c₁ - 1 / U) * (F.cdf b - t)) ^ 2 =
          (1 / c₁ - 1 / U) ^ 2 * (t - F.cdf b) ^ 2 by ring]
      exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hc₁_pos hc₁.le))
        (sub_nonneg.mpr ht.2)) (by linarith [show (t - F.cdf b) / U + b -
          ((t - F.cdf b) / c₁ + b) = (1 / c₁ - 1 / U) * (F.cdf b - t) by ring]) 2
    linarith [h0, show (1 / c₁ - 1 / U) ^ 2 / 3 * ((F.cdf b - F.cdf b) ^ 3 -
      (G.cdf s - F.cdf b) ^ 3) = (1 / c₁ - 1 / U) ^ 2 / 3 * (F.cdf b - G.cdf s) ^ 3 by ring]
  let d := min (1 / L - 1 / c₀) (1 / c₁ - 1 / U)
  have hd : 0 < d := lt_min (sub_pos.mpr (one_div_lt_one_div_of_lt hL hc₀))
    (sub_pos.mpr (one_div_lt_one_div_of_lt hc₁_pos hc₁))
  have h12 : (d ^ 2 / 3) * ((G.cdf s - F.cdf a) ^ 3 + (F.cdf b - G.cdf s) ^ 3) ≤
      ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - G.quantile t) ^ 2 := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (sub_sq_int (G₁ := F) (G₂ := G) (F.isCdf_cdf.nonneg a) hFa_Gs.le
        (hGs_Fb.le.trans (F.isCdf_cdf.le_one b)))
      (sub_sq_int (G₁ := F) (G₂ := G) ((F.isCdf_cdf.nonneg a).trans hFa_Gs.le)
        hGs_Fb.le (F.isCdf_cdf.le_one b))).symm
    have h1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hd.le (min_le_left _ _) 2) (by norm_num : (0 : ℝ) ≤ 3))
      (pow_nonneg (sub_nonneg.mpr hFa_Gs.le) 3)
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hd.le (min_le_right _ _) 2) (by norm_num : (0 : ℝ) ≤ 3))
      (pow_nonneg (sub_nonneg.mpr hGs_Fb.le) 3)
    linarith
  have hcube_add : (F.cdf b - F.cdf a) ^ 3 ≤
      4 * ((G.cdf s - F.cdf a) ^ 3 + (F.cdf b - G.cdf s) ^ 3) := by
    have : 0 ≤ F.cdf b - F.cdf a := sub_nonneg.mpr (hFa_Gs.le.trans hGs_Fb.le)
    have : 0 ≤ 3 * (G.cdf s - F.cdf a - (F.cdf b - G.cdf s)) ^ 2 * (F.cdf b - F.cdf a) := by
      positivity
    linarith [show 4 * ((G.cdf s - F.cdf a) ^ 3 + (F.cdf b - G.cdf s) ^ 3) -
      (F.cdf b - F.cdf a) ^ 3 =
      3 * (G.cdf s - F.cdf a - (F.cdf b - G.cdf s)) ^ 2 * (F.cdf b - F.cdf a) by ring]
  have hstrict := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ((mul_lt_mul_of_pos_right hc₀
    (sub_pos.mpr hab)).trans_le (cdf_sub_bounds_of_twoSided hF ha0 hab.le hb1).1)
    (mul_nonneg hL.le (sub_nonneg.mpr hab.le)) three_ne_zero) (by positivity : 0 < d ^ 2 / 12)
  have hle_chain : (d ^ 2 / 12) * (F.cdf b - F.cdf a) ^ 3 ≤
      (d ^ 2 / 3) * ((G.cdf s - F.cdf a) ^ 3 + (F.cdf b - G.cdf s) ^ 3) := by
    have hm := mul_le_mul_of_nonneg_left hcube_add (by positivity : 0 ≤ d ^ 2 / 12)
    linarith [show (d ^ 2 / 12) * (4 * ((G.cdf s - F.cdf a) ^ 3 + (F.cdf b - G.cdf s) ^ 3)) =
      (d ^ 2 / 3) * ((G.cdf s - F.cdf a) ^ 3 + (F.cdf b - G.cdf s) ^ 3) by ring]
  have hval : (d ^ 2 / 12) * (L * (b - a)) ^ 3 =
      2 * δ ^ 2 * ((9 * L ^ 3 / (128 * U)) * d ^ 2) := by
    rw [mul_pow, hcube]; field_simp [hU.ne']; ring
  have heps_le : (secondEpsZero L U c₀ c₁) ^ 2 ≤ (9 * L ^ 3 / (128 * U)) * d ^ 2 := by
    have hr : ((9 * L ^ 3 / (128 * U)) ^ (1 / 2 : ℝ)) ^ 2 = 9 * L ^ 3 / (128 * U) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hsq := pow_le_pow_left₀ (secondEpsZero_pos hL hc₀ hc₀₁ hc₁).le
      (min_le_left _ _ : secondEpsZero L U c₀ c₁ ≤ (9 * L ^ 3 / (128 * U)) ^ (1 / 2 : ℝ) * d) 2
    rwa [mul_pow, hr] at hsq
  have heps_mul := mul_le_mul_of_nonneg_left heps_le (by positivity : 0 ≤ 2 * δ ^ 2)
  change _ < ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - G.quantile t) ^ 2; linarith

/-- Perturbation `F_l` on the `l`-th grid interval `[a_{l-1}(δ), a_l(δ)]`. -/
noncomputable def secondGridPerturb {L U c₀ c₁ δ : ℝ} (hL : 0 < L) (hLU : L < U)
    (hc₀ : L < c₀) (hc₁ : c₁ < U) (hδ : 0 < δ) {F : WassersteinLip L U}
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.val.cdf u - F.val.cdf v| ∧ |F.val.cdf u - F.val.cdf v| ≤ c₁ * |u - v|)
    {l : ℕ} (hl : 1 ≤ l) (hlK : l ≤ secondGridCount U δ) : WassersteinLip L U :=
  have hU : 0 < U := hL.trans hLU
  secondPerturb hL.le hLU F.mem (secondGridPt_nonneg hU.le (l - 1)) (secondGridPt_le_one hU hδ hlK)
    (lt_secondSplitPt hLU hc₁ hF (secondGridPt_nonneg hU.le _)
      (secondGridPt_lt_next hU hδ hl) (secondGridPt_le_one hU hδ hlK))
    (secondSplitPt_lt hLU hc₀ hF (secondGridPt_nonneg hU.le _)
      (secondGridPt_lt_next hU hδ hl) (secondGridPt_le_one hU hδ hlK))

/-- Pairwise separation `2 * δ * secondEpsZero L U c₀ c₁ ≤ dist F_l F_m` for distinct grid
perturbations `1 ≤ l < m ≤ secondGridCount U δ`. -/
theorem dist_secondPerturb_family_ge {L U c₀ c₁ δ : ℝ} (hL : 0 < L) (hLU : L < U)
    (hc₀ : L < c₀) (hc₀₁ : c₀ < c₁) (hc₁ : c₁ < U) (hδ : 0 < δ) {F : WassersteinLip L U}
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.val.cdf u - F.val.cdf v| ∧ |F.val.cdf u - F.val.cdf v| ≤ c₁ * |u - v|)
    {l m : ℕ} (hl : 1 ≤ l) (hlm : l < m) (hmK : m ≤ secondGridCount U δ) :
    2 * δ * secondEpsZero L U c₀ c₁ ≤
      dist (secondGridPerturb hL hLU hc₀ hc₁ hδ hF hl (hlm.le.trans hmK))
        (secondGridPerturb hL hLU hc₀ hc₁ hδ hF (hl.trans hlm.le) hmK) := by
  let Gl := secondGridPerturb hL hLU hc₀ hc₁ hδ hF hl (hlm.le.trans hmK)
  let Gm := secondGridPerturb hL hLU hc₀ hc₁ hδ hF (hl.trans hlm.le) hmK; have hU := hL.trans hLU
  have hal_am : secondGridPt U δ l ≤ secondGridPt U δ (m - 1) := mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_sub_one_of_lt hlm) (Real.rpow_nonneg (by positivity) _)
  have hsplit := dist_sq_split_two_disjoint (F := F.val) (G₁ := Gl.val) (G₂ := Gm.val)
    (F.val.isCdf_cdf.nonneg _) (F.val.isCdf_cdf.monotone (secondGridPt_lt_next hU hδ hl).le)
    (F.val.isCdf_cdf.monotone hal_am)
    (F.val.isCdf_cdf.monotone (secondGridPt_lt_next hU hδ (hl.trans hlm.le)).le)
    (F.val.isCdf_cdf.le_one _)
    (fun _ ht ↦ by
      dsimp only [Gl, secondGridPerturb]; exact secondPerturb_quantile_outside _ _ _ _ _ _ _ ht)
    (fun _ ht ↦ by
      dsimp only [Gm, secondGridPerturb]; exact secondPerturb_quantile_outside _ _ _ _ _ _ _ ht)
  have hgt : ∀ {k} (hk : 1 ≤ k) (hkK : k ≤ secondGridCount U δ),
      2 * δ ^ 2 * (secondEpsZero L U c₀ c₁) ^ 2 <
        ∫ t in (F.val.cdf (secondGridPt U δ (k - 1)))..(F.val.cdf (secondGridPt U δ k)),
          (F.val.quantile t -
            (secondGridPerturb hL hLU hc₀ hc₁ hδ hF hk hkK).val.quantile t) ^ 2 := by
    intro k hk hkK; dsimp only [secondGridPerturb]
    exact secondPerturb_integral_gt hL hLU hc₀ hc₀₁ hc₁ hδ (mem_twoSidedLipschitzSet_iff.mpr hF)
      (secondGridPt_nonneg hU.le _) (secondGridPt_lt_next hU hδ hk)
      (secondGridPt_le_one hU hδ hkK) (secondGridPt_sub_cube hU.le k hk) _ _ F.mem
  have hsq_gt : (2 * δ * secondEpsZero L U c₀ c₁) ^ 2 < dist Gl Gm ^ 2 := by
    rw [WassersteinLip.dist_def, hsplit]
    linarith [hgt hl (hlm.le.trans hmK), hgt (hl.trans hlm.le) hmK]
  exact (lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_gt).le

/-- Explicit $\sqrt{\log(1/\delta)}$ lower bound on `entropyIntegralHLU F δ` for small `δ > 0`.
-/
theorem prop_second_lower_bound {L U c₀ c₁ δ : ℝ} (hL : 0 < L) (hLU : L < U) (hc₀ : L < c₀)
    (hc₀₁ : c₀ < c₁) (hc₁ : c₁ < U) (hδ : 0 < δ) (hδ_le : δ ^ 2 ≤ 16 * U / 27)
    (F : WassersteinLip L U)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.val.cdf u - F.val.cdf v| ∧ |F.val.cdf u - F.val.cdf v| ≤ c₁ * |u - v|) :
    (secondEpsZero L U c₀ c₁ / 2) *
        √(1 + Real.log (Nat.floor ((16 * U / (27 * δ ^ 2)) ^ (1 / 3 : ℝ)) : ℝ)) ≤
      entropyIntegralHLU F δ := by
  have hU := hL.trans hLU
  have hK : 1 ≤ secondGridCount U δ := by
    rw [secondGridCount, Nat.one_le_floor_iff]
    simpa using Real.rpow_le_rpow zero_le_one
      ((one_le_div (by positivity)).mpr (by linarith : 27 * δ ^ 2 ≤ 16 * U))
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
  let f : Fin (secondGridCount U δ) → WassersteinLip L U := fun k ↦
    secondGridPerturb hL hLU hc₀ hc₁ hδ hF (Nat.succ_pos k.1) k.2
  have hdist : ∀ k, dist F (f k) ≤ δ / 2 := fun k ↦ by
    dsimp only [f, secondGridPerturb]; rw [WassersteinLip.dist_def]
    exact (dist_secondPerturb_lt hL hLU hc₀ hc₁ hδ (mem_twoSidedLipschitzSet_iff.mpr hF)
      (secondGridPt_nonneg hU.le _) (secondGridPt_lt_next hU hδ (Nat.succ_pos k.1))
      (secondGridPt_le_one hU hδ k.2) (secondGridPt_sub_cube hU.le _ (Nat.succ_pos k.1))
      _ _ F.mem).le
  have hsep : ∀ j k : Fin (secondGridCount U δ), j ≠ k →
      2 * δ * secondEpsZero L U c₀ c₁ ≤ dist (f j) (f k) := fun j k hjk ↦ by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · exact dist_secondPerturb_family_ge hL hLU hc₀ hc₀₁ hc₁ hδ hF
        (Nat.succ_pos _) (Nat.succ_lt_succ hlt) k.2
    · rw [dist_comm]
      exact dist_secondPerturb_family_ge hL hLU hc₀ hc₀₁ hc₁ hδ hF
        (Nat.succ_pos _) (Nat.succ_lt_succ hgt) j.2
  rw [entropyIntegralHLU_def]
  exact localEntropyIntegral_ge_of_separated_family hδ (secondEpsZero_pos hL hc₀ hc₀₁ hc₁)
    (secondEpsZero_le_half L U c₀ c₁) hK
    ((totallyBounded_univ_wassersteinLip L U).subset (Set.subset_univ _))
    (intervalIntegrable_entropyIntegralHLU F hδ) hdist hsep

/-- Divergence `entropyIntegralHLU F δ → +∞` as `δ → 0⁺` for any `F : WassersteinLip L U`
satisfying strictly tighter two-sided Lipschitz bounds `c₀` and `c₁` with `L < c₀ < c₁ < U`. -/
theorem prop_second {L U c₀ c₁ : ℝ} (hL : 0 < L) (hLU : L < U) (hc₀ : L < c₀)
    (hc₀₁ : c₀ < c₁) (hc₁ : c₁ < U) (F : WassersteinLip L U)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.val.cdf u - F.val.cdf v| ∧ |F.val.cdf u - F.val.cdf v| ≤ c₁ * |u - v|) :
    Tendsto (fun δ ↦ entropyIntegralHLU F δ) (𝓝[>] (0 : ℝ)) atTop := by
  have hU := hL.trans hLU; have hc_pos : 0 < 16 * U / 27 := by positivity
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (secondEpsZero L U c₀ c₁ / 2) *
          √(1 + Real.log (Nat.floor ((16 * U / 27 / δ ^ 2) ^ (1 / 3 : ℝ)) : ℝ)) ≤
        entropyIntegralHLU F δ := by
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hc_pos)] with δ hδ
    have h1 := pow_lt_pow_left₀ hδ.2 hδ.1.le two_ne_zero; rw [Real.sq_sqrt hc_pos.le] at h1
    rw [show (16 * U / 27) / δ ^ 2 = 16 * U / (27 * δ ^ 2) by ring]
    exact prop_second_lower_bound hL hLU hc₀ hc₀₁ hc₁ hδ.1 h1.le F hF
  exact tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hev <| tendsto_const_mul_sqrt_one_add_log_floor_rpow
    (half_pos (secondEpsZero_pos hL hc₀ hc₀₁ hc₁)) hc_pos

/-- Under the hypotheses of `prop_second`, `F : WassersteinLip L U` fails `ConditionA`. -/
theorem not_conditionA_wassersteinLip {L U c₀ c₁ : ℝ} (hL : 0 < L) (hLU : L < U)
    (hc₀ : L < c₀) (hc₀₁ : c₀ < c₁) (hc₁ : c₁ < U) (F : WassersteinLip L U)
    (hF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      c₀ * |u - v| ≤ |F.val.cdf u - F.val.cdf v| ∧ |F.val.cdf u - F.val.cdf v| ≤ c₁ * |u - v|) :
    ¬ ConditionA F := not_conditionA_of_tendsto_atTop (prop_second hL hLU hc₀ hc₀₁ hc₁ F hF)

end BoundsAndMain

/-! ### 4. Intended-Domain Joint-Satisfiability Witnesses -/

section Witnesses

private lemma cdf_uniform_zero_one_on_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (MeasureTheory.WassersteinIcc.uniform (p := 2) (a := 0) (b := 1) zero_lt_one).cdf u = u := by
  rw [MeasureTheory.WassersteinIcc.cdf_uniform_zero_one]
  rcases eq_or_lt_of_le hu.1 with rfl | h0
  · simp
  · rcases eq_or_lt_of_le hu.2 with rfl | h1
    · simp
    · rw [ite_eq_right (not_le.mpr h0), ite_eq_right (not_le.mpr h1)]

/-- Explicit uniform witness inside `WassersteinLip (1 / 2) 2`. -/
noncomputable def uniformWassersteinLip : WassersteinLip (1 / 2) 2 :=
  WassersteinLip.mk (MeasureTheory.WassersteinIcc.uniform (p := 2) (a := 0) (b := 1) zero_lt_one)
    (mem_twoSidedLipschitzSet_iff.mpr fun u hu v hv ↦ by
      rw [cdf_uniform_zero_one_on_Icc hu, cdf_uniform_zero_one_on_Icc hv]
      exact ⟨by nlinarith [abs_nonneg (u - v)], by nlinarith [abs_nonneg (u - v)]⟩)

/-- The uniform distribution on `[0, 1]` inside `WassersteinLip (1 / 2) 2` exhibits
`entropyIntegralHLU uniformWassersteinLip δ → +∞` as `δ → 0⁺`. -/
theorem tendsto_entropyIntegralHLU_uniformWassersteinLip :
    Tendsto (fun δ ↦ entropyIntegralHLU uniformWassersteinLip δ) (𝓝[>] (0 : ℝ)) atTop := by
  refine prop_second (c₀ := 3 / 4) (c₁ := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) uniformWassersteinLip fun u hu v hv ↦ ?_
  dsimp only [uniformWassersteinLip]
  rw [WassersteinLip.coe_mk, cdf_uniform_zero_one_on_Icc hu, cdf_uniform_zero_one_on_Icc hv]
  exact ⟨by nlinarith [abs_nonneg (u - v)], by nlinarith [abs_nonneg (u - v)]⟩

/-- The uniform distribution on `[0, 1]` fails `ConditionA` inside `WassersteinLip (1 / 2) 2`. -/
theorem not_conditionA_uniformWassersteinLip : ¬ ConditionA uniformWassersteinLip :=
  not_conditionA_of_tendsto_atTop tendsto_entropyIntegralHLU_uniformWassersteinLip

/-- Explicit non-uniform witness with CDF `(u + u ^ 2) / 2` on `[0, 1]` inside
`WassersteinLip (1 / 4) 2`. -/
noncomputable def quadraticWitness : WassersteinLip (1 / 4) 2 :=
  WassersteinLip.mk (WassersteinIcc.ofIsCdf isCdf_quadCdfFun
      (fun _ hu ↦ quadCdfFun_of_le_zero hu.le) (quadCdfFun_of_one_le le_rfl))
    (mem_twoSidedLipschitzSet_iff.mpr fun u hu v hv ↦ by
      rw [WassersteinIcc.cdf_ofIsCdf]; have h2 := quadCdfFun_twoSided hu hv
      exact ⟨by nlinarith [abs_nonneg (u - v)], by nlinarith [abs_nonneg (u - v)]⟩)

/-- The non-uniform distribution `quadraticWitness` satisfies
`entropyIntegralHLU quadraticWitness δ → +∞` as `δ → 0⁺`. -/
theorem tendsto_entropyIntegralHLU_quadraticWitness :
    Tendsto (fun δ ↦ entropyIntegralHLU quadraticWitness δ) (𝓝[>] (0 : ℝ)) atTop := by
  refine prop_second (c₀ := 1 / 2) (c₁ := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) quadraticWitness fun u hu v hv ↦ ?_
  dsimp only [quadraticWitness]; rw [WassersteinLip.coe_mk, WassersteinIcc.cdf_ofIsCdf]
  exact quadCdfFun_twoSided hu hv

/-- The non-uniform distribution `quadraticWitness` fails `ConditionA` inside
`WassersteinLip (1 / 4) 2`. -/
theorem not_conditionA_quadraticWitness : ¬ ConditionA quadraticWitness :=
  not_conditionA_of_tendsto_atTop tendsto_entropyIntegralHLU_quadraticWitness

end Witnesses

end Papers.arxiv_2609_08403
