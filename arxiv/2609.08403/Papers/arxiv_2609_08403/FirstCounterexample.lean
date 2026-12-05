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
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# First Counterexample on the Compact-Interval Quadratic Wasserstein Space

Formalizes the first counterexample showing that the local metric entropy condition
`Papers.«arxiv-2609.08403».ConditionA` fails on the full compact-interval quadratic Wasserstein
space `Papers.«arxiv-2609.08403».WassersteinUnit` at every distribution function `F` that is
strictly increasing and absolutely continuous on `[0, 1]` with derivative bounded away from `0` and
`∞` almost everywhere on `(0, 1)`.

## Main declarations

* `Papers.«arxiv-2609.08403».firstGridPt`, `Papers.«arxiv-2609.08403».firstGridCount`,
  `Papers.«arxiv-2609.08403».firstPerturbCdf`, `Papers.«arxiv-2609.08403».isCdf_firstPerturbCdf`,
  `Papers.«arxiv-2609.08403».firstPerturb`, `Papers.«arxiv-2609.08403».quantile_firstPerturb`,
  `Papers.«arxiv-2609.08403».firstGridPerturb`: perturbation grid points, grid size, flattened
  cumulative distribution functions, and exact quantile formula.
* `Papers.«arxiv-2609.08403».integral_quantile_sub_sq_firstPerturb_eq`,
  `Papers.«arxiv-2609.08403».dist_firstPerturb_le`,
  `Papers.«arxiv-2609.08403».dist_sq_firstPerturb_ge`,
  `Papers.«arxiv-2609.08403».dist_firstPerturb_ge`,
  `Papers.«arxiv-2609.08403».firstPerturb_iUnion_ball_subset`,
  `Papers.«arxiv-2609.08403».internalOpenCoveringNumber_firstPerturb_iUnion_ball_eq`:
  change-of-variables identity, quadratic Wasserstein distance bounds, pairwise separation,
  ball-union containment, and exact internal open-ball covering number.
* `Papers.«arxiv-2609.08403».prop_first_lower_bound`, `Papers.«arxiv-2609.08403».prop_first`,
  `Papers.«arxiv-2609.08403».not_conditionA_of_strictMono_ac_deriv_bounds`: explicit logarithmic
  lower bound on `entropyIntegralH F δ`, divergence as `δ → 0⁺`, and refutation of `ConditionA F`.
* `Papers.«arxiv-2609.08403».uniform_zero_one_satisfies_prop_first`,
  `Papers.«arxiv-2609.08403».quadCdf`, `Papers.«arxiv-2609.08403».quadCdf_satisfies_prop_first`:
  concrete intended-domain witnesses on `[0, 1]` (the uniform law and `u ↦ (u + u ^ 2) / 2`)
  jointly satisfying all hypotheses and refuting `ConditionA`.

## Source correspondence

* `A_note_on_a_local_entropy_condition_in_the_Wasserstein_space.tex`
  (`arXiv:2609.08403`, Section 2):
  * Grid construction and flattened distributions: `Papers.«arxiv-2609.08403».firstGridPt`,
    `Papers.«arxiv-2609.08403».firstGridCount`, `Papers.«arxiv-2609.08403».firstPerturbCdf`,
    `Papers.«arxiv-2609.08403».firstPerturb`, `Papers.«arxiv-2609.08403».quantile_firstPerturb`.
  * Distance bounds and separation (`\label{dist-Fmn}`):
    `Papers.«arxiv-2609.08403».dist_firstPerturb_le`,
    `Papers.«arxiv-2609.08403».dist_sq_firstPerturb_ge`,
    `Papers.«arxiv-2609.08403».dist_firstPerturb_ge`.
  * Covering containment and exact covering count (`\label{covering1}`, `\label{claim-entropy}`):
    `Papers.«arxiv-2609.08403».firstPerturb_iUnion_ball_subset`,
    `Papers.«arxiv-2609.08403».internalOpenCoveringNumber_firstPerturb_iUnion_ball_eq`.
  * Main theorem (`\label{thm:first}`): `Papers.«arxiv-2609.08403».prop_first_lower_bound`,
    `Papers.«arxiv-2609.08403».prop_first`,
    `Papers.«arxiv-2609.08403».not_conditionA_of_strictMono_ac_deriv_bounds`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_08403

/-! ### 1. Perturbation Grid and Flattened Distributions -/

section GridAndPerturb

/-- The `l`-th grid point $a_l(\delta) = (3 \delta^2 / (4 c_1))^{1/3} \cdot l$. -/
noncomputable def firstGridPt (c₁ δ : ℝ) (l : ℕ) : ℝ :=
  (3 * δ ^ 2 / (4 * c₁)) ^ (1 / 3 : ℝ) * l

lemma firstGridPt_def (c₁ δ : ℝ) (l : ℕ) :
    firstGridPt c₁ δ l = (3 * δ ^ 2 / (4 * c₁)) ^ (1 / 3 : ℝ) * l := rfl

@[simp] lemma firstGridPt_zero (c₁ δ : ℝ) : firstGridPt c₁ δ 0 = 0 := by simp [firstGridPt_def]

/-- Every grid point `firstGridPt c₁ δ l` is nonnegative when `0 ≤ c₁`. -/
theorem firstGridPt_nonneg {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (δ : ℝ) (l : ℕ) :
    0 ≤ firstGridPt c₁ δ l :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg l)

/-- Monotonicity of `firstGridPt c₁ δ` in the grid index `l` when `0 ≤ c₁`. -/
theorem firstGridPt_mono {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (δ : ℝ) : Monotone (firstGridPt c₁ δ) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Real.rpow_nonneg (by positivity) _)

/-- Every grid step difference cubes to `3 * δ ^ 2 / (4 * c₁)` for `1 ≤ l`. -/
theorem firstGridPt_sub_pow_three {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (δ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    (firstGridPt c₁ δ l - firstGridPt c₁ δ (l - 1)) ^ 3 = 3 * δ ^ 2 / (4 * c₁) := by
  have hsub : (l : ℝ) - ((l - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hl, Nat.cast_one]; ring
  have hdiff : firstGridPt c₁ δ l - firstGridPt c₁ δ (l - 1) =
      (3 * δ ^ 2 / (4 * c₁)) ^ (1 / 3 : ℝ) := by
    simp only [firstGridPt_def, ← mul_sub, hsub, mul_one]
  rw [hdiff, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- The grid interval count $L(\delta) = \lfloor (4 c_1 / (3 \delta^2))^{1/3} \rfloor$. -/
noncomputable def firstGridCount (c₁ δ : ℝ) : ℕ :=
  Nat.floor ((4 * c₁ / (3 * δ ^ 2)) ^ (1 / 3 : ℝ))

lemma firstGridCount_def (c₁ δ : ℝ) :
    firstGridCount c₁ δ = Nat.floor ((4 * c₁ / (3 * δ ^ 2)) ^ (1 / 3 : ℝ)) := rfl

/-- At least one grid interval fits inside `[0, 1]` whenever `0 < δ` and `δ ^ 2 ≤ 4 * c₁ / 3`. -/
theorem one_le_firstGridCount {c₁ δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ^ 2 ≤ 4 * c₁ / 3) :
    1 ≤ firstGridCount c₁ δ := by
  rw [firstGridCount_def, Nat.one_le_floor_iff]
  exact Real.one_le_rpow ((one_le_div (by positivity)).mpr (by linarith)) (by norm_num)

/-- Every grid point up to `firstGridCount c₁ δ` lies in `[0, 1]`. -/
theorem firstGridPt_le_one {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) {l : ℕ}
    (hl : l ≤ firstGridCount c₁ δ) : firstGridPt c₁ δ l ≤ 1 := by
  let r : ℝ := 4 * c₁ / (3 * δ ^ 2)
  have hr_pos : 0 < r := by positivity
  have hrpow_pos : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr_pos _
  have hl_le : (l : ℝ) ≤ r ^ (1 / 3 : ℝ) := (Nat.cast_le.mpr hl).trans (Nat.floor_le hrpow_pos.le)
  have hstep : (3 * δ ^ 2 / (4 * c₁)) ^ (1 / 3 : ℝ) = (r ^ (1 / 3 : ℝ))⁻¹ := by
    rw [show 3 * δ ^ 2 / (4 * c₁) = r⁻¹ by dsimp only [r]; rw [inv_div], Real.inv_rpow hr_pos.le]
  calc firstGridPt c₁ δ l
    _ = (r ^ (1 / 3 : ℝ))⁻¹ * l := by rw [firstGridPt_def, hstep]
    _ ≤ (r ^ (1 / 3 : ℝ))⁻¹ * r ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hl_le (by positivity)
    _ = 1 := inv_mul_cancel₀ hrpow_pos.ne'

/-- Flattened cumulative distribution function agreeing with `F.cdf` outside `[a, b)` and taking
the constant value `F.cdf a` on `[a, b)`. -/
noncomputable def firstPerturbCdf (F : WassersteinUnit) (a b u : ℝ) : ℝ :=
  if a ≤ u ∧ u < b then F.cdf a else F.cdf u

lemma firstPerturbCdf_def (F : WassersteinUnit) (a b : ℝ) :
    firstPerturbCdf F a b = fun u ↦ if a ≤ u ∧ u < b then F.cdf a else F.cdf u := rfl

@[simp, grind =] lemma firstPerturbCdf_apply (F : WassersteinUnit) (a b u : ℝ) :
    firstPerturbCdf F a b u = if a ≤ u ∧ u < b then F.cdf a else F.cdf u := rfl

/-- Flattening `F.cdf` across `[a, b)` for `a ≤ b` preserves `ProbabilityTheory.IsCdf`. -/
theorem isCdf_firstPerturbCdf (F : WassersteinUnit) {a b : ℝ} (hab : a ≤ b) :
    ProbabilityTheory.IsCdf (firstPerturbCdf F a b) := by
  refine isCdf_piecewisePatch (a := a) (b := b) F.isCdf_cdf
    (fun u hu ↦ by simp [firstPerturbCdf_apply, hu.not_ge])
    (fun u hu ↦ by simp [firstPerturbCdf_apply, hu.not_gt])
    (fun u hu v hv _ ↦ by simp [firstPerturbCdf_apply, hu.1, hu.2, hv.1, hv.2])
    (fun u hu ↦ by
      simp only [firstPerturbCdf_apply, hu.1, hu.2, and_self, ↓reduceIte]
      exact ⟨le_rfl, F.isCdf_cdf.monotone hab⟩)
    fun u hu ↦ (continuousWithinAt_const (b := F.cdf a)).congr_of_eventuallyEq
      (Eventually.mono (Ico_mem_nhdsGE hu.2) fun v hv ↦ by
        simp [firstPerturbCdf_apply, hu.1.trans hv.1, hv.2])
      (by simp [firstPerturbCdf_apply, hu.1, hu.2])

/-- Flattened probability distribution in `WassersteinUnit` obtained by patching `F.cdf` to the
constant `F.cdf a` on `[a, b)` for `0 ≤ a ≤ b ≤ 1`. -/
noncomputable def firstPerturb (F : WassersteinUnit) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : WassersteinUnit :=
  MeasureTheory.WassersteinIcc.ofIsCdf (isCdf_firstPerturbCdf F hab)
    (fun u hu ↦ by
      rw [firstPerturbCdf_apply, ite_eq_right fun h ↦ not_lt_of_ge (ha.trans h.1) hu,
        F.cdf_eq_zero_of_lt hu])
    (by
      rw [firstPerturbCdf_apply, ite_eq_right fun h ↦ not_lt_of_ge hb h.2, F.cdf_right_eq_one])

@[simp] theorem cdf_firstPerturb (F : WassersteinUnit) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : (firstPerturb F ha hab hb).cdf = firstPerturbCdf F a b :=
  MeasureTheory.WassersteinIcc.cdf_ofIsCdf _ _ _

/-- Exact quantile formula for `firstPerturb F ha hab hb`: on `(F.cdf a, F.cdf b]` it equals `b`,
and outside that interval it agrees with `F.quantile`. -/
theorem quantile_firstPerturb (F : WassersteinUnit) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (t : ℝ) :
    (firstPerturb F ha hab hb).quantile t =
      if F.cdf a < t ∧ t ≤ F.cdf b then b else F.quantile t := by
  have hq : (firstPerturb F ha hab hb).quantile t = sInf {u : ℝ | t ≤ firstPerturbCdf F a b u} := by
    rw [firstPerturb, MeasureTheory.WassersteinIcc.quantile_ofIsCdf,
      ProbabilityTheory.genInvCdf_apply]
  have hqF : F.quantile t = sInf {u : ℝ | t ≤ F.cdf u} := by
    rw [MeasureTheory.WassersteinIcc.quantile_apply, Measure.quantile_def]
    simp only [MeasureTheory.WassersteinIcc.cdf_apply]
  rw [hq, hqF]
  split_ifs with ht
  · have hset : {u : ℝ | t ≤ firstPerturbCdf F a b u} = Set.Ici b := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ici, firstPerturbCdf_apply]
      refine ⟨fun hu ↦ by_contra fun hub ↦ ?_, fun hub ↦ ?_⟩
      · rcases lt_or_ge u a with hua | hua
        · rw [ite_eq_right (fun h ↦ hua.not_ge h.1)] at hu
          exact (ht.1.trans_le hu).not_ge (F.isCdf_cdf.monotone hua.le)
        · rw [ite_eq_left ⟨hua, not_le.mp hub⟩] at hu; exact ht.1.not_ge hu
      · rw [ite_eq_right (fun h ↦ h.2.not_ge hub)]; exact ht.2.trans (F.isCdf_cdf.monotone hub)
    rw [hset, csInf_Ici]
  · have hset : {u : ℝ | t ≤ firstPerturbCdf F a b u} = {u : ℝ | t ≤ F.cdf u} := by
      ext u; simp only [Set.mem_ofPred_eq, firstPerturbCdf_apply]
      by_cases huab : a ≤ u ∧ u < b
      · rw [ite_eq_left huab]
        rcases le_or_gt t (F.cdf a) with hta | hta
        · exact iff_of_true hta (hta.trans (F.isCdf_cdf.monotone huab.1))
        · have hbt : F.cdf b < t := lt_of_not_ge fun htb ↦ ht ⟨hta, htb⟩
          exact iff_of_false hta.not_ge ((F.isCdf_cdf.monotone huab.2.le).trans_lt hbt).not_ge
      · rw [ite_eq_right huab]
    rw [hset]

/-- The `l`-th grid-flattened perturbation `F_{a_l, a_{l+1}}` for `l : Fin (firstGridCount c₁ δ)`.
Index `l` corresponds to the `(l + 1)`-th subinterval `[a_l, a_{l+1}]` of `[0, 1]`. -/
noncomputable def firstGridPerturb (F : WassersteinUnit) {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (l : Fin (firstGridCount c₁ δ)) : WassersteinUnit :=
  firstPerturb F (firstGridPt_nonneg hc₁.le δ l.1)
    (firstGridPt_mono hc₁.le δ (Nat.le_succ l.1)) (firstGridPt_le_one hc₁ hδ l.2)

lemma firstGridPerturb_def (F : WassersteinUnit) {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (l : Fin (firstGridCount c₁ δ)) :
    firstGridPerturb F hc₁ hδ l = firstPerturb F (firstGridPt_nonneg hc₁.le δ l.1)
      (firstGridPt_mono hc₁.le δ (Nat.le_succ l.1)) (firstGridPt_le_one hc₁ hδ l.2) := rfl

end GridAndPerturb

/-! ### 2. Quadratic Wasserstein Distance Bounds, Separation, and Covering Count -/

section DistanceAndCovering

private lemma intervalIntegral_eq_subinterval_of_zero {f : ℝ → ℝ} {a b : ℝ}
    (hint : IntervalIntegrable f volume 0 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hleft : ∀ t ∈ Set.Ioc (0 : ℝ) a, f t = 0) (hright : ∀ t ∈ Set.Ioc b 1, f t = 0) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in a..b, f t := by
  let hsub (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable f volume x y :=
    hint.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx hy)
  have h0a := hsub 0 a le_rfl ha (hab.trans hb)
  have habi := hsub a b ha hab hb
  have h0 : ∫ t in (0 : ℝ)..a, f t = 0 :=
    (intervalIntegral.integral_of_le ha).trans (setIntegral_eq_zero_of_forall_eq_zero hleft)
  have h1 : ∫ t in b..1, f t = 0 :=
    (intervalIntegral.integral_of_le hb).trans (setIntegral_eq_zero_of_forall_eq_zero hright)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h0a.trans habi)
      (hsub b 1 (ha.trans hab) hb le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals h0a habi, h0, h1, zero_add, add_zero]

private lemma intervalIntegral_eq_two_subintervals_of_zero {f : ℝ → ℝ} {a b c d : ℝ}
    (hint : IntervalIntegrable f volume 0 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (h0a : ∀ t ∈ Set.Ioc (0 : ℝ) a, f t = 0) (hbc0 : ∀ t ∈ Set.Ioc b c, f t = 0)
    (hd1 : ∀ t ∈ Set.Ioc d 1, f t = 0) :
    ∫ t in (0 : ℝ)..1, f t = (∫ t in a..b, f t) + (∫ t in c..d, f t) := by
  let hsub (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ d) : IntervalIntegrable f volume x y :=
    hint.mono_set (by
      rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (ha.trans hx) (hy.trans hd))
  have habi := hsub a b le_rfl hab (hbc.trans hcd)
  have hbci := hsub b c hab hbc hcd
  have h1 : ∫ t in b..c, f t = 0 :=
    (intervalIntegral.integral_of_le hbc).trans (setIntegral_eq_zero_of_forall_eq_zero hbc0)
  rw [intervalIntegral_eq_subinterval_of_zero hint ha (hab.trans (hbc.trans hcd)) hd h0a hd1,
    ← intervalIntegral.integral_add_adjacent_intervals (habi.trans hbci)
      (hsub c d (hab.trans hbc) hcd le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals habi hbci, h1, add_zero]

private lemma dist_sq_firstPerturb_eq_integral (F : WassersteinUnit) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist F (firstPerturb F ha hab hb) ^ 2 =
      ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - b) ^ 2 := by
  let G := firstPerturb F ha hab hb
  have hab' : F.cdf a ≤ F.cdf b := F.isCdf_cdf.monotone hab
  rw [MeasureTheory.WassersteinIcc.dist_sq_eq_intervalIntegral]
  trans ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - G.quantile t) ^ 2
  · exact intervalIntegral_eq_subinterval_of_zero
      (MeasureTheory.WassersteinIcc.intervalIntegrable_quantile_sub_sq F G)
      (F.isCdf_cdf.nonneg a) hab' (F.isCdf_cdf.le_one b)
      (fun t ht ↦ by simp [quantile_firstPerturb, ht.2.not_gt])
      (fun t ht ↦ by simp [quantile_firstPerturb, ht.1.not_ge])
  · rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hab']
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      dsimp only [G]; rw [quantile_firstPerturb, ite_eq_left ⟨ht.1, ht.2⟩]

/-- Change-of-variables formula on `(F.cdf a, F.cdf b)` for the flattened-perturbation integral:
`∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - b) ^ 2 = ∫ u in a..b, (u - b) ^ 2 * deriv F.cdf u`. -/
theorem integral_quantile_sub_sq_firstPerturb_eq (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - b) ^ 2 =
      ∫ u in a..b, (u - b) ^ 2 * deriv F.cdf u := by
  let d : WassersteinUnit :=
    MeasureTheory.WassersteinIcc.dirac (p := 2) (a := 0) (b := 1) b ⟨ha.trans hab, hb⟩
  have hint01 : IntervalIntegrable (fun t ↦ (F.quantile t - b) ^ 2) volume 0 1 := by
    refine (MeasureTheory.WassersteinIcc.intervalIntegrable_quantile_sub_sq F d).congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      dsimp only [d]
      rw [MeasureTheory.WassersteinIcc.quantile_dirac b ⟨ha.trans hab, hb⟩ ht.1 ht.2.le]
  have hintab : IntervalIntegrable (fun t ↦ (F.quantile t - b) ^ 2) volume (F.cdf a) (F.cdf b) :=
    hint01.mono_set (by
      rw [uIcc_of_le (F.isCdf_cdf.monotone hab), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (F.isCdf_cdf.nonneg a) (F.isCdf_cdf.le_one b))
  have hac_ab : AbsolutelyContinuousOnInterval F.cdf a b :=
    hac.mono (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  rw [← hac_ab.integral_deriv_smul_comp_of_monotoneOn hab (F.isCdf_cdf.monotone.monotoneOn _)
    hintab]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le hab] at hu
  rw [smul_eq_mul, quantile_cdf_eq_of_strictMonoOn F hmono ⟨ha.trans hu.1, hu.2.trans hb⟩,
    mul_comm]

private lemma dist_sq_firstPerturb_add_of_le (F : WassersteinUnit) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    dist (firstPerturb F ha hab (hbc.trans (hcd.trans hd)))
        (firstPerturb F (ha.trans (hab.trans hbc)) hcd hd) ^ 2 =
      dist F (firstPerturb F ha hab (hbc.trans (hcd.trans hd))) ^ 2 +
        dist F (firstPerturb F (ha.trans (hab.trans hbc)) hcd hd) ^ 2 := by
  let G₁ := firstPerturb F ha hab (hbc.trans (hcd.trans hd))
  let G₂ := firstPerturb F (ha.trans (hab.trans hbc)) hcd hd
  have hab' : F.cdf a ≤ F.cdf b := F.isCdf_cdf.monotone hab
  have hbc' : F.cdf b ≤ F.cdf c := F.isCdf_cdf.monotone hbc
  have hcd' : F.cdf c ≤ F.cdf d := F.isCdf_cdf.monotone hcd
  rw [MeasureTheory.WassersteinIcc.dist_sq_eq_intervalIntegral]
  trans (∫ t in (F.cdf a)..(F.cdf b), (G₁.quantile t - G₂.quantile t) ^ 2) +
      (∫ t in (F.cdf c)..(F.cdf d), (G₁.quantile t - G₂.quantile t) ^ 2)
  · exact intervalIntegral_eq_two_subintervals_of_zero
      (MeasureTheory.WassersteinIcc.intervalIntegrable_quantile_sub_sq G₁ G₂)
      (F.isCdf_cdf.nonneg a) hab' hbc' hcd' (F.isCdf_cdf.le_one d)
      (fun t ht ↦ by simp [quantile_firstPerturb, ht.2.not_gt,
        (ht.2.trans (hab'.trans hbc')).not_gt])
      (fun t ht ↦ by simp [quantile_firstPerturb, ht.1.not_ge, ht.2.not_gt])
      (fun t ht ↦ by simp [quantile_firstPerturb, ht.1.not_ge,
        ((hbc'.trans hcd').trans_lt ht.1).not_ge])
  · have hab_piece : ∫ t in (F.cdf a)..(F.cdf b), (G₁.quantile t - G₂.quantile t) ^ 2 =
        ∫ t in (F.cdf a)..(F.cdf b), (F.quantile t - b) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le hab']
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hnot : ¬ (F.cdf c < t ∧ t ≤ F.cdf d) := fun h ↦ h.1.not_ge (ht.2.trans hbc')
      dsimp only [G₁, G₂]; rw [quantile_firstPerturb, ite_eq_left ⟨ht.1, ht.2⟩,
        quantile_firstPerturb, ite_eq_right hnot, ← neg_sub, neg_sq]
    have hcd_piece : ∫ t in (F.cdf c)..(F.cdf d), (G₁.quantile t - G₂.quantile t) ^ 2 =
        ∫ t in (F.cdf c)..(F.cdf d), (F.quantile t - d) ^ 2 := by
      rw [intervalIntegral.integral_of_le hcd', intervalIntegral.integral_of_le hcd']
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hnot : ¬ (F.cdf a < t ∧ t ≤ F.cdf b) := fun h ↦ (hbc'.trans_lt ht.1).not_ge h.2
      dsimp only [G₁, G₂]
      rw [quantile_firstPerturb, ite_eq_right hnot, quantile_firstPerturb, ite_eq_left ⟨ht.1, ht.2⟩]
    rw [hab_piece, hcd_piece, dist_sq_firstPerturb_eq_integral, dist_sq_firstPerturb_eq_integral]

private lemma intervalIntegral_sub_sq (a b : ℝ) :
    ∫ u in a..b, (u - b) ^ 2 = (b - a) ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) b, integral_pow]; ring

private lemma intervalIntegral_mono_Ioo {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume a b) (hg₂ : IntervalIntegrable g₂ volume a b)
    (hle : ∀ᵐ u ∂volume, u ∈ Set.Ioo a b → g₁ u ≤ g₂ u) :
    ∫ u in a..b, g₁ u ≤ ∫ u in a..b, g₂ u := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_mono_ae_restrict
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg₁).mono_set Ioo_subset_Ioc_self)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg₂).mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr hle)

private lemma dist_sq_firstPerturb_bounds (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∀ {c₁ : ℝ}, (∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → deriv F.cdf u ≤ c₁) →
      dist F (firstPerturb F ha hab hb) ^ 2 ≤ (c₁ / 3) * (b - a) ^ 3) ∧
    (∀ {c₀ : ℝ}, (∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u) →
      (c₀ / 3) * (b - a) ^ 3 ≤ dist F (firstPerturb F ha hab hb) ^ 2) := by
  have hac_ab : AbsolutelyContinuousOnInterval F.cdf a b :=
    hac.mono (by rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  have hint_d : IntervalIntegrable (fun u ↦ (u - b) ^ 2 * deriv F.cdf u) volume a b :=
    hac_ab.intervalIntegrable_deriv.continuousOn_mul (by fun_prop)
  have hint_c (c : ℝ) : IntervalIntegrable (fun u ↦ (u - b) ^ 2 * c) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hdist : dist F (firstPerturb F ha hab hb) ^ 2 = ∫ u in a..b, (u - b) ^ 2 * deriv F.cdf u :=
    (dist_sq_firstPerturb_eq_integral F ha hab hb).trans
      (integral_quantile_sub_sq_firstPerturb_eq F hmono hac ha hab hb)
  refine ⟨fun {c₁} hderiv ↦ ?_, fun {c₀} hderiv ↦ ?_⟩ <;> rw [hdist]
  · refine (intervalIntegral_mono_Ioo hab hint_d (hint_c c₁) ?_).trans_eq ?_
    · filter_upwards [hderiv] with u hu hua
      exact mul_le_mul_of_nonneg_left (hu ⟨ha.trans_lt hua.1, hua.2.trans_le hb⟩) (sq_nonneg _)
    · rw [intervalIntegral.integral_mul_const, intervalIntegral_sub_sq]; ring
  · refine (le_of_eq ?_).trans (intervalIntegral_mono_Ioo hab (hint_c c₀) hint_d ?_)
    · rw [intervalIntegral.integral_mul_const, intervalIntegral_sub_sq]; ring
    · filter_upwards [hderiv] with u hu hua
      exact mul_le_mul_of_nonneg_left (hu ⟨ha.trans_lt hua.1, hua.2.trans_le hb⟩) (sq_nonneg _)

/-- Quadratic Wasserstein ball containment for a single flattened perturbation: if
`(b - a) ^ 3 = 3 * δ ^ 2 / (4 * c₁)` and `deriv F.cdf ≤ c₁` a.e. on `(0, 1)`, then
`dist F (firstPerturb F ha hab hb) ≤ δ / 2`. -/
theorem dist_firstPerturb_le (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 ≤ δ)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → deriv F.cdf u ≤ c₁)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hcube : (b - a) ^ 3 = 3 * δ ^ 2 / (4 * c₁)) :
    dist F (firstPerturb F ha hab hb) ≤ δ / 2 := by
  have hsq : dist F (firstPerturb F ha hab hb) ^ 2 ≤ (δ / 2) ^ 2 := by
    calc dist F (firstPerturb F ha hab hb) ^ 2
      _ ≤ (c₁ / 3) * (b - a) ^ 3 := (dist_sq_firstPerturb_bounds F hmono hac ha hab hb).1 hderiv
      _ = (c₁ / 3) * (3 * δ ^ 2 / (4 * c₁)) := by rw [hcube]
      _ = (δ / 2) ^ 2 := by field_simp [hc₁.ne']; norm_num
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

/-- Squared Wasserstein separation between distinct grid perturbations: for `l ≠ m` in
`Fin (firstGridCount c₁ δ)`, the squared distance between `firstGridPerturb F hc₁ hδ m` and
`firstGridPerturb F hc₁ hδ l` is at least `4 * δ ^ 2 * (√(c₀ / (8 * c₁))) ^ 2`. -/
theorem dist_sq_firstPerturb_ge (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₀ c₁ δ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u)
    {l m : Fin (firstGridCount c₁ δ)} (hlm : l ≠ m) :
    4 * δ ^ 2 * (√(c₀ / (8 * c₁))) ^ 2 ≤
      dist (firstGridPerturb F hc₁ hδ m) (firstGridPerturb F hc₁ hδ l) ^ 2 := by
  wlog hlt : l < m generalizing l m
  · exact dist_comm (firstGridPerturb F hc₁ hδ m) (firstGridPerturb F hc₁ hδ l) ▸
      this hlm.symm (lt_of_le_of_ne (not_lt.mp hlt) hlm.symm)
  have hadd :
      dist (firstGridPerturb F hc₁ hδ l) (firstGridPerturb F hc₁ hδ m) ^ 2 =
        dist F (firstGridPerturb F hc₁ hδ l) ^ 2 +
          dist F (firstGridPerturb F hc₁ hδ m) ^ 2 := by
    simpa only [firstGridPerturb_def] using dist_sq_firstPerturb_add_of_le F
      (firstGridPt_nonneg hc₁.le δ l.1) (firstGridPt_mono hc₁.le δ (Nat.le_succ l.1))
      (firstGridPt_mono hc₁.le δ (Fin.lt_def.mp hlt))
      (firstGridPt_mono hc₁.le δ (Nat.le_succ m.1)) (firstGridPt_le_one hc₁ hδ m.2)
  have hcube (k : ℕ) : (firstGridPt c₁ δ (k + 1) - firstGridPt c₁ δ k) ^ 3 =
      3 * δ ^ 2 / (4 * c₁) := by
    simpa [Nat.add_sub_cancel] using firstGridPt_sub_pow_three hc₁.le δ (l := k + 1) (by omega)
  rw [dist_comm, hadd, Real.sq_sqrt (by positivity)]
  calc 4 * δ ^ 2 * (c₀ / (8 * c₁))
    _ = (c₀ / 3) * (3 * δ ^ 2 / (4 * c₁)) + (c₀ / 3) * (3 * δ ^ 2 / (4 * c₁)) := by
        field_simp [hc₁.ne']; ring
    _ = (c₀ / 3) * (firstGridPt c₁ δ (l.1 + 1) - firstGridPt c₁ δ l.1) ^ 3 +
          (c₀ / 3) * (firstGridPt c₁ δ (m.1 + 1) - firstGridPt c₁ δ m.1) ^ 3 := by
        rw [hcube l.1, hcube m.1]
    _ ≤ dist F (firstGridPerturb F hc₁ hδ l) ^ 2 + dist F (firstGridPerturb F hc₁ hδ m) ^ 2 :=
        add_le_add ((dist_sq_firstPerturb_bounds F hmono hac (firstGridPt_nonneg hc₁.le δ l.1)
          (firstGridPt_mono hc₁.le δ (Nat.le_succ l.1))
          (firstGridPt_le_one hc₁ hδ l.2)).2 hderiv)
          ((dist_sq_firstPerturb_bounds F hmono hac (firstGridPt_nonneg hc₁.le δ m.1)
          (firstGridPt_mono hc₁.le δ (Nat.le_succ m.1))
          (firstGridPt_le_one hc₁ hδ m.2)).2 hderiv)

/-- Pairwise quadratic Wasserstein separation between distinct grid perturbations: for `l ≠ m` in
`Fin (firstGridCount c₁ δ)`,
`2 * δ * √(c₀ / (8 * c₁)) ≤ dist (firstGridPerturb F hc₁ hδ l) (firstGridPerturb F hc₁ hδ m)`. -/
theorem dist_firstPerturb_ge (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₀ c₁ δ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u)
    {l m : Fin (firstGridCount c₁ δ)} (hlm : l ≠ m) :
    2 * δ * √(c₀ / (8 * c₁)) ≤
      dist (firstGridPerturb F hc₁ hδ l) (firstGridPerturb F hc₁ hδ m) := by
  have hsq := dist_sq_firstPerturb_ge F hmono hac hc₀ hc₁ hδ hderiv hlm.symm
  rw [show 4 * δ ^ 2 * (√(c₀ / (8 * c₁))) ^ 2 = (2 * δ * √(c₀ / (8 * c₁))) ^ 2 by ring] at hsq
  exact (Real.sqrt_sq (by positivity)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq dist_nonneg))

private lemma sqrt_div_eight_le_half {c₀ c₁ : ℝ} (hc₀₁ : c₀ ≤ c₁) (hc₁ : 0 < c₁) :
    √(c₀ / (8 * c₁)) ≤ 1 / 2 := by
  have hle : c₀ / (8 * c₁) ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hc₀₁ (by positivity : (0 : ℝ) ≤ 8 * c₁)
    have h2 : c₁ / (8 * c₁) = 1 / 8 := by field_simp [hc₁.ne']
    linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))

private lemma dist_firstGridPerturb_le (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₁ δ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → deriv F.cdf u ≤ c₁)
    (l : Fin (firstGridCount c₁ δ)) :
    dist F (firstGridPerturb F hc₁ hδ l) ≤ δ / 2 := by
  rw [firstGridPerturb_def]
  refine dist_firstPerturb_le F hmono hac hc₁ hδ.le hderiv _ _ _ ?_
  simpa [Nat.add_sub_cancel] using firstGridPt_sub_pow_three hc₁.le δ (l := l.1 + 1) (by omega)

/-- Union of open `(δ * ε)`-balls centered at the grid perturbations lies inside `Metric.ball F δ`
for all `ε < √(c₀ / (8 * c₁))`. -/
theorem firstPerturb_iUnion_ball_subset (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₀ c₁ δ ε : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁) (hδ : 0 < δ)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → deriv F.cdf u ≤ c₁)
    (hε : ε < √(c₀ / (8 * c₁))) :
    (⋃ l : Fin (firstGridCount c₁ δ),
        Metric.ball (firstGridPerturb F (hc₀.trans_le hc₀₁) hδ l) (δ * ε)) ⊆
      Metric.ball F δ :=
  iUnion_ball_subset_ball_of_dist_le hδ
    (hε.trans_le (sqrt_div_eight_le_half hc₀₁ (hc₀.trans_le hc₀₁)))
    (dist_firstGridPerturb_le F hmono hac (hc₀.trans_le hc₀₁) hδ hderiv)

/-- Exact internal open-ball covering number at radius `δ * ε` for the union of open `(δ * ε)`-balls
around the grid perturbations, when `0 < ε < √(c₀ / (8 * c₁))`. -/
theorem internalOpenCoveringNumber_firstPerturb_iUnion_ball_eq (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₀ c₁ δ ε : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ : 0 < δ)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u)
    (hε_pos : 0 < ε) (hε_lt : ε < √(c₀ / (8 * c₁))) :
    Metric.internalOpenCoveringNumber
        (⋃ l : Fin (firstGridCount c₁ δ), Metric.ball (firstGridPerturb F hc₁ hδ l) (δ * ε))
        (δ * ε) =
      firstGridCount c₁ δ := by
  have hsep0 : ∀ l m : Fin (firstGridCount c₁ δ), l ≠ m →
      2 * δ * √(c₀ / (8 * c₁)) ≤
        dist (firstGridPerturb F hc₁ hδ l) (firstGridPerturb F hc₁ hδ m) :=
    fun l m hlm ↦ dist_firstPerturb_ge F hmono hac hc₀.le hc₁ hδ hderiv hlm
  have hf_inj : Function.Injective (firstGridPerturb F hc₁ hδ) :=
    fun l m hlm ↦ by_contra fun hne ↦ by
      have hpos : 0 < 2 * δ * √(c₀ / (8 * c₁)) :=
        mul_pos (mul_pos two_pos hδ) (Real.sqrt_pos.mpr (by positivity))
      linarith [hlm ▸ hsep0 l m hne, dist_self (firstGridPerturb F hc₁ hδ m)]
  have hsep : ∀ l m : Fin (firstGridCount c₁ δ), l ≠ m →
      2 * δ * ε ≤ dist (firstGridPerturb F hc₁ hδ l) (firstGridPerturb F hc₁ hδ m) :=
    fun l m hlm ↦ (mul_le_mul_of_nonneg_left hε_lt.le (by positivity)).trans (hsep0 l m hlm)
  exact internalOpenCoveringNumber_iUnion_ball_eq hδ hε_pos hf_inj hsep

end DistanceAndCovering

/-! ### 3. Main Theorems of Section 2 -/

section MainTheorems

/-- Quantitative logarithmic lower bound on `entropyIntegralH F δ` for small `δ > 0`. -/
theorem prop_first_lower_bound (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u ∧ deriv F.cdf u ≤ c₁)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ^ 2 ≤ 4 * c₁ / 3) :
    (1 / (4 * √2)) * √(c₀ / c₁) *
        √(1 + Real.log (Nat.floor ((4 * c₁ / (3 * δ ^ 2)) ^ (1 / 3 : ℝ)) : ℝ)) ≤
      entropyIntegralH F δ := by
  have hc₁ : 0 < c₁ := hc₀.trans_le hc₀₁
  let ε₀ : ℝ := √(c₀ / (8 * c₁))
  have hbound := localEntropyIntegral_ge_of_separated_family hδ (Real.sqrt_pos.mpr (by positivity))
    (sqrt_div_eight_le_half hc₀₁ hc₁) (one_le_firstGridCount hδ hδ_le)
    ((totallyBounded_wassersteinInterval 0 1).subset (Set.subset_univ _))
    (intervalIntegrable_entropyIntegralH F hδ)
    (dist_firstGridPerturb_le F hmono hac hc₁ hδ (hderiv.mono fun _ hu h ↦ (hu h).2))
    (fun _ _ hlm ↦ dist_firstPerturb_ge F hmono hac hc₀.le hc₁ hδ
      (hderiv.mono fun _ hu h ↦ (hu h).1) hlm)
  have hconst : ε₀ / 2 = (1 / (4 * √2)) * √(c₀ / c₁) := by
    dsimp only [ε₀]
    rw [show c₀ / (8 * c₁) = (c₀ / c₁) / (4 * 2) by ring, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rwa [hconst, ← entropyIntegralH_def, firstGridCount_def] at hbound

/-- Divergence of the local entropy integral `entropyIntegralH F δ` as `δ → 0⁺` for any strictly
increasing, absolutely continuous `F : WassersteinUnit` whose derivative is bounded away from `0`
and `∞` almost everywhere on `(0, 1)`. -/
theorem prop_first (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    (hc : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧
      ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u ∧ deriv F.cdf u ≤ c₁) :
    Tendsto (fun δ ↦ entropyIntegralH F δ) (𝓝[>] (0 : ℝ)) atTop := by
  rcases hc with ⟨c₀, c₁, hc₀, hc₀₁, hderiv⟩
  have hc₁ : 0 < c₁ := hc₀.trans_le hc₀₁
  let α : ℝ := (1 / (4 * √2)) * √(c₀ / c₁)
  let c : ℝ := 4 * c₁ / 3
  have hα : 0 < α := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hc_pos : 0 < c := by positivity
  refine tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_
    (tendsto_const_mul_sqrt_one_add_log_floor_rpow hα hc_pos)
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr hc_pos)] with δ hδ
  have hδ_le : δ ^ 2 ≤ 4 * c₁ / 3 := by
    have hlt := pow_lt_pow_left₀ hδ.2 hδ.1.le two_ne_zero
    rw [Real.sq_sqrt hc_pos.le] at hlt; exact hlt.le
  simpa only [α, c, div_div, mul_comm (3 : ℝ) (δ ^ 2)] using
    prop_first_lower_bound F hmono hac hc₀ hc₀₁ hderiv hδ.1 hδ_le

/-- Failure of `ConditionA F` for any strictly increasing, absolutely continuous
`F : WassersteinUnit` whose derivative is bounded away from `0` and `∞` almost everywhere on
`(0, 1)`. -/
theorem not_conditionA_of_strictMono_ac_deriv_bounds (F : WassersteinUnit)
    (hmono : StrictMonoOn F.cdf (Set.Icc 0 1)) (hac : AbsolutelyContinuousOnInterval F.cdf 0 1)
    (hc : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧
      ∀ᵐ u ∂volume, u ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv F.cdf u ∧ deriv F.cdf u ≤ c₁) :
    ¬ ConditionA F :=
  not_conditionA_of_tendsto_atTop
    (by simpa only [entropyIntegralH_def] using prop_first F hmono hac hc)

end MainTheorems

/-! ### 4. Intended-Domain Joint-Satisfiability Witnesses -/

section Witnesses

/-- The uniform distribution on `[0, 1]` satisfies all hypotheses of `prop_first` with
`c₀ = c₁ = 1`, exhibits local entropy divergence `entropyIntegralH u δ → ∞`, fails `ConditionA`,
and realizes a Dirac conditional Fréchet mean failing `ConditionA`. -/
theorem uniform_zero_one_satisfies_prop_first :
    let _ : MeasurableSpace WassersteinUnit := borel WassersteinUnit
    let u : WassersteinUnit :=
      MeasureTheory.WassersteinIcc.uniform (p := 2) (a := 0) (b := 1) zero_lt_one
    StrictMonoOn u.cdf (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval u.cdf 0 1 ∧
      (∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → (1 : ℝ) ≤ deriv u.cdf x ∧ deriv u.cdf x ≤ 1) ∧
      Tendsto (fun δ ↦ entropyIntegralH u δ) (𝓝[>] 0) atTop ∧
      ¬ ConditionA u ∧
      IsConditionalFrechetMean (Measure.dirac u) u := by
  let _ : MeasurableSpace WassersteinUnit := borel WassersteinUnit
  have _ : BorelSpace WassersteinUnit := ⟨rfl⟩
  let u : WassersteinUnit :=
    MeasureTheory.WassersteinIcc.uniform (p := 2) (a := 0) (b := 1) zero_lt_one
  have hu_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, u.cdf x = x := fun x hx ↦ by
    rw [MeasureTheory.WassersteinIcc.cdf_uniform_zero_one]
    split_ifs with h0 h1 <;> [exact (le_antisymm h0 hx.1).symm; exact le_antisymm h1 hx.2; rfl]
  have hmono : StrictMonoOn u.cdf (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
    rwa [hu_eq x hx, hu_eq y hy]
  have hac : AbsolutelyContinuousOnInterval u.cdf 0 1 :=
    (LipschitzWith.id.lipschitzOnWith (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval.congr
      fun x hx ↦ (hu_eq x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)).symm
  have hderiv : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 →
      (1 : ℝ) ≤ deriv u.cdf x ∧ deriv u.cdf x ≤ 1 :=
    Eventually.of_forall fun x hx ↦ by
      have hev : u.cdf =ᶠ[𝓝 x] id :=
        Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hu_eq y (Ioo_subset_Icc_self hy)
      rw [((hasDerivAt_id x).congr_of_eventuallyEq hev).deriv]
      exact ⟨le_rfl, le_rfl⟩
  have hcond : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧
      ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv u.cdf x ∧ deriv u.cdf x ≤ c₁ :=
    ⟨1, 1, zero_lt_one, le_rfl, hderiv⟩
  exact ⟨hmono, hac, hderiv, prop_first u hmono hac hcond,
    not_conditionA_of_strictMono_ac_deriv_bounds u hmono hac hcond,
    isConditionalFrechetMean_dirac u⟩

/-- Non-uniform distribution in `WassersteinUnit` with cumulative distribution function
`u ↦ (u + u ^ 2) / 2` on `[0, 1]`. -/
noncomputable def quadCdf : WassersteinUnit :=
  MeasureTheory.WassersteinIcc.ofIsCdf isCdf_quadCdfFun
    (fun _ hu ↦ quadCdfFun_of_le_zero hu.le) (quadCdfFun_of_one_le le_rfl)

@[simp] theorem cdf_quadCdf : quadCdf.cdf = quadCdfFun :=
  MeasureTheory.WassersteinIcc.cdf_ofIsCdf _ _ _

/-- The non-uniform quadratic distribution `quadCdf` satisfies all hypotheses of `prop_first` with
`c₀ = 1 / 2` and `c₁ = 3 / 2`, exhibits local entropy divergence, and fails `ConditionA`. -/
theorem quadCdf_satisfies_prop_first :
    StrictMonoOn quadCdf.cdf (Set.Icc 0 1) ∧
      AbsolutelyContinuousOnInterval quadCdf.cdf 0 1 ∧
      (∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 →
        (1 / 2 : ℝ) ≤ deriv quadCdf.cdf x ∧ deriv quadCdf.cdf x ≤ 3 / 2) ∧
      Tendsto (fun δ ↦ entropyIntegralH quadCdf δ) (𝓝[>] 0) atTop ∧
      ¬ ConditionA quadCdf := by
  have hmono : StrictMonoOn quadCdf.cdf (Set.Icc 0 1) := fun x hx y hy hxy ↦ by
    rw [cdf_quadCdf, quadCdfFun_of_mem_Icc hx, quadCdfFun_of_mem_Icc hy]
    linarith [pow_le_pow_left₀ hx.1 hxy.le 2]
  have hac : AbsolutelyContinuousOnInterval quadCdf.cdf 0 1 := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := (3 / 2 : ℝ≥0)) ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx y hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ≥0))]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, Real.dist_eq, cdf_quadCdf, quadCdfFun_of_mem_Icc hx,
      quadCdfFun_of_mem_Icc hy, show (x + x ^ 2) / 2 - (y + y ^ 2) / 2 =
        (1 + x + y) / 2 * (x - y) by ring, abs_mul,
      show ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩) (abs_nonneg _)
  have hderiv : ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 →
      (1 / 2 : ℝ) ≤ deriv quadCdf.cdf x ∧ deriv quadCdf.cdf x ≤ 3 / 2 :=
    Eventually.of_forall fun x hx ↦ by
      have hev : quadCdf.cdf =ᶠ[𝓝 x] (fun y : ℝ ↦ (y + y ^ 2) / 2) :=
        Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
          rw [cdf_quadCdf, quadCdfFun_of_mem_Icc (Ioo_subset_Icc_self hy)]
      have hdx_poly : HasDerivAt (fun y : ℝ ↦ (y + y ^ 2) / 2) ((1 + 2 * x) / 2) x := by
        simpa using ((hasDerivAt_id x).add ((hasDerivAt_id x).pow 2)).div_const 2
      rw [(hdx_poly.congr_of_eventuallyEq hev).deriv]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcond : ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧
      ∀ᵐ x ∂volume, x ∈ Set.Ioo (0 : ℝ) 1 → c₀ ≤ deriv quadCdf.cdf x ∧ deriv quadCdf.cdf x ≤ c₁ :=
    ⟨1 / 2, 3 / 2, by norm_num, by norm_num, hderiv⟩
  exact ⟨hmono, hac, hderiv, prop_first quadCdf hmono hac hcond,
    not_conditionA_of_strictMono_ac_deriv_bounds quadCdf hmono hac hcond⟩

end Witnesses

end Papers.arxiv_2609_08403
