module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24752.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Pointwise Fractional Inner Bound for Bounded Lipschitz Functions

This module formalizes `Lemma 2.4` (`Lip func`, `main.tex:623-629`) of `arxiv-2610.24752` under
standard Lean axioms: for `0 < s < 1` and `0 < q ≤ ∞`, any `L`-Lipschitz function `u : X → ℝ`
with `0 ≤ u ≤ 1` satisfies `fracInner μ s q u x ≤ C * L ^ s` everywhere on a doubling metric
measure space.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section LipschitzBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ennreal_div_mul {a b c : ℝ≥0∞} (hb0 : b ≠ 0) (hb : b ≠ ⊤) :
    a / (b * c) = (a / b) / c := by
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hb0) (Or.inl hb), ← mul_assoc,
    ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Pointwise inner integral bound for bounded `L`-Lipschitz functions at `q < ∞`
(`Lemma 2.4`, `Lip func`, `main.tex:623-629`). -/
theorem exists_lintegral_fracKernel_le_of_lipschitz [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ} {u : X → ℝ}, 0 ≤ L → (∀ x y, |u x - u y| ≤ L * dist x y) →
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) → ∀ x : X,
        (∫⁻ y, fracKernel μ s q u x y ∂μ) ≤ ENNReal.ofReal (C * L ^ (s * q)) := by
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun {L u} _ _ _ x ↦ False.elim (hEmpty.false x)⟩
  let S₁ : ℝ := (2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (-((1 - s) * q)))
  let S₂ : ℝ := 1 / (1 - (2 : ℝ) ^ (-(s * q)))
  have hpow1 : (2 : ℝ) ^ (-((1 - s) * q)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos (sub_pos.mpr hs1) hq))
  have hpow2 : (2 : ℝ) ^ (-(s * q)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hs0 hq))
  have hS₁ : 0 < S₁ := div_pos (by positivity) (sub_pos.mpr hpow1)
  have hS₂ : 0 < S₂ := div_pos one_pos (sub_pos.mpr hpow2)
  let C : ℝ := (cD : ℝ) ^ 2 * (S₁ + S₂)
  have hC : 0 < C := by
    have hcD1 : 1 ≤ cD := hD.one_le_of_exists_closedBall_pos_ne_top
      ⟨x₀, 1, one_pos, (measure_ball_pos_of_openPos μ x₀ one_pos).trans_le
        (measure_mono ball_subset_closedBall), measure_closedBall_ne_top_of_bounded⟩
    have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast zero_lt_one.trans_le hcD1
    exact mul_pos (sq_pos_of_pos hcD_pos) (add_pos hS₁ hS₂)
  refine ⟨C, hC, fun {L u} hL_nonneg hLip hu01 x ↦ ?_⟩
  rcases eq_or_lt_of_le hL_nonneg with rfl | hL
  · have hconst : ∀ y : X, u x = u y := fun y ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      ((hLip x y).trans_eq (zero_mul _)) (abs_nonneg _)))
    have hker0 : ∀ y : X, fracKernel μ s q u x y = 0 := fun y ↦ by
      rw [fracKernel_def]; simp [hconst y]
    simp [hker0]
  let A_small : ℕ → Set X := fun k ↦
    ball x (((2 : ℝ) ^ k * L)⁻¹) \ ball x (((2 : ℝ) ^ (k + 1) * L)⁻¹)
  let A_large : ℕ → Set X := fun k ↦
    ball x ((2 : ℝ) ^ (k + 1) / L) \ ball x ((2 : ℝ) ^ k / L)
  have hcov : {y : X | 0 < dist x y} ⊆ (⋃ k : ℕ, A_small k) ∪ (⋃ k : ℕ, A_large k) := by
    intro y hy
    change 0 < dist x y at hy
    by_cases hlt : dist x y < L⁻¹
    · left
      have hex : ∃ m : ℕ, ((2 : ℝ) ^ m * L)⁻¹ ≤ dist x y := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (L * dist x y)⁻¹ one_lt_two
        refine ⟨m, ?_⟩
        have hm2 : 1 < (2 : ℝ) ^ m * (L * dist x y) :=
          (inv_lt_iff_one_lt_mul₀ (mul_pos hL hy)).mp hm
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      classical
      let m := Nat.find hex
      have hm_spec : ((2 : ℝ) ^ m * L)⁻¹ ≤ dist x y := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero, one_mul] at hm_spec
        exact (not_le_of_gt hlt) hm_spec
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hk_gt : dist x y < ((2 : ℝ) ^ k * L)⁻¹ := by
        by_contra! hge
        have hlt_m : k < m := hk ▸ Nat.lt_succ_self k
        exact Nat.find_min hex hlt_m hge
      rw [hk] at hm_spec
      exact mem_iUnion.mpr ⟨k, by
        simpa only [A_small, Set.mem_sdiff, mem_ball, dist_comm, not_lt] using ⟨hk_gt, hm_spec⟩⟩
    · right
      have hge : L⁻¹ ≤ dist x y := le_of_not_gt hlt
      have hex : ∃ m : ℕ, dist x y < (2 : ℝ) ^ m / L := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (L * dist x y) one_lt_two
        exact ⟨m, (lt_div_iff₀ hL).mpr (by linarith)⟩
      classical
      let m := Nat.find hex
      have hm_spec : dist x y < (2 : ℝ) ^ m / L := Nat.find_spec hex
      have hm_ne : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero, one_div] at hm_spec
        exact (not_le_of_gt hm_spec) hge
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
      have hk_ge : (2 : ℝ) ^ k / L ≤ dist x y := by
        by_contra! hlt_k
        have hkm : k < m := by omega
        exact Nat.find_min hex hkm hlt_k
      rw [hk] at hm_spec
      exact mem_iUnion.mpr ⟨k, by
        simpa only [A_large, Set.mem_sdiff, mem_ball, dist_comm, not_lt] using ⟨hm_spec, hk_ge⟩⟩
  have hzero_on : ∀ y, y ∉ {y : X | 0 < dist x y} → fracKernel μ s q u x y = 0 := fun y hy ↦ by
    have h0 : dist x y = 0 := le_antisymm (not_lt.mp hy) dist_nonneg
    rw [fracKernel_def]; simp [h0]
  have hsplit : ∫⁻ y, fracKernel μ s q u x y ∂μ ≤
      (∑' k : ℕ, ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ) +
        (∑' k : ℕ, ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ) := by
    have hmeas_pos : MeasurableSet {y : X | 0 < dist x y} :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).measurableSet
    calc ∫⁻ y, fracKernel μ s q u x y ∂μ
      _ = ∫⁻ y, ({y : X | 0 < dist x y}.indicator (fun z ↦ fracKernel μ s q u x z)) y ∂μ :=
        lintegral_congr fun y ↦ by
          by_cases hy : 0 < dist x y
          · simp [hy]
          · simp [hy, hzero_on y hy]
      _ = ∫⁻ y in {y : X | 0 < dist x y}, fracKernel μ s q u x y ∂μ :=
        lintegral_indicator hmeas_pos _
      _ ≤ ∫⁻ y in (⋃ k : ℕ, A_small k) ∪ (⋃ k : ℕ, A_large k), fracKernel μ s q u x y ∂μ :=
        lintegral_mono_set hcov
      _ ≤ (∫⁻ y in ⋃ k : ℕ, A_small k, fracKernel μ s q u x y ∂μ) +
          (∫⁻ y in ⋃ k : ℕ, A_large k, fracKernel μ s q u x y ∂μ) :=
        lintegral_union_le _ _ _
      _ ≤ (∑' k : ℕ, ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ) +
          (∑' k : ℕ, ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ) :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
  have hsmall_term : ∀ k : ℕ, ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ ≤
      ENNReal.ofReal ((cD : ℝ) ^ 2 * (2 : ℝ) ^ q * L ^ (s * q)) *
        ENNReal.ofReal (((2 : ℝ) ^ (-((1 - s) * q))) ^ k) := fun k ↦ by
    let r_k : ℝ := ((2 : ℝ) ^ (k + 1) * L)⁻¹
    have hrk_pos : 0 < r_k := by positivity
    have h2rk : 2 * r_k = ((2 : ℝ) ^ k * L)⁻¹ := by
      dsimp [r_k]; rw [pow_succ', mul_assoc, mul_inv]; field_simp
    have hpt : ∀ y ∈ A_small k, fracKernel μ s q u x y ≤
        ENNReal.ofReal ((2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k) /
          μ (ball x r_k) := fun y hy ↦ by
      have hy_ub : dist x y < 2 * r_k := by simpa [A_small, h2rk, mem_ball, dist_comm] using hy.1
      have hy_lb : r_k ≤ dist x y := by simpa [A_small, r_k, mem_ball, dist_comm] using hy.2
      have hxy_pos : 0 < dist x y := hrk_pos.trans_le hy_lb
      rw [fracKernel_of_dist_pos hq hxy_pos]
      have hnum : |u x - u y| ^ q ≤ (2 * (r_k * L)) ^ q := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
        exact (hLip x y).trans (by nlinarith)
      have h2rkL : 2 * (r_k * L) = (2 : ℝ) ^ (-(k : ℝ)) := by
        dsimp [r_k]
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ']
        field_simp [hL.ne']
      have hnum' : |u x - u y| ^ q ≤ (2 : ℝ) ^ (-(k : ℝ) * q) := by
        calc |u x - u y| ^ q ≤ ((2 : ℝ) ^ (-(k : ℝ))) ^ q := h2rkL ▸ hnum
          _ = (2 : ℝ) ^ (-(k : ℝ) * q) := by rw [← Real.rpow_mul zero_le_two]
      have hden_dist : r_k ^ (s * q) ≤ dist x y ^ (s * q) :=
        Real.rpow_le_rpow hrk_pos.le hy_lb (mul_pos hs0 hq).le
      have hrk_pow : (r_k ^ (s * q))⁻¹ = L ^ (s * q) * (2 : ℝ) ^ (((k : ℝ) + 1) * s * q) := by
        dsimp [r_k]
        rw [← Real.inv_rpow (by positivity), inv_inv, Real.mul_rpow (by positivity) hL.le,
          mul_comm _ (L ^ (s * q)), ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul zero_le_two]
        push_cast; ring_nf
      have hquot : |u x - u y| ^ q / r_k ^ (s * q) ≤
          (2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k := by
        have hquo1 : |u x - u y| ^ q / r_k ^ (s * q) ≤
            (2 : ℝ) ^ (-(k : ℝ) * q) * (r_k ^ (s * q))⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hnum' (inv_nonneg.mpr (Real.rpow_nonneg hrk_pos.le _))
        have h2pow : (2 : ℝ) ^ (-(k : ℝ) * q) * (2 : ℝ) ^ (((k : ℝ) + 1) * s * q) =
            (2 : ℝ) ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((1 - s) * q))) k,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
            ← Real.rpow_add zero_lt_two]
          congr 1; ring
        have h2sq_le : (2 : ℝ) ^ (s * q) ≤ (2 : ℝ) ^ q :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hs1, hq])
        calc |u x - u y| ^ q / r_k ^ (s * q)
          _ ≤ (2 : ℝ) ^ (-(k : ℝ) * q) * (r_k ^ (s * q))⁻¹ := hquo1
          _ = L ^ (s * q) * ((2 : ℝ) ^ (-(k : ℝ) * q) * (2 : ℝ) ^ (((k : ℝ) + 1) * s * q)) := by
            rw [hrk_pow]; ring
          _ = (2 : ℝ) ^ (s * q) * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k := by
            rw [h2pow]; ring
          _ ≤ (2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k := by
            gcongr
      have hμ_le : μ (ball x r_k) ≤ μ (ball x (dist x y)) := measure_mono (ball_subset_ball hy_lb)
      have hden_le : ENNReal.ofReal (r_k ^ (s * q)) * μ (ball x r_k) ≤
          ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y)) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hden_dist) hμ_le zero_le zero_le
      calc ENNReal.ofReal (|u x - u y| ^ q) /
            (ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y)))
        _ ≤ ENNReal.ofReal (|u x - u y| ^ q) /
            (ENNReal.ofReal (r_k ^ (s * q)) * μ (ball x r_k)) :=
          ENNReal.div_le_div_left hden_le _
        _ = (ENNReal.ofReal (|u x - u y| ^ q) / ENNReal.ofReal (r_k ^ (s * q))) / μ (ball x r_k) :=
          ennreal_div_mul (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hrk_pos _)).ne'
            ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (|u x - u y| ^ q / r_k ^ (s * q)) / μ (ball x r_k) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hrk_pos _)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k) /
            μ (ball x r_k) := ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hquot) _
    have hAsub : A_small k ⊆ ball x (2 * r_k) := h2rk ▸ sdiff_subset
    have hμ_ub : μ (A_small k) ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball x r_k) :=
      (measure_mono hAsub).trans (hD.measure_ball_two_mul_le x hrk_pos)
    calc ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ
      _ ≤ ∫⁻ _ in A_small k,
          ENNReal.ofReal ((2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k) /
            μ (ball x r_k) ∂μ := setLIntegral_mono_ae measurable_const.aemeasurable
          (Eventually.of_forall hpt)
      _ = (ENNReal.ofReal ((2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k) /
            μ (ball x r_k)) * μ (A_small k) := setLIntegral_const _ _
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k) /
            μ (ball x r_k)) * ((cD : ℝ≥0∞) ^ 2 * μ (ball x r_k)) :=
        mul_le_mul_right hμ_ub _
      _ = (cD : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal ((2 : ℝ) ^ q * L ^ (s * q) * ((2 : ℝ) ^ (-((1 - s) * q))) ^ k) := by
        rw [div_eq_mul_inv, mul_assoc, mul_left_comm (μ (ball x r_k))⁻¹,
          ENNReal.inv_mul_cancel (measure_ball_pos_of_openPos μ x hrk_pos).ne'
            measure_ball_ne_top_of_bounded, mul_one, mul_comm]
      _ = ENNReal.ofReal ((cD : ℝ) ^ 2 * (2 : ℝ) ^ q * L ^ (s * q)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-((1 - s) * q))) ^ k) := by
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have hlarge_term : ∀ k : ℕ, ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ ≤
      ENNReal.ofReal ((cD : ℝ) ^ 2 * L ^ (s * q)) *
        ENNReal.ofReal (((2 : ℝ) ^ (-(s * q))) ^ k) := fun k ↦ by
    let r_k : ℝ := (2 : ℝ) ^ k / L
    have hrk_pos : 0 < r_k := by positivity
    have h2rk : 2 * r_k = (2 : ℝ) ^ (k + 1) / L := by dsimp [r_k]; rw [pow_succ']; ring
    have hpt : ∀ y ∈ A_large k, fracKernel μ s q u x y ≤
        ENNReal.ofReal (L ^ (s * q) * ((2 : ℝ) ^ (-(s * q))) ^ k) / μ (ball x r_k) := fun y hy ↦ by
      have hy_lb : r_k ≤ dist x y := by simpa [A_large, r_k, mem_ball, dist_comm] using hy.2
      have hxy_pos : 0 < dist x y := hrk_pos.trans_le hy_lb
      rw [fracKernel_of_dist_pos hq hxy_pos]
      have hnum : |u x - u y| ^ q ≤ 1 := by
        have hdiff_le : |u x - u y| ≤ 1 := by
          have hx01 := hu01 x
          have hy01 := hu01 y
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact Real.rpow_le_one (abs_nonneg _) hdiff_le hq.le
      have hden_dist : r_k ^ (s * q) ≤ dist x y ^ (s * q) :=
        Real.rpow_le_rpow hrk_pos.le hy_lb (mul_pos hs0 hq).le
      have hquot : 1 / r_k ^ (s * q) = L ^ (s * q) * ((2 : ℝ) ^ (-(s * q))) ^ k := by
        dsimp [r_k]
        rw [Real.div_rpow (by positivity) hL.le, one_div_div,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ (-(s * q))) k,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
        congr 2; ring
      have hμ_le : μ (ball x r_k) ≤ μ (ball x (dist x y)) := measure_mono (ball_subset_ball hy_lb)
      have hden_le : ENNReal.ofReal (r_k ^ (s * q)) * μ (ball x r_k) ≤
          ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y)) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hden_dist) hμ_le zero_le zero_le
      calc ENNReal.ofReal (|u x - u y| ^ q) /
            (ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y)))
        _ ≤ ENNReal.ofReal 1 / (ENNReal.ofReal (r_k ^ (s * q)) * μ (ball x r_k)) :=
          ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hnum) hden_le
        _ = (ENNReal.ofReal 1 / ENNReal.ofReal (r_k ^ (s * q))) / μ (ball x r_k) :=
          ennreal_div_mul (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hrk_pos _)).ne'
            ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (1 / r_k ^ (s * q)) / μ (ball x r_k) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hrk_pos _)]
        _ = ENNReal.ofReal (L ^ (s * q) * ((2 : ℝ) ^ (-(s * q))) ^ k) / μ (ball x r_k) := by
          rw [hquot]
    have hAsub : A_large k ⊆ ball x (2 * r_k) := h2rk ▸ sdiff_subset
    have hμ_ub : μ (A_large k) ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball x r_k) :=
      (measure_mono hAsub).trans (hD.measure_ball_two_mul_le x hrk_pos)
    calc ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ
      _ ≤ ∫⁻ _ in A_large k,
          ENNReal.ofReal (L ^ (s * q) * ((2 : ℝ) ^ (-(s * q))) ^ k) / μ (ball x r_k) ∂μ :=
        setLIntegral_mono_ae measurable_const.aemeasurable (Eventually.of_forall hpt)
      _ = (ENNReal.ofReal (L ^ (s * q) * ((2 : ℝ) ^ (-(s * q))) ^ k) / μ (ball x r_k)) *
          μ (A_large k) := setLIntegral_const _ _
      _ ≤ (ENNReal.ofReal (L ^ (s * q) * ((2 : ℝ) ^ (-(s * q))) ^ k) / μ (ball x r_k)) *
          ((cD : ℝ≥0∞) ^ 2 * μ (ball x r_k)) := mul_le_mul_right hμ_ub _
      _ = ENNReal.ofReal ((cD : ℝ) ^ 2 * L ^ (s * q)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-(s * q))) ^ k) := by
        rw [div_eq_mul_inv, mul_assoc, mul_left_comm (μ (ball x r_k))⁻¹,
          ENNReal.inv_mul_cancel (measure_ball_pos_of_openPos μ x hrk_pos).ne'
            measure_ball_ne_top_of_bounded, mul_one, mul_comm, ← ENNReal.coe_pow,
          ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  have hsum_small : (∑' k : ℕ, ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ) ≤
      ENNReal.ofReal ((cD : ℝ) ^ 2 * S₁ * L ^ (s * q)) := by
    have htsum_eq : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-((1 - s) * q))) ^ k) =
        ENNReal.ofReal (1 / (1 - (2 : ℝ) ^ (-((1 - s) * q)))) := by
      have hr0 : 0 ≤ (2 : ℝ) ^ (-((1 - s) * q)) := by positivity
      have hsumb := hasSum_geometric_of_lt_one hr0 hpow1
      rw [one_div, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr0 k) hsumb.summable,
        hsumb.tsum_eq]
    calc (∑' k : ℕ, ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((cD : ℝ) ^ 2 * (2 : ℝ) ^ q * L ^ (s * q)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-((1 - s) * q))) ^ k) := tsum_le_tsum hsmall_term
      _ = ENNReal.ofReal ((cD : ℝ) ^ 2 * (2 : ℝ) ^ q * L ^ (s * q)) *
          ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-((1 - s) * q))) ^ k) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((cD : ℝ) ^ 2 * S₁ * L ^ (s * q)) := by
        rw [htsum_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [S₁]; ring
  have hsum_large : (∑' k : ℕ, ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ) ≤
      ENNReal.ofReal ((cD : ℝ) ^ 2 * S₂ * L ^ (s * q)) := by
    have htsum_eq : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(s * q))) ^ k) = ENNReal.ofReal S₂ := by
      have hr0 : 0 ≤ (2 : ℝ) ^ (-(s * q)) := by positivity
      have hsumb := hasSum_geometric_of_lt_one hr0 hpow2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr0 k) hsumb.summable,
        hsumb.tsum_eq]; dsimp [S₂]; rw [one_div]
    calc (∑' k : ℕ, ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((cD : ℝ) ^ 2 * L ^ (s * q)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-(s * q))) ^ k) := tsum_le_tsum hlarge_term
      _ = ENNReal.ofReal ((cD : ℝ) ^ 2 * L ^ (s * q)) *
          ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(s * q))) ^ k) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((cD : ℝ) ^ 2 * S₂ * L ^ (s * q)) := by
        rw [htsum_eq, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  calc ∫⁻ y, fracKernel μ s q u x y ∂μ
    _ ≤ (∑' k : ℕ, ∫⁻ y in A_small k, fracKernel μ s q u x y ∂μ) +
        (∑' k : ℕ, ∫⁻ y in A_large k, fracKernel μ s q u x y ∂μ) := hsplit
    _ ≤ ENNReal.ofReal ((cD : ℝ) ^ 2 * S₁ * L ^ (s * q)) +
        ENNReal.ofReal ((cD : ℝ) ^ 2 * S₂ * L ^ (s * q)) := add_le_add hsum_small hsum_large
    _ = ENNReal.ofReal (C * L ^ (s * q)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [C]; ring

/-- Unified `fracInner` bound for bounded `L`-Lipschitz functions (`Lemma 2.4`, `main.tex:623-629`)
covering all `q ∈ (0, ∞]`. -/
theorem exists_fracInner_le_of_lipschitz [OpensMeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ} {u : X → ℝ}, 0 ≤ L → (∀ x y, |u x - u y| ≤ L * dist x y) →
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) → ∀ x : X,
        fracInner μ s q u x ≤ ENNReal.ofReal (C * L ^ s) := by
  by_cases htop : q = ⊤
  · subst htop
    refine ⟨1, one_pos, fun {L u} hL_nonneg hLip hu01 x ↦ ?_⟩
    rcases eq_or_lt_of_le hL_nonneg with rfl | hL
    · have hconst : ∀ y : X, u x = u y := fun y ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((hLip x y).trans_eq (zero_mul _)) (abs_nonneg _)))
      rw [fracInner_top]
      exact essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ by
        dsimp only; split_ifs <;> simp [hconst y])
    · rw [fracInner_top, one_mul]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      split_ifs with hd
      · exact zero_le
      · have hxy : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hle : dist x y ≤ L⁻¹
        · have h1 : |u x - u y| ≤ L * dist x y := hLip x y
          calc |u x - u y| / dist x y ^ s ≤ L * dist x y / dist x y ^ s :=
                div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hxy.le s)
            _ = L * dist x y ^ (1 - s) := by
              rw [Real.rpow_sub hxy, Real.rpow_one]; ring
            _ ≤ L * (L⁻¹) ^ (1 - s) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hxy.le hle (sub_pos.mpr hs1).le) hL.le
            _ = L ^ s := by
              rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, mul_comm,
                ← Real.rpow_add_one hL.ne']
              congr 1; ring
        · have hgt : L⁻¹ < dist x y := lt_of_not_ge hle
          have h1 : |u x - u y| ≤ 1 := abs_le.mpr ⟨by linarith [hu01 x, hu01 y],
            by linarith [hu01 x, hu01 y]⟩
          calc |u x - u y| / dist x y ^ s ≤ 1 / dist x y ^ s :=
                div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hxy.le s)
            _ ≤ 1 / (L⁻¹) ^ s := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (inv_pos.mpr hL) s)
              (Real.rpow_le_rpow (inv_pos.mpr hL).le hgt.le hs0.le)
            _ = L ^ s := by rw [one_div, Real.inv_rpow hL.le, inv_inv]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    obtain ⟨C₀, hC₀, hbound⟩ := exists_lintegral_fracKernel_le_of_lipschitz hD hs0 hs1 hqr
    refine ⟨C₀ ^ (1 / q.toReal), Real.rpow_pos_of_pos hC₀ _, fun {L u} hL hLip hu01 x ↦ ?_⟩
    rw [fracInner_of_ne_top _ _ htop]
    have h1 := ENNReal.rpow_le_rpow (hbound hL hLip hu01 x) (one_div_nonneg.mpr hqr.le)
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg hL _))
      (one_div_nonneg.mpr hqr.le), Real.mul_rpow hC₀.le (Real.rpow_nonneg hL _),
      ← Real.rpow_mul hL, mul_assoc s, mul_one_div_cancel hqr.ne', mul_one]

end LipschitzBound

end Papers.arxiv_2610_24752

end
