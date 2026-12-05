module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.HyperbolicOperator

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Test-Space Admissibility for the Hyperbolic Operator

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the Roumieu
and Beurling test-space domain admissibility theorems for `hyperbolicPDO` on `U ⊆ ℝ^2`: for every
log-convex non-quasianalytic weight sequence `L`, the shifted normalized sequence `shiftNormSeq L m`
(with `m = max 1 (2 * k)`) is log-convex, normalized, weight-sequence, and non-quasianalytic, and
both the identity inclusion and the formal adjoint `(hyperbolicPDO U a b p q k)^*` map
`𝒟_{\{K\}}(U)` into `𝒟_{\{L\}}(U)` and `𝒟_{(K)}(U)` into `𝒟_{(L)}(U)`.

## Main declarations

- `Papers.arxiv_2607_28112.hyperbolicPDO_roumieu_admissible`: Roumieu `{K}`-to-`{L}`
  test-space admissibility for `hyperbolicPDO` and its formal adjoint.
- `Papers.arxiv_2607_28112.hyperbolicPDO_beurling_admissible`: Beurling `(K)`-to-`(L)`
  test-space admissibility for `hyperbolicPDO` and its formal adjoint.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.3
  (`Definition \ref{locsovdef}`, `Theorem \ref{Thm12igeneral}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Complex Filter Finset MultiIndex Real Set TopologicalSpace
open scoped ContDiff Distributions Topology

private noncomputable def shiftNormSeq (L : ℕ → ℝ) (m q : ℕ) : ℝ :=
  (max 1 (L 0 / L 1)) ^ (q - m) * (L (q - m) / L 0)

private lemma shiftNormSeq_pos {L : ℕ → ℝ} (hL : IsPosSeq1D L) (m q : ℕ) :
    0 < shiftNormSeq L m q :=
  mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _)
    (div_pos (isPosSeq1D_iff.mp hL _) (isPosSeq1D_iff.mp hL 0))

private lemma shiftNormSeq_of_le {L : ℕ → ℝ} (hL : IsPosSeq1D L) {m q : ℕ} (hqm : q ≤ m) :
    shiftNormSeq L m q = 1 := by
  rw [shiftNormSeq, Nat.sub_eq_zero_of_le hqm, pow_zero, one_mul,
    div_self (isPosSeq1D_iff.mp hL 0).ne']

private lemma stepQuot_shiftNormSeq_ge {L : ℕ → ℝ} (hL : IsPosSeq1D L) {m j : ℕ} (hmj : m ≤ j) :
    stepQuot (shiftNormSeq L m) (j + 1) = max 1 (L 0 / L 1) * stepQuot L (j - m + 1) := by
  have hLp := isPosSeq1D_iff.mp hL
  have hc : max 1 (L 0 / L 1) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  rw [stepQuot_succ, shiftNormSeq, shiftNormSeq, show j + 1 - m = j - m + 1 by omega,
    stepQuot_succ, pow_succ']
  field_simp [hc, (hLp 0).ne', (hLp (j - m)).ne']

private lemma isLogConvex1D_shiftNormSeq {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) (m : ℕ) :
    IsLogConvex1D (shiftNormSeq L m) := by
  have hL := (isLogConvex1D_iff.mp hL_lc).1; have hLp := isPosSeq1D_iff.mp hL
  have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hL_lc).2
  have hc0 : 0 ≤ max 1 (L 0 / L 1) := zero_le_one.trans (le_max_left _ _)
  refine isLogConvex1D_iff_monotoneOn_stepQuot.mpr
    ⟨isPosSeq1D_iff.mpr (shiftNormSeq_pos hL m), fun a ha b _ hab ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by simp only [Set.mem_Ici] at ha; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  have hlt (k : ℕ) (hk : k < m) : stepQuot (shiftNormSeq L m) (k + 1) = 1 := by
    rw [stepQuot_succ, shiftNormSeq_of_le hL hk, shiftNormSeq_of_le hL hk.le, div_one]
  by_cases hi : i < m <;> by_cases hj : j < m
  · rw [hlt i hi, hlt j hj]
  · push Not at hj
    have h1 : 1 ≤ max 1 (L 0 / L 1) * stepQuot L 1 := by
      rw [stepQuot_succ]
      have he : (L 0 / L 1) * (L 1 / L 0) = 1 := by field_simp [(hLp 0).ne', (hLp 1).ne']
      exact he.symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_pos (hLp 1) (hLp 0)).le)
    rw [hlt i hi, stepQuot_shiftNormSeq_ge hL hj]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hmono (by simp : (1 : ℕ) ∈ Set.Ici 1) (by simp : j - m + 1 ∈ Set.Ici 1) (by omega)) hc0)
  · exfalso; omega
  · push Not at hi hj
    rw [stepQuot_shiftNormSeq_ge hL hi, stepQuot_shiftNormSeq_ge hL hj]
    exact mul_le_mul_of_nonneg_left
      (hmono (by simp : i - m + 1 ∈ Set.Ici 1) (by simp : j - m + 1 ∈ Set.Ici 1) (by omega)) hc0

private lemma isWeightSeq1D_shiftNormSeq {L : ℕ → ℝ} (hLw : IsWeightSeq1D L) (m : ℕ) :
    IsWeightSeq1D (shiftNormSeq L m) := by
  have hL := (isWeightSeq1D_iff.mp hLw).1; have hLp := isPosSeq1D_iff.mp hL
  have hL_tend := (isWeightSeq1D_iff.mp hLw).2
  have hdiv_tend : Tendsto (fun r : ℕ ↦ (L r / L 0) ^ ((r : ℝ)⁻¹)) atTop atTop := by
    have hL0_lim : Tendsto (fun r : ℕ ↦ ((L 0) ^ ((r : ℝ)⁻¹))⁻¹) atTop (𝓝 1) := by
      have hp : Tendsto (fun r : ℕ ↦ (L 0) ^ ((r : ℝ)⁻¹)) atTop (𝓝 ((L 0) ^ (0 : ℝ))) :=
        Tendsto.rpow tendsto_const_nhds
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl (hLp 0).ne')
      simpa using hp.inv₀ (by positivity)
    rw [tendsto_atTop]; intro B; rw [eventually_atTop]; let B' := max B 0
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hL0_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hL_tend (2 * B'))
    refine ⟨max N₁ N₂, fun r hr ↦ ?_⟩
    rw [Real.div_rpow (hLp r).le (hLp 0).le, div_eq_mul_inv]
    have hLr0 : 0 ≤ L r := (hLp r).le
    have hmul := mul_le_mul (hN₂ r ((le_max_right N₁ N₂).trans hr))
      (hN₁ r ((le_max_left N₁ N₂).trans hr)) (by positivity) (by positivity)
    linarith [le_max_left B 0]
  refine isWeightSeq1D_iff.mpr ⟨isPosSeq1D_iff.mpr (shiftNormSeq_pos hL m), ?_⟩
  rw [tendsto_atTop]; intro B; rw [eventually_atTop]; let B₁ : ℝ := max 1 (max B 0 ^ 2)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (tendsto_atTop.mp hdiv_tend B₁)
  refine ⟨max (2 * m) (m + max R 1), fun p hp ↦ ?_⟩
  let r : ℕ := p - m
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLr : 0 < L r / L 0 := div_pos (hLp r) (hLp 0)
  have hle_sh : L r / L 0 ≤ shiftNormSeq L m p := by
    change L r / L 0 ≤ (max 1 (L 0 / L 1)) ^ r * (L r / L 0)
    exact le_mul_of_one_le_left hLr.le (one_le_pow₀ (le_max_left _ _))
  have hpow_sh := Real.rpow_le_rpow hLr.le hle_sh (by positivity : 0 ≤ (p : ℝ)⁻¹)
  have hpow_r := Real.rpow_le_rpow (by positivity) (hR r (by omega))
    (by positivity : 0 ≤ (r : ℝ) / (p : ℝ))
  rw [← Real.rpow_mul hLr.le,
    show (r : ℝ)⁻¹ * ((r : ℝ) / (p : ℝ)) = (p : ℝ)⁻¹ by field_simp [hr0]] at hpow_r
  have hhalf : (1 / 2 : ℝ) ≤ (r : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ zero_lt_two (Nat.cast_pos.mpr (by omega : 0 < p)), one_mul]
    exact_mod_cast (by omega : p ≤ r * 2)
  have hB_le : B ≤ B₁ ^ (1 / 2 : ℝ) := by
    have hsq : max B 0 = (max B 0 ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (max B 0) 2, ← Real.rpow_mul (le_max_right _ _)]; norm_num
    exact (le_max_left B 0).trans (hsq ▸ Real.rpow_le_rpow (sq_nonneg _) (le_max_right _ _)
      (by norm_num))
  exact hB_le.trans (((Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hhalf).trans
    hpow_r).trans hpow_sh)

private lemma isLCSeq_shiftNormSeq {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) (hLw : IsWeightSeq1D L)
    {m : ℕ} (hm : 1 ≤ m) : IsLCSeq (shiftNormSeq L m) :=
  have hL := (isLogConvex1D_iff.mp hL_lc).1
  isLCSeq_iff.mpr ⟨isLogConvex1D_shiftNormSeq hL_lc m,
    isNormalized1D_iff.mpr ⟨shiftNormSeq_of_le hL (Nat.zero_le m), by
      rw [shiftNormSeq_of_le hL (Nat.zero_le m), shiftNormSeq_of_le hL hm]⟩,
    isWeightSeq1D_shiftNormSeq hLw m⟩

private lemma isNonQuasianalytic1D_shiftNormSeq {L : ℕ → ℝ} (hL : IsPosSeq1D L)
    (hLnq : IsNonQuasianalytic1D L) (m : ℕ) : IsNonQuasianalytic1D (shiftNormSeq L m) := by
  rw [isNonQuasianalytic1D_iff, ← summable_nat_add_iff m]
  have hfun : (fun p : ℕ ↦ (stepQuot (shiftNormSeq L m) (p + m + 1))⁻¹) =
      fun p : ℕ ↦ (max 1 (L 0 / L 1))⁻¹ * (stepQuot L (p + 1))⁻¹ := by
    ext p; rw [stepQuot_shiftNormSeq_ge hL (by omega : m ≤ p + m), Nat.add_sub_cancel, mul_inv]
  rw [hfun]; exact (isNonQuasianalytic1D_iff.mp hLnq).mul_left _

private lemma weight_sub_le_inv_rpow_mul {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) (q d : ℕ) :
    L (q - d) ≤ ((min 1 (stepQuot L 1))⁻¹) ^ d * L q := by
  have hL := (isLogConvex1D_iff.mp hL_lc).1; have hLp := isPosSeq1D_iff.mp hL
  have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hL_lc).2
  have hr_pos : 0 < min 1 (stepQuot L 1) := lt_min zero_lt_one (stepQuot_pos hL 1)
  have hstep : ∀ k a : ℕ, L a ≤ ((min 1 (stepQuot L 1))⁻¹) ^ k * L (a + k) := fun k ↦ by
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have hr_le : min 1 (stepQuot L 1) ≤ stepQuot L (a + k + 1) :=
        (min_le_right 1 _).trans (hmono (by simp : (1 : ℕ) ∈ Set.Ici 1)
          (by simp : a + k + 1 ∈ Set.Ici 1) (by omega))
      rw [stepQuot_succ L (a + k), le_div_iff₀ (hLp (a + k))] at hr_le
      have h1 : L (a + k) ≤ (min 1 (stepQuot L 1))⁻¹ * L (a + k + 1) := by
        rw [inv_mul_eq_div, le_div_iff₀' hr_pos]; exact hr_le
      calc L a ≤ ((min 1 (stepQuot L 1))⁻¹) ^ k * L (a + k) := ih a
        _ ≤ ((min 1 (stepQuot L 1))⁻¹) ^ k * ((min 1 (stepQuot L 1))⁻¹ * L (a + k + 1)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_pos.mpr hr_pos).le k)
        _ = ((min 1 (stepQuot L 1))⁻¹) ^ (k + 1) * L (a + (k + 1)) := by
          rw [add_assoc]; ring
  rcases le_or_gt d q with hdq | hqd
  · simpa only [Nat.sub_add_cancel hdq] using hstep d (q - d)
  · rw [Nat.sub_eq_zero_of_le hqd.le]
    refine (hstep q 0).trans ?_
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ((one_le_inv₀ hr_pos).mpr (min_le_left _ _)) hqd.le) (hLp q).le

private lemma shiftNormSeq_le_seqWeight {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) (m : ℕ)
    {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hle : h₁ * max 1 (L 0 / L 1) ≤ h₂) (q : ℕ) :
    seqWeight (shiftNormSeq L m) h₁ q ≤
      (((min 1 (stepQuot L 1))⁻¹) ^ m / L 0) * seqWeight L h₂ q := by
  have hL := (isLogConvex1D_iff.mp hL_lc).1; have hLp := isPosSeq1D_iff.mp hL
  have hc1 : 1 ≤ max 1 (L 0 / L 1) := le_max_left _ _
  have hK : shiftNormSeq L m q ≤
      (((min 1 (stepQuot L 1))⁻¹) ^ m / L 0) * (max 1 (L 0 / L 1)) ^ q * L q := by
    rw [shiftNormSeq]
    calc (max 1 (L 0 / L 1)) ^ (q - m) * (L (q - m) / L 0)
        ≤ (max 1 (L 0 / L 1)) ^ q * (((min 1 (stepQuot L 1))⁻¹) ^ m * L q / L 0) :=
          mul_le_mul (pow_le_pow_right₀ hc1 (Nat.sub_le q m))
            (div_le_div_of_nonneg_right (weight_sub_le_inv_rpow_mul hL_lc q m) (hLp 0).le)
            (div_nonneg (hLp _).le (hLp 0).le) (pow_nonneg (zero_le_one.trans hc1) q)
      _ = (((min 1 (stepQuot L 1))⁻¹) ^ m / L 0) * (max 1 (L 0 / L 1)) ^ q * L q := by ring
  have hC0 : 0 ≤ ((min 1 (stepQuot L 1))⁻¹) ^ m / L 0 :=
    div_nonneg (pow_nonneg (inv_pos.mpr (lt_min zero_lt_one (stepQuot_pos hL 1))).le m)
      (hLp 0).le
  rw [seqWeight_apply, seqWeight_apply]
  calc h₁ ^ q * shiftNormSeq L m q
      ≤ h₁ ^ q * ((((min 1 (stepQuot L 1))⁻¹) ^ m / L 0) * (max 1 (L 0 / L 1)) ^ q * L q) :=
        mul_le_mul_of_nonneg_left hK (pow_nonneg hh₁ q)
    _ = (((min 1 (stepQuot L 1))⁻¹) ^ m / L 0) * ((h₁ * max 1 (L 0 / L 1)) ^ q * L q) := by
        rw [mul_pow]; ring
    _ ≤ (((min 1 (stepQuot L 1))⁻¹) ^ m / L 0) * (h₂ ^ q * L q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hh₁ (zero_le_one.trans hc1)) hle q) (hLp q).le) hC0

private lemma shiftNormSeq_sub_le_mul {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L)
    {m n d_α q j : ℕ} (hdα : d_α ≤ m) (hj : j ≤ n) :
    shiftNormSeq L m ((d_α + q) - j) ≤
      (((min 1 (stepQuot L 1))⁻¹) ^ (m + n) / L 0) * (max 1 (L 0 / L 1)) ^ q * L q := by
  have hL := (isLogConvex1D_iff.mp hL_lc).1; have hLp := isPosSeq1D_iff.mp hL
  have hr_inv1 : 1 ≤ (min 1 (stepQuot L 1))⁻¹ :=
    (one_le_inv₀ (lt_min zero_lt_one (stepQuot_pos hL 1))).mpr (min_le_left _ _)
  have hc1 : 1 ≤ max 1 (L 0 / L 1) := le_max_left _ _
  let d : ℕ := (d_α + q) - j
  have hsub1 : L (d - m) ≤ ((min 1 (stepQuot L 1))⁻¹) ^ (q - (d - m)) * L q := by
    simpa only [show q - (q - (d - m)) = d - m by omega] using
      weight_sub_le_inv_rpow_mul hL_lc q (q - (d - m))
  have hsub2 : L (d - m) ≤ ((min 1 (stepQuot L 1))⁻¹) ^ (m + n) * L q :=
    hsub1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_inv1 (by omega)) (hLp q).le)
  rw [shiftNormSeq]
  calc (max 1 (L 0 / L 1)) ^ (d - m) * (L (d - m) / L 0)
      ≤ (max 1 (L 0 / L 1)) ^ q * (((min 1 (stepQuot L 1))⁻¹) ^ (m + n) * L q / L 0) :=
        mul_le_mul (pow_le_pow_right₀ hc1 (by omega))
          (div_le_div_of_nonneg_right hsub2 (hLp 0).le)
          (div_nonneg (hLp _).le (hLp 0).le) (pow_nonneg (zero_le_one.trans hc1) q)
    _ = (((min 1 (stepQuot L 1))⁻¹) ^ (m + n) / L 0) * (max 1 (L 0 / L 1)) ^ q * L q := by ring

private lemma pow_sub_le_mul_pow {m n d_α q j : ℕ} (hdα : d_α ≤ m) (hj : j ≤ n)
    {h₁ : ℝ} (hh₁ : 0 < h₁) :
    h₁ ^ ((d_α + q) - j) ≤ (max 1 h₁) ^ m * (max 1 h₁⁻¹) ^ n * h₁ ^ q := by
  let d : ℕ := (d_α + q) - j
  rcases le_or_gt 1 h₁ with h1 | h1
  · calc h₁ ^ d ≤ h₁ ^ (m + q) := pow_le_pow_right₀ h1 (by dsimp only [d]; omega)
      _ = h₁ ^ m * 1 * h₁ ^ q := by rw [pow_add, mul_one]
      _ ≤ (max 1 h₁) ^ m * (max 1 h₁⁻¹) ^ n * h₁ ^ q := by
          rw [max_eq_right h1]; gcongr; exact one_le_pow₀ (le_max_left _ _)
  · have hpow1 : h₁ ^ d ≤ h₁ ^ (q - n) :=
      pow_le_pow_of_le_one hh₁.le h1.le (by dsimp only [d]; omega)
    have hpow2 : h₁ ^ (q - n) ≤ (h₁⁻¹) ^ n * h₁ ^ q := by
      rcases le_or_gt n q with hnq | hqn
      · rw [pow_sub₀ _ hh₁.ne' hnq, inv_pow, mul_comm]
      · rw [Nat.sub_eq_zero_of_le hqn.le, pow_zero,
          show (1 : ℝ) = (h₁⁻¹) ^ q * h₁ ^ q by rw [← mul_pow, inv_mul_cancel₀ hh₁.ne', one_pow]]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ ((one_le_inv₀ hh₁).mpr h1.le) hqn.le) (pow_nonneg hh₁.le q)
    have hmin : max 1 h₁⁻¹ = h₁⁻¹ := max_eq_right ((one_le_inv₀ hh₁).mpr h1.le)
    calc h₁ ^ d ≤ (h₁⁻¹) ^ n * h₁ ^ q := hpow1.trans hpow2
      _ ≤ (max 1 h₁) ^ m * ((max 1 h₁⁻¹) ^ n * h₁ ^ q) := by
          rw [hmin]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_max_left _ _))
      _ = (max 1 h₁) ^ m * (max 1 h₁⁻¹) ^ n * h₁ ^ q := by ring

private lemma sub_single_props {d : ℕ} {α : MultiIndex d} {i : Fin d} (hi : 1 ≤ α i) :
    Pi.single i 1 ≤ α ∧ Pi.single i 1 + (α - Pi.single i 1) = α ∧
      (α - Pi.single i 1).degree + 1 = α.degree := by
  have hle : Pi.single i 1 ≤ α := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simp [hj]
  have hdeg1 : 1 ≤ α.degree := hi.trans (MultiIndex.apply_le_degree α i)
  refine ⟨hle, ?_, by rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]; omega⟩
  ext j; by_cases hj : j = i
  · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
  · simp [hj]

private lemma partialDerivVec_partialDerivVec {d : ℕ} {F : (Fin d → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (α β : MultiIndex d) (x : Fin d → ℝ) :
    partialDerivVec ℝ β (partialDerivVec ℝ α F) x = partialDerivVec ℝ (α + β) F x := by
  suffices hgen : ∀ (m : ℕ) (β : MultiIndex d), β.degree = m → ∀ x : Fin d → ℝ,
      partialDerivVec ℝ β (partialDerivVec ℝ α F) x = partialDerivVec ℝ (α + β) F x from
    hgen β.degree β rfl x
  intro m; induction m with
  | zero =>
    intro β hdeg y; rw [MultiIndex.eq_zero_of_degree_eq_zero hdeg, partialDerivVec_zero, add_zero]
  | succ m ih =>
    intro β hdeg y
    obtain ⟨i, hi⟩ : ∃ i : Fin d, β i ≠ 0 := by
      by_contra! h0
      have : β.degree = 0 := by rw [MultiIndex.degree_def]; exact Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    let β' : MultiIndex d := β - Pi.single i 1
    obtain ⟨_, hsum, hβdeg'⟩ := sub_single_props (Nat.pos_of_ne_zero hi)
    have hαF : ContDiff ℝ ∞ (partialDerivVec ℝ α F) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℂ
        (fun k ↦ Pi.single (α.coordFun k) 1)).contDiff.comp (hF.iteratedFDeriv_right (by simp))
    have heq : partialDerivVec ℝ β' (partialDerivVec ℝ α F) = partialDerivVec ℝ (α + β') F :=
      funext (ih β' (by have h' : β'.degree + 1 = β.degree := hβdeg'; omega))
    rw [← hsum, partialDerivVec_single_add i β' (hαF.contDiffAt.of_le (by simp)), heq,
      ← partialDerivVec_single_add i (α + β') (hF.contDiffAt.of_le (by simp)),
      add_left_comm (Pi.single i 1) α β']

private lemma hasUltraWeightBound_partialDerivVec_mul_coord_pow {L : ℕ → ℝ}
    (hL_lc : IsLogConvex1D L) {m : ℕ} {α : MultiIndex 2} (hα : α.degree ≤ m) (n : ℕ) (c₀ : ℂ)
    (C₀ : Compacts (Fin 2 → ℝ)) {h₁ : ℝ} (hh₁ : 0 < h₁) {ψ : (Fin 2 → ℝ) → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_bd : HasUltraWeightBound (seqWeight (shiftNormSeq L m) h₁) (C₀ : Set (Fin 2 → ℝ)) ψ) :
    HasUltraWeightBound (seqWeight L (4 * max 1 (L 0 / L 1) * h₁)) (C₀ : Set (Fin 2 → ℝ))
      (partialDerivVec ℝ α (fun y ↦ (c₀ * (y 0 : ℂ) ^ n) * ψ y)) := by
  let g : (Fin 2 → ℝ) → ℂ := fun y ↦ c₀ * (y 0 : ℂ) ^ n
  have hg : ContDiff ℝ ∞ g := contDiff_const_mul_coord_pow n c₀
  have hbdj (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ x ∈ (C₀ : Set (Fin 2 → ℝ)),
      ‖iteratedFDeriv ℝ j g x‖ ≤ B := by
    obtain ⟨B₀, hB₀⟩ := C₀.isCompact.exists_bound_of_continuousOn
      ((hg.continuous_iteratedFDeriv (by simp)).norm.continuousOn)
    exact ⟨max B₀ 0, le_max_right _ _, fun x hx ↦ by
      have := hB₀ x hx; simp only [Real.norm_eq_abs, abs_norm] at this
      exact this.trans (le_max_left _ _)⟩
  choose B hB0 hBbd using hbdj
  let Mg : ℝ := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ B
  let Uψ : ℝ := ultraWeightNorm (seqWeight (shiftNormSeq L m) h₁) (C₀ : Set (Fin 2 → ℝ)) ψ
  have hUψ0 : 0 ≤ Uψ := ultraWeightNorm_nonneg hψ_bd
  have hL := (isLogConvex1D_iff.mp hL_lc).1; have hLp := isPosSeq1D_iff.mp hL
  let r : ℝ := min 1 (stepQuot L 1)
  have hr_pos : 0 < r := lt_min zero_lt_one (stepQuot_pos hL 1)
  have hc1 : 1 ≤ max 1 (L 0 / L 1) := le_max_left _ _
  let Dconst : ℝ := (max 1 h₁) ^ m * (max 1 h₁⁻¹) ^ n * ((r⁻¹) ^ (m + n) / L 0)
  let Cterm : ℝ := (2 : ℝ) ^ m * Mg * (2 : ℝ) ^ m * Dconst * Uψ
  have hMg0 : 0 ≤ Mg := (hB0 0).trans (Finset.le_sup' B (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hL0 : 0 < L 0 := hLp 0
  have hDconst : 0 ≤ Dconst := by positivity
  have hCterm : 0 ≤ Cterm := by positivity
  refine hasUltraWeightBound_iff.mpr ⟨((n + 1 : ℕ) : ℝ) * Cterm, by positivity, fun β x hx ↦ ?_⟩
  let γ : MultiIndex 2 := α + β
  have hγ_deg : γ.degree ≤ m + β.degree := by
    change (α + β).degree ≤ m + β.degree; rw [MultiIndex.degree_add]; omega
  rw [partialDerivVec_partialDerivVec (hg.mul hψ_cd) α β x]
  have hnorm_pdv : ‖partialDerivVec ℝ γ (fun y ↦ g y * ψ y) x‖ ≤
      ‖iteratedFDeriv ℝ γ.degree (fun y ↦ g y * ψ y) x‖ := by
    rw [partialDerivVec_def]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
      by_cases hj : j = γ.coordFun k <;> simp [hj]
  have hleib := norm_iteratedFDeriv_mul_le hg hψ_cd x (by simp : (γ.degree : ℕ∞ω) ≤ ∞)
  have hsplit :
      ∑ j ∈ Finset.range (γ.degree + 1),
        (γ.degree.choose j : ℝ) * ‖iteratedFDeriv ℝ j g x‖ * ‖iteratedFDeriv ℝ (γ.degree - j) ψ x‖ =
      ∑ j ∈ (Finset.range (γ.degree + 1)).filter (· ≤ n),
        (γ.degree.choose j : ℝ) * ‖iteratedFDeriv ℝ j g x‖ *
          ‖iteratedFDeriv ℝ (γ.degree - j) ψ x‖ := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjn; · rfl
    · push Not at hjn
      rw [iteratedFDeriv_const_mul_coord_pow_eq_zero n c₀ j hjn x, norm_zero, mul_zero, zero_mul]
  have hterm : ∀ j ∈ (Finset.range (γ.degree + 1)).filter (· ≤ n),
      (γ.degree.choose j : ℝ) * ‖iteratedFDeriv ℝ j g x‖ * ‖iteratedFDeriv ℝ (γ.degree - j) ψ x‖ ≤
        Cterm * seqWeight L (4 * max 1 (L 0 / L 1) * h₁) β.degree := fun j hj ↦ by
    have hjn : j ≤ n := (Finset.mem_filter.mp hj).2
    have hch : (γ.degree.choose j : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ β.degree := by
      have h1 : γ.degree.choose j ≤ 2 ^ γ.degree := by
        rw [← Nat.sum_range_choose γ.degree]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mp hj).1
      exact (Nat.cast_le (α := ℝ).mpr h1).trans (by
        simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_add] using
          pow_le_pow_right₀ one_le_two hγ_deg)
    have hg_bd : ‖iteratedFDeriv ℝ j g x‖ ≤ Mg :=
      (hBbd j x hx).trans (Finset.le_sup' B (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)))
    have hsw_nn : 0 ≤ seqWeight (shiftNormSeq L m) h₁ (γ.degree - j) := by
      rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh₁.le _) (shiftNormSeq_pos hL m _).le
    have hψ_d : ‖iteratedFDeriv ℝ (γ.degree - j) ψ x‖ ≤
        (2 : ℝ) ^ (γ.degree - j) * seqWeight (shiftNormSeq L m) h₁ (γ.degree - j) * Uψ := by
      simpa only [Nat.cast_ofNat, max_eq_left hsw_nn] using
        norm_iteratedFDeriv_le_of_ultraWeightNorm hx hψ_cd.contDiffAt hψ_bd (γ.degree - j)
    have h2_d : (2 : ℝ) ^ (γ.degree - j) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ β.degree :=
      (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)).trans
        ((pow_le_pow_right₀ one_le_two hγ_deg).trans_eq (pow_add _ _ _))
    have hsw_d : seqWeight (shiftNormSeq L m) h₁ (γ.degree - j) ≤
        Dconst * (max 1 (L 0 / L 1) * h₁) ^ β.degree * L β.degree := by
      rw [seqWeight_apply]
      have hp1 := pow_sub_le_mul_pow (q := β.degree) hα hjn hh₁
      have hp2 := shiftNormSeq_sub_le_mul (q := β.degree) hL_lc hα hjn
      simp only [← MultiIndex.degree_add] at hp1 hp2
      have hD0 : 0 ≤ (max 1 h₁) ^ m * (max 1 h₁⁻¹) ^ n * h₁ ^ β.degree := by positivity
      have hrhs : ((max 1 h₁) ^ m * (max 1 h₁⁻¹) ^ n * h₁ ^ β.degree) *
          ((((min 1 (stepQuot L 1))⁻¹) ^ (m + n) / L 0) * (max 1 (L 0 / L 1)) ^ β.degree *
            L β.degree) = Dconst * (max 1 (L 0 / L 1) * h₁) ^ β.degree * L β.degree := by
        dsimp only [Dconst]; rw [mul_pow]; ring
      exact (mul_le_mul hp1 hp2 (shiftNormSeq_pos hL m _).le hD0).trans_eq hrhs
    have hψ_bd' := hψ_d.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h2_d hsw_d hsw_nn (by positivity)) hUψ0)
    refine (mul_le_mul (mul_le_mul hch hg_bd (norm_nonneg _) (by positivity))
      hψ_bd' (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [Cterm]
    rw [seqWeight_apply, show (4 * max 1 (L 0 / L 1) * h₁) ^ β.degree =
      (2 : ℝ) ^ β.degree * (2 : ℝ) ^ β.degree * (max 1 (L 0 / L 1) * h₁) ^ β.degree by
        rw [← mul_pow, ← mul_pow]; ring_nf]
    ring
  have hsw_L : 0 ≤ seqWeight L (4 * max 1 (L 0 / L 1) * h₁) β.degree := by
    rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg (by positivity) _) (hLp _).le
  calc ‖partialDerivVec ℝ γ (fun y ↦ g y * ψ y) x‖
      ≤ ‖iteratedFDeriv ℝ γ.degree (fun y ↦ g y * ψ y) x‖ := hnorm_pdv
    _ ≤ ∑ j ∈ (Finset.range (γ.degree + 1)).filter (· ≤ n),
          (γ.degree.choose j : ℝ) * ‖iteratedFDeriv ℝ j g x‖ *
            ‖iteratedFDeriv ℝ (γ.degree - j) ψ x‖ := hsplit ▸ hleib
    _ ≤ ∑ _j ∈ (Finset.range (γ.degree + 1)).filter (· ≤ n),
          Cterm * seqWeight L (4 * max 1 (L 0 / L 1) * h₁) β.degree := Finset.sum_le_sum hterm
    _ ≤ (((n + 1 : ℕ) : ℝ) * Cterm) * seqWeight L (4 * max 1 (L 0 / L 1) * h₁) β.degree := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hsub : (Finset.range (γ.degree + 1)).filter (· ≤ n) ⊆ Finset.range (n + 1) :=
          fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
        have hcard : (((Finset.range (γ.degree + 1)).filter (· ≤ n)).card : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (n + 1))
        exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg hCterm hsw_L)).trans_eq (by ring)

private lemma hasUltraWeightBound_univ_of_compact {d : ℕ} {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    {K : Compacts (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ} (hsupp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (hb : HasUltraWeightBound w (K : Set (Fin d → ℝ)) f) : HasUltraWeightBound w Set.univ f := by
  rcases hasUltraWeightBound_iff.mp hb with ⟨C, hC, hbd⟩
  refine hasUltraWeightBound_iff.mpr ⟨C, hC, fun α x _ ↦ ?_⟩
  by_cases hx : x ∈ (K : Set (Fin d → ℝ))
  · exact hbd α x hx
  · have hev : f =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hx) hsupp
    rw [partialDerivVec_congr_of_eventuallyEq hev α, partialDerivVec_zero_fun, norm_zero]
    exact mul_nonneg hC (hw α.degree)

private lemma exists_compact_bound_of_mem_ultraTestSeqRoumieu {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M : ℕ → ℝ} (hM : IsPosSeq1D M) (f : UltraTestSeqRoumieu U M) :
    ∃ (C₀ : CompactInOpen U) (h : ℝ), 0 < h ∧ EqOn f.val 0 (C₀.1 : Set (Fin d → ℝ))ᶜ ∧
      HasUltraWeightBound (seqWeight M h) (C₀.1 : Set (Fin d → ℝ)) f.val := by
  have hMp := isPosSeq1D_iff.mp hM
  have hnn : ∀ h ≥ (0 : ℝ), ∀ p, 0 ≤ seqWeight M h p := fun _ hh p ↦ by
    rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh p) (hMp p).le
  let S : Submodule ℂ (TestFunction U ℂ ⊤) :=
    { carrier := {g | ∃ (C₀ : CompactInOpen U) (h : ℝ), 0 < h ∧
        EqOn (g : (Fin d → ℝ) → ℂ) 0 (C₀.1 : Set (Fin d → ℝ))ᶜ ∧
        HasUltraWeightBound (seqWeight M h) (C₀.1 : Set (Fin d → ℝ)) g}
      zero_mem' := ⟨⟨⊥, by simp⟩, 1, zero_lt_one, fun _ _ ↦ rfl, .zero _ _⟩
      add_mem' := fun {g₁ g₂} ⟨C₁, h₁, hh₁, hs₁, hb₁⟩ ⟨C₂, h₂, hh₂, hs₂, hb₂⟩ ↦ by
        let K : Compacts (Fin d → ℝ) := ⟨C₁.1 ∪ C₂.1, C₁.1.isCompact.union C₂.1.isCompact⟩
        refine ⟨⟨K, Set.union_subset C₁.2 C₂.2⟩, max h₁ h₂, lt_max_of_lt_left hh₁, fun x hx ↦ ?_,
          HasUltraWeightBound.add (fun _ _ ↦ g₁.contDiff.contDiffAt)
            (fun _ _ ↦ g₂.contDiff.contDiffAt) ?_ ?_⟩
        · have hx' : x ∉ (C₁.1 : Set (Fin d → ℝ)) ∧ x ∉ (C₂.1 : Set (Fin d → ℝ)) := by
            simpa [K] using hx
          simp only [FunLike.coe_add, Pi.add_apply, hs₁ hx'.1, hs₂ hx'.2, Pi.zero_apply, add_zero]
        · exact ((hasUltraWeightBound_univ_of_compact (hnn h₁ hh₁.le) hs₁ hb₁).mono_set
            (Set.subset_univ _)).mono_weight zero_le_one fun p ↦ by
              rw [one_mul, seqWeight_apply, seqWeight_apply]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh₁.le (le_max_left _ _) p)
                (hMp p).le
        · exact ((hasUltraWeightBound_univ_of_compact (hnn h₂ hh₂.le) hs₂ hb₂).mono_set
            (Set.subset_univ _)).mono_weight zero_le_one fun p ↦ by
              rw [one_mul, seqWeight_apply, seqWeight_apply]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh₂.le (le_max_right _ _) p)
                (hMp p).le
      smul_mem' := fun c {g} ⟨C₀, h, hh, hs, hb⟩ ↦
        ⟨C₀, h, hh, fun x hx ↦ by simp [hs hx], hb.smul (fun _ _ ↦ g.contDiff.contDiffAt) c⟩ }
  exact (Submodule.mem_iSup _).mp f.mem S fun s g hg ↦ ⟨s.1, s.2.2.1, s.2.2.2, hg.1, by
    rw [show seqWeight M s.2.2.1 = seqWeight (constMatrix1D M s.2.1.1) s.2.2.1 by
      ext p; simp [seqWeight_apply, constMatrix1D_apply]]
    exact hg.2⟩

private lemma exists_compact_bound_of_mem_ultraTestSeqBeurling {d : ℕ}
    {U : Opens (Fin d → ℝ)} {M : ℕ → ℝ} (hM : IsPosSeq1D M) (f : UltraTestSeqBeurling U M) :
    ∃ C₀ : CompactInOpen U, EqOn f.val 0 (C₀.1 : Set (Fin d → ℝ))ᶜ ∧
      ∀ h > (0 : ℝ), HasUltraWeightBound (seqWeight M h) (C₀.1 : Set (Fin d → ℝ)) f.val := by
  have hMp := isPosSeq1D_iff.mp hM
  have hnn : ∀ h ≥ (0 : ℝ), ∀ p, 0 ≤ seqWeight M h p := fun _ hh p ↦ by
    rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh p) (hMp p).le
  let S : Submodule ℂ (TestFunction U ℂ ⊤) :=
    { carrier := {g | ∃ C₀ : CompactInOpen U,
        EqOn (g : (Fin d → ℝ) → ℂ) 0 (C₀.1 : Set (Fin d → ℝ))ᶜ ∧
        ∀ h > (0 : ℝ), HasUltraWeightBound (seqWeight M h) (C₀.1 : Set (Fin d → ℝ)) g}
      zero_mem' := ⟨⟨⊥, by simp⟩, fun _ _ ↦ rfl, fun _ _ ↦ .zero _ _⟩
      add_mem' := fun {g₁ g₂} ⟨C₁, hs₁, hb₁⟩ ⟨C₂, hs₂, hb₂⟩ ↦ by
        let K : Compacts (Fin d → ℝ) := ⟨C₁.1 ∪ C₂.1, C₁.1.isCompact.union C₂.1.isCompact⟩
        refine ⟨⟨K, Set.union_subset C₁.2 C₂.2⟩, fun x hx ↦ ?_, fun h hh ↦
          ((hasUltraWeightBound_univ_of_compact (hnn h hh.le) hs₁ (hb₁ h hh)).mono_set
            (Set.subset_univ _)).add (fun _ _ ↦ g₁.contDiff.contDiffAt)
            (fun _ _ ↦ g₂.contDiff.contDiffAt)
            ((hasUltraWeightBound_univ_of_compact (hnn h hh.le) hs₂ (hb₂ h hh)).mono_set
              (Set.subset_univ _))⟩
        have hx' : x ∉ (C₁.1 : Set (Fin d → ℝ)) ∧ x ∉ (C₂.1 : Set (Fin d → ℝ)) := by
          simpa [K] using hx
        simp only [FunLike.coe_add, Pi.add_apply, hs₁ hx'.1, hs₂ hx'.2, Pi.zero_apply, add_zero]
      smul_mem' := fun c {g} ⟨C₀, hs, hb⟩ ↦
        ⟨C₀, fun x hx ↦ by simp [hs hx],
          fun h hh ↦ (hb h hh).smul (fun _ _ ↦ g.contDiff.contDiffAt) c⟩ }
  exact (Submodule.mem_iSup _).mp f.mem S fun s g hg ↦ ⟨s, hg.1, fun h hh ↦ by
    rw [show seqWeight M h = seqWeight (constMatrix1D M 1) h by
      ext p; simp [seqWeight_apply, constMatrix1D_apply]]
    exact hg.2 zero_lt_one hh⟩

private lemma mulSmoothMapCLM_add {d : ℕ} {U : Opens (Fin d → ℝ)} (g₁ g₂ : SmoothMap U ℂ)
    (φ : TestFunction U ℂ ⊤) :
    mulSmoothMapCLM (g₁ + g₂) φ = mulSmoothMapCLM g₁ φ + mulSmoothMapCLM g₂ φ := by
  ext x; simp [SmoothMap.extend_add, add_mul]

private lemma mulSmoothMapCLM_zero {d : ℕ} {U : Opens (Fin d → ℝ)} (φ : TestFunction U ℂ ⊤) :
    mulSmoothMapCLM (0 : SmoothMap U ℂ) φ = 0 := by
  ext x; simp [SmoothMap.extend_zero]

private lemma tfPartialDerivCLM_mul_coord_pow_mem_tfStepSub {U : Opens (Fin 2 → ℝ)}
    {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) {m : ℕ} {α : MultiIndex 2} (hα : α.degree ≤ m)
    (n : ℕ) (c₀ : ℂ) {C₀ : CompactInOpen U} {h₁ : ℝ} (hh₁ : 0 < h₁) {ψ : TestFunction U ℂ ⊤}
    (hsupp : EqOn ψ 0 (C₀.1 : Set (Fin 2 → ℝ))ᶜ)
    (hbd : HasUltraWeightBound (seqWeight (shiftNormSeq L m) h₁) (C₀.1 : Set (Fin 2 → ℝ)) ψ)
    (ι : ℝ) :
    tfPartialDerivCLM α (mulSmoothMapCLM
      (SmoothMap.ofContDiff (Ω := U) (fun v : Fin 2 → ℝ ↦ c₀ * (v 0 : ℂ) ^ n)
        (contDiff_const_mul_coord_pow n c₀)) ψ) ∈
      tfStepSub U C₀.1 (seqWeight (constMatrix1D L ι) (4 * max 1 (L 0 / L 1) * h₁)) := by
  let sm := SmoothMap.ofContDiff (Ω := U)
    (fun v : Fin 2 → ℝ ↦ c₀ * (v 0 : ℂ) ^ n) (contDiff_const_mul_coord_pow n c₀)
  let F := tfPartialDerivCLM α (mulSmoothMapCLM sm ψ)
  have hF_eq : (F : (Fin 2 → ℝ) → ℂ) =
      partialDerivVec ℝ α (fun y ↦ (c₀ * (y 0 : ℂ) ^ n) * ψ y) := by
    ext x; rw [show (F : (Fin 2 → ℝ) → ℂ) x = F x from rfl, tfPartialDerivCLM_apply]
    congr 1; ext y; rw [mulSmoothMapCLM_apply]
    by_cases hy : y ∈ (U : Set (Fin 2 → ℝ))
    · rw [sm.extend_apply_of_mem hy, SmoothMap.ofContDiff_apply]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (ψ.tsupport_subset h)]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hev : (mulSmoothMapCLM sm ψ : (Fin 2 → ℝ) → ℂ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [C₀.1.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [mulSmoothMapCLM_apply, hsupp hy]
    rw [show (F : (Fin 2 → ℝ) → ℂ) x = F x from rfl, tfPartialDerivCLM_apply,
      partialDerivVec_congr_of_eventuallyEq hev α, partialDerivVec_zero_fun, Pi.zero_apply]
  · rw [show seqWeight (constMatrix1D L ι) (4 * max 1 (L 0 / L 1) * h₁) =
        seqWeight L (4 * max 1 (L 0 / L 1) * h₁) by
          ext q; simp [seqWeight_apply, constMatrix1D_apply],
      hF_eq]
    exact hasUltraWeightBound_partialDerivVec_mul_coord_pow hL_lc hα n c₀ C₀.1 hh₁ ψ.contDiff hbd

private noncomputable def hyperbolicPDOModel (U : Opens (Fin 2 → ℝ)) (a b : ℝ) (p q k : ℕ) :
    UltradiffPDO U where
  support := {Pi.single 0 1, Pi.single 1 (2 * k), Pi.single 1 k}
  coeff α :=
    (if α = Pi.single 0 1 then SmoothMap.ofContDiff
      (fun v : Fin 2 → ℝ ↦ (1 : ℂ) * (v 0 : ℂ) ^ 0) (contDiff_const_mul_coord_pow 0 1) else 0) +
    (if α = Pi.single 1 (2 * k) then SmoothMap.ofContDiff
      (fun v : Fin 2 → ℝ ↦ ((a : ℂ) * (-Complex.I) ^ (2 * k)) * (v 0 : ℂ) ^ p)
      (contDiff_const_mul_coord_pow p _) else 0) +
    (if α = Pi.single 1 k then SmoothMap.ofContDiff
      (fun v : Fin 2 → ℝ ↦ (-(b : ℂ) * (-Complex.I) ^ k) * (v 0 : ℂ) ^ q)
      (contDiff_const_mul_coord_pow q _) else 0)

private lemma eval_hyperbolicPDOModel_eq {U : Opens (Fin 2 → ℝ)} (a b : ℝ) (p q k : ℕ)
    (u : (Fin 2 → ℝ) → ℂ) {v : Fin 2 → ℝ} (hv : v ∈ U) :
    (hyperbolicPDOModel U a b p q k).eval u v =
      partialDerivVec ℝ (Pi.single 0 1) u v +
        ((a * (v 0) ^ p : ℝ) : ℂ) * (-Complex.I) ^ (2 * k) *
          partialDerivVec ℝ (Pi.single 1 (2 * k)) u v -
        ((b * (v 0) ^ q : ℝ) : ℂ) * (-Complex.I) ^ k *
          partialDerivVec ℝ (Pi.single 1 k) u v := by
  rw [UltradiffPDO.eval_apply]
  have hext : ∀ α, ((hyperbolicPDOModel U a b p q k).coeff α).extend v =
      (if α = Pi.single 0 1 then (1 : ℂ) else 0) +
      (if α = Pi.single 1 (2 * k) then
        ((a * (v 0) ^ p : ℝ) : ℂ) * (-Complex.I) ^ (2 * k) else 0) +
      (if α = Pi.single 1 k then
        -((b * (v 0) ^ q : ℝ) : ℂ) * (-Complex.I) ^ k else 0) := fun α ↦ by
    rw [SmoothMap.extend_apply_of_mem _ hv]; dsimp only [hyperbolicPDOModel]
    simp only [FunLike.coe_add, Pi.add_apply]; congr 1
    · congr 1
      · split_ifs <;> simp [SmoothMap.ofContDiff_apply]
      · split_ifs
        · simp only [SmoothMap.ofContDiff_apply]; push_cast; ring
        · simp
    · split_ifs
      · simp only [SmoothMap.ofContDiff_apply]; push_cast; ring
      · simp
  simp_rw [hext, add_mul, Finset.sum_add_distrib]
  have hite {α₀ : MultiIndex 2} (hmem : α₀ ∈ (hyperbolicPDOModel U a b p q k).support) (c : ℂ) :
      (∑ α ∈ (hyperbolicPDOModel U a b p q k).support,
        (if α = α₀ then c else 0) * partialDerivVec ℝ α u v) =
        c * partialDerivVec ℝ α₀ u v := by
    rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hne]) (fun h ↦ absurd hmem h)]; simp
  rw [hite (by simp [hyperbolicPDOModel]), hite (by simp [hyperbolicPDOModel]),
    hite (by simp [hyperbolicPDOModel])]; ring

private lemma formalAdjoint_restrict_hyperbolicPDO_eq {U : Opens (Fin 2 → ℝ)} (a b : ℝ) (p q k : ℕ)
    (ψ : TestFunction U ℂ ⊤) :
    ((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ =
      (hyperbolicPDOModel U a b p q k).formalAdjoint ψ := by
  let P := hyperbolicPDO U a b p q k
  let Q := hyperbolicPDOModel U a b p q k
  let w : TestFunction U ℂ ⊤ := (P.restrict le_rfl).formalAdjoint ψ - Q.formalAdjoint ψ
  let u : (Fin 2 → ℝ) → ℂ := fun v ↦ Complex.conjCLE (w v)
  have hu : ContDiff ℝ ∞ u := Complex.conjCLE.contDiff.comp w.contDiff
  have hL : ∫ v : Fin 2 → ℝ, u v * (P.restrict le_rfl).formalAdjoint ψ v =
      ∫ v : Fin 2 → ℝ, P.eval u v * ψ v :=
    integral_restrict_eval_mul_eq le_rfl P hu (fun _ _ ↦ rfl) ψ
  have hR : ∫ v : Fin 2 → ℝ, Q.eval u v * ψ v =
      ∫ v : Fin 2 → ℝ, u v * Q.formalAdjoint ψ v :=
    integral_eval_mul_eq_integral_mul_formalAdjoint Q hu ψ
  have hev : (fun v : Fin 2 → ℝ ↦ P.eval u v * ψ v) = fun v ↦ Q.eval u v * ψ v := by
    ext v
    by_cases hv : v ∈ (U : Set (Fin 2 → ℝ))
    · rw [eval_hyperbolicPDO_eq a b p q k u hv, eval_hyperbolicPDOModel_eq a b p q k u hv]
    · have hψ0 : ψ v = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hv (ψ.tsupport_subset h)
      simp [hψ0]
  have hint_eq : ∫ v : Fin 2 → ℝ, u v * (P.restrict le_rfl).formalAdjoint ψ v =
      ∫ v : Fin 2 → ℝ, u v * Q.formalAdjoint ψ v := hL.trans (hev ▸ hR)
  have hInt1 : MeasureTheory.Integrable
      (fun v : Fin 2 → ℝ ↦ u v * (P.restrict le_rfl).formalAdjoint ψ v) MeasureTheory.volume :=
    Continuous.integrable_of_hasCompactSupport
      (hu.continuous.mul ((P.restrict le_rfl).formalAdjoint ψ).continuous)
      ((P.restrict le_rfl).formalAdjoint ψ).hasCompactSupport.mul_left
  have hInt2 : MeasureTheory.Integrable
      (fun v : Fin 2 → ℝ ↦ u v * Q.formalAdjoint ψ v) MeasureTheory.volume :=
    (hu.continuous.mul (Q.formalAdjoint ψ).continuous).integrable_of_hasCompactSupport
      (Q.formalAdjoint ψ).hasCompactSupport.mul_left
  have hzeroC : ∫ v : Fin 2 → ℝ, u v * w v = 0 := by
    have hsub : (fun v : Fin 2 → ℝ ↦ u v * w v) =
        fun v ↦ u v * (P.restrict le_rfl).formalAdjoint ψ v - u v * Q.formalAdjoint ψ v := by
      ext v; simp [w, mul_sub]
    rw [hsub, MeasureTheory.integral_sub hInt1 hInt2, hint_eq, sub_self]
  have huw : (fun v : Fin 2 → ℝ ↦ u v * w v) = fun v ↦ ((‖w v‖ ^ 2 : ℝ) : ℂ) := by
    ext v; simpa [u, Complex.conjCLE_apply] using Complex.conj_mul' (w v)
  have hzeroR : ∫ v : Fin 2 → ℝ, ‖w v‖ ^ 2 = 0 := by
    rw [huw, integral_complex_ofReal] at hzeroC
    exact Complex.ofReal_eq_zero.mp hzeroC
  have hIntN : MeasureTheory.Integrable (fun v : Fin 2 → ℝ ↦ ‖w v‖ ^ 2) MeasureTheory.volume :=
    (w.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact w.hasCompactSupport fun v hv ↦
        subset_tsupport _ (by simpa using hv))
  have hae : (fun v : Fin 2 → ℝ ↦ ‖w v‖ ^ 2) =ᵐ[MeasureTheory.volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIntN).mp hzeroR
  have hfn0 : (fun v : Fin 2 → ℝ ↦ ‖w v‖ ^ 2) = 0 :=
    ((w.continuous.norm.pow 2).ae_eq_iff_eq MeasureTheory.volume continuous_zero).mp hae
  have hw0 : w = 0 := DFunLike.ext _ _ fun v ↦ by
    have hv : ‖w v‖ ^ 2 = 0 := congrFun hfn0 v
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  exact sub_eq_zero.mp hw0

private lemma formalAdjoint_hyperbolicPDO_mem_tfStepSub {U : Opens (Fin 2 → ℝ)}
    (a b : ℝ) (p q k : ℕ) {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) {C₀ : CompactInOpen U}
    {h₁ : ℝ} (hh₁ : 0 < h₁) {ψ : TestFunction U ℂ ⊤}
    (hsupp : EqOn ψ 0 (C₀.1 : Set (Fin 2 → ℝ))ᶜ)
    (hbd : HasUltraWeightBound (seqWeight (shiftNormSeq L (max 1 (2 * k))) h₁)
      (C₀.1 : Set (Fin 2 → ℝ)) ψ) (ι : ℝ) :
    ((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ ∈
      tfStepSub U C₀.1 (seqWeight (constMatrix1D L ι) (4 * max 1 (L 0 / L 1) * h₁)) := by
  rw [formalAdjoint_restrict_hyperbolicPDO_eq]
  let P := hyperbolicPDOModel U a b p q k
  let S := tfStepSub U C₀.1 (seqWeight (constMatrix1D L ι) (4 * max 1 (L 0 / L 1) * h₁))
  rw [UltradiffPDO.formalAdjoint_def, sum_apply]
  refine Submodule.sum_mem S fun α _ ↦ ?_
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    ← one_smul ℂ (tfPartialDerivCLM α (mulSmoothMapCLM (P.coeff α) ψ)),
    ← smul_assoc, Complex.real_smul, mul_one]
  refine Submodule.smul_mem S _ ?_
  dsimp only [P, hyperbolicPDOModel]
  rw [mulSmoothMapCLM_add, mulSmoothMapCLM_add, map_add, map_add]
  refine Submodule.add_mem S (Submodule.add_mem S ?_ ?_) ?_
  · split_ifs with hα
    · subst hα
      exact tfPartialDerivCLM_mul_coord_pow_mem_tfStepSub hL_lc (by simp) 0 1 hh₁ hsupp hbd ι
    · rw [mulSmoothMapCLM_zero, map_zero]; exact S.zero_mem
  · split_ifs with hα
    · subst hα
      exact tfPartialDerivCLM_mul_coord_pow_mem_tfStepSub hL_lc (by simp) p _ hh₁ hsupp hbd ι
    · rw [mulSmoothMapCLM_zero, map_zero]; exact S.zero_mem
  · split_ifs with hα
    · subst hα
      exact tfPartialDerivCLM_mul_coord_pow_mem_tfStepSub hL_lc (by simp; omega) q _ hh₁
        hsupp hbd ι
    · rw [mulSmoothMapCLM_zero, map_zero]; exact S.zero_mem

/-- Roumieu test-space admissibility for `hyperbolicPDO`: for any log-convex non-quasianalytic
weight sequence `L`, there exists `K ∈ ℒ𝒞` non-quasianalytic such that both `id` and the formal
adjoint `(hyperbolicPDO U a b p q k)^*` map `𝒟_{\{K\}}(U)` into `𝒟_{\{L\}}(U)`. -/
theorem hyperbolicPDO_roumieu_admissible {U : Opens (Fin 2 → ℝ)} (a b : ℝ) (p q k : ℕ)
    {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) (hLw : IsWeightSeq1D L)
    (hLnq : IsNonQuasianalytic1D L) :
    ∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
      ∀ ψ : UltraTestSeqRoumieu U K,
        (∃ ψ' : UltraTestSeqRoumieu U L, ψ'.val = ψ.val) ∧
        (∃ φ : UltraTestSeqRoumieu U L,
          φ.val = ((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ.val) := by
  have hL := (isLogConvex1D_iff.mp hL_lc).1
  let m : ℕ := max 1 (2 * k)
  refine ⟨shiftNormSeq L m, isLCSeq_shiftNormSeq hL_lc hLw (le_max_left 1 _),
    isNonQuasianalytic1D_shiftNormSeq hL hLnq m, fun ψ ↦ ?_⟩
  obtain ⟨C₀, h₁, hh₁, hsupp, hbd⟩ :=
    exists_compact_bound_of_mem_ultraTestSeqRoumieu (isPosSeq1D_iff.mpr (shiftNormSeq_pos hL m)) ψ
  let c : ℝ := max 1 (L 0 / L 1); let h₂ : ℝ := 4 * c * h₁
  have hC0 : 0 ≤ ((min 1 (stepQuot L 1))⁻¹) ^ m / L 0 :=
    div_nonneg (pow_nonneg (inv_pos.mpr (lt_min zero_lt_one (stepQuot_pos hL 1))).le m)
      (isPosSeq1D_iff.mp hL 0).le
  have hψ_mem : ψ.val ∈ tfStepSub U C₀.1 (seqWeight (constMatrix1D L 1) h₂) := ⟨hsupp, by
    rw [show seqWeight (constMatrix1D L 1) h₂ = seqWeight L h₂ by
      ext q; simp [seqWeight_apply, constMatrix1D_apply]]
    exact hbd.mono_weight hC0 (shiftNormSeq_le_seqWeight hL_lc m hh₁.le
      (by dsimp only [h₂]; nlinarith [le_max_left 1 (L 0 / L 1), hh₁]))⟩
  exact ⟨⟨⟨ψ.val, Submodule.mem_iSup_of_mem (C₀, (⟨1, zero_lt_one⟩, ⟨h₂, by positivity⟩))
      hψ_mem⟩, rfl⟩,
    ⟨⟨((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ.val,
      Submodule.mem_iSup_of_mem (C₀, (⟨1, zero_lt_one⟩, ⟨h₂, by positivity⟩))
        (formalAdjoint_hyperbolicPDO_mem_tfStepSub a b p q k hL_lc hh₁ hsupp hbd 1)⟩, rfl⟩⟩

/-- Beurling test-space admissibility for `hyperbolicPDO`: for any log-convex non-quasianalytic
weight sequence `L`, there exists `K ∈ ℒ𝒞` non-quasianalytic such that both `id` and the formal
adjoint `(hyperbolicPDO U a b p q k)^*` map `𝒟_{(K)}(U)` into `𝒟_{(L)}(U)`. -/
theorem hyperbolicPDO_beurling_admissible {U : Opens (Fin 2 → ℝ)} (a b : ℝ) (p q k : ℕ)
    {L : ℕ → ℝ} (hL_lc : IsLogConvex1D L) (hLw : IsWeightSeq1D L)
    (hLnq : IsNonQuasianalytic1D L) :
    ∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
      ∀ ψ : UltraTestSeqBeurling U K,
        (∃ ψ' : UltraTestSeqBeurling U L, ψ'.val = ψ.val) ∧
        (∃ φ : UltraTestSeqBeurling U L,
          φ.val = ((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ.val) := by
  have hL := (isLogConvex1D_iff.mp hL_lc).1
  let m : ℕ := max 1 (2 * k)
  refine ⟨shiftNormSeq L m, isLCSeq_shiftNormSeq hL_lc hLw (le_max_left 1 _),
    isNonQuasianalytic1D_shiftNormSeq hL hLnq m, fun ψ ↦ ?_⟩
  obtain ⟨C₀, hsupp, hbd_all⟩ :=
    exists_compact_bound_of_mem_ultraTestSeqBeurling (isPosSeq1D_iff.mpr (shiftNormSeq_pos hL m)) ψ
  let c : ℝ := max 1 (L 0 / L 1); have hc : 1 ≤ c := le_max_left _ _
  have hC0 : 0 ≤ ((min 1 (stepQuot L 1))⁻¹) ^ m / L 0 :=
    div_nonneg (pow_nonneg (inv_pos.mpr (lt_min zero_lt_one (stepQuot_pos hL 1))).le m)
      (isPosSeq1D_iff.mp hL 0).le
  have hψ_mem : ψ.val ∈ tfFrechSub U C₀.1 (fun ι h ↦ seqWeight (constMatrix1D L ι) h) :=
    ⟨hsupp, fun {ι} _ {h₂} hh₂ ↦ by
      let h₁ : ℝ := h₂ / c; have hh₁ : 0 < h₁ := div_pos hh₂ (lt_of_lt_of_le zero_lt_one hc)
      dsimp only
      rw [show seqWeight (constMatrix1D L ι) h₂ = seqWeight L h₂ by
        ext q; simp [seqWeight_apply, constMatrix1D_apply]]
      exact (hbd_all h₁ hh₁).mono_weight hC0 (shiftNormSeq_le_seqWeight hL_lc m hh₁.le
        (by dsimp only [h₁]; rw [div_mul_cancel₀ _ (by linarith)]))⟩
  have hφ_mem : ((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ.val ∈
      tfFrechSub U C₀.1 (fun ι h ↦ seqWeight (constMatrix1D L ι) h) :=
    ⟨(formalAdjoint_hyperbolicPDO_mem_tfStepSub a b p q k hL_lc zero_lt_one hsupp
        (hbd_all 1 zero_lt_one) 1).1, fun {ι} _ {h₂} hh₂ ↦ by
      let h₁ : ℝ := h₂ / (4 * c); have hh₁ : 0 < h₁ := div_pos hh₂ (by positivity)
      have heq : 4 * max 1 (L 0 / L 1) * h₁ = h₂ := by
        dsimp only [c, h₁]; field_simp [show c ≠ 0 by linarith]
      dsimp only; rw [← heq]
      exact (formalAdjoint_hyperbolicPDO_mem_tfStepSub a b p q k hL_lc hh₁ hsupp
        (hbd_all h₁ hh₁) ι).2⟩
  exact ⟨⟨⟨ψ.val, Submodule.mem_iSup_of_mem C₀ hψ_mem⟩, rfl⟩,
    ⟨⟨((hyperbolicPDO U a b p q k).restrict le_rfl).formalAdjoint ψ.val,
      Submodule.mem_iSup_of_mem C₀ hφ_mem⟩, rfl⟩⟩

end Papers.arxiv_2607_28112
