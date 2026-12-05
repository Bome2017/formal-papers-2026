module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithanya Rayudu, Jun Takahashi, "Spectral
   gap of Lee-Yang Hamiltonians", arXiv:2607.10765 (v1), https://arxiv.org/abs/2607.10765v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10765.Defs

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Papers.arxiv_2607_10765.HolderMoments
import Papers.arxiv_2607_10765.LogPartition
import Papers.arxiv_2607_10765.SuzukiFisher
import Papers.arxiv_2607_10765.TaylorSupport
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Exponential Decay of the Trotterized Two-Point Correlator

This module formalizes the exponential decay bound for the Trotterized two-point connected
correlator `f_{S,ε}(k)` (`prop:fixed_eps`) for Chaithanya Rayudu and Jun Takahashi, *"Spectral
gap of Lee-Yang Hamiltonians"* (`arXiv:2607.10765v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10765.norm_trotterCorr_le_exp`, `norm_trotterCorr_div_le_exp`:
  `prop:fixed_eps` — for `ε h ≤ 2` and `1 ≤ k ≤ M - 1`,
  `‖f_{S,ε}(k)‖ ≤ 128 C_* / (ε h) * exp (-ε h (min k (M - k) + 1))`.

## Source correspondence

* `prop:fixed_eps` (`main.tex:216-251`): `norm_trotterCorr_le_exp`, `norm_trotterCorr_div_le_exp`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2607_10765

/-! ### Maximum Modulus Decay of `f_{S,ε}(k)` (`prop:fixed_eps`) -/

section FixedEpsDecay

variable {n : ℕ}

private lemma norm_prod_geometric_lt_one (n M : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun q : Fin n → Fin M → ℕ ↦ ∏ i : Fin n, ∏ m : Fin M, ρ ^ q i m) := by
  have hnorm : ∀ _ : Fin n × Fin M, ‖ρ‖ < 1 := fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact hρ1
  have hs := (TauCeti.hasSum_prod_geometric_of_norm_lt_one hnorm).summable
  have heq : (fun q : Fin n → Fin M → ℕ ↦ ∏ i : Fin n, ∏ m : Fin M, ρ ^ q i m) =
      (fun α : Fin n × Fin M → ℕ ↦ ∏ p : Fin n × Fin M, ρ ^ α p) ∘
        (Equiv.curry (Fin n) (Fin M) ℕ).symm := by
    ext q
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin M ↦ ρ ^ q p.1 p.2)).symm
  rw [heq]
  exact ((Equiv.curry (Fin n) (Fin M) ℕ).symm.summable_iff).mpr hs

private lemma signMask_prod_pow {M : ℕ} (S : Finset (Fin n)) (m₀ : Fin M)
    (q : Fin n → Fin M → ℕ) :
    (∏ i : Fin n, ∏ m : Fin M,
        ((if m = m₀ ∧ i ∈ S then (-1 : ℂ) else 1) ^ q i m)) =
      (-1 : ℂ) ^ (∑ i ∈ S, q i m₀) := by
  calc
    (∏ i : Fin n, ∏ m : Fin M, (if m = m₀ ∧ i ∈ S then (-1 : ℂ) else 1) ^ q i m)
        = ∏ i : Fin n, (if i ∈ S then (-1 : ℂ) ^ q i m₀ else 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_eq_single m₀]
          · by_cases hi : i ∈ S <;> simp [hi]
          · intro m _ hm
            simp [hm]
          · intro hm
            exact absurd (Finset.mem_univ m₀) hm
    _ = ∏ i ∈ S, (-1 : ℂ) ^ q i m₀ := by
          rw [← Finset.univ_inter S, Finset.prod_ite_mem, Finset.univ_inter]
    _ = (-1 : ℂ) ^ (∑ i ∈ S, q i m₀) := by
          rw [Finset.prod_pow_eq_pow_sum]

private lemma signMaskTwo_prod_pow {M : ℕ} (S : Finset (Fin n)) (m₀ mₖ : Fin M)
    (q : Fin n → Fin M → ℕ) :
    (∏ i : Fin n, ∏ m : Fin M,
        ((if m = m₀ ∧ i ∈ S then (-1 : ℂ) else 1) *
          (if m = mₖ ∧ i ∈ S then (-1 : ℂ) else 1)) ^ q i m) =
      (-1 : ℂ) ^ (∑ i ∈ S, q i m₀) * (-1 : ℂ) ^ (∑ i ∈ S, q i mₖ) := by
  calc
    (∏ i : Fin n, ∏ m : Fin M,
        ((if m = m₀ ∧ i ∈ S then (-1 : ℂ) else 1) *
          (if m = mₖ ∧ i ∈ S then (-1 : ℂ) else 1)) ^ q i m)
        = ∏ i : Fin n,
            ((∏ m : Fin M, (if m = m₀ ∧ i ∈ S then (-1 : ℂ) else 1) ^ q i m) *
              (∏ m : Fin M, (if m = mₖ ∧ i ∈ S then (-1 : ℂ) else 1) ^ q i m)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ = (∏ i : Fin n, ∏ m : Fin M, (if m = m₀ ∧ i ∈ S then (-1 : ℂ) else 1) ^ q i m) *
          (∏ i : Fin n, ∏ m : Fin M, (if m = mₖ ∧ i ∈ S then (-1 : ℂ) else 1) ^ q i m) :=
          Finset.prod_mul_distrib
    _ = (-1 : ℂ) ^ (∑ i ∈ S, q i m₀) * (-1 : ℂ) ^ (∑ i ∈ S, q i mₖ) := by
          rw [signMask_prod_pow S m₀ q, signMask_prod_pow S mₖ q]

private lemma neg_one_pow_combo (a b : ℕ) :
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ b + 1 - (-1 : ℂ) ^ a - (-1 : ℂ) ^ b =
      (1 - (-1 : ℂ) ^ a) * (1 - (-1 : ℂ) ^ b) := by
  ring

private lemma neg_one_pow_combo_eq_zero_of_even {a b : ℕ} (h : ¬ (Odd a ∧ Odd b)) :
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ b + 1 - (-1 : ℂ) ^ a - (-1 : ℂ) ^ b = 0 := by
  rw [neg_one_pow_combo]
  rcases Nat.even_or_odd a with ha | ha
  · rw [ha.neg_one_pow, sub_self, zero_mul]
  · have hb : Even b := Nat.not_odd_iff_even.mp (fun hbo ↦ h ⟨ha, hbo⟩)
    rw [hb.neg_one_pow, sub_self, mul_zero]

private lemma trotterCorrLogDiff_norm_le {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hεh : ε * h ≤ 2)
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    ‖trotterCorrLogDiff sys S ε h M k‖ ≤
      64 * constCStar sys ((M : ℝ) * ε) / (ε * h) *
        Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ)) := by
  have hM : 0 < M := by omega
  let m0 : Fin M := ⟨0, hM⟩
  let mk : Fin M := ⟨k, by omega⟩
  let d_k : ℕ := min k (M - k) + 1
  let r : ℝ := Real.exp (ε * h)
  let s : ℝ := Real.exp (3 / 2 * ε * h)
  let s₀ : ℝ := Real.exp (7 / 4 * ε * h)
  let R_max : ℝ := Real.exp (2 * ε * h)
  have hεh_pos : 0 < ε * h := mul_pos hε hh
  have hr_pos : 0 < r := Real.exp_pos _
  have hs_pos : 0 < s := Real.exp_pos _
  have hs₀_pos : 0 < s₀ := Real.exp_pos _
  have hr1 : 1 ≤ r := Real.one_le_exp hεh_pos.le
  have hrs : r < s := Real.exp_lt_exp.mpr (by linarith)
  have hss₀ : s < s₀ := Real.exp_lt_exp.mpr (by linarith)
  have hs₀R : s₀ < R_max := Real.exp_lt_exp.mpr (by linarith)
  have hrR : r < R_max := hrs.trans (hss₀.trans hs₀R)
  let a := taylorCoeffTrotterLog sys ε M
  let y_ray : (Fin n → Fin M → ℂ) → ℂ → Fin n → Fin M → ℂ :=
    fun mask lam i m ↦ lam * yStar ε h * mask i m
  let mask0 : Fin n → Fin M → ℂ := fun _ _ ↦ 1
  let mask_m0 : Fin n → Fin M → ℂ := fun i m ↦ if m = m0 ∧ i ∈ S then -1 else 1
  let mask_mk : Fin n → Fin M → ℂ := fun i m ↦ if m = mk ∧ i ∈ S then -1 else 1
  let mask_m0k : Fin n → Fin M → ℂ := fun i m ↦ mask_m0 i m * mask_mk i m
  have hmask_norm : ∀ (mask : Fin n → Fin M → ℂ),
      (∀ i m, mask i m = 1 ∨ mask i m = -1) → ∀ i m, ‖mask i m‖ = 1 := by
    intro mask hmask i m
    rcases hmask i m with hp | hp <;> simp [hp]
  have hm0_norm : ∀ i m, ‖mask_m0 i m‖ = 1 := hmask_norm mask_m0 fun i m ↦ by
    dsimp only [mask_m0]; split_ifs <;> simp
  have hmk_norm : ∀ i m, ‖mask_mk i m‖ = 1 := hmask_norm mask_mk fun i m ↦ by
    dsimp only [mask_mk]; split_ifs <;> simp
  have hm0k_norm : ∀ i m, ‖mask_m0k i m‖ = 1 := fun i m ↦ by
    rw [show mask_m0k i m = mask_m0 i m * mask_mk i m from rfl, norm_mul, hm0_norm i m,
      hmk_norm i m, mul_one]
  have hm0_norm0 : ∀ i m, ‖mask0 i m‖ = 1 := fun _ _ ↦ by simp [mask0]
  have hy_polydisc : ∀ (mask : Fin n → Fin M → ℂ), (∀ i m, ‖mask i m‖ = 1) →
      ∀ lam ∈ Metric.ball (0 : ℂ) R_max, ∀ i m, ‖y_ray mask lam i m‖ < 1 := by
    intro mask hmn lam hlam i m
    rw [mem_ball_zero_iff] at hlam
    dsimp only [y_ray]
    rw [norm_mul, norm_mul, hmn i m, mul_one, yStar_def, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hRinv : Real.exp (-2 * ε * h) = R_max⁻¹ := by
      dsimp only [R_max]
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hRinv]
    calc
      ‖lam‖ * R_max⁻¹ < R_max * R_max⁻¹ :=
            mul_lt_mul_of_pos_right hlam (inv_pos.mpr (Real.exp_pos _))
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  let g : ℂ → ℂ := fun lam ↦
    trotterLogPartFn sys ε M (y_ray mask_m0k lam) +
      trotterLogPartFn sys ε M (y_ray mask0 lam) -
      trotterLogPartFn sys ε M (y_ray mask_m0 lam) -
      trotterLogPartFn sys ε M (y_ray mask_mk lam)
  have hcomp_diff : ∀ (mask : Fin n → Fin M → ℂ), (∀ i m, ‖mask i m‖ = 1) →
      DifferentiableOn ℂ (fun lam ↦ trotterLogPartFn sys ε M (y_ray mask lam))
        (Metric.ball (0 : ℂ) R_max) := by
    intro mask hmn
    let L : ℂ → (Fin n × Fin M → ℂ) := fun lam p ↦ y_ray mask lam p.1 p.2
    have hL_diff : Differentiable ℂ L :=
      differentiable_pi.mpr fun p ↦ (differentiable_id.mul_const _).mul_const _
    have hL_maps : Set.MapsTo L (Metric.ball (0 : ℂ) R_max) (openPolydisc (Fin n × Fin M)) := by
      intro lam hlam
      rw [mem_openPolydisc]
      intro p
      exact hy_polydisc mask hmn lam hlam p.1 p.2
    exact (differentiableOn_trotterLogPartFn hsys hε.le M).comp hL_diff.differentiableOn hL_maps
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R_max) :=
    (((hcomp_diff mask_m0k hm0k_norm).add (hcomp_diff mask0 hm0_norm0)).sub
      (hcomp_diff mask_m0 hm0_norm)).sub (hcomp_diff mask_mk hmk_norm)
  let deg : (Fin n → Fin M → ℕ) → ℕ := fun q ↦ ∑ i : Fin n, ∑ m : Fin M, q i m
  let e₀ : (Fin n → Fin M → ℕ) → ℕ := fun q ↦ ∑ i ∈ S, q i m0
  let eₖ : (Fin n → Fin M → ℕ) → ℕ := fun q ↦ ∑ i ∈ S, q i mk
  let coeff : (Fin n → Fin M → ℕ) → ℂ := fun q ↦
    (yStar ε h) ^ deg q *
      ((-1 : ℂ) ^ e₀ q * (-1 : ℂ) ^ eₖ q + 1 - (-1 : ℂ) ^ e₀ q - (-1 : ℂ) ^ eₖ q) * a q
  have hcoeff_deg : ∀ q : Fin n → Fin M → ℕ, coeff q ≠ 0 → d_k ≤ deg q := by
    intro q hne
    have hcombo_ne :
        (-1 : ℂ) ^ e₀ q * (-1 : ℂ) ^ eₖ q + 1 - (-1 : ℂ) ^ e₀ q - (-1 : ℂ) ^ eₖ q ≠ 0 := by
      intro h0
      apply hne
      simp [coeff, h0]
    have ha_ne : a q ≠ 0 := by
      intro h0
      apply hne
      simp [coeff, h0]
    have hodd : Odd (e₀ q) ∧ Odd (eₖ q) := by
      by_contra hnot
      exact hcombo_ne (neg_one_pow_combo_eq_zero_of_even hnot)
    have h0_ex : ∃ j₀ : Fin n, 1 ≤ q j₀ m0 := by
      by_contra! hfa
      have hsum0 : e₀ q = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hfa i)
      rw [hsum0] at hodd
      exact absurd hodd.1 (by decide)
    have hk_ex : ∃ jₖ : Fin n, 1 ≤ q jₖ mk := by
      by_contra! hfa
      have hsum0 : eₖ q = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hfa i)
      rw [hsum0] at hodd
      exact absurd hodd.2 (by decide)
    exact sum_ge_of_taylorCoeffTrotterLog_ne_zero hsys hε.le hk1 hkM q ha_ne h0_ex hk_ex
  have hterm_comp : ∀ (mask : Fin n → Fin M → ℂ) (s_pow : (Fin n → Fin M → ℕ) → ℂ),
      (∀ i m, ‖mask i m‖ = 1) →
      (∀ q, (∏ i : Fin n, ∏ m : Fin M, mask i m ^ q i m) = s_pow q) →
      ∀ lam ∈ Metric.ball (0 : ℂ) R_max,
      HasSum (fun q : Fin n → Fin M → ℕ ↦
          lam ^ deg q * (yStar ε h) ^ deg q * s_pow q * a q)
        (trotterLogPartFn sys ε M (y_ray mask lam)) := by
    intro mask s_pow hmn hsp lam hlam
    have hsum := hasSum_taylorCoeffTrotterLog hsys hε.le M (hy_polydisc mask hmn lam hlam)
    have hrew : (fun q : Fin n → Fin M → ℕ ↦
          (∏ i : Fin n, ∏ m : Fin M, (y_ray mask lam i m) ^ q i m) * a q) =
        fun q : Fin n → Fin M → ℕ ↦
          lam ^ deg q * (yStar ε h) ^ deg q * s_pow q * a q := by
      ext q
      have hinner : ∀ i : Fin n,
          (∏ m : Fin M, (lam * yStar ε h * mask i m) ^ q i m) =
            lam ^ (∑ m : Fin M, q i m) * (yStar ε h) ^ (∑ m : Fin M, q i m) *
              ∏ m : Fin M, mask i m ^ q i m := fun i ↦ by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hprod : (∏ i : Fin n, ∏ m : Fin M, (y_ray mask lam i m) ^ q i m) =
          lam ^ deg q * (yStar ε h) ^ deg q * ∏ i : Fin n, ∏ m : Fin M, mask i m ^ q i m := by
        dsimp only [y_ray, deg]
        simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod, hsp q]
    rwa [hrew] at hsum
  have hg_hasSum : ∀ lam ∈ Metric.ball (0 : ℂ) R_max,
      HasSum (fun q : Fin n → Fin M → ℕ ↦ lam ^ deg q * coeff q) (g lam) := by
    intro lam hlam
    have hs1 := hterm_comp mask_m0k (fun q ↦ (-1 : ℂ) ^ e₀ q * (-1 : ℂ) ^ eₖ q)
      hm0k_norm (signMaskTwo_prod_pow S m0 mk) lam hlam
    have hs2 := hterm_comp mask0 (fun _ ↦ 1) hm0_norm0 (fun q ↦ by simp [mask0]) lam hlam
    have hs3 := hterm_comp mask_m0 (fun q ↦ (-1 : ℂ) ^ e₀ q)
      hm0_norm (signMask_prod_pow S m0) lam hlam
    have hs4 := hterm_comp mask_mk (fun q ↦ (-1 : ℂ) ^ eₖ q)
      hmk_norm (signMask_prod_pow S mk) lam hlam
    have hcomb := ((hs1.add hs2).sub hs3).sub hs4
    convert hcomb using 1
    ext q
    dsimp only [coeff]
    ring
  have hs₀_mem : (s₀ : ℂ) ∈ Metric.ball (0 : ℂ) R_max := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀_pos]
    exact hs₀R
  obtain ⟨K₀, hK₀⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp
    (hg_hasSum (s₀ : ℂ) hs₀_mem).summable.tendsto_cofinite_zero).bddAbove_range_of_cofinite
  have hK₀_le : ∀ q : Fin n → Fin M → ℕ, ‖(s₀ : ℂ) ^ deg q * coeff q‖ ≤ K₀ :=
    fun q ↦ hK₀ ⟨q, rfl⟩
  let f_div : ℂ → ℂ := fun lam ↦ g lam / lam ^ d_k
  let f_ext : ℂ → ℂ := Function.update f_div 0 (Filter.limUnder (𝓝[≠] (0 : ℂ)) f_div)
  have hf_div_diff : DifferentiableOn ℂ f_div (Metric.ball (0 : ℂ) s \ {0}) := by
    have hsR_sub : Metric.ball (0 : ℂ) s \ {0} ⊆ Metric.ball (0 : ℂ) R_max :=
      Set.sdiff_subset.trans (Metric.ball_subset_ball (hss₀.trans hs₀R).le)
    refine (hg_diff.mono hsR_sub).div (differentiable_pow d_k).differentiableOn ?_
    intro lam hlam
    exact pow_ne_zero d_k (Set.mem_sdiff_singleton.mp hlam).2
  have hgeom : Summable (fun q : Fin n → Fin M → ℕ ↦ ∏ i : Fin n, ∏ m : Fin M, (s / s₀) ^ q i m) :=
    norm_prod_geometric_lt_one n M (div_nonneg hs_pos.le hs₀_pos.le) ((div_lt_one hs₀_pos).mpr hss₀)
  let M_bdd : ℝ :=
    (K₀ / s ^ d_k) * ∑' q : Fin n → Fin M → ℕ, ∏ i : Fin n, ∏ m : Fin M, (s / s₀) ^ q i m
  have hf_div_bdd : BddAbove (norm ∘ f_div '' (Metric.ball (0 : ℂ) s \ {0})) := by
    refine ⟨M_bdd, ?_⟩
    rintro _ ⟨lam, hlam, rfl⟩
    have hlam_s : ‖lam‖ < s := mem_ball_zero_iff.mp (Set.mem_sdiff_singleton.mp hlam).1
    have hlam_ne : lam ≠ 0 := (Set.mem_sdiff_singleton.mp hlam).2
    have hlam_R : lam ∈ Metric.ball (0 : ℂ) R_max :=
      Metric.ball_subset_ball (hss₀.trans hs₀R).le (Set.mem_sdiff_singleton.mp hlam).1
    have hsum_div : HasSum
        (fun q : Fin n → Fin M → ℕ ↦ (lam ^ deg q * coeff q) / lam ^ d_k)
        (f_div lam) :=
      (hg_hasSum lam hlam_R).div_const (lam ^ d_k)
    have hterm_le : ∀ q : Fin n → Fin M → ℕ,
        ‖(lam ^ deg q * coeff q) / lam ^ d_k‖ ≤
          (K₀ / s ^ d_k) * ∏ i : Fin n, ∏ m : Fin M, (s / s₀) ^ q i m := by
      intro q
      by_cases hc : coeff q = 0
      · have hK₀_nn : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀_le q)
        simp only [hc, mul_zero, zero_div, norm_zero]
        exact mul_nonneg (div_nonneg hK₀_nn (pow_nonneg hs_pos.le _))
          (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
            pow_nonneg (div_nonneg hs_pos.le hs₀_pos.le) _)
      · have hdeg := hcoeff_deg q hc
        have hsplit : lam ^ deg q = lam ^ (deg q - d_k) * lam ^ d_k := by
          rw [← pow_add, Nat.sub_add_cancel hdeg]
        rw [hsplit, mul_assoc, mul_comm (lam ^ d_k) (coeff q), ← mul_assoc,
          mul_div_cancel_right₀ _ (pow_ne_zero d_k hlam_ne), norm_mul, norm_pow]
        have hpow_le : ‖lam‖ ^ (deg q - d_k) ≤ s ^ (deg q - d_k) :=
          pow_le_pow_left₀ (norm_nonneg _) hlam_s.le _
        have hs_split : s ^ (deg q - d_k) = s ^ deg q / s ^ d_k := by
          rw [eq_div_iff (pow_ne_zero d_k hs_pos.ne'), ← pow_add, Nat.sub_add_cancel hdeg]
        have hs₀_bound : s₀ ^ deg q * ‖coeff q‖ ≤ K₀ := by
          simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀_pos] using
            hK₀_le q
        have hcoeff_le : ‖coeff q‖ ≤ K₀ / s₀ ^ deg q :=
          (le_div_iff₀ (pow_pos hs₀_pos _)).mpr (by simpa [mul_comm] using hs₀_bound)
        have hprod_eq : (∏ i : Fin n, ∏ m : Fin M, (s / s₀) ^ q i m) =
            s ^ deg q / s₀ ^ deg q := by
          dsimp only [deg]
          simp_rw [Finset.prod_pow_eq_pow_sum, div_pow]
        calc
          ‖lam‖ ^ (deg q - d_k) * ‖coeff q‖
              ≤ (s ^ deg q / s ^ d_k) * (K₀ / s₀ ^ deg q) := by
                refine mul_le_mul (hpow_le.trans_eq hs_split) hcoeff_le (norm_nonneg _) ?_
                exact div_nonneg (pow_nonneg hs_pos.le _) (pow_nonneg hs_pos.le _)
          _ = (K₀ / s ^ d_k) * (s ^ deg q / s₀ ^ deg q) := by ring
          _ = (K₀ / s ^ d_k) * ∏ i : Fin n, ∏ m : Fin M, (s / s₀) ^ q i m := by rw [← hprod_eq]
    have hnorm_sum : Summable (fun q : Fin n → Fin M → ℕ ↦
        ‖(lam ^ deg q * coeff q) / lam ^ d_k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hgeom.mul_left _)
    calc
      ‖f_div lam‖ = ‖∑' q : Fin n → Fin M → ℕ,
          (lam ^ deg q * coeff q) / lam ^ d_k‖ := by rw [hsum_div.tsum_eq]
      _ ≤ ∑' q : Fin n → Fin M → ℕ,
            ‖(lam ^ deg q * coeff q) / lam ^ d_k‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' q : Fin n → Fin M → ℕ,
            (K₀ / s ^ d_k) * ∏ i : Fin n, ∏ m : Fin M, (s / s₀) ^ q i m :=
            hnorm_sum.tsum_le_tsum hterm_le (hgeom.mul_left _)
      _ = M_bdd := tsum_mul_left
  have hf_ext_diff : DifferentiableOn ℂ f_ext (Metric.ball (0 : ℂ) s) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hs_pos)) hf_div_diff hf_div_bdd
  have hf_ext_dcl : DiffContOnCl ℂ f_ext (Metric.ball (0 : ℂ) r) := by
    refine ⟨hf_ext_diff.mono (Metric.ball_subset_ball hrs.le), ?_⟩
    exact hf_ext_diff.continuousOn.mono
      (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hrs))
  have hfrontier_le : ∀ lam ∈ frontier (Metric.ball (0 : ℂ) r),
      ‖f_ext lam‖ ≤
        64 * constCStar sys ((M : ℝ) * ε) / (ε * h) * Real.exp (-ε * h * (d_k : ℝ)) := by
    intro lam hlam
    have hsph : lam ∈ Metric.sphere (0 : ℂ) r := Metric.frontier_ball_subset_sphere hlam
    have hlam_norm : ‖lam‖ = r := mem_sphere_zero_iff_norm.mp hsph
    have hlam_ne : lam ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlam_norm
      linarith
    have hf_eq : f_ext lam = g lam / lam ^ d_k := by
      dsimp only [f_ext, f_div]
      simp [Function.update_of_ne hlam_ne]
    have hterm_log_le : ∀ (mask : Fin n → Fin M → ℂ), (∀ i m, ‖mask i m‖ = 1) →
        ‖trotterLogPartFn sys ε M (y_ray mask lam)‖ ≤
          16 * constCStar sys ((M : ℝ) * ε) / (ε * h) := by
      intro mask hmn
      have hy_grid_le : ∀ i m, ‖y_ray mask lam i m‖ ≤ Real.exp (-ε * h / 2) := by
        intro i m
        dsimp only [y_ray]
        rw [norm_mul, norm_mul, hmn i m, mul_one, hlam_norm, yStar_def, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        dsimp only [r]
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact norm_trotterLogPartFn_le hsys hε hh hM hεh hy_grid_le
    have hg_le : ‖g lam‖ ≤ 64 * constCStar sys ((M : ℝ) * ε) / (ε * h) := by
      have h1 := hterm_log_le mask_m0k hm0k_norm
      have h2 := hterm_log_le mask0 hm0_norm0
      have h3 := hterm_log_le mask_m0 hm0_norm
      have h4 := hterm_log_le mask_mk hmk_norm
      have htri : ‖g lam‖ ≤
          ‖trotterLogPartFn sys ε M (y_ray mask_m0k lam)‖ +
            ‖trotterLogPartFn sys ε M (y_ray mask0 lam)‖ +
            ‖trotterLogPartFn sys ε M (y_ray mask_m0 lam)‖ +
            ‖trotterLogPartFn sys ε M (y_ray mask_mk lam)‖ := by
        dsimp only [g]
        calc
          ‖trotterLogPartFn sys ε M (y_ray mask_m0k lam) +
                trotterLogPartFn sys ε M (y_ray mask0 lam) -
                trotterLogPartFn sys ε M (y_ray mask_m0 lam) -
                trotterLogPartFn sys ε M (y_ray mask_mk lam)‖
              ≤ ‖trotterLogPartFn sys ε M (y_ray mask_m0k lam) +
                    trotterLogPartFn sys ε M (y_ray mask0 lam) -
                    trotterLogPartFn sys ε M (y_ray mask_m0 lam)‖ +
                  ‖trotterLogPartFn sys ε M (y_ray mask_mk lam)‖ := norm_sub_le _ _
          _ ≤ (‖trotterLogPartFn sys ε M (y_ray mask_m0k lam) +
                    trotterLogPartFn sys ε M (y_ray mask0 lam)‖ +
                  ‖trotterLogPartFn sys ε M (y_ray mask_m0 lam)‖) +
                ‖trotterLogPartFn sys ε M (y_ray mask_mk lam)‖ := by
                gcongr
                exact norm_sub_le _ _
          _ ≤ ‖trotterLogPartFn sys ε M (y_ray mask_m0k lam)‖ +
                  ‖trotterLogPartFn sys ε M (y_ray mask0 lam)‖ +
                  ‖trotterLogPartFn sys ε M (y_ray mask_m0 lam)‖ +
                  ‖trotterLogPartFn sys ε M (y_ray mask_mk lam)‖ := by
                gcongr
                exact norm_add_le _ _
      calc
        ‖g lam‖ ≤ 4 * (16 * constCStar sys ((M : ℝ) * ε) / (ε * h)) := by linarith
        _ = 64 * constCStar sys ((M : ℝ) * ε) / (ε * h) := by ring
    have hpow_eq : ‖lam ^ d_k‖ = Real.exp (ε * h * (d_k : ℝ)) := by
      rw [norm_pow, hlam_norm]
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hf_eq, norm_div, hpow_eq, div_eq_mul_inv]
    calc
      ‖g lam‖ * (Real.exp (ε * h * (d_k : ℝ)))⁻¹
          = ‖g lam‖ * Real.exp (-(ε * h * (d_k : ℝ))) := by rw [← Real.exp_neg]
      _ ≤ (64 * constCStar sys ((M : ℝ) * ε) / (ε * h)) *
            Real.exp (-ε * h * (d_k : ℝ)) := by
          rw [show -(ε * h * (d_k : ℝ)) = -ε * h * (d_k : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le
  have h1_cl : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) r) :=
    subset_closure (mem_ball_zero_iff.mpr
      (by simpa [norm_one, r] using Real.one_lt_exp_iff.mpr hεh_pos))
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hf_ext_dcl
    hfrontier_le h1_cl
  have hf1_eq : f_ext 1 = trotterCorrLogDiff sys S ε h M k := by
    have hf1_div : f_ext 1 = g 1 := by
      dsimp only [f_ext, f_div]
      simp
    have hg1_eq : g 1 = trotterCorrLogDiff sys S ε h M k := by
      rw [trotterCorrLogDiff_eq sys S ε h (by omega : k < M)]
      have hm0k_ne : m0 ≠ mk := fun heq ↦ by
        have hv := congrArg Fin.val heq
        dsimp [m0, mk] at hv
        omega
      have hmask_y0 : ∀ (mask : Fin n → Fin M → ℂ) (y_target : Fin n → Fin M → ℂ),
          (∀ i m, yStar ε h * mask i m = y_target i m) →
          trotterLogPartFn sys ε M (y_ray mask 1) = trotterLogPartFn sys ε M y_target := by
        intro mask y_target hmy
        congr 1
        ext i m
        simpa [y_ray, one_mul] using hmy i m
      have h1 : trotterLogPartFn sys ε M (y_ray mask_m0k 1) =
          trotterLogPartFn sys ε M
            (reflectionMask S m0 (reflectionMask S mk (yStarVec n M ε h))) :=
        hmask_y0 mask_m0k _ fun i m ↦ by
          by_cases hm0 : m = m0 <;> by_cases hmk : m = mk <;> by_cases hi : i ∈ S <;>
            simp [mask_m0k, mask_m0, mask_mk, reflectionMask_apply, hm0, hmk, hi,
              hm0k_ne, hm0k_ne.symm]
      have h2 : trotterLogPartFn sys ε M (y_ray mask0 1) =
          trotterLogPartFn sys ε M (yStarVec n M ε h) :=
        hmask_y0 mask0 _ fun i m ↦ by simp [mask0]
      have h3 : trotterLogPartFn sys ε M (y_ray mask_m0 1) =
          trotterLogPartFn sys ε M (reflectionMask S m0 (yStarVec n M ε h)) :=
        hmask_y0 mask_m0 _ fun i m ↦ by
          by_cases hm0 : m = m0 <;> by_cases hi : i ∈ S <;>
            simp [mask_m0, reflectionMask_apply, hm0, hi]
      have h4 : trotterLogPartFn sys ε M (y_ray mask_mk 1) =
          trotterLogPartFn sys ε M (reflectionMask S mk (yStarVec n M ε h)) :=
        hmask_y0 mask_mk _ fun i m ↦ by
          by_cases hmk : m = mk <;> by_cases hi : i ∈ S <;>
            simp [mask_mk, reflectionMask_apply, hmk, hi]
      dsimp only [g]
      rw [h1, h2, h3, h4]
    exact hf1_div.trans hg1_eq
  rwa [hf1_eq] at hmax

/-- **Proposition (`prop:fixed_eps`)**: if `0 < ε`, `0 < h`, `ε * h ≤ 2`, and `1 ≤ k ≤ M - 1`, then
`‖f_{S,ε}(k)‖ ≤ 128 C_* / (ε h) * exp (-ε h (min k (M - k) + 1))` where
`C_* = constCStar sys (M * ε)`. -/
theorem norm_trotterCorr_le_exp {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) (hεh : ε * h ≤ 2)
    {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) :
    ‖trotterCorr sys S ε h M k‖ ≤
      128 * constCStar sys ((M : ℝ) * ε) / (ε * h) *
        Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ)) := by
  let B : ℝ :=
    64 * constCStar sys ((M : ℝ) * ε) / (ε * h) *
      Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ))
  have hlogDiff : ‖trotterCorrLogDiff sys S ε h M k‖ ≤ B :=
    trotterCorrLogDiff_norm_le hsys S hε hh hεh hk1 hkM
  have hgoal_eq : 2 * B =
      128 * constCStar sys ((M : ℝ) * ε) / (ε * h) *
        Real.exp (-ε * h * ((min k (M - k) + 1 : ℕ) : ℝ)) := by
    dsimp only [B]
    ring
  rw [← hgoal_eq]
  by_cases hB : B ≤ 1
  · have hu1 : ‖trotterCorrLogDiff sys S ε h M k‖ ≤ 1 := hlogDiff.trans hB
    exact (norm_trotterCorr_le_two_mul_logDiff hsys S hε hh hk1 hkM hu1).trans
      (mul_le_mul_of_nonneg_left hlogDiff zero_le_two)
  · push Not at hB
    have h2 : ‖trotterCorr sys S ε h M k‖ ≤ 2 := norm_trotterCorr_le sys S ε h hk1 hkM
    linarith

/-- Inverse-temperature convenience form of `prop:fixed_eps` at `ε = β / M`. -/
theorem norm_trotterCorr_div_le_exp {sys : TwoQubitSystem n} (hsys : sys.IsLeeYang)
    (S : Finset (Fin n)) {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k ≤ M - 1) (hεh : (β / M) * h ≤ 2) :
    ‖trotterCorr sys S (β / M) h M k‖ ≤
      128 * constCStar sys β / ((β / M) * h) *
        Real.exp (-(β / M) * h * ((min k (M - k) + 1 : ℕ) : ℝ)) := by
  have hM : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hε : 0 < β / (M : ℝ) := div_pos hβ (Nat.cast_pos.mpr hM)
  simpa [mul_div_cancel₀ β hM_ne] using
    norm_trotterCorr_le_exp hsys S hε hh hεh hk1 hkM

end FixedEpsDecay

end Papers.arxiv_2607_10765
