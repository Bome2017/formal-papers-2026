module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10575.LinearFractionalClassification

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Shadowing for Fixed-Point and Parabolic Composition Operators

This module formalizes Subsections 3.1 and 3.2 of `arXiv:2603.10575v2`, proving that composition
operators on `TauCeti.HardySpace` induced by holomorphic self-maps with an interior fixed point
(hence `EA`, `HNA II`, and `LOX` linear fractional self-maps) and by parabolic linear fractional
self-maps (`PA` and `PNA`) fail the positive shadowing property under standard Lean axioms.

## Main declarations

- `compositionOp_not_hasPositiveShadowing_of_fixedPt`,
  `lftCompOp_not_hasPositiveShadowing_of_fixedPt`: Proposition 3.1.
- `not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX`: Corollary 3.2.
- `norm_sum_cpow_ge`: sharp lower bound for $\left\|\sum_{j=0}^n (2 + j a)^s\right\|$ when
  $a \neq 0$ and $\mathrm{Re}(a) \ge 0$ (Lemma 3.3).
- `parabolicForm_not_hasPositiveShadowing`, `IsParabolic.not_hasPositiveShadowing`: Theorem 3.4.

## Source correspondence

In `arXiv:2603.10575v2` (`Arquivo_corrigido.tex`, Subsections
3.1–3.2, lines 231–340):
- Proposition 3.1 (`\label{loxodromic-elliptic}`, `\eqref{fixedpoint}`) and Corollary 3.2.
- Lemma 3.3 (`\label{lemma}`, `\eqref{equality1}`, `\eqref{inequality2}`, `\eqref{inequality3}`).
- Theorem 3.4 (`\label{parabolic}`, `\eqref{inequality4}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10575

open Complex Filter Finset Metric Set
open scoped ComplexConjugate

/-! ### Composition operators with interior fixed points -/

private lemma compositionOp_pow_diskFunction (φ : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (n : ℕ) (f : TauCeti.HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (((TauCeti.HardySpace.compositionOp φ hφ hmaps) ^ n) f).diskFunction z =
      f.diskFunction ((φ^[n]) z) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp,
      TauCeti.HardySpace.diskFunction_compositionOp hφ hmaps _ hz,
      ih (hmaps hz), Function.iterate_succ_apply]

private lemma iterate_fixedPt {α : ℂ} {φ : ℂ → ℂ} (hfix : φ α = α) :
    ∀ j : ℕ, (φ^[j]) α = α
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', iterate_fixedPt hfix j, hfix]

private lemma compositionOp_fixedPt_lower_bound (φ : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hfix : φ α = α)
    {δ : ℝ} (hδ : 0 < δ) (g : TauCeti.HardySpace) (n : ℕ) :
    (1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ) * (δ * (n : ℝ) - ‖g.diskFunction α‖) ≤
      ‖((TauCeti.HardySpace.compositionOp φ hφ hmaps) ^ n) g -
        naturalPseudoOrbit (TauCeti.HardySpace.compositionOp φ hφ hmaps) δ
          (TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩) n‖ := by
  let T := TauCeti.HardySpace.compositionOp φ hφ hmaps
  let k0 := TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩
  let kα := TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩
  have hα_norm : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have h1α : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hsqrt_pos : 0 < √(1 - ‖α‖ ^ 2) := Real.sqrt_pos.mpr h1α
  have hk0_norm : ‖k0‖ = 1 := by
    rw [TauCeti.HardySpace.norm_reproducingKernel]; simp
  have hk0_disk : k0.diskFunction α = 1 := by
    dsimp only [k0]
    rw [TauCeti.HardySpace.diskFunction_reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ hα_norm]
    simp
  have hx_disk : (naturalPseudoOrbit T δ k0 n).diskFunction α = (n : ℂ) * (δ : ℂ) := by
    rw [naturalPseudoOrbit_of_norm_eq_one T δ hk0_norm n,
      ← TauCeti.HardySpace.diskEvaluation_apply ⟨α, hα⟩, map_smul, map_sum]
    dsimp only [T]
    simp only [smul_eq_mul, TauCeti.HardySpace.diskEvaluation_apply,
      compositionOp_pow_diskFunction φ hφ hmaps _ _ hα, iterate_fixedPt hfix, hk0_disk,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]
  have hdiff_disk : ((T ^ n) g - naturalPseudoOrbit T δ k0 n).diskFunction α =
      g.diskFunction α - (n : ℂ) * (δ : ℂ) := by
    rw [← TauCeti.HardySpace.diskEvaluation_apply ⟨α, hα⟩, map_sub,
      TauCeti.HardySpace.diskEvaluation_apply, TauCeti.HardySpace.diskEvaluation_apply,
      compositionOp_pow_diskFunction φ hφ hmaps n g hα, iterate_fixedPt hfix, hx_disk]
  have hcs : ‖g.diskFunction α - (n : ℂ) * (δ : ℂ)‖ ≤
      (√(1 - ‖α‖ ^ 2))⁻¹ * ‖(T ^ n) g - naturalPseudoOrbit T δ k0 n‖ := by
    rw [← hdiff_disk, ← TauCeti.HardySpace.inner_reproducingKernel ⟨α, hα⟩,
      ← TauCeti.HardySpace.norm_reproducingKernel ⟨α, hα⟩]
    exact norm_inner_le_norm kα ((T ^ n) g - naturalPseudoOrbit T δ k0 n)
  have htri : δ * (n : ℝ) - ‖g.diskFunction α‖ ≤ ‖g.diskFunction α - (n : ℂ) * (δ : ℂ)‖ := by
    have hnorm : ‖(n : ℂ) * (δ : ℂ)‖ = δ * (n : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hδ.le, mul_comm]
    rw [← hnorm, norm_sub_rev (g.diskFunction α)]
    exact norm_sub_norm_le _ _
  have hmul := mul_le_mul_of_nonneg_left (htri.trans hcs) hsqrt_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, Real.sqrt_eq_rpow] at hmul
  exact hmul

/-- Every composition operator on `TauCeti.HardySpace` induced by a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` having an interior fixed point fails the positive shadowing property. -/
theorem compositionOp_not_hasPositiveShadowing_of_fixedPt (φ : ℂ → ℂ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hfix : φ α = α) :
    ¬ HasPositiveShadowing (TauCeti.HardySpace.compositionOp φ hφ hmaps) := by
  let T := TauCeti.HardySpace.compositionOp φ hφ hmaps
  let k0 := TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩
  have hk0_ne : k0 ≠ 0 :=
    TauCeti.HardySpace.reproducingKernel_ne_zero ⟨0, mem_ball_self zero_lt_one⟩
  have hα_norm : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have h1α : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
  have hpow_pos : 0 < (1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h1α _
  refine not_hasPositiveShadowing_of_forall_delta zero_lt_one fun δ hδ ↦
    ⟨naturalPseudoOrbit T δ k0, isPseudoOrbit_naturalPseudoOrbit T hk0_ne hδ, fun g ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((‖g.diskFunction α‖ + ((1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹ + 1) / δ)
  let n : ℕ := max m 1
  have hmn : m ≤ n := le_max_left m 1
  have hlt_n : (‖g.diskFunction α‖ + ((1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹ + 1) / δ < (n : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr hmn)
  have h1lt : 1 < (1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ) * (δ * (n : ℝ) - ‖g.diskFunction α‖) := by
    have hmul : ‖g.diskFunction α‖ + ((1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹ + 1 < δ * (n : ℝ) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hlt_n
    have hsub : ((1 - ‖α‖ ^ 2) ^ (1 / 2 : ℝ))⁻¹ < δ * (n : ℝ) - ‖g.diskFunction α‖ := by
      linarith
    have hmul2 := mul_lt_mul_of_pos_left hsub hpow_pos
    rwa [mul_inv_cancel₀ hpow_pos.ne'] at hmul2
  exact ⟨n, h1lt.trans_le (compositionOp_fixedPt_lower_bound φ hφ hmaps hα hfix hδ g n)⟩

/-- Every composition operator on `TauCeti.HardySpace` induced by a linear fractional self-map
with an interior fixed point fails the positive shadowing property. -/
theorem lftCompOp_not_hasPositiveShadowing_of_fixedPt (φ : LinearFractionalSelfMap)
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hfix : φ α = α) :
    ¬ HasPositiveShadowing (lftCompOp φ) := by
  rw [lftCompOp_def]
  exact compositionOp_not_hasPositiveShadowing_of_fixedPt φ φ.differentiableOn_disk
    (fun _ hz ↦ φ.apply_mem_disk hz) hα hfix

/-- Composition operators induced by elliptic automorphisms (`IsEA`), hyperbolic
non-automorphisms of type II (`IsHNAII`), or loxodromic linear fractional self-maps (`IsLOX`) do
not have the positive shadowing property on `TauCeti.HardySpace`. -/
theorem not_hasPositiveShadowing_of_isEA_or_isHNAII_or_isLOX (φ : LinearFractionalSelfMap)
    (hφ : φ.IsEA ∨ φ.IsHNAII ∨ φ.IsLOX) : ¬ HasPositiveShadowing (lftCompOp φ) := by
  obtain ⟨α, hα, hfix⟩ := φ.hasFixedPtInDisk_of_isEA_or_isHNAII_or_isLOX hφ
  exact lftCompOp_not_hasPositiveShadowing_of_fixedPt φ hα hfix

/-! ### Complex power sum lower bound -/

private lemma cpow_ofReal_re {w : ℂ} (hw : w ≠ 0) (s : ℝ) :
    (w ^ (s : ℂ)).re = ‖w‖ ^ s * Real.cos (s * Complex.arg w) := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  have hre : (Complex.log w * (s : ℂ)).re = s * Real.log ‖w‖ := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.log_re]
    ring
  have him : (Complex.log w * (s : ℂ)).im = s * Complex.arg w := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.log_im]
    ring
  rw [hre, him, mul_comm s (Real.log ‖w‖), ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

private lemma sum_nat_rpow_ge {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (n : ℝ) ^ (s + 1) / (s + 1) ≤ ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ s := by
  have hs1 : (-1 : ℝ) < s := by linarith
  have hs_pos : 0 < s + 1 := by linarith
  have hint : ∀ k : ℕ,
      (((k + 1 : ℕ) : ℝ) ^ (s + 1) - (k : ℝ) ^ (s + 1)) / (s + 1) ≤ ((k + 1 : ℕ) : ℝ) ^ s := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnonneg : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), 0 ≤ x := fun x hx ↦
      (Nat.cast_nonneg k).trans hx.1
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ s) MeasureTheory.volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' hs1
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ ((k + 1 : ℕ) : ℝ) ^ s) MeasureTheory.volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      intervalIntegrable_const
    have hmono : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ s ≤
        ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ s :=
      intervalIntegral.integral_mono_on hle hint1 hint2 fun x hx ↦
        Real.rpow_le_rpow (hnonneg x hx) hx.2 hs.le
    have hval1 : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ s =
        (((k + 1 : ℕ) : ℝ) ^ (s + 1) - (k : ℝ) ^ (s + 1)) / (s + 1) :=
      integral_rpow (Or.inl hs1)
    have hval2 : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ s =
        ((k + 1 : ℕ) : ℝ) ^ s := by
      simp [intervalIntegral.integral_const, sub_eq_add_neg]
    linarith [hmono, hval1, hval2]
  have hsum_le : ∑ k ∈ Finset.range n,
      ((((k + 1 : ℕ) : ℝ) ^ (s + 1) - (k : ℝ) ^ (s + 1)) / (s + 1)) ≤
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ s :=
    Finset.sum_le_sum fun k _ ↦ hint k
  have htele : ∑ k ∈ Finset.range n,
      ((((k + 1 : ℕ) : ℝ) ^ (s + 1) - (k : ℝ) ^ (s + 1)) / (s + 1)) =
      (n : ℝ) ^ (s + 1) / (s + 1) := by
    rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ (s + 1)) n,
      Nat.cast_zero, Real.zero_rpow hs_pos.ne', sub_zero]
  exact htele ▸ hsum_le

/-- For `0 < s < 1` and `a : ℂ` with `0 ≤ a.re` and `a ≠ 0`, there exists `c > 0` such that
`c * n ^ (s + 1) ≤ ‖∑ j ≤ n, (2 + j * a) ^ s‖` for all `n ≥ 1`. -/
theorem norm_sum_cpow_ge (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (a : ℂ)
    (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (s + 1) ≤ ‖∑ j ∈ Finset.range (n + 1), (2 + (j : ℂ) * a) ^ (s : ℂ)‖ := by
  let c1 : ℝ := Real.cos (s * Real.pi / 2)
  have hs_pi_pos : 0 < s * Real.pi / 2 := by positivity [Real.pi_pos]
  have hs_pi_lt : s * Real.pi / 2 < Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hc1_pos : 0 < c1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hs_pi_lt⟩
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  refine ⟨c1 * ‖a‖ ^ s / (s + 1), by positivity, fun n _ ↦ ?_⟩
  have hterm : ∀ j : ℕ, c1 * ‖a‖ ^ s * (j : ℝ) ^ s ≤ ((2 + (j : ℂ) * a) ^ (s : ℂ)).re := by
    intro j
    let z : ℂ := 2 + (j : ℂ) * a
    have hz_re : 0 < z.re := by
      dsimp only [z]
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      linarith [mul_nonneg (Nat.cast_nonneg j) ha_re]
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
    have harg_lt : |Complex.arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)
    have hcos_le : c1 ≤ Real.cos (s * Complex.arg z) := by
      have habs : |s * Complex.arg z| ≤ s * Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hs0]
        nlinarith [harg_lt.le]
      rw [← Real.cos_abs (s * Complex.arg z)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨hs_pi_pos.le, by linarith [Real.pi_pos]⟩ habs
    have hnorm_le : ‖(j : ℂ) * a‖ ≤ ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      have hdiff : Complex.normSq z - Complex.normSq ((j : ℂ) * a) =
          4 + 4 * ((j : ℂ) * a).re := by
        dsimp only [z]; simp [Complex.normSq_apply]; ring
      have hre_ja : 0 ≤ ((j : ℂ) * a).re := by
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        exact mul_nonneg (Nat.cast_nonneg j) ha_re
      linarith
    have hrpow_le : (j : ℝ) ^ s * ‖a‖ ^ s ≤ ‖z‖ ^ s := by
      have hmul_norm : ‖(j : ℂ) * a‖ = (j : ℝ) * ‖a‖ := by
        rw [norm_mul, Complex.norm_natCast]
      rw [← Real.mul_rpow (Nat.cast_nonneg j) (norm_nonneg a), ← hmul_norm]
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le hs0.le
    rw [cpow_ofReal_re hz_ne s]
    calc
      c1 * ‖a‖ ^ s * (j : ℝ) ^ s = ((j : ℝ) ^ s * ‖a‖ ^ s) * c1 := by ring
      _ ≤ ‖z‖ ^ s * Real.cos (s * Complex.arg z) :=
        mul_le_mul hrpow_le hcos_le hc1_pos.le (Real.rpow_nonneg (norm_nonneg z) s)
  have hsum_re : ∑ j ∈ Finset.range (n + 1), c1 * ‖a‖ ^ s * (j : ℝ) ^ s ≤
      (∑ j ∈ Finset.range (n + 1), (2 + (j : ℂ) * a) ^ (s : ℂ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm j
  have hsum_nat : (n : ℝ) ^ (s + 1) / (s + 1) ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ s := by
    rw [Finset.sum_range_succ', Nat.cast_zero, Real.zero_rpow hs0.ne', add_zero]
    exact sum_nat_rpow_ge hs0 n
  have hre_norm : (∑ j ∈ Finset.range (n + 1), (2 + (j : ℂ) * a) ^ (s : ℂ)).re ≤
      ‖∑ j ∈ Finset.range (n + 1), (2 + (j : ℂ) * a) ^ (s : ℂ)‖ :=
    (le_abs_self _).trans (Complex.abs_re_le_norm _)
  calc
    (c1 * ‖a‖ ^ s / (s + 1)) * (n : ℝ) ^ (s + 1)
        = (c1 * ‖a‖ ^ s) * ((n : ℝ) ^ (s + 1) / (s + 1)) := by ring
    _ ≤ (c1 * ‖a‖ ^ s) * ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left hsum_nat (by positivity)
    _ = ∑ j ∈ Finset.range (n + 1), c1 * ‖a‖ ^ s * (j : ℝ) ^ s := by
      rw [Finset.mul_sum]
    _ ≤ ‖∑ j ∈ Finset.range (n + 1), (2 + (j : ℂ) * a) ^ (s : ℂ)‖ := hsum_re.trans hre_norm

/-! ### Parabolic composition operators (`PA` and `PNA`) -/

private lemma cpow_neg_div_eq {u : ℂ} (hu : 0 < u.re) (s : ℝ) :
    ((2 : ℂ) / u) ^ (-(s : ℂ)) = (2 : ℂ) ^ (-(s : ℂ)) * u ^ (s : ℂ) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  have h2u_re : 0 < ((2 : ℂ) / u).re := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hmul : (2 * (starRingEnd ℂ) u).re = 2 * u.re := by simp
    rw [hmul]
    exact mul_pos (mul_pos two_pos hu) (inv_pos.mpr (Complex.normSq_pos.mpr hu_ne))
  have harg_2u : Complex.arg ((2 : ℂ) / u) ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2u_re)
    intro hpi; rw [hpi, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]
  have harg_2 : Complex.arg (2 : ℂ) ≠ Real.pi := by
    change Complex.arg ((2 : ℝ) : ℂ) ≠ Real.pi
    rw [Complex.arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_ne_zero.symm
  have hmul_cpow : (((1 / 2 : ℝ) : ℂ) * u) ^ (s : ℂ) =
      ((1 / 2 : ℝ) : ℂ) ^ (s : ℂ) * u ^ (s : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hu_ne),
      Complex.cpow_def_of_ne_zero (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0),
      Complex.cpow_def_of_ne_zero hu_ne,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 2) hu_ne,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2), add_mul, Complex.exp_add]
  rw [Complex.cpow_neg, ← Complex.inv_cpow _ _ harg_2u, inv_div,
    show u / 2 = (((1 / 2 : ℝ) : ℂ)) * u by push_cast; ring, hmul_cpow,
    show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
    Complex.inv_cpow _ _ harg_2, ← Complex.cpow_neg]

private lemma parabolicForm_iterate_zero (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) (j : ℕ) :
    ((parabolicForm a ha_re ha_ne)^[j]) 0 = ((j : ℂ) * a) / (2 + (j : ℂ) * a) := by
  rw [← (parabolicForm a ha_re ha_ne).iterateLFT_apply_of_mem j (mem_ball_self zero_lt_one),
    parabolicForm_iterateLFT a ha_re ha_ne j (mem_ball_self zero_lt_one)]
  simp

private lemma parabolicForm_one_sub_norm_sq_iterate_zero (a : ℂ) (ha_re : 0 ≤ a.re)
    (ha_ne : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    4 / ((n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2) ≤ 1 - ‖((parabolicForm a ha_re ha_ne)^[n]) 0‖ ^ 2 := by
  rw [parabolicForm_iterate_zero a ha_re ha_ne n]
  let u : ℂ := 2 + (n : ℂ) * a
  have hu_re : 2 ≤ u.re := by
    dsimp only [u]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    linarith [mul_nonneg (Nat.cast_nonneg n) ha_re]
  have hu_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr fun h0 ↦ by
    rw [h0, Complex.zero_re] at hu_re; linarith
  have hdiff : Complex.normSq u - Complex.normSq ((n : ℂ) * a) =
      4 + 4 * (n : ℝ) * a.re := by
    dsimp only [u]; simp [Complex.normSq_apply]; ring
  have hnum_ge : 4 ≤ Complex.normSq u - Complex.normSq ((n : ℂ) * a) := by
    rw [hdiff]
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg n)) ha_re]
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_norm_le : ‖u‖ ≤ (n : ℝ) * (2 + ‖a‖) := by
    calc
      ‖u‖ ≤ ‖(2 : ℂ)‖ + ‖(n : ℂ) * a‖ := norm_add_le _ _
      _ = 2 + (n : ℝ) * ‖a‖ := by rw [Complex.norm_ofNat, norm_mul, Complex.norm_natCast]
      _ ≤ 2 * (n : ℝ) + (n : ℝ) * ‖a‖ := by linarith
      _ = (n : ℝ) * (2 + ‖a‖) := by ring
  have hns_le : Complex.normSq u ≤ (n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2 := by
    rw [← Complex.sq_norm]
    have := pow_le_pow_left₀ (norm_nonneg u) hu_norm_le 2
    simpa only [mul_pow] using this
  have hsub_eq : 1 - ‖((n : ℂ) * a) / u‖ ^ 2 =
      (Complex.normSq u - Complex.normSq ((n : ℂ) * a)) / Complex.normSq u := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, one_sub_div hu_pos.ne']
  rw [hsub_eq]
  have hden_pos : 0 < (n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2 := by
    have : 0 < (n : ℝ) := by linarith
    positivity
  calc
    4 / ((n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2)
        ≤ 4 / Complex.normSq u := div_le_div_of_nonneg_left (by norm_num) hu_pos hns_le
    _ ≤ (Complex.normSq u - Complex.normSq ((n : ℂ) * a)) / Complex.normSq u :=
      div_le_div_of_nonneg_right hnum_ge hu_pos.le

/-- For every `a : ℂ` with `0 ≤ a.re` and `a ≠ 0`, `lftCompOp (parabolicForm a ha_re ha_ne)`
fails the positive shadowing property. -/
theorem parabolicForm_not_hasPositiveShadowing (a : ℂ) (ha_re : 0 ≤ a.re) (ha_ne : a ≠ 0) :
    ¬ HasPositiveShadowing (lftCompOp (parabolicForm a ha_re ha_ne)) := by
  let φ := parabolicForm a ha_re ha_ne
  let T := lftCompOp φ
  let s : ℝ := 1 / 4
  have hs0 : 0 < s := by norm_num
  have hs1 : s < 1 := by norm_num
  have hs_re : (s : ℂ).re < 1 / 2 := by norm_num [s]
  let f0 : Complex.DiskHardySpace 2 := Complex.DiskHardySpace.powerSubOne 2 (s : ℂ) hs_re
  let f : TauCeti.HardySpace := diskHardySpaceTwoEquiv f0
  have hf_disk0 : f.diskFunction 0 = 1 := by
    rw [diskFunction_diskHardySpaceTwoEquiv f0 (mem_ball_self zero_lt_one),
      Complex.DiskHardySpace.powerSubOne_apply_of_mem (s : ℂ) hs_re (mem_ball_self zero_lt_one),
      sub_zero, Complex.one_cpow]
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    rw [h0, TauCeti.HardySpace.diskFunction_zero] at hf_disk0
    exact zero_ne_one hf_disk0
  have hf_norm : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  obtain ⟨c, hc0, hc⟩ := norm_sum_cpow_ge s hs0 hs1 a ha_re ha_ne
  refine not_hasPositiveShadowing_of_forall_delta zero_lt_one fun δ hδ ↦
    ⟨naturalPseudoOrbit T δ f, isPseudoOrbit_naturalPseudoOrbit T hf_ne hδ, fun g ↦ ?_⟩
  let x := naturalPseudoOrbit T δ f
  have hx_val : ∀ n : ℕ, (x n).diskFunction 0 =
      ((δ / ‖f‖ : ℝ) : ℂ) * (2 : ℂ) ^ (-(s : ℂ)) *
        ∑ j ∈ Finset.range n, (2 + (j : ℂ) * a) ^ (s : ℂ) := fun n ↦ by
    dsimp only [x]
    rw [naturalPseudoOrbit_apply, ← TauCeti.HardySpace.diskEvaluation_apply
      ⟨0, mem_ball_self zero_lt_one⟩, map_smul, map_sum, smul_eq_mul, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_mem : (φ^[j]) 0 ∈ Metric.ball (0 : ℂ) 1 :=
      φ.mapsTo_disk.iterate j (mem_ball_self zero_lt_one)
    have hre_pos : 0 < (2 + (j : ℂ) * a).re := by
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      linarith [mul_nonneg (Nat.cast_nonneg j) ha_re]
    have hne : 2 + (j : ℂ) * a ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    rw [TauCeti.HardySpace.diskEvaluation_apply,
      diskFunction_lftCompOp_pow φ j f (mem_ball_self zero_lt_one),
      diskFunction_diskHardySpaceTwoEquiv f0 hj_mem,
      Complex.DiskHardySpace.powerSubOne_apply_of_mem (s : ℂ) hs_re hj_mem,
      parabolicForm_iterate_zero a ha_re ha_ne j, one_sub_div hne,
      show (2 + (j : ℂ) * a) - (j : ℂ) * a = 2 by ring, cpow_neg_div_eq hre_pos s]
  have h2_norm : 0 < ‖(2 : ℂ) ^ (-(s : ℂ))‖ := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
    positivity
  have hcs_main : ∀ n : ℕ, 1 ≤ n →
      (2 / ((n : ℝ) * (2 + ‖a‖))) * ‖(x n).diskFunction 0‖ - ‖g‖ ≤ ‖(T ^ n) g - x n‖ := by
    intro n hn
    have hwn_mem : (φ^[n]) 0 ∈ Metric.ball (0 : ℂ) 1 :=
      φ.mapsTo_disk.iterate n (mem_ball_self zero_lt_one)
    have hwn_norm : ‖(φ^[n]) 0‖ < 1 := mem_ball_zero_iff.mp hwn_mem
    have h1wn : 0 < 1 - ‖(φ^[n]) 0‖ ^ 2 := by nlinarith [norm_nonneg ((φ^[n]) 0)]
    have h1wn_le1 : 1 - ‖(φ^[n]) 0‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖(φ^[n]) 0‖]
    have hsqrt_pos : 0 < √(1 - ‖(φ^[n]) 0‖ ^ 2) := Real.sqrt_pos.mpr h1wn
    have hsqrt_le1 : √(1 - ‖(φ^[n]) 0‖ ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt h1wn_le1).trans_eq Real.sqrt_one
    let k0 := TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩
    let kwn := TauCeti.HardySpace.reproducingKernel ⟨(φ^[n]) 0, hwn_mem⟩
    have hk0_norm : ‖k0‖ = 1 := by rw [TauCeti.HardySpace.norm_reproducingKernel]; simp
    have h1 : ‖g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0‖ ≤ ‖(T ^ n) g - x n‖ := by
      have heq : ((T ^ n) g - x n).diskFunction 0 =
          g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0 := by
        rw [← TauCeti.HardySpace.diskEvaluation_apply ⟨0, mem_ball_self zero_lt_one⟩, map_sub,
          TauCeti.HardySpace.diskEvaluation_apply, TauCeti.HardySpace.diskEvaluation_apply,
          diskFunction_lftCompOp_pow φ n g (mem_ball_self zero_lt_one)]
      rw [← heq, ← TauCeti.HardySpace.inner_reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩]
      simpa only [hk0_norm, one_mul] using norm_inner_le_norm k0 ((T ^ n) g - x n)
    have h2 : √(1 - ‖(φ^[n]) 0‖ ^ 2) * ‖g.diskFunction ((φ^[n]) 0)‖ ≤ ‖g‖ := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) kwn g
      rw [TauCeti.HardySpace.inner_reproducingKernel ⟨(φ^[n]) 0, hwn_mem⟩,
        TauCeti.HardySpace.norm_reproducingKernel ⟨(φ^[n]) 0, hwn_mem⟩] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs hsqrt_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hmul
    have htri : ‖(x n).diskFunction 0‖ ≤
        ‖g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0‖ + ‖g.diskFunction ((φ^[n]) 0)‖ := by
      have heq : (x n).diskFunction 0 =
          -(g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0) + g.diskFunction ((φ^[n]) 0) := by
        ring
      calc
        ‖(x n).diskFunction 0‖ =
            ‖-(g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0) +
              g.diskFunction ((φ^[n]) 0)‖ := congrArg norm heq
        _ ≤ ‖-(g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0)‖ +
            ‖g.diskFunction ((φ^[n]) 0)‖ := norm_add_le _ _
        _ = ‖g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0‖ +
            ‖g.diskFunction ((φ^[n]) 0)‖ := by rw [norm_neg]
    have hmul_tri := mul_le_mul_of_nonneg_left htri hsqrt_pos.le
    rw [mul_add] at hmul_tri
    have hstep1 : √(1 - ‖(φ^[n]) 0‖ ^ 2) * ‖(x n).diskFunction 0‖ ≤
        ‖(T ^ n) g - x n‖ + ‖g‖ := by
      have hle1 : √(1 - ‖(φ^[n]) 0‖ ^ 2) * ‖g.diskFunction ((φ^[n]) 0) - (x n).diskFunction 0‖ ≤
          1 * ‖(T ^ n) g - x n‖ :=
        mul_le_mul hsqrt_le1 h1 (norm_nonneg _) zero_le_one
      linarith [hmul_tri, h2, hle1]
    have hden_pos : 0 < (n : ℝ) * (2 + ‖a‖) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hsqrt_ge : 2 / ((n : ℝ) * (2 + ‖a‖)) ≤ √(1 - ‖(φ^[n]) 0‖ ^ 2) := by
      have hsq : (2 / ((n : ℝ) * (2 + ‖a‖))) ^ 2 = 4 / ((n : ℝ) ^ 2 * (2 + ‖a‖) ^ 2) := by
        field_simp
        ring
      rw [← Real.sqrt_sq (div_pos (by norm_num) hden_pos).le, hsq]
      exact Real.sqrt_le_sqrt (parabolicForm_one_sub_norm_sq_iterate_zero a ha_re ha_ne hn)
    have hstep2 : (2 / ((n : ℝ) * (2 + ‖a‖))) * ‖(x n).diskFunction 0‖ ≤
        √(1 - ‖(φ^[n]) 0‖ ^ 2) * ‖(x n).diskFunction 0‖ :=
      mul_le_mul_of_nonneg_right hsqrt_ge (norm_nonneg _)
    linarith
  let K : ℝ := (δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * c / (2 + ‖a‖)
  have hK_pos : 0 < K := by positivity
  have hmain_ge : ∀ n : ℕ, 2 ≤ n → K * ((n - 1 : ℕ) : ℝ) ^ s - ‖g‖ ≤ ‖(T ^ n) g - x n‖ := by
    intro n hn2
    have hn1 : 1 ≤ n := by omega
    have hm1 : 1 ≤ n - 1 := by omega
    have hsum_ge := hc (n - 1) hm1
    rw [Nat.sub_add_cancel hn1] at hsum_ge
    have hx_norm : (δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * (c * ((n - 1 : ℕ) : ℝ) ^ (s + 1)) ≤
        ‖(x n).diskFunction 0‖ := by
      rw [hx_val n, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hδ hf_norm).le]
      exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hhalf : (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ s ≤
        ((n - 1 : ℕ) : ℝ) ^ (s + 1) / (n : ℝ) := by
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hhalf_le : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
          have h2 : n ≤ 2 * (n - 1) := by omega
          exact_mod_cast h2
        linarith
      calc
        (1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ s
            ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n - 1 : ℕ) : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
        _ = ((n - 1 : ℕ) : ℝ) ^ (s + 1) / (n : ℝ) := by
          rw [Real.rpow_add_one hm_pos.ne', div_mul_eq_mul_div, mul_comm ((n - 1 : ℕ) : ℝ)]
    have hcoeff : K * ((n - 1 : ℕ) : ℝ) ^ s ≤
        (2 / ((n : ℝ) * (2 + ‖a‖))) * ‖(x n).diskFunction 0‖ := by
      calc
        K * ((n - 1 : ℕ) : ℝ) ^ s
            = (2 / (2 + ‖a‖)) * ((δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * c) *
                ((1 / 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ s) := by dsimp only [K]; ring
        _ ≤ (2 / (2 + ‖a‖)) * ((δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * c) *
              (((n - 1 : ℕ) : ℝ) ^ (s + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ = (2 / ((n : ℝ) * (2 + ‖a‖))) *
              ((δ / ‖f‖) * ‖(2 : ℂ) ^ (-(s : ℂ))‖ * (c * ((n - 1 : ℕ) : ℝ) ^ (s + 1))) := by
          field_simp
        _ ≤ (2 / ((n : ℝ) * (2 + ‖a‖))) * ‖(x n).diskFunction 0‖ :=
          mul_le_mul_of_nonneg_left hx_norm (by positivity)
    exact (sub_le_sub_right hcoeff ‖g‖).trans (hcs_main n hn1)
  obtain ⟨m, hm⟩ := exists_nat_gt (((2 + ‖g‖) / K) ^ 4)
  let m1 : ℕ := max m 1
  let n : ℕ := m1 + 1
  have hn2 : 2 ≤ n := by dsimp only [n, m1]; omega
  have hmn : m ≤ m1 := le_max_left m 1
  have hm_gt : ((2 + ‖g‖) / K) ^ 4 < (m1 : ℝ) := hm.trans_le (Nat.cast_le.mpr hmn)
  have hpow4 : ((m1 : ℝ) ^ s) ^ 4 = (m1 : ℝ) := by
    rw [← Real.rpow_natCast ((m1 : ℝ) ^ s) 4, ← Real.rpow_mul (Nat.cast_nonneg m1)]
    norm_num [s]
  have hrpow_gt : (2 + ‖g‖) / K < (m1 : ℝ) ^ s := by
    have h4 : ((2 + ‖g‖) / K) ^ 4 < ((m1 : ℝ) ^ s) ^ 4 := by rwa [hpow4]
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (by positivity : 0 ≤ (m1 : ℝ) ^ s) hle 4
    linarith
  have hlt1 : 1 < K * ((n - 1 : ℕ) : ℝ) ^ s - ‖g‖ := by
    have hsub1 : n - 1 = m1 := by dsimp only [n]; omega
    rw [hsub1]
    have := mul_lt_mul_of_pos_left hrpow_gt hK_pos
    rw [mul_div_cancel₀ _ hK_pos.ne'] at this
    linarith
  exact ⟨n, hlt1.trans_le (hmain_ge n hn2)⟩

/-- Composition operators on `TauCeti.HardySpace` induced by parabolic linear fractional self-maps
(`PA` and `PNA`) do not have the positive shadowing property. -/
theorem IsParabolic.not_hasPositiveShadowing (φ : LinearFractionalSelfMap)
    (hφ : φ.IsParabolic) : ¬ HasPositiveShadowing (lftCompOp φ) := by
  obtain ⟨σ, hσ, a, ha_re, ha_ne, hconj⟩ :=
    LinearFractionalSelfMap.exists_conj_parabolicForm hφ
  have hsim : AreSimilar (lftCompOp φ) (lftCompOp (parabolicForm a ha_re ha_ne)) := by
    rw [← lftCompOp_congr hconj]
    exact areSimilar_lftCompOp_conj φ σ hσ
  rw [hsim.hasPositiveShadowing_iff]
  exact parabolicForm_not_hasPositiveShadowing a ha_re ha_ne

end Papers.arxiv_2603_10575
