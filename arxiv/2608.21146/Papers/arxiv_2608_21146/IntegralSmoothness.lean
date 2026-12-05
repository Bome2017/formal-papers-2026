module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_21146.Defs
public import Papers.arxiv_2608_21146.TerekhinEmbedding

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Integral Smoothness of Riemann's Function, Theorem 1.2(b), and Remark 4.2

This module formalizes Proposition 4.1, Theorem 1.2(b), Remark 4.2, and the Hausdorff dimension
upper bound `(1.8)` of Martin Lind, *On the $p$-variation of Riemann's "nondifferentiable''
function* (`arXiv:2608.21146`), under standard Lean axioms.

## Main declarations

- `lpNormOn_riemannPhi_sub_sq`, `lpModulus_riemannPhi_le`: Parseval identity `(4.3)` and
  Proposition 4.1 (`\label{modulusLp}`, `(4.2)`), establishing
  $\omega(\Phi; \delta)_p \le 6 \delta^{3/4}$ for `1 ≤ p ≤ 2` and `δ ∈ (0, 1]`.
- `hasFinitePVariationOn_riemannPhi_of_four_thirds_lt`: Theorem 1.2(b), showing
  $\Phi \in \mathcal{BV}_p(0, 2)$ for every `4 / 3 < p`.
- `dimH_image_Icc_le`, `dimH_image_Icc_le_min`, `dimH_riemannPhi_image_Icc_le`: Remark 4.2
  (`dim_H f([0, P]) ≤ min(p, 2)`) and Eceizabarrena's upper bound `dim_H Φ([0, 2]) ≤ 4 / 3`.

## Source correspondence

Corresponds to `main__6_.tex`, Section 1 & Section 4:
- Proposition 4.1 (`\label{modulusLp}`, Eq. `(4.2)` `\label{modulusIneq}`):
  `lpModulus_riemannPhi_le`.
- Parseval identity, Eq. `(4.3)`: `lpNormOn_riemannPhi_sub_sq`.
- Theorem 1.2(b): `hasFinitePVariationOn_riemannPhi_of_four_thirds_lt`.
- Remark 4.2, Eq. `(4.5)`, and Eq. `(1.8)`: `dimH_image_Icc_le_min`, `dimH_riemannPhi_image_Icc_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_21146

/-! ### Parseval identity and $L^p$ modulus of continuity of $\Phi$ -/

section RiemannModulus

private def phiSqEmbed (n : ℕ) : ℤ := (((n + 1 : ℕ) ^ 2 : ℕ) : ℤ)

private lemma phiSqEmbed_injective : Function.Injective phiSqEmbed := by
  intro m n h
  have hnat : (m + 1) ^ 2 = (n + 1) ^ 2 := Int.ofNat.inj h
  nlinarith

private noncomputable def phiDiffCoeff (h : ℝ) (n : ℕ) : ℂ :=
  (Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1) /
    (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2))

private noncomputable def phiSqTerm (h : ℝ) (n : ℕ) : ℝ :=
  ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ^ 2 /
    (Real.pi ^ 2 * (n + 1 : ℝ) ^ 4)

private lemma norm_exp_pi_I_mul_sub_one_le_two (r : ℝ) :
    ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ)) - 1‖ ≤ 2 := by
  have he := norm_sub_le (Complex.exp (((Real.pi * r : ℝ) : ℂ) * Complex.I)) 1
  rw [Complex.norm_exp_ofReal_mul_I, norm_one] at he
  have harg : (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact he.trans (by norm_num)

private lemma norm_pi_I_mul_sq_add_one (n : ℕ) :
    ‖(Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2‖ =
      Real.pi * (n + 1 : ℝ) ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

private lemma hasSum_fourier_phiDiff (h x : ℝ) :
    HasSum (fun n : ℕ ↦
        fourier (T := (2 : ℝ)) (phiSqEmbed n) (x : AddCircle (2 : ℝ)) • phiDiffCoeff h n)
      (riemannPhi (x + h) - riemannPhi x) := by
  have hsub := (summable_riemannPhi_term (x + h)).hasSum.sub (summable_riemannPhi_term x).hasSum
  rw [riemannPhi_def (x + h), riemannPhi_def x]
  refine hsub.congr_fun fun n ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul, phiDiffCoeff, phiSqEmbed]
  have harg : (2 : ℂ) * Real.pi * Complex.I * (((n + 1) ^ 2 : ℕ) : ℂ) * (x : ℂ) / 2 =
      Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2 : ℂ) * (x : ℂ) := by
    push_cast; ring
  push_cast at harg ⊢
  rw [harg, mul_div_assoc', mul_sub_one, ← Complex.exp_add, ← sub_div]
  congr 4; ring

/-- Parseval identity for the $L^2(0, 2)$ increments of `riemannPhi`:
`lpNormOn 2 (fun x ↦ riemannPhi (x + h) - riemannPhi x) 2 ^ 2` equals
`2 * ∑' n, ‖exp(π i (n+1)^2 h) - 1‖^2 / (π^2 (n+1)^4)`. -/
theorem lpNormOn_riemannPhi_sub_sq (h : ℝ) :
    lpNormOn 2 (fun x ↦ riemannPhi (x + h) - riemannPhi x) 2 ^ 2 =
      2 * ∑' n : ℕ, ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ^ 2 /
        (Real.pi ^ 2 * (n + 1 : ℝ) ^ 4) := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let g : ℝ → ℂ := fun x ↦ riemannPhi (x + h) - riemannPhi x
  have hg_cont : Continuous g :=
    (continuous_riemannPhi.comp (continuous_id.add continuous_const)).sub continuous_riemannPhi
  have hg_per : Function.Periodic g 2 := fun x ↦ by
    dsimp only [g]
    rw [show x + 2 + h = (x + h) + 2 by ring, periodic_riemannPhi (x + h), periodic_riemannPhi x]
  let c : ℤ → ℂ := Function.extend phiSqEmbed (phiDiffCoeff h) 0
  have hg_hasSum : ∀ z : AddCircle (2 : ℝ),
      HasSum (fun k : ℤ ↦ fourier (T := (2 : ℝ)) k z • c k) (hg_per.lift z) := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      have hext : (fun k : ℤ ↦ fourier (T := (2 : ℝ)) k (x : AddCircle (2 : ℝ)) • c k) =
          Function.extend phiSqEmbed (fun n : ℕ ↦
            fourier (T := (2 : ℝ)) (phiSqEmbed n) (x : AddCircle (2 : ℝ)) •
              phiDiffCoeff h n) 0 := by
        ext k
        by_cases hk : k ∈ Set.range phiSqEmbed
        · obtain ⟨n, rfl⟩ := hk; simp [c, phiSqEmbed_injective.extend_apply]
        · simp [c, Function.extend_apply' _ _ _ hk]
      rw [hg_per.lift_coe, hext, hasSum_extend_zero phiSqEmbed_injective]
      exact hasSum_fourier_phiDiff h x
  have hfc : fourierCoeff hg_per.lift = c := fourierCoeff_eq_of_hasSum hg_hasSum
  have hlift : AddCircle.liftIoc 2 0 g = hg_per.lift := by
    ext z
    change g (AddCircle.equivIoc 2 0 z : ℝ) = hg_per.lift z
    rw [← hg_per.lift_coe (AddCircle.equivIoc 2 0 z : ℝ), AddCircle.coe_equivIoc]
  have hmem : MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (0 + 2))) := by
    simpa only [zero_add, ENNReal.ofReal_ofNat] using continuous_memLp_Ioc hg_cont (2 : ℝ)
  have hparseval := tsum_sq_fourierCoeffOn (lt_add_of_pos_right 0 (by norm_num : (0 : ℝ) < 2)) hmem
  have hfc_on : ∀ k : ℤ,
      fourierCoeffOn (lt_add_of_pos_right 0 (by norm_num : (0 : ℝ) < 2)) g k = c k := fun k ↦ by
    rw [← fourierCoeff_liftIoc_eq (T := (2 : ℝ)) (a := 0) g k, hlift, hfc]
  simp_rw [hfc_on, add_sub_cancel_left, zero_add] at hparseval
  have hnorm_sq_ext : (fun k : ℤ ↦ ‖c k‖ ^ 2) =
      Function.extend phiSqEmbed (fun n : ℕ ↦ ‖phiDiffCoeff h n‖ ^ 2) 0 := by
    ext k
    by_cases hk : k ∈ Set.range phiSqEmbed
    · obtain ⟨n, rfl⟩ := hk; simp [c, phiSqEmbed_injective.extend_apply]
    · simp [c, Function.extend_apply' _ _ _ hk]
  have htsum_eq : ∑' k : ℤ, ‖c k‖ ^ 2 = ∑' n : ℕ, ‖phiDiffCoeff h n‖ ^ 2 := by
    rw [hnorm_sq_ext]; exact tsum_extend_zero phiSqEmbed_injective _
  have hterm_sq : ∀ n : ℕ, ‖phiDiffCoeff h n‖ ^ 2 = phiSqTerm h n := fun n ↦ by
    rw [phiDiffCoeff, norm_div, div_pow, phiSqTerm]
    congr 1
    rw [norm_pi_I_mul_sq_add_one n]; ring
  change lpNormOn 2 g 2 ^ 2 = 2 * ∑' n : ℕ, phiSqTerm h n
  have hsq : lpNormOn 2 g 2 ^ (2 : ℝ) = ∫ x in (0 : ℝ)..2, ‖g x‖ ^ (2 : ℝ) :=
    lpNormOn_rpow_eq_integral_of_continuous hg_cont (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at hsq
  rw [hsq]
  have hl2 : (2 : ℝ)⁻¹ • ∫ x in (0 : ℝ)..2, ‖g x‖ ^ 2 =
      (2 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..2, ‖g x‖ ^ 2 := by simp [smul_eq_mul]
  rw [hl2, htsum_eq] at hparseval
  have hmul := congrArg (2 * ·) hparseval.symm
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] at hmul
  rw [hmul]
  congr 1
  exact tsum_congr hterm_sq

private lemma sum_one_div_add_pow_four_le (N M : ℕ) (_hN : 1 ≤ N) :
    ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 4) ≤ 1 / (3 * (N : ℝ) ^ 3) := by
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((N + k + 1 : ℝ) ^ 4) ≤
        (1 / 3 : ℝ) * (1 / ((N + k : ℝ) ^ 3) - 1 / ((N + k + 1 : ℝ) ^ 3)) := by
    intro k _
    have hm_pos : (0 : ℝ) < (N + k : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (N + k + 1 : ℝ) := by positivity
    have hpoly : (3 : ℝ) * ((N + k : ℝ) ^ 3) ≤
        (((N + k + 1 : ℝ) ^ 3 - (N + k : ℝ) ^ 3)) * (N + k + 1 : ℝ) := by
      nlinarith [sq_nonneg (N + k : ℝ)]
    rw [div_sub_div _ _ (pow_pos hm_pos 3).ne' (pow_pos hm1_pos 3).ne', one_mul, mul_one,
      mul_div_assoc', div_le_div_iff₀ (pow_pos hm1_pos 4) (by positivity)]
    have h4 : (N + k + 1 : ℝ) ^ 4 = (N + k + 1 : ℝ) ^ 3 * (N + k + 1 : ℝ) := by ring
    rw [h4]
    nlinarith [pow_pos hm_pos 3, pow_pos hm1_pos 3]
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 4)
      ≤ ∑ k ∈ Finset.range M,
          (1 / 3 : ℝ) * (1 / ((N + k : ℝ) ^ 3) - 1 / ((N + k + 1 : ℝ) ^ 3)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 3 : ℝ) * (1 / (N : ℝ) ^ 3 - 1 / ((N + M : ℝ) ^ 3)) := by
        rw [← Finset.mul_sum]
        congr 1
        have h := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((N + k : ℝ) ^ 3)) M
        simpa only [Nat.cast_add, add_assoc, Nat.cast_zero, add_zero, Nat.cast_one] using h
    _ ≤ (1 / 3 : ℝ) * (1 / (N : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = 1 / (3 * (N : ℝ) ^ 3) := by ring

private lemma tsum_one_div_add_pow_four_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 4) ≤ 1 / (3 * (N : ℝ) ^ 3) := by
  have hs4 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 4) := by
    have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ (4 : ℕ))⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h
  have hs : Summable fun k : ℕ ↦ (1 : ℝ) / ((N + k + 1 : ℝ) ^ 4) :=
    ((summable_nat_add_iff N).mpr hs4).congr fun k ↦ by push_cast; ring_nf
  refine hs.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ ↦ by positivity).trans
    (sum_one_div_add_pow_four_le N M hN)

private lemma phiSqTerm_le_four_div (h : ℝ) (n : ℕ) :
    phiSqTerm h n ≤ (4 / Real.pi ^ 2) * (1 / ((n + 1 : ℝ) ^ 4)) := by
  have h2 : ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ≤ 2 := by
    have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (h : ℂ) =
        (Real.pi : ℂ) * Complex.I * (((n + 1 : ℝ) ^ 2 * h : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]
    exact norm_exp_pi_I_mul_sub_one_le_two ((n + 1 : ℝ) ^ 2 * h)
  have hsq : ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1)]
  rw [phiSqTerm]
  calc ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ^ 2 /
          (Real.pi ^ 2 * (n + 1 : ℝ) ^ 4)
      ≤ 4 / (Real.pi ^ 2 * (n + 1 : ℝ) ^ 4) := div_le_div_of_nonneg_right hsq (by positivity)
    _ = (4 / Real.pi ^ 2) * (1 / ((n + 1 : ℝ) ^ 4)) := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, one_div]; ring

private lemma lpNormOn_two_riemannPhi_sub_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    lpNormOn 2 (fun x ↦ riemannPhi (x + h) - riemannPhi x) 2 ≤ 3 * h ^ (3 / 4 : ℝ) := by
  let s : ℝ := Real.sqrt h
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hh0
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hs_sq : s ^ 2 = h := Real.sq_sqrt hh0.le
  let N : ℕ := Nat.floor (1 / s)
  have hN_ge1 : 1 ≤ N := (Nat.one_le_floor_iff (1 / s)).mpr ((one_le_div hs_pos).mpr hs_le)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hN_lt : 1 / s < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
  have hN_inv : 1 / (N : ℝ) ≤ 2 * s := by
    have h1 : 1 / s ≤ 2 * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith
    rw [div_le_iff₀ hN_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 hs_pos.le
    rw [div_mul_cancel₀ _ hs_pos.ne'] at hmul
    linarith
  have hs_cube : s ^ 3 = h ^ (3 / 2 : ℝ) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
  have hterm_summable : Summable (phiSqTerm h) := by
    have hs4 : Summable fun n : ℕ ↦ (4 / Real.pi ^ 2) * (1 / ((n + 1 : ℝ) ^ 4)) := by
      have h4 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (4 : ℕ))⁻¹ :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      exact ((summable_nat_add_iff 1).mpr h4).congr (fun n ↦ by
        simp only [Nat.cast_add, Nat.cast_one, one_div]) |>.mul_left (4 / Real.pi ^ 2)
    exact hs4.of_nonneg_of_le (fun _ ↦ by dsimp only [phiSqTerm]; positivity)
      (phiSqTerm_le_four_div h)
  have hsplit : ∑' n : ℕ, phiSqTerm h n =
      (∑ n ∈ Finset.range N, phiSqTerm h n) + ∑' k : ℕ, phiSqTerm h (N + k) := by
    simpa only [add_comm] using (hterm_summable.sum_add_tsum_nat_add N).symm
  have hhead : ∑ n ∈ Finset.range N, phiSqTerm h n ≤ h ^ (3 / 2 : ℝ) := by
    have hterm_le : ∀ n ∈ Finset.range N, phiSqTerm h n ≤ h ^ 2 := fun n _ ↦ by
      have hle : ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ≤
          Real.pi * (n + 1 : ℝ) ^ 2 * h := by
        have harg : (Real.pi : ℂ) * Complex.I * ((n + 1 : ℝ) : ℂ) ^ 2 * (h : ℂ) =
            Complex.I * ((Real.pi * (n + 1 : ℝ) ^ 2 * h : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg]
        calc ‖Complex.exp (Complex.I * ((Real.pi * (n + 1 : ℝ) ^ 2 * h : ℝ) : ℂ)) - 1‖
            ≤ ‖Real.pi * (n + 1 : ℝ) ^ 2 * h‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
          _ = Real.pi * (n + 1 : ℝ) ^ 2 * h := Real.norm_of_nonneg (by positivity)
      have hsq : ‖Complex.exp (Real.pi * Complex.I * ((n + 1 : ℝ) ^ 2) * h) - 1‖ ^ 2 ≤
          Real.pi ^ 2 * (n + 1 : ℝ) ^ 4 * h ^ 2 := by
        have h1 : (Real.pi * (n + 1 : ℝ) ^ 2 * h) ^ 2 =
            Real.pi ^ 2 * (n + 1 : ℝ) ^ 4 * h ^ 2 := by ring
        rw [← h1]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hden_pos : 0 < Real.pi ^ 2 * (n + 1 : ℝ) ^ 4 := by positivity
      exact (div_le_div_of_nonneg_right hsq hden_pos.le).trans_eq
        (mul_div_cancel_left₀ _ hden_pos.ne')
    calc ∑ n ∈ Finset.range N, phiSqTerm h n
        ≤ ∑ _n ∈ Finset.range N, h ^ 2 := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) * h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / s) * (s ^ 2) ^ 2 := by
          rw [hs_sq]; exact mul_le_mul_of_nonneg_right hN_le (sq_nonneg _)
      _ = s ^ 3 := by field_simp [hs_pos.ne']
      _ = h ^ (3 / 2 : ℝ) := hs_cube
  have htail : ∑' k : ℕ, phiSqTerm h (N + k) ≤ (32 / (3 * Real.pi ^ 2)) * h ^ (3 / 2 : ℝ) := by
    have hterm_tail : Summable fun k : ℕ ↦ phiSqTerm h (N + k) :=
      ((summable_nat_add_iff N).mpr hterm_summable).congr fun k ↦ by simp only [add_comm k N]
    have h4 : Summable fun k : ℕ ↦ (4 / Real.pi ^ 2) * (1 / ((N + k + 1 : ℝ) ^ 4)) := by
      have h4' : Summable fun n : ℕ ↦ ((n : ℝ) ^ (4 : ℕ))⁻¹ :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      have hs1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 4) := by
        simpa only [Nat.cast_add, Nat.cast_one, one_div] using (summable_nat_add_iff 1).mpr h4'
      exact (((summable_nat_add_iff N).mpr hs1).congr fun k ↦ by
        push_cast; ring_nf).mul_left (4 / Real.pi ^ 2)
    have hle_k : ∀ k : ℕ, phiSqTerm h (N + k) ≤
        (4 / Real.pi ^ 2) * (1 / ((N + k + 1 : ℝ) ^ 4)) := fun k ↦ by
      simpa only [Nat.cast_add, add_assoc] using phiSqTerm_le_four_div h (N + k)
    have hN_cube : 1 / (N : ℝ) ^ 3 ≤ 8 * h ^ (3 / 2 : ℝ) := by
      calc 1 / (N : ℝ) ^ 3 = (1 / (N : ℝ)) ^ 3 := by ring
        _ ≤ (2 * s) ^ 3 := pow_le_pow_left₀ (by positivity) hN_inv 3
        _ = 8 * h ^ (3 / 2 : ℝ) := by rw [← hs_cube]; ring
    calc ∑' k : ℕ, phiSqTerm h (N + k)
        ≤ ∑' k : ℕ, (4 / Real.pi ^ 2) * (1 / ((N + k + 1 : ℝ) ^ 4)) :=
          hterm_tail.tsum_le_tsum hle_k h4
      _ = (4 / Real.pi ^ 2) * ∑' k : ℕ, (1 : ℝ) / ((N + k + 1 : ℝ) ^ 4) := tsum_mul_left
      _ ≤ (4 / Real.pi ^ 2) * (1 / (3 * (N : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (tsum_one_div_add_pow_four_le N hN_ge1) (by positivity)
      _ = (4 / (3 * Real.pi ^ 2)) * (1 / (N : ℝ) ^ 3) := by ring
      _ ≤ (4 / (3 * Real.pi ^ 2)) * (8 * h ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hN_cube (by positivity)
      _ = (32 / (3 * Real.pi ^ 2)) * h ^ (3 / 2 : ℝ) := by ring
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hconst : 2 * (1 + 32 / (3 * Real.pi ^ 2)) ≤ 9 := by
    have h1 : 32 / (3 * Real.pi ^ 2) ≤ 32 / 27 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hsq_le : lpNormOn 2 (fun x ↦ riemannPhi (x + h) - riemannPhi x) 2 ^ 2 ≤
      9 * h ^ (3 / 2 : ℝ) := by
    rw [lpNormOn_riemannPhi_sub_sq h]
    change 2 * ∑' n : ℕ, phiSqTerm h n ≤ 9 * h ^ (3 / 2 : ℝ)
    calc 2 * ∑' n : ℕ, phiSqTerm h n
        = 2 * ((∑ n ∈ Finset.range N, phiSqTerm h n) + ∑' k : ℕ, phiSqTerm h (N + k)) := by
            rw [hsplit]
      _ ≤ 2 * (h ^ (3 / 2 : ℝ) + (32 / (3 * Real.pi ^ 2)) * h ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead htail) (by norm_num)
      _ = (2 * (1 + 32 / (3 * Real.pi ^ 2))) * h ^ (3 / 2 : ℝ) := by ring
      _ ≤ 9 * h ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hh0.le _)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (lpNormOn_nonneg _ _ _), Real.sqrt_mul (by norm_num),
    show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_eq_rpow, ← Real.rpow_mul hh0.le] at hsqrt
  norm_num at hsqrt
  exact hsqrt

/-- For `1 ≤ p ≤ 2` and `δ ∈ (0, 1]`, the $L^p(0, 2)$ modulus of continuity of `riemannPhi`
satisfies `lpModulus p riemannPhi 2 δ ≤ 6 * δ ^ (3 / 4 : ℝ)`. -/
theorem lpModulus_riemannPhi_le {p δ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hδ : δ ∈ Set.Ioc 0 1) :
    lpModulus p riemannPhi 2 δ ≤ 6 * δ ^ (3 / 4 : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [lpModulus_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans (le_of_eq (ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.1.le _))))
  rw [eLpModulus_def]
  refine iSup₂_le fun h hh ↦ ?_
  let g : ℝ → ℂ := fun x ↦ riemannPhi (x + h) - riemannPhi x
  have hg_cont : Continuous g :=
    (continuous_riemannPhi.comp (continuous_id.add continuous_const)).sub continuous_riemannPhi
  have hpq : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by simpa using ENNReal.ofReal_le_ofReal hp2
  have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  have hcomp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := g) (μ := MeasureTheory.volume.restrict (Set.Ioc 0 2)) hpq hp_pos
  have hmeas : MeasureTheory.volume (Set.Ioc (0 : ℝ) 2) = ENNReal.ofReal 2 := by
    rw [Real.volume_Ioc, sub_zero]
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hmeas,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat] at hcomp
  have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hl2_le : eLpNormOn 2 g 2 ≤ ENNReal.ofReal (3 * h ^ (3 / 4 : ℝ)) := by
    rw [eLpNormOn_eq_ofReal_integral_rpow_of_continuous hg_cont (by norm_num) (by norm_num),
      ← lpNormOn_eq_integral_rpow_of_continuous hg_cont (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (lpNormOn_two_riemannPhi_sub_le hh.1 (hh.2.trans hδ.2))
  have hexp_le : (2 : ℝ) ^ (1 / p - 1 / 2) ≤ 2 := by
    have h1 : 1 / p - 1 / 2 ≤ 1 := by linarith [(div_le_one hp0).mpr hp1]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1).trans_eq (Real.rpow_one 2)
  have hexp_nn : 0 ≤ 1 / p - 1 / 2 := by
    have := one_div_le_one_div_of_le hp0 hp2; linarith
  have hmul_le : ENNReal.ofReal (3 * h ^ (3 / 4 : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1 / 2)) ≤
      ENNReal.ofReal (6 * δ ^ (3 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg hh.1.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hhδ : h ^ (3 / 4 : ℝ) ≤ δ ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hh.1.le hh.2 (by norm_num)
    calc (3 * h ^ (3 / 4 : ℝ)) * (2 : ℝ) ^ (1 / p - 1 / 2)
        ≤ (3 * δ ^ (3 / 4 : ℝ)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hhδ (by norm_num)) hexp_le
            (Real.rpow_nonneg (by norm_num) _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ.1.le _))
      _ = 6 * δ ^ (3 / 4 : ℝ) := by ring
  have hcomp' : eLpNormOn p g 2 ≤ eLpNormOn 2 g 2 * ENNReal.ofReal ((2 : ℝ) ^ (1 / p - 1 / 2)) := by
    rw [eLpNormOn_def, eLpNormOn_def, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hexp_nn]
    simpa only [← h2_eq] using hcomp
  exact hcomp'.trans ((mul_le_mul_of_nonneg_right hl2_le zero_le).trans hmul_le)

end RiemannModulus

/-! ### $\mathcal{BV}_p(0, 2)$ membership for $p > 4/3$ -/

section MainTheoremB

/-- Riemann's complex companion function `riemannPhi` has finite $p$-variation on `[0, 2]` for
every `4 / 3 < p`. -/
theorem hasFinitePVariationOn_riemannPhi_of_four_thirds_lt {p : ℝ} (hp : 4 / 3 < p) :
    HasFinitePVariationOn p riemannPhi (Set.Icc 0 2) := by
  rcases le_or_gt p 2 with hp2 | hp2
  · have hp1 : 1 < p := by linarith
    have hp_ge1 : 1 ≤ p := hp1.le
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hIoc_split : Set.Ioc (0 : ℝ) 2 = Set.Ioc 0 1 ∪ Set.Ioc 1 2 :=
      (Set.Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)).symm
    let g : ℝ → ℝ := fun t ↦ t ^ (-1 / p) * lpModulus p riemannPhi 2 t / t
    have hg_meas : AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Ioc 0 2)) := by
      have hm1 : Measurable (fun t : ℝ ↦ t ^ (-1 / p)) := measurable_id.pow_const (-1 / p)
      have hm2 : Measurable (fun t : ℝ ↦ lpModulus p riemannPhi 2 t) :=
        Monotone.measurable (fun _ _ h ↦ lpModulus_mono_of_continuous continuous_riemannPhi p 2 h)
      exact (((hm1.mul hm2).div measurable_id).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self
    have hg_01 : IntegrableOn g (Set.Ioc 0 1) := by
      have hrpow_int : IntegrableOn (fun t : ℝ ↦ 6 * t ^ (3 / 4 - 1 / p - 1)) (Set.Ioc 0 1) := by
        have hlt : -1 < 3 / 4 - 1 / p - 1 := by
          have : 1 / p < 3 / 4 := by rw [div_lt_iff₀ hp0]; linarith
          linarith
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow' hlt (a := 0) (b := 1)).const_mul 6)
      refine hrpow_int.mono' (hg_meas.mono_set (Set.Ioc_subset_Ioc_right (by norm_num))) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have ht_pos : 0 < t := ht.1
      have hmod := lpModulus_riemannPhi_le hp_ge1 hp2 ht
      have hg_nn : 0 ≤ g t := div_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (lpModulus_nonneg _ _ _ _)) ht_pos.le
      rw [Real.norm_of_nonneg hg_nn]
      calc t ^ (-1 / p) * lpModulus p riemannPhi 2 t / t
          ≤ t ^ (-1 / p) * (6 * t ^ (3 / 4 : ℝ)) / t := by gcongr
        _ = 6 * (t ^ (3 / 4 : ℝ) * t ^ (-1 / p) * t ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = 6 * t ^ (3 / 4 - 1 / p - 1) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 2; ring
    have hg_12 : IntegrableOn g (Set.Ioc 1 2) := by
      let C : ℝ := 2 * lpNormOn p riemannPhi 2
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioc 1 2) := integrableOn_const (by simp)
      refine hconst_int.mono' (hg_meas.mono_set (Set.Ioc_subset_Ioc_left zero_le_one)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht.1
      have hmod := lpModulus_le_two_mul_lpNormOn_of_continuous continuous_riemannPhi
        periodic_riemannPhi hp_ge1 t
      have hg_nn : 0 ≤ g t := div_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (lpModulus_nonneg _ _ _ _)) ht_pos.le
      have ht_pow : t ^ (-1 / p) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one ht.1.le
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp0.le)
      have ht_inv : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht.1.le
      rw [Real.norm_of_nonneg hg_nn]
      calc t ^ (-1 / p) * lpModulus p riemannPhi 2 t / t
          = (t ^ (-1 / p) * (1 / t)) * lpModulus p riemannPhi 2 t := by ring
        _ ≤ 1 * C := mul_le_mul ((mul_le_mul ht_pow ht_inv (by positivity) zero_le_one).trans_eq
            (one_mul 1)) hmod (lpModulus_nonneg _ _ _ _) zero_le_one
        _ = C := one_mul C
    have hg_int : IntegrableOn g (Set.Ioc 0 2) := by rw [hIoc_split]; exact hg_01.union hg_12
    exact hasFinitePVariationOn_of_terekhin_integrableOn hp1 (by norm_num) continuous_riemannPhi
      periodic_riemannPhi hg_int
  · exact hasFinitePVariationOn_of_lt (by norm_num : (1 : ℝ) ≤ 2) hp2
      hasFinitePVariationOn_two_riemannPhi

end MainTheoremB

/-! ### Remark 4.2: Hausdorff dimension bound for finite $p$-variation images -/

section HausdorffDimension

private lemma card_separated_le_of_hasFinitePVariationOn {E : Type*} [MetricSpace E]
    {p P ε : ℝ} (hp : 0 < p) (hε : 0 < ε) {f : ℝ → E}
    (hf : HasFinitePVariationOn p f (Set.Icc 0 P)) {F : Finset E}
    (hF_sub : (F : Set E) ⊆ f '' Set.Icc 0 P)
    (hF_sep : ∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ → ε < dist y₁ y₂) :
    F.card ≤ Nat.floor ((pVariationSeminorm p f (Set.Icc 0 P) / ε) ^ p) + 1 := by
  classical
  rcases le_or_gt F.card 1 with hcard | hcard
  · exact hcard.trans (Nat.le_add_left 1 _)
  have hpre : ∀ y ∈ F, ∃ x ∈ Set.Icc 0 P, f x = y := fun y hy ↦ hF_sub hy
  choose x hx_mem hx_eq using hpre
  let Fsub : Finset { y : E // y ∈ F } := Finset.univ
  let g : { y : E // y ∈ F } → ℝ := fun y ↦ x y.1 y.2
  have hg_inj : Function.Injective g := fun y1 y2 h ↦ by
    have heq : f (g y1) = f (g y2) := congrArg f h
    rw [hx_eq y1.1 y1.2, hx_eq y2.1 y2.2] at heq
    exact Subtype.ext heq
  let X : Finset ℝ := Fsub.image g
  have hX_card : X.card = F.card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
  let m : ℕ := F.card - 1
  have hm1 : m + 1 = F.card := by omega
  let e : Fin (m + 1) ≃o X := X.orderIsoOfFin (by rw [hX_card, hm1])
  let u : ℕ → ℝ := fun i ↦
    if hi : i < m + 1 then (e ⟨i, hi⟩ : ℝ) else (e ⟨m, Nat.lt_succ_self m⟩ : ℝ)
  have hu_strict : StrictMonoOn u (Set.Iic m) := fun i hi j hj hij ↦ by
    rw [Set.mem_Iic] at hi hj
    have hi' : i < m + 1 := Nat.lt_succ_of_le hi
    have hj' : j < m + 1 := Nat.lt_succ_of_le hj
    simp only [u, hi', hj', ↓reduceDIte]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have hu_mem : ∀ i ≤ m, u i ∈ Set.Icc 0 P := fun i hi ↦ by
    have hi' : i < m + 1 := Nat.lt_succ_of_le hi
    simp only [u, hi', ↓reduceDIte]
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (e ⟨i, hi'⟩).2
    rw [← hy]; exact hx_mem y.1 y.2
  have hstep_dist : ∀ i ∈ Finset.range m, ε ≤ dist (f (u (i + 1))) (f (u i)) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hi1 : i + 1 < m + 1 := by omega
    have hi0 : i < m + 1 := by omega
    have hlt_u := hu_strict (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i)
    obtain ⟨y0, _, hy0⟩ := Finset.mem_image.mp
      (show u i ∈ X by simp only [u, hi0, ↓reduceDIte]; exact (e ⟨i, hi0⟩).2)
    obtain ⟨y1, _, hy1⟩ := Finset.mem_image.mp
      (show u (i + 1) ∈ X by simp only [u, hi1, ↓reduceDIte]; exact (e ⟨i + 1, hi1⟩).2)
    have hy_ne : y1.1 ≠ y0.1 := fun heq ↦ hlt_u.ne (by rw [← hy1, Subtype.ext heq, hy0])
    rw [← hy1, hx_eq y1.1 y1.2, ← hy0, hx_eq y0.1 y0.2]
    exact (hF_sep y1.1 y1.2 y0.1 y0.2 hy_ne).le
  have hvar := hf.sum_dist_rpow_le hp hu_strict.monotoneOn hu_mem
  have hm_le_sum : (m : ℝ) * ε ^ p ≤ pVariationSeminorm p f (Set.Icc 0 P) ^ p :=
    calc (m : ℝ) * ε ^ p = ∑ _i ∈ Finset.range m, ε ^ p := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i)) ^ p :=
          Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow hε.le (hstep_dist i hi) hp.le
      _ ≤ pVariationSeminorm p f (Set.Icc 0 P) ^ p := hvar
  have hm_le_div : (m : ℝ) ≤ (pVariationSeminorm p f (Set.Icc 0 P) / ε) ^ p := by
    rw [Real.div_rpow (pVariationSeminorm_nonneg p f _) hε.le,
      le_div_iff₀ (Real.rpow_pos_of_pos hε p)]
    exact hm_le_sum
  have hm_floor := Nat.le_floor hm_le_div
  omega

private lemma exists_closedBall_cover_of_hasFinitePVariationOn {E : Type*} [MetricSpace E]
    {p P ε : ℝ} (hp : 0 < p) (hε : 0 < ε) {f : ℝ → E}
    (hf : HasFinitePVariationOn p f (Set.Icc 0 P)) :
    ∃ F : Finset E, F.card ≤ Nat.floor ((pVariationSeminorm p f (Set.Icc 0 P) / ε) ^ p) + 1 ∧
      f '' Set.Icc 0 P ⊆ ⋃ y ∈ F, Metric.closedBall y ε := by
  classical
  let M : ℕ := Nat.floor ((pVariationSeminorm p f (Set.Icc 0 P) / ε) ^ p) + 1
  let S : Set ℕ := { k : ℕ | ∃ F : Finset E, (F : Set E) ⊆ f '' Set.Icc 0 P ∧
    (∀ y₁ ∈ F, ∀ y₂ ∈ F, y₁ ≠ y₂ → ε < dist y₁ y₂) ∧ F.card = k }
  have hS_ne : S.Nonempty := ⟨0, ∅, by simp, by simp, rfl⟩
  have hS_bdd : BddAbove S := ⟨M, by
    rintro k ⟨F, hF1, hF2, rfl⟩
    exact card_separated_le_of_hasFinitePVariationOn hp hε hf hF1 hF2⟩
  obtain ⟨F, hF_sub, hF_sep, hF_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hF_le : F.card ≤ M := by
    rw [hF_card]
    exact csSup_le hS_ne fun k ⟨F', hF1, hF2, hk⟩ ↦
      hk ▸ card_separated_le_of_hasFinitePVariationOn hp hε hf hF1 hF2
  refine ⟨F, hF_le, fun z hz ↦ ?_⟩
  by_contra hz_not
  simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hz_not
  have hz_not_mem : z ∉ F := fun hzF ↦ by
    have := hz_not z hzF; rw [dist_self] at this; linarith
  have hF'_sub : ((insert z F : Finset E) : Set E) ⊆ f '' Set.Icc 0 P := fun y hy ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyF
    · exact hz
    · exact hF_sub hyF
  have hF'_sep : ∀ y₁ ∈ insert z F, ∀ y₂ ∈ insert z F, y₁ ≠ y₂ → ε < dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_insert.mp hy₁ with rfl | hy₁'
    · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
      · exact absurd rfl hne
      · exact hz_not y₂ hy₂'
    · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂'
      · rw [dist_comm]; exact hz_not y₁ hy₁'
      · exact hF_sep y₁ hy₁' y₂ hy₂' hne
  have hF'_mem : F.card + 1 ∈ S :=
    ⟨insert z F, hF'_sub, hF'_sep, Finset.card_insert_of_notMem hz_not_mem⟩
  have hle := le_csSup hS_bdd hF'_mem
  omega

/-- Hausdorff dimension upper bound for finite $p$-variation images in any metric space:
`dimH (f '' Set.Icc 0 P) ≤ ENNReal.ofReal p` (`0 < p`). -/
theorem dimH_image_Icc_le {E : Type*} [MetricSpace E] {p P : ℝ} (hp : 0 < p) {f : ℝ → E}
    (hf : HasFinitePVariationOn p f (Set.Icc 0 P)) :
    dimH (f '' Set.Icc 0 P) ≤ ENNReal.ofReal p := by
  borelize E
  refine dimH_le fun d hd_top ↦ ?_
  by_contra! hd_gt
  have hd_gt_p : p < (d : ℝ) := (ENNReal.ofReal_lt_coe_iff hp.le).mp hd_gt
  have hd0 : 0 < (d : ℝ) := hp.trans hd_gt_p
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  choose F hF_card hF_cover using
    fun n ↦ exists_closedBall_cover_of_hasFinitePVariationOn hp (hε_pos n) hf
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * ε n)
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ 2 * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hε_tend.const_mul 2
    have hr' := ENNReal.tendsto_ofReal ht
    rwa [ENNReal.ofReal_zero] at hr'
  have hediam : ∀ (n : ℕ) (y : E), Metric.ediam (Metric.closedBall y (ε n)) ≤ r n := fun n y ↦
    Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦
      (dist_triangle_right a b y).trans (by
        linarith [Metric.mem_closedBall.mp ha, Metric.mem_closedBall.mp hb])
  let t : ∀ n : ℕ, { y : E // y ∈ F n } → Set E := fun n y ↦ Metric.closedBall y.1 (ε n)
  have ht_diam : ∀ᶠ n in atTop, ∀ y : { y : E // y ∈ F n }, Metric.ediam (t n y) ≤ r n :=
    Eventually.of_forall fun n y ↦ hediam n y.1
  have hst : ∀ᶠ n in atTop, f '' Set.Icc 0 P ⊆ ⋃ y : { y : E // y ∈ F n }, t n y :=
    Eventually.of_forall fun n z hz ↦ by
      obtain ⟨y, hyF, hyz⟩ := Set.mem_iUnion₂.mp (hF_cover n hz)
      exact Set.mem_iUnion.mpr ⟨⟨y, hyF⟩, hyz⟩
  have hmu := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (f '' Set.Icc 0 P)
    r hr_tend t ht_diam hst
  let V := pVariationSeminorm p f (Set.Icc 0 P)
  have hV : 0 ≤ V := pVariationSeminorm_nonneg p f _
  have hsum_le : ∀ n : ℕ, (∑ y : F n, Metric.ediam (t n y) ^ (d : ℝ)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * V ^ p * ε n ^ ((d : ℝ) - p) +
        (2 : ℝ) ^ (d : ℝ) * ε n ^ (d : ℝ)) := by
    intro n
    have hdiam_pow : ∀ y : F n, Metric.ediam (t n y) ^ (d : ℝ) ≤
        ENNReal.ofReal ((2 * ε n) ^ (d : ℝ)) := fun y ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd0.le]
      exact ENNReal.rpow_le_rpow (hediam n y.1) hd0.le
    have hcard_le : ((F n).card : ℝ) ≤ (V / ε n) ^ p + 1 :=
      (Nat.cast_le.mpr (hF_card n)).trans
        (by push_cast; exact add_le_add (Nat.floor_le (by positivity)) le_rfl)
    calc ∑ y : F n, Metric.ediam (t n y) ^ (d : ℝ)
        ≤ ∑ _y : F n, ENNReal.ofReal ((2 * ε n) ^ (d : ℝ)) :=
          Finset.sum_le_sum fun y _ ↦ hdiam_pow y
      _ = ENNReal.ofReal (((F n).card : ℝ) * (2 * ε n) ^ (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((V / ε n) ^ p + 1) * (2 * ε n) ^ (d : ℝ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_le (by positivity))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * V ^ p * ε n ^ ((d : ℝ) - p) +
            (2 : ℝ) ^ (d : ℝ) * ε n ^ (d : ℝ)) := by
          congr 1
          rw [add_mul, one_mul, Real.mul_rpow (by norm_num) (hε_pos n).le,
            Real.div_rpow hV (hε_pos n).le, sub_eq_add_neg, Real.rpow_add (hε_pos n),
            Real.rpow_neg (hε_pos n).le]
          ring
  have hlim_zero : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * V ^ p * ε n ^ ((d : ℝ) - p) +
        (2 : ℝ) ^ (d : ℝ) * ε n ^ (d : ℝ))) atTop (𝓝 0) := by
    have h1 := (hε_tend.rpow_const (Or.inr (sub_pos.mpr hd_gt_p).le)).const_mul
      ((2 : ℝ) ^ (d : ℝ) * V ^ p)
    rw [Real.zero_rpow (sub_pos.mpr hd_gt_p).ne', mul_zero] at h1
    have h2 := (hε_tend.rpow_const (Or.inr hd0.le)).const_mul ((2 : ℝ) ^ (d : ℝ))
    rw [Real.zero_rpow hd0.ne', mul_zero] at h2
    have hadd := h1.add h2
    rw [add_zero] at hadd
    have hr' := ENNReal.tendsto_ofReal hadd
    rwa [ENNReal.ofReal_zero] at hr'
  have hzero : MeasureTheory.Measure.hausdorffMeasure (d : ℝ) (f '' Set.Icc 0 P) = 0 :=
    le_antisymm (hmu.trans ((liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq
      hlim_zero.liminf_eq)) zero_le
  exact absurd (hzero ▸ hd_top) ENNReal.zero_ne_top

/-- For `0 < p` and `f : ℝ → ℂ` with finite $p$-variation on `[0, P]`,
`dimH (f '' Set.Icc 0 P) ≤ min (ENNReal.ofReal p) 2`. -/
theorem dimH_image_Icc_le_min {p : ℝ} (hp : 0 < p) (P : ℝ) {f : ℝ → ℂ}
    (hf : HasFinitePVariationOn p f (Set.Icc 0 P)) :
    dimH (f '' Set.Icc 0 P) ≤ min (ENNReal.ofReal p) 2 := by
  refine le_min (dimH_image_Icc_le hp hf) ?_
  calc dimH (f '' Set.Icc 0 P)
      ≤ dimH (Set.univ : Set ℂ) := dimH_mono (Set.subset_univ _)
    _ = Module.finrank ℝ ℂ := Real.dimH_univ_eq_finrank ℂ
    _ = 2 := by rw [Complex.finrank_real_complex]; norm_num

/-- The Hausdorff dimension of the image `riemannPhi '' [0, 2]` satisfies
`dimH (riemannPhi '' Set.Icc 0 2) ≤ 4 / 3`. -/
theorem dimH_riemannPhi_image_Icc_le :
    dimH (riemannPhi '' Set.Icc 0 2) ≤ (4 / 3 : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have h43 : 4 / 3 < (4 / 3 : ℝ) + (ε : ℝ) := by
    have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    linarith
  have hfin := hasFinitePVariationOn_riemannPhi_of_four_thirds_lt h43
  have hdim := (dimH_image_Icc_le_min (by linarith) 2 hfin).trans (min_le_left _ _)
  refine hdim.trans ?_
  rw [ENNReal.ofReal_add (by norm_num) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  exact add_le_add (by norm_num [ENNReal.ofReal_div_of_pos]) le_rfl

end HausdorffDimension

end Papers.arxiv_2608_21146
