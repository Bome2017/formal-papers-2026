module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2609_06152.SeriesFunctionalEq
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Order.Field

/-!
# Algebraic Reductions and Closed-Form Sums of 2D and 3D Oscillatory Series

Explicit coordinate transformations, factorized functional equations, boundary continuity,
non-absolute convergence, and unconditional rectangular partial-sum closed-form evaluations for
the two-dimensional and three-dimensional oscillatory series examples under standard Lean axioms.
Formalizes Subsection 4.3 (`\label{sum2Example}`--`\label{2DSvalue}`, `\label{2Dexact}`) and
Subsection 4.5 (`\label{3Dexample}`--`\label{3DSvalue}`, `\label{3Dexact}`) of David Levin,
`arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Filter Finset Function
open Complex (exp I)
open scoped Topology

/-! ## Private Analytic and Combinatorial Helpers -/

private theorem norm_exp_I : ‖exp I‖ = 1 := by
  simpa using Complex.norm_exp_I_mul_ofReal 1

private theorem exp_I_ne_one : exp I ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him := congrArg Complex.im hn
  simp at him
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rcases le_or_gt n 0 with hn0 | hn1
  · have hnR : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn0
    nlinarith
  · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith

private theorem one_sub_mem_slitPlane_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (1 - z).im = 0
  · left
    have hzim : z.im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at him; exact him
    have hzre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
    have hzre_ne : z.re ≠ 1 := fun hre ↦ hz1 (Complex.ext hre hzim)
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (lt_of_le_of_ne hzre_le hzre_ne)
  · exact Or.inr him

private theorem one_sub_mul_ne_zero_of_Icc {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - (t : ℂ) * z ≠ 0 := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · simpa using sub_ne_zero.mpr hz1.symm
  · intro h0
    have heq : (t : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖(t : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.1
        _ < 1 := by linarith
    rw [heq, norm_one] at hn
    exact lt_irrefl 1 hn

private theorem integral_unit_pow (k : ℕ) :
    ∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ k = (1 : ℂ) / (k + 1 : ℂ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h := Complex.ofRealCLM.integral_comp_comm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
    (φ := fun t : ℝ ↦ t ^ k) (continuous_pow k).integrableOn_Ioc
  have hreal : ∫ t : ℝ in Set.Ioc (0 : ℝ) 1, t ^ k = (1 : ℝ) / (k + 1 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]; simp
  simpa [hreal] using h

private theorem intervalIntegrable_sum_pow (z : ℂ) :
    ∀ K : ℕ, IntervalIntegrable (fun t : ℝ ↦ ∑ k ∈ range K, ((t : ℂ) * z) ^ k)
      MeasureTheory.volume 0 1
  | 0 => by simp
  | K + 1 => by
    have hi : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) * z) ^ K) MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (((Complex.continuous_ofReal.mul continuous_const).pow K).continuousOn)
    exact ((intervalIntegrable_sum_pow z K).add hi).congr fun t _ ↦ (sum_range_succ _ K).symm

private theorem intervalIntegral_sum_pow (z : ℂ) :
    ∀ K : ℕ, ∑ k ∈ range K, ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * z) ^ k =
      ∫ t : ℝ in (0 : ℝ)..1, ∑ k ∈ range K, ((t : ℂ) * z) ^ k
  | 0 => by simp
  | K + 1 => by
    have hi : IntervalIntegrable (fun t : ℝ ↦ ((t : ℂ) * z) ^ K) MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (((Complex.continuous_ofReal.mul continuous_const).pow K).continuousOn)
    rw [sum_range_succ, intervalIntegral_sum_pow z K,
      ← intervalIntegral.integral_add (intervalIntegrable_sum_pow z K) hi]
    exact intervalIntegral.integral_congr fun t _ ↦ (sum_range_succ _ K).symm

private theorem abel_partial_identity (z : ℂ) (a : ℕ → ℝ) (A : ℕ) :
    ∀ n : ℕ, ∑ r ∈ range (n + 1), z ^ (A + r) * (a (A + r) : ℂ) =
      (∑ r ∈ range (n + 1), z ^ (A + r)) * (a (A + n) : ℂ) +
        ∑ r ∈ range n, (∑ m ∈ range (r + 1), z ^ (A + m)) *
          ((a (A + r) - a (A + r + 1) : ℝ) : ℂ)
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, abel_partial_identity z a A n,
      sum_range_succ (f := fun r ↦ z ^ (A + r)) (n := n + 1),
      sum_range_succ (f := fun r ↦ (∑ m ∈ range (r + 1), z ^ (A + m)) *
        ((a (A + r) - a (A + r + 1) : ℝ) : ℂ)) (n := n), ← Nat.add_assoc A n 1]
    push_cast; ring

private theorem sum_range_diff_shift (a : ℕ → ℝ) (A : ℕ) :
    ∀ n : ℕ, ∑ r ∈ range n, (a (A + r) - a (A + r + 1)) = a A - a (A + n)
  | 0 => by simp
  | n + 1 => by rw [sum_range_succ, sum_range_diff_shift a A n, ← Nat.add_assoc A n 1]; ring

private theorem norm_sum_Ico_pow_mul_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (a : ℕ → ℝ) (ha_nonneg : ∀ j, 0 ≤ a j) (ha_anti : Antitone a) (A B : ℕ) :
    ‖∑ j ∈ Finset.Ico A B, z ^ j * (a j : ℂ)‖ ≤ (2 / ‖z - 1‖) * a A := by
  have hz_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  let C : ℝ := 2 / ‖z - 1‖
  by_cases hAB : B ≤ A
  · rw [Finset.Ico_eq_empty (not_lt.mpr hAB), sum_empty, norm_zero]
    exact mul_nonneg (div_nonneg zero_le_two hz_pos.le) (ha_nonneg A)
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, B - A = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [Finset.sum_Ico_eq_sum_range, hn, abel_partial_identity z a A n]
    let S : ℕ → ℂ := fun m ↦ ∑ r ∈ range m, z ^ (A + r)
    have hS_norm (m : ℕ) : ‖S m‖ ≤ C := by
      have hgeom : S m * (z - 1) = z ^ A * (z ^ m - 1) := by
        dsimp only [S]; simp_rw [pow_add, ← mul_sum]; rw [mul_assoc, geom_sum_mul]
      refine (le_div_iff₀ hz_pos).mpr ?_
      rw [← norm_mul, hgeom, norm_mul, norm_pow]
      have htri := norm_sub_le (z ^ m) 1
      rw [norm_pow, norm_one] at htri
      calc ‖z‖ ^ A * ‖z ^ m - 1‖ ≤ 1 * 2 := mul_le_mul (pow_le_one₀ (norm_nonneg z) hz)
            (by linarith [pow_le_one₀ (norm_nonneg z) hz (n := m)]) (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    have hterm1 : ‖S (n + 1) * (a (A + n) : ℂ)‖ ≤ C * a (A + n) := by
      rw [norm_mul, Complex.norm_of_nonneg (ha_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hS_norm (n + 1)) (ha_nonneg _)
    have hterm2 : ‖∑ r ∈ range n, S (r + 1) * ((a (A + r) - a (A + r + 1) : ℝ) : ℂ)‖ ≤
        ∑ r ∈ range n, C * (a (A + r) - a (A + r + 1)) :=
      (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ by
        have hd : 0 ≤ a (A + r) - a (A + r + 1) := sub_nonneg.mpr (ha_anti (by omega))
        rw [norm_mul, Complex.norm_of_nonneg hd]
        exact mul_le_mul_of_nonneg_right (hS_norm (r + 1)) hd)
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq
      (by rw [← mul_sum, sum_range_diff_shift]; ring))

private theorem norm_sum_Ico_pow_div_pow_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (p m A B : ℕ) :
    ‖∑ j ∈ Finset.Ico A B, z ^ (m + j) / (((m : ℂ) + j + 1) ^ p)‖ ≤
      (2 / ‖z - 1‖) * ((m + A + 1 : ℝ) ^ p)⁻¹ := by
  let a : ℕ → ℝ := fun j ↦ ((m + j + 1 : ℝ) ^ p)⁻¹
  have hfac : ∑ j ∈ Finset.Ico A B, z ^ (m + j) / (((m : ℂ) + j + 1) ^ p) =
      z ^ m * ∑ j ∈ Finset.Ico A B, z ^ j * (a j : ℂ) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [a]; rw [pow_add]; push_cast; ring
  have ha_nn : ∀ j, 0 ≤ a j := fun _ ↦ by dsimp only [a]; positivity
  have ha_anti : Antitone a := fun i j hij ↦ by
    dsimp only [a]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hij m) 1) p)
  rw [hfac, norm_mul, norm_pow]
  calc ‖z‖ ^ m * ‖∑ j ∈ Finset.Ico A B, z ^ j * (a j : ℂ)‖
      ≤ 1 * ((2 / ‖z - 1‖) * a A) := mul_le_mul (pow_le_one₀ (norm_nonneg z) hz)
        (norm_sum_Ico_pow_mul_le hz hz1 a ha_nn ha_anti A B) (norm_nonneg _) zero_le_one
    _ = (2 / ‖z - 1‖) * ((m + A + 1 : ℝ) ^ p)⁻¹ := by simp [a]

private theorem simplex2D_sum {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∀ K : ℕ, ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), F (n₁ + n₂) =
      ∑ k ∈ range K, (k + 1) • F k
  | 0 => by simp
  | K + 1 => by
    rw [sum_range_succ (n := K), show K + 1 - K = 1 by omega, sum_range_one, add_zero]
    have hcongr : ∀ n₁ ∈ range K, ∑ n₂ ∈ range (K + 1 - n₁), F (n₁ + n₂) =
        (∑ n₂ ∈ range (K - n₁), F (n₁ + n₂)) + F K := fun n₁ hn₁ ↦ by
      have := mem_range.mp hn₁
      rw [show K + 1 - n₁ = (K - n₁) + 1 by omega, sum_range_succ,
        show n₁ + (K - n₁) = K by omega]
    rw [sum_congr rfl hcongr, sum_add_distrib, sum_const, card_range, simplex2D_sum F K,
      sum_range_succ, add_assoc, succ_nsmul]

private theorem two_mul_sum_range_add_one :
    ∀ K : ℕ, 2 * ∑ j ∈ range (K + 1), (j + 1) = (K + 1) * (K + 2)
  | 0 => by simp
  | K + 1 => by rw [sum_range_succ, mul_add, two_mul_sum_range_add_one K]; ring

private theorem sum_range_sub_add_one_succ (K : ℕ) :
    (∑ n₁ ∈ range K, (K - n₁ + 1)) + 1 = (K + 1) * (K + 2) / 2 := by
  have htot (m : ℕ) : (∑ j ∈ range m, (j + 2)) + 1 = ∑ j ∈ range (m + 1), (j + 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ (n := m + 1), sum_range_succ (n := m)]; omega
  have href : ∑ n₁ ∈ range K, (K - n₁ + 1) = ∑ j ∈ range K, (j + 2) := by
    rw [← sum_range_reflect (fun j ↦ j + 2) K]
    exact sum_congr rfl fun n₁ hn₁ ↦ by have := mem_range.mp hn₁; omega
  rw [href, htot K]
  have := two_mul_sum_range_add_one K; omega

private theorem simplex3D_sum {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∀ K : ℕ, ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂),
        F (n₁ + n₂ + n₃) =
      ∑ k ∈ range K, ((k + 1) * (k + 2) / 2) • F k := by
  intro K
  rw [show (∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂),
      F (n₁ + n₂ + n₃)) = ∑ n₁ ∈ range K, ∑ r ∈ range (K - n₁), (r + 1) • F (n₁ + r) from
    sum_congr rfl fun n₁ _ ↦ by
      simpa only [Nat.add_assoc] using simplex2D_sum (fun r ↦ F (n₁ + r)) (K - n₁)]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ (n := K), show K + 1 - K = 1 by omega, sum_range_one]
    simp only [zero_add, add_zero, one_nsmul]
    have hcongr : ∀ n₁ ∈ range K, ∑ r ∈ range (K + 1 - n₁), (r + 1) • F (n₁ + r) =
        (∑ r ∈ range (K - n₁), (r + 1) • F (n₁ + r)) + (K - n₁ + 1) • F K := fun n₁ hn₁ ↦ by
      have := mem_range.mp hn₁
      rw [show K + 1 - n₁ = (K - n₁) + 1 by omega, sum_range_succ,
        show n₁ + (K - n₁) = K by omega]
    have hnsmul (m : ℕ) : ∑ n₁ ∈ range m, (K - n₁ + 1) • F K =
        (∑ n₁ ∈ range m, (K - n₁ + 1)) • F K := by
      induction m with
      | zero => simp
      | succ m ihm => rw [sum_range_succ, sum_range_succ, ihm, ← add_nsmul]
    rw [sum_congr rfl hcongr, sum_add_distrib, hnsmul K, ih, sum_range_succ, add_assoc,
      ← succ_nsmul, sum_range_sub_add_one_succ]

private theorem inv_succ_sq_le_sub {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / (m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiff : (1 : ℝ) / (m : ℝ) - 1 / (m + 1 : ℝ) = 1 / ((m : ℝ) * (m + 1 : ℝ)) := by
    field_simp; ring
  rw [hdiff]
  exact one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) (by nlinarith)

private theorem sum_shift_inv_sub_le (n₁ A B : ℕ) (hpos : 1 ≤ n₁ + A) :
    ∑ n₂ ∈ Finset.Ico A B,
      ((1 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) - 1 / ((n₁ + n₂ : ℕ) + 1 : ℝ)) ≤
      1 / ((n₁ + A : ℕ) : ℝ) := by
  by_cases hAB : B ≤ A
  · rw [Finset.Ico_eq_empty (not_lt.mpr hAB), sum_empty]; positivity
  · push Not at hAB
    rw [Finset.sum_Ico_eq_sum_range]
    have htel := sum_range_diff_shift (fun j : ℕ ↦ (1 : ℝ) / ((n₁ + j : ℕ) : ℝ)) A (B - A)
    have hcongr : ∑ r ∈ range (B - A),
        ((1 : ℝ) / ((n₁ + (A + r) : ℕ) : ℝ) - 1 / ((n₁ + (A + r) : ℕ) + 1 : ℝ)) =
        ∑ r ∈ range (B - A),
          ((1 : ℝ) / ((n₁ + (A + r) : ℕ) : ℝ) - 1 / ((n₁ + (A + r + 1) : ℕ) : ℝ)) :=
      sum_congr rfl fun r _ ↦ by
        rw [show ((n₁ + (A + r + 1) : ℕ) : ℝ) = ((n₁ + (A + r) : ℕ) : ℝ) + 1 by push_cast; ring]
    rw [hcongr, htel]
    have hnn : (0 : ℝ) ≤ 1 / ((n₁ + (A + (B - A)) : ℕ) : ℝ) := by positivity
    linarith [hpos]

private theorem sum_Ico_inv_sub_le {A B : ℕ} (hA : 1 ≤ A) :
    ∑ m ∈ Finset.Ico A B, ((1 : ℝ) / (m : ℝ) - 1 / (m + 1 : ℝ)) ≤ 1 / (A : ℝ) := by
  simpa only [zero_add] using sum_shift_inv_sub_le 0 A B (by simpa using hA)

private theorem prod_atTop_three_eq :
    (atTop ×ˢ atTop ×ˢ atTop : Filter (ℕ × ℕ × ℕ)) = atTop := by
  rw [Filter.prod_atTop_atTop_eq, Filter.prod_atTop_atTop_eq]

private theorem tendsto_fst_atTop {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (Prod.fst : α × β → α) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_fst

private theorem tendsto_snd_atTop {α β : Type*} [Preorder α] [Preorder β] :
    Tendsto (Prod.snd : α × β → β) atTop atTop := by
  rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_snd

private theorem tendsto_pow_mul_zero_of_norm_le_one {α : Type*} {l : Filter α} {z : ℂ}
    (hz : ‖z‖ ≤ 1) (m : α → ℕ) {g : α → ℂ} (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun a ↦ z ^ m a * g a) l (𝓝 0) :=
  squeeze_zero_norm (fun a ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz))
    (tendsto_zero_iff_norm_tendsto_zero.mp hg)

/-! ## Unit-Disk Boundary Power Series Evaluations -/

/-- Conditional 1D logarithmic series evaluation on the closed unit disk away from `0` and `1`:
`∑_{k=0}^{K-1} z^k / (k + 1) → -log(1 - z) / z`. -/
theorem tendsto_sum_pow_div_succ {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ range K, z ^ k / (k + 1 : ℂ))
      atTop (𝓝 (-Complex.log (1 - z) / z)) := by
  have hmem : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_norm_le_one hz hz1
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹) (Set.Icc 0 1) :=
    ContinuousOn.inv₀
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ ht ↦ one_sub_mul_ne_zero_of_Icc hz hz1 ht
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_cont.norm
  let M : ℝ := max M₀ 0
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - (t : ℂ) * z)⁻¹‖ ≤ M := fun t ht ↦ by
    have hb := hM₀ t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  have hint_main : ∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ = -Complex.log (1 - z) / z := by
    have hlog := Complex.log_inv_eq_integral hmem
    rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hmem)] at hlog
    have hmul : z * ∫ t : ℝ in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ = -Complex.log (1 - z) := by
      simpa [Complex.real_smul] using hlog.symm
    exact eq_div_of_mul_eq hz0 (by rw [mul_comm, hmul])
  have hident (K : ℕ) : ∑ k ∈ range K, z ^ k / (k + 1 : ℂ) =
      (-Complex.log (1 - z) / z) -
        ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹ := by
    have hterm (k : ℕ) : z ^ k / (k + 1 : ℂ) = ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * z) ^ k := by
      have hp : (fun t : ℝ ↦ ((t : ℂ) * z) ^ k) = fun t : ℝ ↦ z ^ k * (t : ℂ) ^ k :=
        funext fun t ↦ by rw [mul_pow, mul_comm]
      rw [hp, intervalIntegral.integral_const_mul, integral_unit_pow, mul_one_div]
    simp_rw [hterm]
    rw [intervalIntegral_sum_pow z K]
    have hgeom : Set.EqOn (fun t : ℝ ↦ ∑ k ∈ range K, ((t : ℂ) * z) ^ k)
        (fun t : ℝ ↦ (1 - (t : ℂ) * z)⁻¹ - ((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹)
        (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hne0 : 1 - (t : ℂ) * z ≠ 0 := one_sub_mul_ne_zero_of_Icc hz hz1 ht
      have hne1 : (t : ℂ) * z ≠ 1 := fun h ↦ hne0 (by rw [h, sub_self])
      dsimp only
      rw [geom_sum_eq hne1]
      field_simp [sub_ne_zero.mpr hne1, hne0]
      ring
    have hpowinv_cont : ContinuousOn
        (fun t : ℝ ↦ ((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹) (Set.Icc 0 1) :=
      ContinuousOn.mul (((Complex.continuous_ofReal.mul continuous_const).pow K).continuousOn)
        hinv_cont
    rw [intervalIntegral.integral_congr hgeom, intervalIntegral.integral_sub
      (hinv_cont.intervalIntegrable_of_Icc zero_le_one)
      (hpowinv_cont.intervalIntegrable_of_Icc zero_le_one), hint_main]
  have hrem : Tendsto (fun K : ℕ ↦
      ∫ t : ℝ in (0 : ℝ)..1, ((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun K ↦ ?_) (a := fun K : ℕ ↦ M / (K + 1 : ℝ)) ?_
    · have hn1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (f := fun t : ℝ ↦ ((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹) zero_le_one
      have hcont_lhs : ContinuousOn
          (fun t : ℝ ↦ ‖((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹‖) (Set.Icc 0 1) :=
        (ContinuousOn.mul (((Complex.continuous_ofReal.mul continuous_const).pow K).continuousOn)
          hinv_cont).norm
      have hn2 : ∫ t : ℝ in (0 : ℝ)..1, ‖((t : ℂ) * z) ^ K * (1 - (t : ℂ) * z)⁻¹‖ ≤
          ∫ t : ℝ in (0 : ℝ)..1, M * t ^ K := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcont_lhs.intervalIntegrable_of_Icc zero_le_one)
          ((ContinuousOn.mul continuousOn_const (continuous_pow K).continuousOn
            ).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_of_nonneg ht.1, mul_pow]
        have hzK : ‖z‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        calc t ^ K * ‖z‖ ^ K * ‖(1 - (t : ℂ) * z)⁻¹‖
            ≤ t ^ K * 1 * M := mul_le_mul
              (mul_le_mul_of_nonneg_left hzK (pow_nonneg ht.1 K)) (hM t ht) (norm_nonneg _)
              (mul_nonneg (pow_nonneg ht.1 K) zero_le_one)
          _ = M * t ^ K := by ring
      have hn3 : ∫ t : ℝ in (0 : ℝ)..1, M * t ^ K = M / (K + 1 : ℝ) := by
        have hp : ∫ t : ℝ in (0 : ℝ)..1, t ^ K = (1 : ℝ) / (K + 1 : ℝ) := by
          rw [integral_pow]; simp
        rw [intervalIntegral.integral_const_mul, hp, mul_one_div]
      exact hn1.trans (hn2.trans_eq hn3)
    · have hdiv : Tendsto (fun K : ℕ ↦ (K + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := M)).mul hdiv
  simpa only [sub_zero] using
    ((tendsto_const_nhds (x := -Complex.log (1 - z) / z)).sub hrem).congr fun K ↦ (hident K).symm

/-- Shifted dilogarithm power series evaluation on the closed unit disk away from `0`:
`∑_{k=0}^{K-1} z^k / (k + 1)^2 → Li₂(z) / z`. -/
theorem tendsto_sum_pow_div_succ_sq {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ range K, z ^ k / ((k + 1 : ℂ) ^ 2))
      atTop (𝓝 (TauCeti.Polylog.polylog 2 z / z)) := by
  have h := (TauCeti.Polylog.hasSum_polylog_two hz).tendsto_sum_nat.div_const z
  refine h.congr fun K ↦ ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ hz0]

/-! ## Two-Dimensional Example Algebraic Reductions -/

/-- Algebraic reduction `B(s) + B(t) + 1 = (1 - s t) / ((1 - s)(1 - t))` away from `1`. -/
theorem levinB_add_levinB_add_one {s t : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) :
    levinB s + levinB t + 1 = (1 - s * t) / ((1 - s) * (1 - t)) := by
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [levinB_apply, levinB_apply]; field_simp; ring

/-- Strict positivity of `1 - s * t` on `[0, 1) × [0, 1)`. -/
theorem one_sub_mul_pos_of_mem_Ico {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 < 1 - s * t := by
  have h : 1 - s * t = (1 - s) + s * (1 - t) := by ring
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [h]; positivity

/-- Strict positivity of `B(s) + B(t) + 1` on `[0, 1) × [0, 1)`. -/
theorem levinB_add_levinB_add_one_pos {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : 0 < levinB s + levinB t + 1 := by
  rw [levinB_add_levinB_add_one hs.2.ne ht.2.ne]
  exact div_pos (one_sub_mul_pos_of_mem_Ico hs ht)
    (mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr ht.2))

/-- Real-power transformation `(B(s) + B(t) + 1)^(-α) = (1 - s)^α (1 - t)^α / (1 - s t)^α` on
`[0, 1) × [0, 1)`. -/
theorem levinB_add_levinB_add_one_rpow_neg {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (α : ℝ) :
    (levinB s + levinB t + 1) ^ (-α) = (1 - s) ^ α * (1 - t) ^ α / (1 - s * t) ^ α := by
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hst : 0 < 1 - s * t := one_sub_mul_pos_of_mem_Ico hs ht
  rw [levinB_add_levinB_add_one hs.2.ne ht.2.ne, Real.rpow_neg_eq_inv_rpow, inv_div,
    Real.div_rpow (mul_nonneg hs1.le ht1.le) hst.le, Real.mul_rpow hs1.le ht1.le]

/-- Explicit expansion of `levin2DLHS` for the general linear phase `q(x, y) = x θ₁ + y θ₂`. -/
theorem levin2DLHS_linearPhase_explicit (θ₁ θ₂ : ℝ) (u : ℝ × ℝ → ℂ) {s t : ℝ}
    (hs : s ≠ 1) (ht : t ≠ 1) :
    levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u s t =
      u (1 / (2 - s), 1 / (2 - t)) * exp (I * ((θ₁ + θ₂ : ℝ) : ℂ)) -
        u (1 / (2 - s), t) * exp (I * (θ₁ : ℂ)) -
        u (s, 1 / (2 - t)) * exp (I * (θ₂ : ℂ)) + u (s, t) := by
  have hcomm : (fun p : ℝ × ℝ ↦ p.1 * θ₁ + p.2 * θ₂) = fun p ↦ θ₁ * p.1 + θ₂ * p.2 :=
    funext fun p ↦ by ring
  rw [hcomm, ← levin2DLHS_linearPhase θ₁ θ₂ u hs ht]
  simp only [levinT_apply, one_div, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Absolute convergence of `∑_{n₁, n₂} (n₁ + n₂ + 1)^(-α) e^{i(n₁ θ₁ + n₂ θ₂)}` for `α > 2`. -/
theorem summable_twoDimPowerSeries {α : ℝ} (hα : 2 < α) (θ₁ θ₂ : ℝ) :
    Summable fun k : ℕ × ℕ ↦
      (((k.1 + k.2 + 1 : ℝ) ^ (-α) : ℝ) : ℂ) *
        exp (I * (((k.1 : ℝ) * θ₁ + (k.2 : ℝ) * θ₂ : ℝ) : ℂ)) := by
  have h1d : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(α / 2)) := by
    have hp : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (α / 2) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, one_div, Real.rpow_neg (by positivity)]
  have hprod : Summable fun k : ℕ × ℕ ↦
      ((k.1 : ℝ) + 1) ^ (-(α / 2)) * ((k.2 : ℝ) + 1) ^ (-(α / 2)) :=
    h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine Summable.of_norm_bounded hprod fun k ↦ ?_
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_of_nonneg (by positivity)]
  have hbase_pos : (0 : ℝ) < ((k.1 : ℝ) + 1) * ((k.2 : ℝ) + 1) := by positivity
  have hsq : ((k.1 : ℝ) + 1) * ((k.2 : ℝ) + 1) ≤ ((k.1 : ℝ) + (k.2 : ℝ) + 1) ^ 2 := by
    have hk1 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
    have hk2 : (0 : ℝ) ≤ k.2 := Nat.cast_nonneg _
    nlinarith
  have hrpow_le : (((k.1 : ℝ) + 1) * ((k.2 : ℝ) + 1)) ^ (α / 2) ≤
      (((k.1 : ℝ) + (k.2 : ℝ) + 1) ^ 2) ^ (α / 2) :=
    Real.rpow_le_rpow hbase_pos.le hsq (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((k.1 : ℝ) + (k.2 : ℝ) + 1) 2,
    ← Real.rpow_mul (by positivity), show (2 : ℕ) * (α / 2) = α by push_cast; ring] at hrpow_le
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    ← mul_inv]
  exact inv_anti₀ (by positivity) hrpow_le

/-- Explicit 2D functional equation at collocation nodes `(t_{n₁}, t_{n₂})` for the family
`∑_{n₁, n₂} (n₁ + n₂ + 1)^(-α) e^{i(n₁ θ₁ + n₂ θ₂)}` when `α > 2`. -/
theorem levin2DLHS_twoDimPowerSeries_at_nodes {α : ℝ} (hα : 2 < α) (θ₁ θ₂ : ℝ) {u : ℝ × ℝ → ℂ}
    (hu : ∀ n₁ n₂ : ℕ, u (levinNode n₁, levinNode n₂) =
      seriesTail2D (fun p ↦ (((p.1 + p.2 + 1) ^ (-α) : ℝ) : ℂ))
        (fun p ↦ p.1 * θ₁ + p.2 * θ₂) n₁ n₂)
    (n₁ n₂ : ℕ) :
    let s := levinNode n₁
    let t := levinNode n₂
    u (1 / (2 - s), 1 / (2 - t)) * exp (I * ((θ₁ + θ₂ : ℝ) : ℂ)) -
      u (1 / (2 - s), t) * exp (I * (θ₁ : ℂ)) -
      u (s, 1 / (2 - t)) * exp (I * (θ₂ : ℂ)) + u (s, t) =
      (((1 - s) ^ α * (1 - t) ^ α / (1 - s * t) ^ α : ℝ) : ℂ) := by
  dsimp only
  have hs := levinNode_mem_Ico n₁
  have ht := levinNode_mem_Ico n₂
  let f : ℝ × ℝ → ℂ := fun p ↦ (((p.1 + p.2 + 1) ^ (-α) : ℝ) : ℂ)
  let q : ℝ × ℝ → ℝ := fun p ↦ p.1 * θ₁ + p.2 * θ₂
  rw [← levin2DLHS_linearPhase_explicit θ₁ θ₂ u hs.2.ne ht.2.ne,
    @levin2DLHS_at_nodes f q u (summable_twoDimPowerSeries hα θ₁ θ₂) hu n₁ n₂]
  dsimp only [f]
  rw [levinB_add_levinB_add_one_rpow_neg hs ht α]

/-- Transformed right-hand side `g(s, t)` of the 2D test example (`θ₁ = θ₂ = 1`, `α = 2`),
extended by zero to the upper faces `s = 1` and `t = 1`. -/
noncomputable def example2DRhs (s t : ℝ) : ℂ :=
  if s = 1 ∨ t = 1 then 0
  else (((1 - (s : ℂ)) * (1 - (t : ℂ))) / (1 - (s : ℂ) * (t : ℂ))) ^ 2

/-- Unapplied definitional equation for `example2DRhs`. -/
theorem example2DRhs_def : example2DRhs = fun (s t : ℝ) ↦
    if s = 1 ∨ t = 1 then 0
    else (((1 - (s : ℂ)) * (1 - (t : ℂ))) / (1 - (s : ℂ) * (t : ℂ))) ^ 2 := by rfl

/-- Pointwise evaluation of `example2DRhs`. -/
@[simp, grind =] theorem example2DRhs_apply (s t : ℝ) :
    example2DRhs s t = if s = 1 ∨ t = 1 then 0
      else (((1 - (s : ℂ)) * (1 - (t : ℂ))) / (1 - (s : ℂ) * (t : ℂ))) ^ 2 := by rfl

/-- Vanishing of `example2DRhs` on the face `s = 1`. -/
theorem example2DRhs_one_left (t : ℝ) : example2DRhs 1 t = 0 := by simp

/-- Vanishing of `example2DRhs` on the face `t = 1`. -/
theorem example2DRhs_one_right (s : ℝ) : example2DRhs s 1 = 0 := by simp

/-- Evaluation of `example2DRhs` away from `s = 1` and `t = 1`. -/
theorem example2DRhs_of_ne_one {s t : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) :
    example2DRhs s t = ((((1 - s) * (1 - t)) / (1 - s * t) : ℝ) : ℂ) ^ 2 := by
  rw [example2DRhs_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hs ht)]
  push_cast; rfl

/-- Agreement of `example2DRhs s t` with `(B(s) + B(t) + 1)⁻¹ ^ 2` on `[0, 1) × [0, 1)`. -/
theorem example2DRhs_eq_inv_sq {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    example2DRhs s t = ((levinB s + levinB t + 1 : ℝ) : ℂ)⁻¹ ^ 2 := by
  rw [example2DRhs_of_ne_one hs.2.ne ht.2.ne, levinB_add_levinB_add_one hs.2.ne ht.2.ne]
  push_cast; rw [inv_div]

/-- Evaluation of `example2DRhs` at collocation lattice nodes `(t_{n₁}, t_{n₂})`. -/
theorem example2DRhs_levinNode (n₁ n₂ : ℕ) :
    example2DRhs (levinNode n₁) (levinNode n₂) = 1 / ((n₁ + n₂ + 1 : ℂ) ^ 2) := by
  rw [example2DRhs_eq_inv_sq (levinNode_mem_Ico n₁) (levinNode_mem_Ico n₂),
    levinB_levinNode, levinB_levinNode]
  push_cast; rw [one_div, inv_pow]

/-- Continuity of `example2DRhs` on the closed unit square `[0, 1] × [0, 1]`. -/
theorem continuousOn_example2DRhs :
    ContinuousOn (fun p : ℝ × ℝ ↦ example2DRhs p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let gR : ℝ × ℝ → ℝ := fun p ↦
    if p.1 = 1 ∨ p.2 = 1 then 0 else ((1 - p.1) * (1 - p.2) / (1 - p.1 * p.2)) ^ 2
  have hcast : (fun p : ℝ × ℝ ↦ example2DRhs p.1 p.2) = fun p ↦ (gR p : ℂ) := funext fun p ↦ by
    dsimp only [gR]; rw [example2DRhs_apply]; split_ifs <;> [simp; (push_cast; rfl)]
  rw [hcast]
  refine Complex.continuous_ofReal.comp_continuousOn fun p₀ hp₀ ↦ ?_
  by_cases hface : p₀.1 = 1 ∨ p₀.2 = 1
  · rw [ContinuousWithinAt, show gR p₀ = 0 by dsimp only [gR]; split_ifs; rfl]
    have hbound : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        0 ≤ gR p ∧ gR p ≤ (1 - p.1) ^ 2 ∧ gR p ≤ (1 - p.2) ^ 2 := by
      intro p ⟨hp1, hp2⟩; dsimp only [gR]; split_ifs with hp
      · exact ⟨le_rfl, sq_nonneg _, sq_nonneg _⟩
      · push Not at hp
        have hs : p.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp1.1, lt_of_le_of_ne hp1.2 hp.1⟩
        have ht : p.2 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp2.1, lt_of_le_of_ne hp2.2 hp.2⟩
        have hden : 0 < 1 - p.1 * p.2 := one_sub_mul_pos_of_mem_Ico hs ht
        have hnn : 0 ≤ (1 - p.1) * (1 - p.2) / (1 - p.1 * p.2) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hp1.2) (sub_nonneg.mpr hp2.2)) hden.le
        have h1 : 1 - p.2 ≤ 1 - p.1 * p.2 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
        have h2 : 1 - p.1 ≤ 1 - p.1 * p.2 := by nlinarith [hs.1, hs.2, ht.1, ht.2]
        have hle1 : (1 - p.1) * (1 - p.2) / (1 - p.1 * p.2) ≤ 1 - p.1 :=
          (div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1.2))
        have hle2 : (1 - p.1) * (1 - p.2) / (1 - p.1 * p.2) ≤ 1 - p.2 :=
          (div_le_iff₀ hden).mpr (by
            simpa only [mul_comm] using mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hp2.2))
        exact ⟨sq_nonneg _, pow_le_pow_left₀ hnn hle1 2, pow_le_pow_left₀ hnn hle2 2⟩
    rcases hface with hp01 | hp02
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun p : ℝ × ℝ ↦ (1 - p.1) ^ 2) ?_
        (eventually_mem_nhdsWithin.mono fun p hp ↦ (hbound p hp).1)
        (eventually_mem_nhdsWithin.mono fun p hp ↦ (hbound p hp).2.1)
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.1) ^ 2) p₀ := by fun_prop
      simpa [hp01] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2) ?_
        (eventually_mem_nhdsWithin.mono fun p hp ↦ (hbound p hp).1)
        (eventually_mem_nhdsWithin.mono fun p hp ↦ (hbound p hp).2.2)
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.2) ^ 2) p₀ := by fun_prop
      simpa [hp02] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · push Not at hface
    have hs0 : p₀.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.1.1, lt_of_le_of_ne hp₀.1.2 hface.1⟩
    have ht0 : p₀.2 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.2.1, lt_of_le_of_ne hp₀.2.2 hface.2⟩
    have hq_cont : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.1) * (1 - p.2) / (1 - p.1 * p.2)) p₀ :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (one_sub_mul_pos_of_mem_Ico hs0 ht0).ne'
    have hrat_cont := ContinuousAt.pow hq_cont 2
    have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ 1 ∧ p.2 ≠ 1} :=
      (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
    refine hrat_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hface)] with p hp
      dsimp only [gR]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hp.1 hp.2)
    · dsimp only [gR]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.elim hface.1 hface.2)

/-- The 2D test series `∑_{n₁, n₂} e^{i(n₁ + n₂)} / (n₁ + n₂ + 1)^2` is not absolutely
convergent. -/
theorem not_summable_norm_example2D :
    ¬ Summable (fun p : ℕ × ℕ ↦
      ‖exp (I * ((p.1 + p.2 : ℕ) : ℂ)) / ((p.1 + p.2 + 1 : ℂ) ^ 2)‖) := by
  intro hs
  have hharm : Summable fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ) := by
    refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := ∑' p : ℕ × ℕ,
      ‖exp (I * ((p.1 + p.2 : ℕ) : ℂ)) / ((p.1 + p.2 + 1 : ℂ) ^ 2)‖) fun K ↦ ?_
    have h1 : ∑ k ∈ range K, (1 : ℝ) / (k + 1 : ℝ) =
        ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), (1 : ℝ) / (((n₁ + n₂ : ℕ) + 1 : ℝ) ^ 2) := by
      rw [simplex2D_sum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) K]
      refine sum_congr rfl fun k _ ↦ ?_
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [nsmul_eq_mul]; push_cast; field_simp
    have h2 : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), (1 : ℝ) / (((n₁ + n₂ : ℕ) + 1 : ℝ) ^ 2) ≤
        ∑ p ∈ range K ×ˢ range K,
          ‖exp (I * ((p.1 + p.2 : ℕ) : ℂ)) / ((p.1 + p.2 + 1 : ℂ) ^ 2)‖ := by
      rw [sum_product]
      refine sum_le_sum fun n₁ _ ↦
        (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le K n₁)) fun _ _ _ ↦ by
          positivity).trans (le_of_eq (sum_congr rfl fun n₂ _ ↦ ?_))
      rw [norm_div, show ((n₁ + n₂ : ℕ) : ℂ) = (((n₁ + n₂ : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_I_mul_ofReal, norm_pow,
        show (n₁ + n₂ + 1 : ℂ) = (((n₁ + n₂ + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
      push_cast; rfl
    exact (h1.trans_le h2).trans (hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp (hharm.congr fun k ↦ by push_cast; rfl))

/-- The 2D test series is not unconditionally summable over `ℕ × ℕ`. -/
theorem not_summable_example2D :
    ¬ Summable (fun p : ℕ × ℕ ↦ exp (I * ((p.1 + p.2 : ℕ) : ℂ)) / ((p.1 + p.2 + 1 : ℂ) ^ 2)) :=
  fun hs ↦ not_summable_norm_example2D hs.norm

/-- First-coordinate linear step operator `(L₁ u)(s, t) = z u(T(s), t) - u(s, t)`. -/
noncomputable def levinStep2D₁ (z : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  z * u (levinT p.1, p.2) - u p

/-- Unapplied definitional equation for `levinStep2D₁`. -/
theorem levinStep2D₁_def (z : ℂ) (u : ℝ × ℝ → ℂ) :
    levinStep2D₁ z u = fun p ↦ z * u (levinT p.1, p.2) - u p := by rfl

/-- Pointwise evaluation of `levinStep2D₁`. -/
@[simp, grind =] theorem levinStep2D₁_apply (z : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    levinStep2D₁ z u p = z * u (levinT p.1, p.2) - u p := by rfl

/-- Second-coordinate linear step operator `(L₂ u)(s, t) = z u(s, T(t)) - u(s, t)`. -/
noncomputable def levinStep2D₂ (z : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  z * u (p.1, levinT p.2) - u p

/-- Unapplied definitional equation for `levinStep2D₂`. -/
theorem levinStep2D₂_def (z : ℂ) (u : ℝ × ℝ → ℂ) :
    levinStep2D₂ z u = fun p ↦ z * u (p.1, levinT p.2) - u p := by rfl

/-- Pointwise evaluation of `levinStep2D₂`. -/
@[simp, grind =] theorem levinStep2D₂_apply (z : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    levinStep2D₂ z u p = z * u (p.1, levinT p.2) - u p := by rfl

/-- Commutativity `L₁(L₂ u) = L₂(L₁ u)` of the 2D coordinate step operators. -/
theorem levinStep2D_comm (z : ℂ) (u : ℝ × ℝ → ℂ) :
    levinStep2D₁ z (levinStep2D₂ z u) = levinStep2D₂ z (levinStep2D₁ z u) := by
  ext ⟨s, t⟩; simp only [levinStep2D₁_apply, levinStep2D₂_apply]; ring

/-- Four-term expansion of the factorized 2D operator `(L₁ (L₂ u))(s, t)`. -/
theorem levinStep2D_comp_apply (z : ℂ) (u : ℝ × ℝ → ℂ) (s t : ℝ) :
    levinStep2D₁ z (levinStep2D₂ z u) (s, t) =
      z ^ 2 * u (levinT s, levinT t) - z * u (levinT s, t) - z * u (s, levinT t) + u (s, t) := by
  simp only [levinStep2D₁_apply, levinStep2D₂_apply]; ring

/-- Agreement of the factorized operator `L₁(L₂ u)` at `z = exp I` with `levin2DLHS` for
`q(x, y) = x + y` away from the faces `s = 1` and `t = 1`. -/
theorem levinStep2D_eq_levin2DLHS (u : ℝ × ℝ → ℂ) {s t : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) :
    levinStep2D₁ (exp I) (levinStep2D₂ (exp I) u) (s, t) =
      levin2DLHS (fun p ↦ p.1 + p.2) u s t := by
  simpa only [Complex.ofReal_one, mul_one, one_mul, levinStep2D₁_apply, levinStep2D₂_apply]
    using levin2DLHS_linearPhase 1 1 u hs ht

/-- Rectangular partial sums of `z^(n₁ + n₂) / (n₁ + n₂ + 1)^2` converge to `u(0, 0)` for any
solution `u` of `L₁(L₂ u) = example2DRhs` on `[0, 1)^2` vanishing continuously at `(1, 1)`,
`(1, 0)`, and `(0, 1)`. -/
theorem tendsto_rect_sum_example2D_of_functionalEq {z : ℂ} (hz : ‖z‖ ≤ 1) {u : ℝ × ℝ → ℂ}
    (hu_eq : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      levinStep2D₁ z (levinStep2D₂ z u) (s, t) = example2DRhs s t)
    (hc11 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (1, 1))
    (hc10 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (1, 0))
    (hc01 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (0, 1))
    (hu11 : u (1, 1) = 0) (hu10 : u (1, 0) = 0) (hu01 : u (0, 1) = 0) :
    Tendsto (fun p : ℕ × ℕ ↦ ∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2,
      z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2)) (atTop ×ˢ atTop) (𝓝 (u (0, 0))) := by
  let P : ℕ → ℕ → ℂ := fun m₁ m₂ ↦ z ^ (m₁ + m₂) * u (levinNode m₁, levinNode m₂)
  have hstep (n₁ n₂ : ℕ) : z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2) =
      (P (n₁ + 1) (n₂ + 1) - P n₁ (n₂ + 1)) - (P (n₁ + 1) n₂ - P n₁ n₂) := by
    have hn := hu_eq (levinNode n₁) (levinNode_mem_Ico n₁) (levinNode n₂) (levinNode_mem_Ico n₂)
    rw [levinStep2D_comp_apply, ← levinNode_succ, ← levinNode_succ, example2DRhs_levinNode] at hn
    have hm := congrArg (fun w ↦ z ^ (n₁ + n₂) * w) hn.symm
    dsimp only [P]; rw [mul_one_div] at hm; convert hm using 1
    simp only [pow_add, pow_one]; ring
  have htel (N M : ℕ) : ∑ n₁ ∈ range N, ∑ n₂ ∈ range M,
      z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2) = P N M - P N 0 - P 0 M + u (0, 0) := by
    have hin (n₁ : ℕ) : ∑ n₂ ∈ range M, z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2) =
        (P (n₁ + 1) M - P n₁ M) - (P (n₁ + 1) 0 - P n₁ 0) := by
      rw [sum_congr rfl fun n₂ _ ↦ hstep n₁ n₂,
        sum_range_sub (fun m₂ ↦ P (n₁ + 1) m₂ - P n₁ m₂) M]
    rw [sum_congr rfl fun n₁ _ ↦ hin n₁, sum_sub_distrib,
      sum_range_sub (fun m₁ ↦ P m₁ M) N, sum_range_sub (fun m₁ ↦ P m₁ 0) N]
    have hP00 : P 0 0 = u (0, 0) := by simp [P]
    rw [hP00]; ring
  have hIcc (n : ℕ) : levinNode n ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ico_subset_Icc_self (levinNode_mem_Ico n)
  have hcorner (a b : ℕ × ℕ → ℕ) {s₀ t₀ : ℝ}
      (hc : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (s₀, t₀)) (hu0 : u (s₀, t₀) = 0)
      (ha : Tendsto (fun p ↦ levinNode (a p)) (atTop ×ˢ atTop) (𝓝 s₀))
      (hb : Tendsto (fun p ↦ levinNode (b p)) (atTop ×ˢ atTop) (𝓝 t₀)) :
      Tendsto (fun p ↦ P (a p) (b p)) (atTop ×ˢ atTop) (𝓝 0) := by
    have hpt : Tendsto (fun p ↦ (levinNode (a p), levinNode (b p))) (atTop ×ˢ atTop)
        (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1] (s₀, t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha.prodMk_nhds hb)
        (Eventually.of_forall fun p ↦ ⟨hIcc (a p), hIcc (b p)⟩)
    have hu : Tendsto (fun p ↦ u (levinNode (a p), levinNode (b p)))
        (atTop ×ˢ atTop) (𝓝 0) := by
      have hlim := hc.tendsto.comp hpt; rwa [hu0] at hlim
    exact tendsto_pow_mul_zero_of_norm_le_one hz (fun p ↦ a p + b p) hu
  have h0 : Tendsto (fun _ : ℕ × ℕ ↦ levinNode 0) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [levinNode_zero] using tendsto_const_nhds (x := (0 : ℝ))
  have hlim11 := hcorner (·.1) (·.2) hc11 hu11
    (tendsto_levinNode.comp tendsto_fst) (tendsto_levinNode.comp tendsto_snd)
  have hlim10 := hcorner (·.1) (fun _ ↦ 0) hc10 hu10 (tendsto_levinNode.comp tendsto_fst) h0
  have hlim01 := hcorner (fun _ ↦ 0) (·.2) hc01 hu01 h0 (tendsto_levinNode.comp tendsto_snd)
  have hcomb := ((hlim11.sub hlim10).sub hlim01).add (tendsto_const_nhds (x := u (0, 0)))
  simp only [sub_zero, zero_add] at hcomb
  exact hcomb.congr fun p ↦ (htel p.1 p.2).symm

/-! ## Exact Closed-Form Sum of the 2D Conditionally Convergent Series -/

private theorem norm_rect_sub_simplex_2D_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {N M K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (hKM : K ≤ M) :
    ‖(∑ n₁ ∈ range N, ∑ n₂ ∈ range M, z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2)) -
        ∑ k ∈ range K, z ^ k / (k + 1 : ℂ)‖ ≤ (2 * (2 / ‖z - 1‖)) / (K : ℝ) := by
  let C : ℝ := 2 / ‖z - 1‖
  have hC : 0 ≤ C := div_nonneg zero_le_two (norm_nonneg _)
  let term : ℕ → ℕ → ℂ := fun n₁ n₂ ↦ z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2)
  have hsplitN : ∑ n₁ ∈ range N, ∑ n₂ ∈ range M, term n₁ n₂ =
      (∑ n₁ ∈ range K, ∑ n₂ ∈ range M, term n₁ n₂) +
        ∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, term n₁ n₂ :=
    (Finset.sum_range_add_sum_Ico _ hKN).symm
  have hsplitM : ∑ n₁ ∈ range K, ∑ n₂ ∈ range M, term n₁ n₂ =
      (∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), term n₁ n₂) +
        ∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, term n₁ n₂ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n₁ _ ↦
      (Finset.sum_range_add_sum_Ico _ ((Nat.sub_le K n₁).trans hKM)).symm
  have hsimp : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), term n₁ n₂ =
      ∑ k ∈ range K, z ^ k / (k + 1 : ℂ) := by
    have hcongr : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), term n₁ n₂ =
        ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), z ^ (n₁ + n₂) / (((n₁ + n₂ : ℕ) + 1 : ℂ) ^ 2) :=
      sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun n₂ _ ↦ by dsimp only [term]; push_cast; rfl
    rw [hcongr, simplex2D_sum (fun k : ℕ ↦ z ^ k / ((k + 1 : ℂ) ^ 2)) K]
    refine sum_congr rfl fun k _ ↦ ?_
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [nsmul_eq_mul]; push_cast; field_simp [hk]
  have hR1 : ‖∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, term n₁ n₂‖ ≤ C / (K : ℝ) := by
    calc ‖∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, term n₁ n₂‖
        ≤ ∑ n₁ ∈ range K, C * ((K + 1 : ℝ) ^ 2)⁻¹ :=
          (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ ↦ by
            have := mem_range.mp hn₁
            have hb := norm_sum_Ico_pow_div_pow_le hz hz1 2 n₁ (K - n₁) M
            rwa [show (n₁ : ℝ) + ((K - n₁ : ℕ) : ℝ) + 1 = (K : ℝ) + 1 by
              exact_mod_cast (by omega : n₁ + (K - n₁) + 1 = K + 1)] at hb)
      _ = (K : ℝ) * (C * ((K + 1 : ℝ) ^ 2)⁻¹) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ C / (K : ℝ) := by
          have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
          have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          rw [div_eq_mul_inv]
          have hinv : (K : ℝ) * ((K + 1 : ℝ) ^ 2)⁻¹ ≤ (K : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hK1pos 2) hKpos]; nlinarith
          nlinarith
  have hR2 : ‖∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, term n₁ n₂‖ ≤ C / (K : ℝ) := by
    calc ‖∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, term n₁ n₂‖
        ≤ ∑ n₁ ∈ Finset.Ico K N, C * ((1 : ℝ) / (n₁ : ℝ) - 1 / (n₁ + 1 : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ ↦ by
            have hKn₁ : 1 ≤ n₁ := hK1.trans (Finset.mem_Ico.mp hn₁).1
            rw [Finset.range_eq_Ico]
            have hb := norm_sum_Ico_pow_div_pow_le hz hz1 2 n₁ 0 M
            simp only [Nat.cast_zero, add_zero, ← one_div] at hb
            exact hb.trans (mul_le_mul_of_nonneg_left (inv_succ_sq_le_sub hKn₁) hC))
      _ = C * ∑ n₁ ∈ Finset.Ico K N, ((1 : ℝ) / (n₁ : ℝ) - 1 / (n₁ + 1 : ℝ)) := by rw [← mul_sum]
      _ ≤ C * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (sum_Ico_inv_sub_le hK1) hC
      _ = C / (K : ℝ) := by ring
  let S1D := ∑ k ∈ range K, z ^ k / (k + 1 : ℂ)
  let E1 := ∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, term n₁ n₂
  let E2 := ∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, term n₁ n₂
  rw [hsplitN, hsplitM, hsimp]
  change ‖(S1D + E1 + E2) - S1D‖ ≤ (2 * C) / (K : ℝ)
  rw [show (S1D + E1 + E2) - S1D = E1 + E2 by ring]
  linarith [norm_add_le E1 E2, show C / (K : ℝ) + C / (K : ℝ) = (2 * C) / (K : ℝ) by ring]

/-- Closed-form rectangular partial-sum limit of `∑_{n₁, n₂} z^(n₁ + n₂) / (n₁ + n₂ + 1)^2`
on the closed unit disk away from `0` and `1`: the limit is `-log(1 - z) / z`. -/
theorem tendsto_rect_sum_pow_div_sq {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Tendsto (fun p : ℕ × ℕ ↦ ∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2,
      z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2))
      (atTop ×ˢ atTop) (𝓝 (-Complex.log (1 - z) / z)) := by
  rw [Filter.prod_atTop_atTop_eq]
  have hmin : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(b, b), fun p hp ↦ le_min hp.1 hp.2⟩
  have h1d : Tendsto (fun p : ℕ × ℕ ↦ ∑ k ∈ range (min p.1 p.2), z ^ k / (k + 1 : ℂ))
      atTop (𝓝 (-Complex.log (1 - z) / z)) :=
    (tendsto_sum_pow_div_succ hz hz0 hz1).comp hmin
  have hdiff : Tendsto (fun p : ℕ × ℕ ↦
      (∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2, z ^ (n₁ + n₂) / ((n₁ + n₂ + 1 : ℂ) ^ 2)) -
        ∑ k ∈ range (min p.1 p.2), z ^ k / (k + 1 : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun p : ℕ × ℕ ↦ (2 * (2 / ‖z - 1‖)) / ((min p.1 p.2 : ℕ) : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1, 1)] with p hp
      exact norm_rect_sub_simplex_2D_le hz hz1 (le_min hp.1 hp.2) (min_le_left _ _)
        (min_le_right _ _)
    · have hinv : Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero, comp_def] using
        (tendsto_const_nhds (x := 2 * (2 / ‖z - 1‖))).mul (hinv.comp hmin)
  have htot := h1d.add hdiff
  rw [add_zero] at htot
  exact htot.congr fun _ ↦ add_sub_cancel _ _

/-- Exact closed-form evaluation of the conditionally convergent 2D series in rectangular partial
sums: `∑_{n₁, n₂} e^{i(n₁ + n₂)} / (n₁ + n₂ + 1)^2 = -log(1 - e^i) / e^i`. -/
theorem tendsto_rect_sum_example2D :
    Tendsto (fun p : ℕ × ℕ ↦ ∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2,
      exp (I * ((n₁ + n₂ : ℕ) : ℂ)) / ((n₁ + n₂ + 1 : ℂ) ^ 2))
      (atTop ×ˢ atTop) (𝓝 (-Complex.log (1 - exp I) / exp I)) := by
  refine (tendsto_rect_sum_pow_div_sq norm_exp_I.le (Complex.exp_ne_zero I) exp_I_ne_one).congr
    fun p ↦ sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun n₂ _ ↦ ?_
  rw [← Complex.exp_nat_mul, mul_comm]

/-- Any boundary-vanishing continuous solution `u` of `L₁(L₂ u) = example2DRhs` at `z = exp I`
evaluates at the origin to `u(0, 0) = -log(1 - e^i) / e^i`. -/
theorem u_zero_eq_example2D_exact {u : ℝ × ℝ → ℂ}
    (hu_eq : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      levinStep2D₁ (exp I) (levinStep2D₂ (exp I) u) (s, t) = example2DRhs s t)
    (hc11 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (1, 1))
    (hc10 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (1, 0))
    (hc01 : ContinuousWithinAt u (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (0, 1))
    (hu11 : u (1, 1) = 0) (hu10 : u (1, 0) = 0) (hu01 : u (0, 1) = 0) :
    u (0, 0) = -Complex.log (1 - exp I) / exp I :=
  tendsto_nhds_unique
    (tendsto_rect_sum_example2D_of_functionalEq norm_exp_I.le hu_eq hc11 hc10 hc01 hu11 hu10 hu01)
    (tendsto_rect_sum_pow_div_sq norm_exp_I.le (Complex.exp_ne_zero I) exp_I_ne_one)

/-! ## Three-Dimensional Example Algebraic Reductions -/

/-- Algebraic reduction
`B(s) + B(t) + B(r) + 1 = (1 - s t - s r - t r + 2 s t r) / ((1 - s)(1 - t)(1 - r))` away from
`1`. -/
theorem levinB_add_three_add_one {s t r : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) (hr : r ≠ 1) :
    levinB s + levinB t + levinB r + 1 =
      (1 - s * t - s * r - t * r + 2 * s * t * r) / ((1 - s) * (1 - t) * (1 - r)) := by
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hr' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [levinB_apply, levinB_apply, levinB_apply]; field_simp; ring

/-- Strict positivity of `1 - s t - s r - t r + 2 s t r` on `[0, 1)^3`. -/
theorem example3DDenom_pos {s t r : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 < 1 - s * t - s * r - t * r + 2 * s * t * r := by
  have h : 1 - s * t - s * r - t * r + 2 * s * t * r =
      (1 - t) * (1 - r) + r * (1 - s) * (1 - t) + t * (1 - s) * (1 - r) := by ring
  have hs0 : 0 ≤ s := hs.1; have ht0 : 0 ≤ t := ht.1; have hr0 : 0 ≤ r := hr.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  rw [h]; positivity

/-- Strict positivity of `B(s) + B(t) + B(r) + 1` on `[0, 1)^3`. -/
theorem levinB_add_three_add_one_pos {s t r : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < levinB s + levinB t + levinB r + 1 := by
  rw [levinB_add_three_add_one hs.2.ne ht.2.ne hr.2.ne]
  exact div_pos (example3DDenom_pos hs ht hr)
    (mul_pos (mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)) (sub_pos.mpr hr.2))

/-- Transformed right-hand side `g(s, t, r)` of the 3D example, extended by zero on the three
faces `s = 1`, `t = 1`, and `r = 1`. -/
noncomputable def example3DRhs (s t r : ℝ) : ℂ :=
  if s = 1 ∨ t = 1 ∨ r = 1 then 0
  else (((1 - (s : ℂ)) * (1 - (t : ℂ)) * (1 - (r : ℂ))) /
    (1 - (s : ℂ) * (t : ℂ) - (s : ℂ) * (r : ℂ) - (t : ℂ) * (r : ℂ) +
      2 * (s : ℂ) * (t : ℂ) * (r : ℂ))) ^ 3

/-- Unapplied definitional equation for `example3DRhs`. -/
theorem example3DRhs_def : example3DRhs = fun (s t r : ℝ) ↦
    if s = 1 ∨ t = 1 ∨ r = 1 then 0
    else (((1 - (s : ℂ)) * (1 - (t : ℂ)) * (1 - (r : ℂ))) /
      (1 - (s : ℂ) * (t : ℂ) - (s : ℂ) * (r : ℂ) - (t : ℂ) * (r : ℂ) +
        2 * (s : ℂ) * (t : ℂ) * (r : ℂ))) ^ 3 := by rfl

/-- Pointwise evaluation of `example3DRhs`. -/
@[simp, grind =] theorem example3DRhs_apply (s t r : ℝ) :
    example3DRhs s t r = if s = 1 ∨ t = 1 ∨ r = 1 then 0
      else (((1 - (s : ℂ)) * (1 - (t : ℂ)) * (1 - (r : ℂ))) /
        (1 - (s : ℂ) * (t : ℂ) - (s : ℂ) * (r : ℂ) - (t : ℂ) * (r : ℂ) +
          2 * (s : ℂ) * (t : ℂ) * (r : ℂ))) ^ 3 := by rfl

/-- Vanishing of `example3DRhs` on the face `s = 1`. -/
theorem example3DRhs_one_first (t r : ℝ) : example3DRhs 1 t r = 0 := by simp

/-- Vanishing of `example3DRhs` on the face `t = 1`. -/
theorem example3DRhs_one_second (s r : ℝ) : example3DRhs s 1 r = 0 := by simp

/-- Vanishing of `example3DRhs` on the face `r = 1`. -/
theorem example3DRhs_one_third (s t : ℝ) : example3DRhs s t 1 = 0 := by simp

/-- Evaluation of `example3DRhs` away from the faces `s = 1`, `t = 1`, and `r = 1`. -/
theorem example3DRhs_of_ne_one {s t r : ℝ} (hs : s ≠ 1) (ht : t ≠ 1) (hr : r ≠ 1) :
    example3DRhs s t r =
      ((((1 - s) * (1 - t) * (1 - r)) /
        (1 - s * t - s * r - t * r + 2 * s * t * r) : ℝ) : ℂ) ^ 3 := by
  rw [example3DRhs_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (by tauto)]
  push_cast; rfl

/-- Agreement of `example3DRhs s t r` with `(B(s) + B(t) + B(r) + 1)⁻¹ ^ 3` on `[0, 1)^3`. -/
theorem example3DRhs_eq_inv_cube {s t r : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    example3DRhs s t r = ((levinB s + levinB t + levinB r + 1 : ℝ) : ℂ)⁻¹ ^ 3 := by
  rw [example3DRhs_of_ne_one hs.2.ne ht.2.ne hr.2.ne,
    levinB_add_three_add_one hs.2.ne ht.2.ne hr.2.ne]
  push_cast; rw [inv_div]

/-- Evaluation of `example3DRhs` at collocation lattice nodes `(t_{n₁}, t_{n₂}, t_{n₃})`. -/
theorem example3DRhs_levinNode (n₁ n₂ n₃ : ℕ) :
    example3DRhs (levinNode n₁) (levinNode n₂) (levinNode n₃) =
      1 / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3) := by
  rw [example3DRhs_eq_inv_cube (levinNode_mem_Ico n₁) (levinNode_mem_Ico n₂)
      (levinNode_mem_Ico n₃), levinB_levinNode, levinB_levinNode, levinB_levinNode]
  push_cast; rw [one_div, inv_pow]

/-- Continuity of `example3DRhs` on the closed unit cube `[0, 1]^3`. -/
theorem continuousOn_example3DRhs :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ example3DRhs p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let gR : ℝ × ℝ × ℝ → ℝ := fun p ↦
    if p.1 = 1 ∨ p.2.1 = 1 ∨ p.2.2 = 1 then 0
    else ((1 - p.1) * (1 - p.2.1) * (1 - p.2.2) /
      (1 - p.1 * p.2.1 - p.1 * p.2.2 - p.2.1 * p.2.2 + 2 * p.1 * p.2.1 * p.2.2)) ^ 3
  have hcast : (fun p : ℝ × ℝ × ℝ ↦ example3DRhs p.1 p.2.1 p.2.2) = fun p ↦ (gR p : ℂ) :=
    funext fun p ↦ by
      dsimp only [gR]; rw [example3DRhs_apply]; split_ifs <;> [simp; (push_cast; rfl)]
  rw [hcast]
  refine Complex.continuous_ofReal.comp_continuousOn fun p₀ hp₀ ↦ ?_
  by_cases hface : p₀.1 = 1 ∨ p₀.2.1 = 1 ∨ p₀.2.2 = 1
  · rw [ContinuousWithinAt, show gR p₀ = 0 by dsimp only [gR]; split_ifs; rfl]
    have hbound : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        0 ≤ gR p ∧ gR p ≤ (1 - p.1) ^ 3 ∧ gR p ≤ (1 - p.2.1) ^ 3 ∧ gR p ≤ (1 - p.2.2) ^ 3 := by
      intro p ⟨hsIcc, htIcc, hrIcc⟩; dsimp only [gR]; split_ifs with hp
      · exact ⟨le_rfl, pow_nonneg (sub_nonneg.mpr hsIcc.2) 3,
          pow_nonneg (sub_nonneg.mpr htIcc.2) 3, pow_nonneg (sub_nonneg.mpr hrIcc.2) 3⟩
      · push Not at hp
        have hs : p.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨hsIcc.1, lt_of_le_of_ne hsIcc.2 hp.1⟩
        have ht : p.2.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨htIcc.1, lt_of_le_of_ne htIcc.2 hp.2.1⟩
        have hr : p.2.2 ∈ Set.Ico (0 : ℝ) 1 := ⟨hrIcc.1, lt_of_le_of_ne hrIcc.2 hp.2.2⟩
        let D : ℝ := 1 - p.1 * p.2.1 - p.1 * p.2.2 - p.2.1 * p.2.2 + 2 * p.1 * p.2.1 * p.2.2
        have hD : 0 < D := example3DDenom_pos hs ht hr
        have hs0 := hs.1; have ht0 := ht.1; have hr0 := hr.1
        have hs1 : 0 ≤ 1 - p.1 := sub_nonneg.mpr hsIcc.2
        have ht1 : 0 ≤ 1 - p.2.1 := sub_nonneg.mpr htIcc.2
        have hr1 : 0 ≤ 1 - p.2.2 := sub_nonneg.mpr hrIcc.2
        have hD1 : (1 - p.2.1) * (1 - p.2.2) ≤ D := by
          have hnn : 0 ≤ p.2.2 * (1 - p.1) * (1 - p.2.1) + p.2.1 * (1 - p.1) * (1 - p.2.2) := by
            positivity
          linarith [show D - (1 - p.2.1) * (1 - p.2.2) =
            p.2.2 * (1 - p.1) * (1 - p.2.1) + p.2.1 * (1 - p.1) * (1 - p.2.2) by dsimp [D]; ring]
        have hD2 : (1 - p.1) * (1 - p.2.2) ≤ D := by
          have hnn : 0 ≤ p.2.2 * (1 - p.1) * (1 - p.2.1) + p.1 * (1 - p.2.1) * (1 - p.2.2) := by
            positivity
          linarith [show D - (1 - p.1) * (1 - p.2.2) =
            p.2.2 * (1 - p.1) * (1 - p.2.1) + p.1 * (1 - p.2.1) * (1 - p.2.2) by dsimp [D]; ring]
        have hD3 : (1 - p.1) * (1 - p.2.1) ≤ D := by
          have hnn : 0 ≤ p.2.1 * (1 - p.1) * (1 - p.2.2) + p.1 * (1 - p.2.1) * (1 - p.2.2) := by
            positivity
          linarith [show D - (1 - p.1) * (1 - p.2.1) =
            p.2.1 * (1 - p.1) * (1 - p.2.2) + p.1 * (1 - p.2.1) * (1 - p.2.2) by dsimp [D]; ring]
        have hq_nn : 0 ≤ (1 - p.1) * (1 - p.2.1) * (1 - p.2.2) / D :=
          div_nonneg (mul_nonneg (mul_nonneg hs1 ht1) hr1) hD.le
        have hle1 : (1 - p.1) * (1 - p.2.1) * (1 - p.2.2) / D ≤ 1 - p.1 :=
          (div_le_iff₀ hD).mpr (by
            simpa only [mul_assoc, mul_comm (1 - p.1)] using mul_le_mul_of_nonneg_right hD1 hs1)
        have hle2 : (1 - p.1) * (1 - p.2.1) * (1 - p.2.2) / D ≤ 1 - p.2.1 :=
          (div_le_iff₀ hD).mpr (by
            have h := mul_le_mul_of_nonneg_right hD2 ht1
            linarith [show (1 - p.1) * (1 - p.2.2) * (1 - p.2.1) =
              (1 - p.1) * (1 - p.2.1) * (1 - p.2.2) by ring])
        have hle3 : (1 - p.1) * (1 - p.2.1) * (1 - p.2.2) / D ≤ 1 - p.2.2 :=
          (div_le_iff₀ hD).mpr (by
            simpa only [mul_comm D] using mul_le_mul_of_nonneg_right hD3 hr1)
        exact ⟨pow_nonneg hq_nn 3, pow_le_pow_left₀ hq_nn hle1 3,
          pow_le_pow_left₀ hq_nn hle2 3, pow_le_pow_left₀ hq_nn hle3 3⟩
    have hsq {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hf0 : f p₀ = 1)
        (hle : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          gR p ≤ (1 - f p) ^ 3) :
        Tendsto gR (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1] p₀) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun p ↦ (1 - f p) ^ 3) ?_
        (eventually_mem_nhdsWithin.mono fun p hp ↦ (hbound p hp).1)
        (eventually_mem_nhdsWithin.mono hle)
      have hc : ContinuousAt (fun p ↦ (1 - f p) ^ 3) p₀ := by fun_prop
      have hlim := hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))
      rwa [hf0, sub_self, zero_pow (by norm_num)] at hlim
    rcases hface with hp1 | hp2 | hp3
    · exact hsq continuous_fst hp1 fun p hp ↦ (hbound p hp).2.1
    · exact hsq (continuous_fst.comp continuous_snd) hp2 fun p hp ↦ (hbound p hp).2.2.1
    · exact hsq (continuous_snd.comp continuous_snd) hp3 fun p hp ↦ (hbound p hp).2.2.2
  · push Not at hface
    have hs0 : p₀.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.1.1, lt_of_le_of_ne hp₀.1.2 hface.1⟩
    have ht0 : p₀.2.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.2.1.1, lt_of_le_of_ne hp₀.2.1.2 hface.2.1⟩
    have hr0 : p₀.2.2 ∈ Set.Ico (0 : ℝ) 1 := ⟨hp₀.2.2.1, lt_of_le_of_ne hp₀.2.2.2 hface.2.2⟩
    have hq_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦
        (1 - p.1) * (1 - p.2.1) * (1 - p.2.2) /
          (1 - p.1 * p.2.1 - p.1 * p.2.2 - p.2.1 * p.2.2 + 2 * p.1 * p.2.1 * p.2.2)) p₀ :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (example3DDenom_pos hs0 ht0 hr0).ne'
    have hrat_cont := ContinuousAt.pow hq_cont 3
    have hopen : IsOpen {p : ℝ × ℝ × ℝ | p.1 ≠ 1 ∧ p.2.1 ≠ 1 ∧ p.2.2 ≠ 1} :=
      (isOpen_ne.preimage continuous_fst).inter
        ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_ne.preimage (continuous_snd.comp continuous_snd)))
    refine hrat_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hface)] with p hp
      dsimp only [gR]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by tauto)
    · dsimp only [gR]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by tauto)

/-- The 3D series `∑_{n₁, n₂, n₃} e^{i(n₁ + n₂ + n₃)} / (n₁ + n₂ + n₃ + 1)^3` is not absolutely
convergent. -/
theorem not_summable_norm_example3D :
    ¬ Summable (fun p : ℕ × ℕ × ℕ ↦
      ‖exp (I * ((p.1 + p.2.1 + p.2.2 : ℕ) : ℂ)) / ((p.1 + p.2.1 + p.2.2 + 1 : ℂ) ^ 3)‖) := by
  intro hs
  have hharm : Summable fun k : ℕ ↦ (1 : ℝ) / (2 * (k + 1 : ℝ)) := by
    refine summable_of_sum_range_le (fun _ ↦ by positivity) (c := ∑' p : ℕ × ℕ × ℕ,
      ‖exp (I * ((p.1 + p.2.1 + p.2.2 : ℕ) : ℂ)) / ((p.1 + p.2.1 + p.2.2 + 1 : ℂ) ^ 3)‖)
      fun K ↦ ?_
    have h1 : ∑ k ∈ range K, (1 : ℝ) / (2 * (k + 1 : ℝ)) ≤
        ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂),
          (1 : ℝ) / (((n₁ + n₂ + n₃ : ℕ) + 1 : ℝ) ^ 3) := by
      rw [simplex3D_sum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 3)) K]
      refine sum_le_sum fun k _ ↦ ?_
      rw [nsmul_eq_mul]
      have h2div : 2 ∣ (k + 1) * (k + 2) :=
        even_iff_two_dvd.mp (by simpa [Nat.add_assoc] using Nat.even_mul_succ_self (k + 1))
      have hcast : (((k + 1) * (k + 2) / 2 : ℕ) : ℝ) = ((k + 1 : ℝ) * (k + 2 : ℝ)) / 2 := by
        have hmR : (((k + 1) * (k + 2) / 2 : ℕ) : ℝ) * 2 = (k + 1 : ℝ) * (k + 2 : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel h2div
        linarith
      rw [hcast]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcalc : ((k + 1 : ℝ) * (k + 2 : ℝ)) / 2 * (1 / ((k + 1 : ℝ) ^ 3)) -
          1 / (2 * (k + 1 : ℝ)) = 1 / (2 * ((k + 1 : ℝ) ^ 2)) := by
        field_simp [hk1.ne']; ring
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((k + 1 : ℝ) ^ 2)) by positivity]
    have h2 : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂),
          (1 : ℝ) / (((n₁ + n₂ + n₃ : ℕ) + 1 : ℝ) ^ 3) ≤
        ∑ p ∈ range K ×ˢ (range K ×ˢ range K),
          ‖exp (I * ((p.1 + p.2.1 + p.2.2 : ℕ) : ℂ)) / ((p.1 + p.2.1 + p.2.2 + 1 : ℂ) ^ 3)‖ := by
      simp_rw [sum_product]
      refine sum_le_sum fun n₁ _ ↦
        (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le K n₁))
          fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by positivity).trans (sum_le_sum fun n₂ _ ↦
            (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
              fun _ _ _ ↦ by positivity).trans (le_of_eq (sum_congr rfl fun n₃ _ ↦ ?_)))
      rw [norm_div,
        show ((n₁ + n₂ + n₃ : ℕ) : ℂ) = (((n₁ + n₂ + n₃ : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_I_mul_ofReal, norm_pow,
        show (n₁ + n₂ + n₃ + 1 : ℂ) = (((n₁ + n₂ + n₃ + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
      push_cast; rfl
    exact (h1.trans h2).trans (hs.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
  have hharm1 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
    (hharm.mul_left 2).congr fun k ↦ by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm1)

/-- The 3D series is not unconditionally summable over `ℕ × ℕ × ℕ`. -/
theorem not_summable_example3D :
    ¬ Summable (fun p : ℕ × ℕ × ℕ ↦
      exp (I * ((p.1 + p.2.1 + p.2.2 : ℕ) : ℂ)) / ((p.1 + p.2.1 + p.2.2 + 1 : ℂ) ^ 3)) :=
  fun hs ↦ not_summable_norm_example3D hs.norm

/-- First-coordinate 3D linear step operator `(L₁ u)(s, t, r) = z u(T(s), t, r) - u(s, t, r)`. -/
noncomputable def levinStep3D₁ (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  z * u (levinT p.1, p.2.1, p.2.2) - u p

/-- Unapplied definitional equation for `levinStep3D₁`. -/
theorem levinStep3D₁_def (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) :
    levinStep3D₁ z u = fun p ↦ z * u (levinT p.1, p.2.1, p.2.2) - u p := by rfl

/-- Pointwise evaluation of `levinStep3D₁`. -/
@[simp, grind =] theorem levinStep3D₁_apply (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) :
    levinStep3D₁ z u p = z * u (levinT p.1, p.2.1, p.2.2) - u p := by rfl

/-- Second-coordinate 3D linear step operator `(L₂ u)(s, t, r) = z u(s, T(t), r) - u(s, t, r)`. -/
noncomputable def levinStep3D₂ (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  z * u (p.1, levinT p.2.1, p.2.2) - u p

/-- Unapplied definitional equation for `levinStep3D₂`. -/
theorem levinStep3D₂_def (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) :
    levinStep3D₂ z u = fun p ↦ z * u (p.1, levinT p.2.1, p.2.2) - u p := by rfl

/-- Pointwise evaluation of `levinStep3D₂`. -/
@[simp, grind =] theorem levinStep3D₂_apply (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) :
    levinStep3D₂ z u p = z * u (p.1, levinT p.2.1, p.2.2) - u p := by rfl

/-- Third-coordinate 3D linear step operator `(L₃ u)(s, t, r) = z u(s, t, T(r)) - u(s, t, r)`. -/
noncomputable def levinStep3D₃ (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  z * u (p.1, p.2.1, levinT p.2.2) - u p

/-- Unapplied definitional equation for `levinStep3D₃`. -/
theorem levinStep3D₃_def (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) :
    levinStep3D₃ z u = fun p ↦ z * u (p.1, p.2.1, levinT p.2.2) - u p := by rfl

/-- Pointwise evaluation of `levinStep3D₃`. -/
@[simp, grind =] theorem levinStep3D₃_apply (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) :
    levinStep3D₃ z u p = z * u (p.1, p.2.1, levinT p.2.2) - u p := by rfl

/-- Eight-term hypercube expansion of the factorized 3D operator `(L₁ (L₂ (L₃ u)))(s, t, r)`. -/
theorem levinStep3D_comp_apply (z : ℂ) (u : ℝ × ℝ × ℝ → ℂ) (s t r : ℝ) :
    levinStep3D₁ z (levinStep3D₂ z (levinStep3D₃ z u)) (s, t, r) =
      z ^ 3 * u (levinT s, levinT t, levinT r) -
        z ^ 2 * (u (levinT s, levinT t, r) + u (levinT s, t, levinT r) +
          u (s, levinT t, levinT r)) +
        z * (u (levinT s, t, r) + u (s, levinT t, r) + u (s, t, levinT r)) -
        u (s, t, r) := by
  simp only [levinStep3D₁_apply, levinStep3D₂_apply, levinStep3D₃_apply]; ring

/-- Agreement of the factorized 3D operator `L₁(L₂(L₃ u))` at `z = exp I` with `levinMultiLHS 3`
for `q(x) = x₀ + x₁ + x₂` away from the faces `s = 1`, `t = 1`, and `r = 1`. -/
theorem levinStep3D_eq_levinMultiLHS (u : ℝ × ℝ × ℝ → ℂ) {s t r : ℝ}
    (hs : s ≠ 1) (ht : t ≠ 1) (hr : r ≠ 1) :
    levinStep3D₁ (exp I) (levinStep3D₂ (exp I) (levinStep3D₃ (exp I) u)) (s, t, r) =
      levinMultiLHS 3 (fun x ↦ x 0 + x 1 + x 2) (fun v ↦ u (v 0, v 1, v 2)) ![s, t, r] := by
  have hv : ∀ j : Fin 3, (![s, t, r] : Fin 3 → ℝ) j ≠ 1 := by
    intro j; fin_cases j <;> assumption
  have hphase : (fun x : Fin 3 → ℝ ↦ x 0 + x 1 + x 2) = fun x ↦ ∑ j : Fin 3, (1 : ℝ) * x j :=
    funext fun x ↦ by simp [Fin.sum_univ_three]
  rw [hphase, levinMultiLHS_linearPhase 3 (fun _ ↦ 1) (fun v ↦ u (v 0, v 1, v 2)) hv]
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  rw [hfr]
  simp only [List.foldr_cons, List.foldr_nil, levinLinearStep_apply, Complex.ofReal_one, mul_one,
    levinStep3D₁_apply, levinStep3D₂_apply, levinStep3D₃_apply]
  rfl

/-- Rectangular partial sums of `z^(n₁ + n₂ + n₃) / (n₁ + n₂ + n₃ + 1)^3` converge to
`-u(0, 0, 0)` for any continuous solution `u` of `L₁(L₂(L₃ u)) = example3DRhs` on `[0, 1]^3`
vanishing on the three faces `s = 1`, `t = 1`, and `r = 1`. -/
theorem tendsto_rect_sum_example3D_of_functionalEq {z : ℂ} (hz : ‖z‖ ≤ 1) {u : ℝ × ℝ × ℝ → ℂ}
    (hu_eq : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      levinStep3D₁ z (levinStep3D₂ z (levinStep3D₃ z u)) (s, t, r) = example3DRhs s t r)
    (hu_cont : ContinuousOn u (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hu_face : ∀ s t r : ℝ, (s = 1 ∨ t = 1 ∨ r = 1) → u (s, t, r) = 0) :
    Tendsto (fun p : ℕ × ℕ × ℕ ↦ ∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2.1, ∑ n₃ ∈ range p.2.2,
      z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3))
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 (-u (0, 0, 0))) := by
  let P : ℕ → ℕ → ℕ → ℂ :=
    fun m₁ m₂ m₃ ↦ z ^ (m₁ + m₂ + m₃) * u (levinNode m₁, levinNode m₂, levinNode m₃)
  let D2 : ℕ → ℕ → ℕ → ℂ := fun m₁ m₂ m₃ ↦
    (P (m₁ + 1) (m₂ + 1) m₃ - P m₁ (m₂ + 1) m₃) - (P (m₁ + 1) m₂ m₃ - P m₁ m₂ m₃)
  have hstep (n₁ n₂ n₃ : ℕ) : z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3) =
      D2 n₁ n₂ (n₃ + 1) - D2 n₁ n₂ n₃ := by
    have hn := hu_eq (levinNode n₁) (levinNode_mem_Ico n₁) (levinNode n₂) (levinNode_mem_Ico n₂)
      (levinNode n₃) (levinNode_mem_Ico n₃)
    rw [levinStep3D_comp_apply, ← levinNode_succ, ← levinNode_succ, ← levinNode_succ,
      example3DRhs_levinNode] at hn
    have hm := congrArg (fun w ↦ z ^ (n₁ + n₂ + n₃) * w) hn.symm
    dsimp only [D2, P]; rw [mul_one_div] at hm; convert hm using 1
    simp only [pow_add, pow_one]; ring
  have htel2 (N M c : ℕ) : ∑ n₁ ∈ range N, ∑ n₂ ∈ range M, D2 n₁ n₂ c =
      P N M c - P N 0 c - P 0 M c + P 0 0 c := by
    have hin (n₁ : ℕ) : ∑ n₂ ∈ range M, D2 n₁ n₂ c =
        (P (n₁ + 1) M c - P n₁ M c) - (P (n₁ + 1) 0 c - P n₁ 0 c) :=
      sum_range_sub (fun m₂ ↦ P (n₁ + 1) m₂ c - P n₁ m₂ c) M
    rw [sum_congr rfl fun n₁ _ ↦ hin n₁, sum_sub_distrib,
      sum_range_sub (fun m₁ ↦ P m₁ M c) N, sum_range_sub (fun m₁ ↦ P m₁ 0 c) N]
    ring
  have htel (N M R : ℕ) : ∑ n₁ ∈ range N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range R,
      z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3) =
      (P N M R - P N 0 R - P 0 M R + P 0 0 R) -
        (P N M 0 - P N 0 0 - P 0 M 0) - u (0, 0, 0) := by
    have hin3 (n₁ n₂ : ℕ) : ∑ n₃ ∈ range R,
        z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3) = D2 n₁ n₂ R - D2 n₁ n₂ 0 := by
      rw [sum_congr rfl fun n₃ _ ↦ hstep n₁ n₂ n₃, sum_range_sub (fun m₃ ↦ D2 n₁ n₂ m₃) R]
    have hinner (n₁ : ℕ) : ∑ n₂ ∈ range M, ∑ n₃ ∈ range R,
        z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3) =
        (∑ n₂ ∈ range M, D2 n₁ n₂ R) - ∑ n₂ ∈ range M, D2 n₁ n₂ 0 := by
      rw [sum_congr rfl fun n₂ _ ↦ hin3 n₁ n₂, sum_sub_distrib]
    rw [sum_congr rfl fun n₁ _ ↦ hinner n₁, sum_sub_distrib, htel2 N M R, htel2 N M 0]
    have hP000 : P 0 0 0 = u (0, 0, 0) := by simp [P]
    rw [hP000]; ring
  rw [prod_atTop_three_eq]
  have hIcc (n : ℕ) : levinNode n ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ico_subset_Icc_self (levinNode_mem_Ico n)
  have hcorner (a b c : ℕ × ℕ × ℕ → ℕ) {s₀ t₀ r₀ : ℝ}
      (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
      (hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1) (hface₀ : s₀ = 1 ∨ t₀ = 1 ∨ r₀ = 1)
      (ha : Tendsto (fun p ↦ levinNode (a p)) atTop (𝓝 s₀))
      (hb : Tendsto (fun p ↦ levinNode (b p)) atTop (𝓝 t₀))
      (hc : Tendsto (fun p ↦ levinNode (c p)) atTop (𝓝 r₀)) :
      Tendsto (fun p ↦ P (a p) (b p) (c p)) atTop (𝓝 0) := by
    have hpt : Tendsto (fun p ↦ (levinNode (a p), levinNode (b p), levinNode (c p))) atTop
        (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1] (s₀, t₀, r₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ha.prodMk_nhds (hb.prodMk_nhds hc))
        (Eventually.of_forall fun p ↦ ⟨hIcc (a p), hIcc (b p), hIcc (c p)⟩)
    have hu : Tendsto (fun p ↦ u (levinNode (a p), levinNode (b p), levinNode (c p)))
        atTop (𝓝 0) := by
      have hc0 := (hu_cont (s₀, t₀, r₀) ⟨hs₀, ht₀, hr₀⟩).tendsto.comp hpt
      rwa [hu_face s₀ t₀ r₀ hface₀] at hc0
    exact tendsto_pow_mul_zero_of_norm_le_one hz (fun p ↦ a p + b p + c p) hu
  have hN : Tendsto (fun p : ℕ × ℕ × ℕ ↦ levinNode p.1) atTop (𝓝 1) :=
    tendsto_levinNode.comp tendsto_fst_atTop
  have hM : Tendsto (fun p : ℕ × ℕ × ℕ ↦ levinNode p.2.1) atTop (𝓝 1) :=
    tendsto_levinNode.comp (tendsto_fst_atTop.comp tendsto_snd_atTop)
  have hR : Tendsto (fun p : ℕ × ℕ × ℕ ↦ levinNode p.2.2) atTop (𝓝 1) :=
    tendsto_levinNode.comp (tendsto_snd_atTop.comp tendsto_snd_atTop)
  have h0 : Tendsto (fun _ : ℕ × ℕ × ℕ ↦ levinNode 0) atTop (𝓝 0) := by
    simpa only [levinNode_zero] using tendsto_const_nhds (x := (0 : ℝ))
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have c111 := hcorner (·.1) (·.2.1) (·.2.2) hI1 hI1 hI1 (Or.inl rfl) hN hM hR
  have c101 := hcorner (·.1) (fun _ ↦ 0) (·.2.2) hI1 hI0 hI1 (Or.inl rfl) hN h0 hR
  have c011 := hcorner (fun _ ↦ 0) (·.2.1) (·.2.2) hI0 hI1 hI1 (Or.inr (Or.inl rfl)) h0 hM hR
  have c001 := hcorner (fun _ ↦ 0) (fun _ ↦ 0) (·.2.2) hI0 hI0 hI1
    (Or.inr (Or.inr rfl)) h0 h0 hR
  have c110 := hcorner (·.1) (·.2.1) (fun _ ↦ 0) hI1 hI1 hI0 (Or.inl rfl) hN hM h0
  have c100 := hcorner (·.1) (fun _ ↦ 0) (fun _ ↦ 0) hI1 hI0 hI0 (Or.inl rfl) hN h0 h0
  have c010 := hcorner (fun _ ↦ 0) (·.2.1) (fun _ ↦ 0) hI0 hI1 hI0 (Or.inr (Or.inl rfl)) h0 hM h0
  have hcomb := ((((c111.sub c101).sub c011).add c001).sub ((c110.sub c100).sub c010)).sub
    (tendsto_const_nhds (x := u (0, 0, 0)))
  simp only [sub_zero, add_zero, zero_sub] at hcomb
  exact hcomb.congr fun p ↦ (htel p.1 p.2.1 p.2.2).symm

/-! ## Exact Closed-Form Sum of the 3D Conditionally Convergent Series -/

private theorem norm_rect_sub_simplex_3D_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    {N M P K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (hKM : K ≤ M) (hKP : K ≤ P) :
    ‖(∑ n₁ ∈ range N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P,
          z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3)) -
        (1 / 2 : ℂ) * ((∑ k ∈ range K, z ^ k / (k + 1 : ℂ)) +
          ∑ k ∈ range K, z ^ k / ((k + 1 : ℂ) ^ 2))‖ ≤ (3 * (2 / ‖z - 1‖)) / (K : ℝ) := by
  let C : ℝ := 2 / ‖z - 1‖
  have hC : 0 ≤ C := div_nonneg zero_le_two (norm_nonneg _)
  let term : ℕ → ℕ → ℕ → ℂ := fun n₁ n₂ n₃ ↦ z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3)
  have hsplitN : ∑ n₁ ∈ range N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃ =
      (∑ n₁ ∈ range K, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃) +
        ∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃ :=
    (Finset.sum_range_add_sum_Ico _ hKN).symm
  have hsplitM : ∑ n₁ ∈ range K, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃ =
      (∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range P, term n₁ n₂ n₃) +
        ∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, ∑ n₃ ∈ range P, term n₁ n₂ n₃ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n₁ _ ↦
      (Finset.sum_range_add_sum_Ico _ ((Nat.sub_le K n₁).trans hKM)).symm
  have hsplitP : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range P, term n₁ n₂ n₃ =
      (∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂), term n₁ n₂ n₃) +
        ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁),
          ∑ n₃ ∈ Finset.Ico (K - n₁ - n₂) P, term n₁ n₂ n₃ := by
    simp_rw [← sum_add_distrib]
    exact sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun n₂ _ ↦
      (Finset.sum_range_add_sum_Ico _ ((by omega : K - n₁ - n₂ ≤ K).trans hKP)).symm
  have hsimp : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂), term n₁ n₂ n₃ =
      (1 / 2 : ℂ) * ((∑ k ∈ range K, z ^ k / (k + 1 : ℂ)) +
        ∑ k ∈ range K, z ^ k / ((k + 1 : ℂ) ^ 2)) := by
    have hcongr : ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂),
        term n₁ n₂ n₃ = ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), ∑ n₃ ∈ range (K - n₁ - n₂),
          z ^ (n₁ + n₂ + n₃) / (((n₁ + n₂ + n₃ : ℕ) + 1 : ℂ) ^ 3) :=
      sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun n₂ _ ↦ sum_congr rfl fun n₃ _ ↦ by
        dsimp only [term]; push_cast; rfl
    rw [hcongr, simplex3D_sum (fun k : ℕ ↦ z ^ k / ((k + 1 : ℂ) ^ 3)) K, ← sum_add_distrib,
      mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [nsmul_eq_mul]
    have h2div : 2 ∣ (k + 1) * (k + 2) :=
      even_iff_two_dvd.mp (by simpa [Nat.add_assoc] using Nat.even_mul_succ_self (k + 1))
    have hcast : (((k + 1) * (k + 2) / 2 : ℕ) : ℂ) = ((k + 1 : ℂ) * (k + 2 : ℂ)) / 2 := by
      have hmC : (((k + 1) * (k + 2) / 2 : ℕ) : ℂ) * 2 = (k + 1 : ℂ) * (k + 2 : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel h2div
      linear_combination (1 / 2 : ℂ) * hmC
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [hcast, show (k + 2 : ℂ) = (k + 1 : ℂ) + 1 by ring]
    field_simp [hk]
  have hrow_bound (n₁ n₂ A B : ℕ) :
      ‖∑ n₃ ∈ Finset.Ico A B, term n₁ n₂ n₃‖ ≤ C * (((n₁ + n₂ : ℕ) + A + 1 : ℝ) ^ 3)⁻¹ := by
    rw [show (∑ n₃ ∈ Finset.Ico A B, term n₁ n₂ n₃) = ∑ n₃ ∈ Finset.Ico A B,
        z ^ ((n₁ + n₂) + n₃) / ((((n₁ + n₂ : ℕ) : ℂ) + n₃ + 1) ^ 3) from
      sum_congr rfl fun n₃ _ ↦ by dsimp only [term]; push_cast; rfl]
    exact norm_sum_Ico_pow_div_pow_le hz hz1 3 (n₁ + n₂) A B
  have hR1 : ‖∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁),
      ∑ n₃ ∈ Finset.Ico (K - n₁ - n₂) P, term n₁ n₂ n₃‖ ≤ C / (K : ℝ) := by
    calc ‖∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁),
            ∑ n₃ ∈ Finset.Ico (K - n₁ - n₂) P, term n₁ n₂ n₃‖
        ≤ ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁), C * ((K + 1 : ℝ) ^ 3)⁻¹ :=
          (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun n₂ hn₂ ↦ by
              have := mem_range.mp hn₁; have := mem_range.mp hn₂
              have hb := hrow_bound n₁ n₂ (K - n₁ - n₂) P
              rwa [show ((n₁ + n₂ : ℕ) : ℝ) + ((K - n₁ - n₂ : ℕ) : ℝ) + 1 = (K : ℝ) + 1 by
                exact_mod_cast (by omega : (n₁ + n₂) + (K - n₁ - n₂) + 1 = K + 1)] at hb))
      _ ≤ ∑ n₁ ∈ range K, (K : ℝ) * (C * ((K + 1 : ℝ) ^ 3)⁻¹) := sum_le_sum fun n₁ _ ↦ by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K n₁) (by positivity)
      _ = (K : ℝ) * ((K : ℝ) * (C * ((K + 1 : ℝ) ^ 3)⁻¹)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ C / (K : ℝ) := by
          have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
          have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          rw [div_eq_mul_inv]
          have hinv : (K : ℝ) * (K : ℝ) * ((K + 1 : ℝ) ^ 3)⁻¹ ≤ (K : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hK1pos 3) hKpos]; nlinarith
          nlinarith
  have hrow0 (n₁ n₂ : ℕ) {L : ℝ} (hLpos : 0 < L) (hLm : L ≤ ((n₁ + n₂ : ℕ) + 1 : ℝ))
      (hm1 : 1 ≤ n₁ + n₂) :
      ‖∑ n₃ ∈ range P, term n₁ n₂ n₃‖ ≤
        (C * L⁻¹) * ((1 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) - 1 / ((n₁ + n₂ : ℕ) + 1 : ℝ)) := by
    rw [Finset.range_eq_Ico]
    have hb := hrow_bound n₁ n₂ 0 P
    simp only [Nat.cast_zero, add_zero] at hb
    refine hb.trans ?_
    have h1 : (((n₁ + n₂ : ℕ) + 1 : ℝ) ^ 3)⁻¹ =
        ((n₁ + n₂ : ℕ) + 1 : ℝ)⁻¹ * (1 / (((n₁ + n₂ : ℕ) + 1 : ℝ) ^ 2)) := by
      rw [one_div, ← mul_inv]; congr 1; ring
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (inv_anti₀ hLpos hLm) (inv_succ_sq_le_sub hm1) (by positivity)
        (inv_nonneg.mpr hLpos.le)) hC
  have hR2 : ‖∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, ∑ n₃ ∈ range P, term n₁ n₂ n₃‖ ≤
      C / (K : ℝ) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    calc ‖∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, ∑ n₃ ∈ range P, term n₁ n₂ n₃‖
        ≤ ∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M,
            (C * (K : ℝ)⁻¹) *
              ((1 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) - 1 / ((n₁ + n₂ : ℕ) + 1 : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ ↦ (norm_sum_le _ _).trans
            (sum_le_sum fun n₂ hn₂ ↦ by
              have hKm : K ≤ n₁ + n₂ := by
                have := mem_range.mp hn₁; have := (Finset.mem_Ico.mp hn₂).1; omega
              exact hrow0 n₁ n₂ hKpos (by
                have : (K : ℝ) ≤ ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast hKm
                linarith) (hK1.trans hKm)))
      _ ≤ ∑ n₁ ∈ range K, (C * (K : ℝ)⁻¹) * (1 / (K : ℝ)) := sum_le_sum fun n₁ hn₁ ↦ by
          rw [← mul_sum]
          have := mem_range.mp hn₁
          have hsh := sum_shift_inv_sub_le n₁ (K - n₁) M (by omega)
          rw [show n₁ + (K - n₁) = K by omega] at hsh
          exact mul_le_mul_of_nonneg_left hsh (by positivity)
      _ = C / (K : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp [hKpos.ne']
  have hR3 : ‖∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃‖ ≤
      C / (K : ℝ) := by
    calc ‖∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃‖
        ≤ ∑ n₁ ∈ Finset.Ico K N, C * ((1 : ℝ) / (n₁ : ℝ) - 1 / (n₁ + 1 : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun n₁ hn₁ ↦ by
            have hn1 : 1 ≤ n₁ := hK1.trans (Finset.mem_Ico.mp hn₁).1
            have hn11_pos : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
            calc ‖∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃‖
                ≤ ∑ n₂ ∈ range M, ‖∑ n₃ ∈ range P, term n₁ n₂ n₃‖ := norm_sum_le _ _
              _ ≤ ∑ n₂ ∈ Finset.Ico 0 M, (C * ((n₁ : ℝ) + 1)⁻¹) *
                    ((1 : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) - 1 / ((n₁ + n₂ : ℕ) + 1 : ℝ)) := by
                  rw [← Finset.range_eq_Ico]
                  exact sum_le_sum fun n₂ _ ↦ hrow0 n₁ n₂ hn11_pos (by push_cast; linarith)
                    (by omega)
              _ ≤ (C * ((n₁ : ℝ) + 1)⁻¹) * (1 / (n₁ : ℝ)) := by
                  rw [← mul_sum]
                  have hsh := sum_shift_inv_sub_le n₁ 0 M (by omega)
                  simp only [add_zero] at hsh
                  exact mul_le_mul_of_nonneg_left hsh (by positivity)
              _ = C * ((1 : ℝ) / (n₁ : ℝ) - 1 / (n₁ + 1 : ℝ)) := by
                  have : (n₁ : ℝ) ≠ 0 := by positivity
                  field_simp; ring)
      _ = C * ∑ n₁ ∈ Finset.Ico K N, ((1 : ℝ) / (n₁ : ℝ) - 1 / (n₁ + 1 : ℝ)) := by rw [← mul_sum]
      _ ≤ C * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (sum_Ico_inv_sub_le hK1) hC
      _ = C / (K : ℝ) := by ring
  let S1D : ℂ := (1 / 2 : ℂ) * ((∑ k ∈ range K, z ^ k / (k + 1 : ℂ)) +
    ∑ k ∈ range K, z ^ k / ((k + 1 : ℂ) ^ 2))
  let E1 : ℂ := ∑ n₁ ∈ range K, ∑ n₂ ∈ range (K - n₁),
    ∑ n₃ ∈ Finset.Ico (K - n₁ - n₂) P, term n₁ n₂ n₃
  let E2 : ℂ := ∑ n₁ ∈ range K, ∑ n₂ ∈ Finset.Ico (K - n₁) M, ∑ n₃ ∈ range P, term n₁ n₂ n₃
  let E3 : ℂ := ∑ n₁ ∈ Finset.Ico K N, ∑ n₂ ∈ range M, ∑ n₃ ∈ range P, term n₁ n₂ n₃
  rw [hsplitN, hsplitM, hsplitP, hsimp]
  change ‖(S1D + E1 + E2 + E3) - S1D‖ ≤ (3 * C) / (K : ℝ)
  rw [show (S1D + E1 + E2 + E3) - S1D = (E1 + E2) + E3 by ring]
  linarith [norm_add_le (E1 + E2) E3, norm_add_le E1 E2,
    show C / (K : ℝ) + C / (K : ℝ) + C / (K : ℝ) = (3 * C) / (K : ℝ) by ring]

/-- Closed-form rectangular partial-sum limit of
`∑_{n₁, n₂, n₃} z^(n₁ + n₂ + n₃) / (n₁ + n₂ + n₃ + 1)^3` on the closed unit disk away from `0`
and `1`: the limit is `(-log(1 - z) + Li₂(z)) / (2 z)`. -/
theorem tendsto_rect_sum_pow_div_cube {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Tendsto (fun p : ℕ × ℕ × ℕ ↦ ∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2.1, ∑ n₃ ∈ range p.2.2,
      z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3))
      (atTop ×ˢ atTop ×ˢ atTop)
      (𝓝 ((-Complex.log (1 - z) + TauCeti.Polylog.polylog 2 z) / (2 * z))) := by
  rw [prod_atTop_three_eq]
  let Kfn : ℕ × ℕ × ℕ → ℕ := fun p ↦ min p.1 (min p.2.1 p.2.2)
  have hmin : Tendsto Kfn atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
      ⟨(b, (b, b)), fun p hp ↦ le_min hp.1 (le_min hp.2.1 hp.2.2)⟩
  have h1d : Tendsto (fun p : ℕ × ℕ × ℕ ↦
      (1 / 2 : ℂ) * ((∑ k ∈ range (Kfn p), z ^ k / (k + 1 : ℂ)) +
        ∑ k ∈ range (Kfn p), z ^ k / ((k + 1 : ℂ) ^ 2)))
      atTop (𝓝 ((-Complex.log (1 - z) + TauCeti.Polylog.polylog 2 z) / (2 * z))) := by
    have hsum := ((tendsto_sum_pow_div_succ hz hz0 hz1).add
      (tendsto_sum_pow_div_succ_sq hz hz0)).const_mul (1 / 2 : ℂ)
    have hval : (1 / 2 : ℂ) * (-Complex.log (1 - z) / z + TauCeti.Polylog.polylog 2 z / z) =
        (-Complex.log (1 - z) + TauCeti.Polylog.polylog 2 z) / (2 * z) := by
      field_simp [hz0]
    rw [hval] at hsum
    exact hsum.comp hmin
  have hdiff : Tendsto (fun p : ℕ × ℕ × ℕ ↦
      (∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2.1, ∑ n₃ ∈ range p.2.2,
          z ^ (n₁ + n₂ + n₃) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3)) -
        (1 / 2 : ℂ) * ((∑ k ∈ range (Kfn p), z ^ k / (k + 1 : ℂ)) +
          ∑ k ∈ range (Kfn p), z ^ k / ((k + 1 : ℂ) ^ 2))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun p : ℕ × ℕ × ℕ ↦ (3 * (2 / ‖z - 1‖)) / ((Kfn p : ℕ) : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1, (1, 1))] with p hp
      exact norm_rect_sub_simplex_3D_le hz hz1 (le_min hp.1 (le_min hp.2.1 hp.2.2))
        (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
    · have hinv : Tendsto (fun K : ℕ ↦ ((K : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv, mul_zero, comp_def] using
        (tendsto_const_nhds (x := 3 * (2 / ‖z - 1‖))).mul (hinv.comp hmin)
  have htot := h1d.add hdiff
  rw [add_zero] at htot
  exact htot.congr fun _ ↦ add_sub_cancel _ _

/-- Exact closed-form evaluation of the conditionally convergent 3D series in rectangular partial
sums: the limit equals `(-log(1 - e^i) + Li₂(e^i)) / (2 e^i)`. -/
theorem tendsto_rect_sum_example3D :
    Tendsto (fun p : ℕ × ℕ × ℕ ↦ ∑ n₁ ∈ range p.1, ∑ n₂ ∈ range p.2.1, ∑ n₃ ∈ range p.2.2,
      exp (I * ((n₁ + n₂ + n₃ : ℕ) : ℂ)) / ((n₁ + n₂ + n₃ + 1 : ℂ) ^ 3))
      (atTop ×ˢ atTop ×ˢ atTop)
      (𝓝 ((-Complex.log (1 - exp I) + TauCeti.Polylog.polylog 2 (exp I)) / (2 * exp I))) := by
  refine (tendsto_rect_sum_pow_div_cube norm_exp_I.le (Complex.exp_ne_zero I) exp_I_ne_one).congr
    fun p ↦ sum_congr rfl fun n₁ _ ↦ sum_congr rfl fun n₂ _ ↦ sum_congr rfl fun n₃ _ ↦ ?_
  rw [← Complex.exp_nat_mul, mul_comm]

/-- Any face-vanishing continuous solution `u` of `L₁(L₂(L₃ u)) = example3DRhs` at `z = exp I`
satisfies `-u(0, 0, 0) = (-log(1 - e^i) + Li₂(e^i)) / (2 e^i)`. -/
theorem neg_u_zero_eq_example3D_exact {u : ℝ × ℝ × ℝ → ℂ}
    (hu_eq : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      levinStep3D₁ (exp I) (levinStep3D₂ (exp I) (levinStep3D₃ (exp I) u)) (s, t, r) =
        example3DRhs s t r)
    (hu_cont : ContinuousOn u (Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hu_face : ∀ s t r : ℝ, (s = 1 ∨ t = 1 ∨ r = 1) → u (s, t, r) = 0) :
    -u (0, 0, 0) =
      (-Complex.log (1 - exp I) + TauCeti.Polylog.polylog 2 (exp I)) / (2 * exp I) :=
  tendsto_nhds_unique
    (tendsto_rect_sum_example3D_of_functionalEq norm_exp_I.le hu_eq hu_cont hu_face)
    (tendsto_rect_sum_pow_div_cube norm_exp_I.le (Complex.exp_ne_zero I) exp_I_ne_one)

end Papers.arxiv_2609_06152
