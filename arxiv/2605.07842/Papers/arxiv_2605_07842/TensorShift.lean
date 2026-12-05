module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.GaussianBiorthogonal

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shifted Gaussian Lattice Bounds and Tensor-Product Shift-Invariance

This module formalizes the regularity properties of `V_β^∞(φ)` and the tensor-product
shift-invariance lemma from Section 3.1 of `arXiv:2605.07842`:

1. **Shifted Gaussian lattice sum bound (`summable_and_tsum_exp_neg_mul_add_sq_le`)**: for all
   `c > 0` and `α : ℝ`, `∑' n : ℤ, exp(-c (n + α)²) ≤ 1 + √(π / c)`.
2. **Continuity and `L^∞(ℝ)` regularity (`continuous_of_memShiftInvariantInfty`,
   `memLp_top_of_memShiftInvariantInfty`)** of signals in `V_β^∞(φ)`.
3. **Shift-invariance of the tensor product (`memGenShiftInvariantInfty_tensorProd`)**: for any
   `f ∈ V_β^∞(φ)` and `ξ : ℝ`, `f_ξ ∈ V_{β / 2}^∞(φ_ξ)`.

## Main declarations

* `summable_and_tsum_exp_neg_mul_add_sq_le`
* `continuous_of_memShiftInvariantInfty`, `memLp_top_of_memShiftInvariantInfty`
* `tensorShiftCoeff`, `memGenShiftInvariantInfty_tensorProd`

## Source correspondence

Corresponds to Section 3.1 of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2605_07842

/-! ### Unimodal Shifted Gaussian Sum Bound and Regularity in `V_β^∞(φ)` -/

/-- Uniform shifted Gaussian lattice sum bound: for all `c > 0` and `α : ℝ`,
`∑' n : ℤ, exp(-c (n + α)²) ≤ 1 + √(π / c)`. -/
theorem summable_and_tsum_exp_neg_mul_add_sq_le {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-c * ((n : ℝ) + α) ^ 2)) ∧
      (∑' n : ℤ, Real.exp (-c * ((n : ℝ) + α) ^ 2)) ≤ 1 + Real.sqrt (Real.pi / c) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-c * u ^ 2)
  have hg_int : Integrable g volume := by
    simpa only [g, neg_mul] using integrable_exp_neg_mul_sq hc
  have hg_nonneg (u : ℝ) : 0 ≤ g u := Real.exp_nonneg _
  have hg_le_one (u : ℝ) : g u ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  let k₀ : ℤ := ⌊-α⌋
  let s : ℝ := (k₀ : ℝ) + α
  have hs_gt : -1 < s := by
    have hlt := Int.lt_floor_add_one (-α)
    dsimp only [s, k₀]; linarith
  have hs_le : s ≤ 0 := by
    have hle := Int.floor_le (-α)
    dsimp only [s, k₀]; linarith
  have hs1_nonneg : 0 ≤ s + 1 := by linarith
  have hs1_le : s + 1 ≤ 1 := by linarith
  have hsum_shifted : Summable fun m : ℤ ↦ g ((m : ℝ) + s) := by
    have hgeom : Summable fun m : ℕ ↦ (Real.exp (-c)) ^ m :=
      summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine (summable_nat_add_iff 2).mp <|
        Summable.of_nonneg_of_le (fun _ ↦ hg_nonneg _) (fun m ↦ ?_) hgeom
      dsimp only [g]
      rw [Int.cast_natCast, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + s := by push_cast; linarith
      have hm_le : (m : ℝ) ≤ (((m + 2 : ℕ) : ℝ) + s) ^ 2 := by
        have hcast : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + s := by push_cast; linarith
        nlinarith
      nlinarith
    · refine Summable.of_nonneg_of_le (fun _ ↦ hg_nonneg _) (fun m ↦ ?_) hgeom
      dsimp only [g]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      rcases m with _ | m
      · simp only [CharP.cast_eq_zero, neg_zero, Int.cast_zero, zero_add, neg_mul, mul_neg,
          zero_mul, Left.neg_nonpos_iff]
        positivity
      · rw [Int.cast_neg, Int.cast_natCast]
        have hneg : -((m + 1 : ℕ) : ℝ) + s ≤ -((m + 1 : ℕ) : ℝ) := by linarith
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hsq : ((m + 1 : ℕ) : ℝ) ≤ (-((m + 1 : ℕ) : ℝ) + s) ^ 2 := by nlinarith
        nlinarith
  have hsum_orig : Summable fun n : ℤ ↦ g ((n : ℝ) + α) := by
    refine (Equiv.addRight k₀).summable_iff.mp ?_
    refine hsum_shifted.congr fun m ↦ ?_
    dsimp only [Equiv.coe_addRight, Function.comp_apply, s]
    congr 1; push_cast; ring
  refine ⟨hsum_orig, ?_⟩
  have htsum_eq : (∑' n : ℤ, g ((n : ℝ) + α)) = ∑' m : ℤ, g ((m : ℝ) + s) := by
    rw [← (Equiv.addRight k₀).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    dsimp only [Equiv.coe_addRight, Function.comp_apply, s]
    congr 1; push_cast; ring
  rw [htsum_eq]
  have hpos_step (m : ℕ) :
      g (((m + 2 : ℕ) : ℝ) + s) ≤ ∫ u in (s + 1 + (m : ℝ))..(s + 1 + ((m + 1 : ℕ) : ℝ)), g u := by
    have hab : s + 1 + (m : ℝ) ≤ s + 1 + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hconst : ∫ _ in (s + 1 + (m : ℝ))..(s + 1 + ((m + 1 : ℕ) : ℝ)),
        g (((m + 2 : ℕ) : ℝ) + s) = g (((m + 2 : ℕ) : ℝ) + s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : s + 1 + ((m + 1 : ℕ) : ℝ) - (s + 1 + (m : ℝ)) = 1 := by push_cast; ring
      rw [hlen, one_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hg_int.intervalIntegrable fun u hu ↦ ?_
    dsimp only [g]
    rw [Real.exp_le_exp]
    have hu0 : 0 ≤ u := by linarith [hu.1]
    have hu1 : u ≤ ((m + 2 : ℕ) : ℝ) + s := by
      have : s + 1 + ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + s := by push_cast; ring
      linarith [hu.2]
    have hsq : u ^ 2 ≤ (((m + 2 : ℕ) : ℝ) + s) ^ 2 :=
      pow_le_pow_left₀ hu0 hu1 2
    nlinarith
  have hneg_step (m : ℕ) :
      g ((Int.negSucc m : ℝ) + s) ≤ ∫ u in (s - ((m + 1 : ℕ) : ℝ))..(s - (m : ℝ)), g u := by
    have hab : s - ((m + 1 : ℕ) : ℝ) ≤ s - (m : ℝ) := by push_cast; linarith
    have hconst : ∫ _ in (s - ((m + 1 : ℕ) : ℝ))..(s - (m : ℝ)),
        g ((Int.negSucc m : ℝ) + s) = g ((Int.negSucc m : ℝ) + s) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : s - (m : ℝ) - (s - ((m + 1 : ℕ) : ℝ)) = 1 := by push_cast; ring
      rw [hlen, one_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hg_int.intervalIntegrable fun u hu ↦ ?_
    dsimp only [g]
    rw [Real.exp_le_exp]
    have hu_neg : u ≤ 0 := by linarith [hu.2]
    have hu_lo : (Int.negSucc m : ℝ) + s ≤ u := by
      have : (Int.negSucc m : ℝ) + s = s - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      linarith [hu.1]
    have hsq : u ^ 2 ≤ ((Int.negSucc m : ℝ) + s) ^ 2 := by
      have h1 : -u ≤ -((Int.negSucc m : ℝ) + s) := by linarith
      simpa only [neg_sq] using pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  have hpos_tail :
      (∑' m : ℕ, g (((m + 2 : ℕ) : ℝ) + s)) ≤ ∫ u in Set.Ioi (s + 1), g u := by
    have hs_nat := (summable_nat_add_iff 2).mpr
      (summable_int_iff_summable_nat_and_neg.mp hsum_shifted).1
    refine hs_nat.tsum_le_of_sum_range_le fun N ↦ ?_
    calc (∑ m ∈ Finset.range N, g (((m + 2 : ℕ) : ℝ) + s))
        ≤ ∑ m ∈ Finset.range N,
            ∫ u in (s + 1 + (m : ℝ))..(s + 1 + ((m + 1 : ℕ) : ℝ)), g u :=
          Finset.sum_le_sum fun m _ ↦ hpos_step m
      _ = ∫ u in (s + 1 + ((0 : ℕ) : ℝ))..(s + 1 + (N : ℝ)), g u :=
          intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hg_int.intervalIntegrable
      _ = ∫ u in Set.Ioc (s + 1) (s + 1 + (N : ℝ)), g u := by
          rw [Nat.cast_zero, add_zero,
            intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      _ ≤ ∫ u in Set.Ioi (s + 1), g u :=
          setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nonneg)
            (Eventually.of_forall fun u hu ↦ hu.1)
  have hneg_tail :
      (∑' m : ℕ, g ((Int.negSucc m : ℝ) + s)) ≤ ∫ u in Set.Iic s, g u := by
    have hs_neg : Summable fun m : ℕ ↦ g ((Int.negSucc m : ℝ) + s) :=
      hsum_shifted.comp_injective fun _ _ h ↦ Int.negSucc.inj h
    refine hs_neg.tsum_le_of_sum_range_le fun N ↦ ?_
    have htel : ∀ M : ℕ,
        (∑ m ∈ Finset.range M, ∫ u in (s - ((m + 1 : ℕ) : ℝ))..(s - (m : ℝ)), g u) =
          ∫ u in (s - (M : ℝ))..s, g u := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, add_comm,
          intervalIntegral.integral_add_adjacent_intervals
            hg_int.intervalIntegrable hg_int.intervalIntegrable]
    calc (∑ m ∈ Finset.range N, g ((Int.negSucc m : ℝ) + s))
        ≤ ∑ m ∈ Finset.range N, ∫ u in (s - ((m + 1 : ℕ) : ℝ))..(s - (m : ℝ)), g u :=
          Finset.sum_le_sum fun m _ ↦ hneg_step m
      _ = ∫ u in (s - (N : ℝ))..s, g u := htel N
      _ = ∫ u in Set.Ioc (s - (N : ℝ)) s, g u :=
          intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
      _ ≤ ∫ u in Set.Iic s, g u :=
          setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall hg_nonneg)
            (Eventually.of_forall fun u hu ↦ hu.2)
  have hmid : g s + g (1 + s) ≤ 1 + ∫ u in Set.Ioc s (s + 1), g u := by
    have hint_s0 : (-s) * g s ≤ ∫ u in s..0, g u := by
      have hconst : ∫ _ in s..0, g s = (-s) * g s := by
        rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hs_le intervalIntegrable_const
        hg_int.intervalIntegrable fun u hu ↦ ?_
      dsimp only [g]; rw [Real.exp_le_exp]
      have hsq : u ^ 2 ≤ s ^ 2 := by
        have h1 : -u ≤ -s := by linarith [hu.1]
        simpa only [neg_sq] using pow_le_pow_left₀ (by linarith [hu.2]) h1 2
      nlinarith
    have hint_0s1 : (s + 1) * g (s + 1) ≤ ∫ u in (0 : ℝ)..(s + 1), g u := by
      have hconst : ∫ _ in (0 : ℝ)..(s + 1), g (s + 1) = (s + 1) * g (s + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hs1_nonneg intervalIntegrable_const
        hg_int.intervalIntegrable fun u hu ↦ ?_
      dsimp only [g]; rw [Real.exp_le_exp]
      have hsq : u ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
      nlinarith
    have hsplit : ∫ u in s..(s + 1), g u = (∫ u in s..0, g u) + ∫ u in (0 : ℝ)..(s + 1), g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        hg_int.intervalIntegrable hg_int.intervalIntegrable).symm
    have hIoc : ∫ u in s..(s + 1), g u = ∫ u in Set.Ioc s (s + 1), g u :=
      intervalIntegral.integral_of_le (by linarith)
    have hcomb : (1 + s) * g s + (-s) * g (s + 1) ≤ 1 := by
      calc (1 + s) * g s + (-s) * g (s + 1)
          ≤ (1 + s) * 1 + (-s) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hg_le_one s) (by linarith))
              (mul_le_mul_of_nonneg_left (hg_le_one (s + 1)) (by linarith))
        _ = 1 := by ring
    rw [show 1 + s = s + 1 by ring]
    linarith
  have htsum_decomp :
      (∑' m : ℤ, g ((m : ℝ) + s)) =
        g s + g (1 + s) + (∑' m : ℕ, g (((m + 2 : ℕ) : ℝ) + s)) +
          ∑' m : ℕ, g ((Int.negSucc m : ℝ) + s) := by
    have h1 : Summable ((fun x ↦ g ((Equiv.intEquivNatSumNat.symm x : ℝ) + s)) ∘ Sum.inl) :=
      (summable_int_iff_summable_nat_and_neg.mp hsum_shifted).1
    have h1m : Summable (fun m : ℕ ↦ g ((m : ℝ) + s)) := h1
    have h2 : Summable ((fun x ↦ g ((Equiv.intEquivNatSumNat.symm x : ℝ) + s)) ∘ Sum.inr) :=
      hsum_shifted.comp_injective fun _ _ h ↦ Int.negSucc.inj h
    rw [← Equiv.intEquivNatSumNat.symm.tsum_eq, h1.tsum_sum h2]
    change (∑' m : ℕ, g ((m : ℝ) + s)) + (∑' m : ℕ, g ((Int.negSucc m : ℝ) + s)) = _
    rw [← h1m.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one]
  have hint_union :
      (∫ u in Set.Iic s, g u) + (∫ u in Set.Ioc s (s + 1), g u) +
          (∫ u in Set.Ioi (s + 1), g u) = ∫ u : ℝ, g u := by
    have hdisj1 : Disjoint (Set.Iic s) (Set.Ioc s (s + 1)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have hunion1 : Set.Iic s ∪ Set.Ioc s (s + 1) = Set.Iic (s + 1) :=
      Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj2 : Disjoint (Set.Iic (s + 1)) (Set.Ioi (s + 1)) := Set.Iic_disjoint_Ioi le_rfl
    have hunion2 : Set.Iic (s + 1) ∪ Set.Ioi (s + 1) = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_union hdisj1 measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
      hunion1,
      ← setIntegral_union hdisj2 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      hunion2, Measure.restrict_univ]
  have hgauss : ∫ u : ℝ, g u = Real.sqrt (Real.pi / c) := by
    simpa only [g, neg_mul] using integral_gaussian c
  linarith

/-- Continuity of every signal `f ∈ V_β^∞(φ)` on `ℝ` for `σ > 0` and `β > 0`. -/
@[fun_prop]
theorem continuous_of_memShiftInvariantInfty {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hK : IsCompact (Metric.closedBall x 1) := isCompact_closedBall x 1
  have hunif := tendstoUniformlyOn_biorthogonal_expansion_gaussian hσ hβ hf hK
  have hcont_dual : Continuous (dualGaussian σ β) := by
    have hinv := (integrable_lambdaFun (by positivity : 0 < Real.sqrt 2 * σ)
      (by positivity : 0 < 2 * β)).continuous_fourierInv
    have heq : dualGaussian σ β = fun t : ℝ ↦
        ((Real.sqrt 2 * Real.exp (0 ^ 2 / (4 * (Real.sqrt 2 * σ) ^ 2)) : ℝ) : ℂ) *
          (𝓕⁻ (lambdaFun (Real.sqrt 2 * σ) (2 * β))) (t - 0 / 2) :=
      funext fun t ↦ (dualGaussian_apply σ β t).trans
        (dualTensorGaussian_apply (Real.sqrt 2 * σ) (2 * β) 0 t)
    rw [heq]
    exact (hinv.comp (by fun_prop)).const_mul _
  have hcont_sum (s : Finset ℤ) :
      Continuous (fun t : ℝ ↦ ∑ n ∈ s,
        l2Inner f (fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ)) *
          dualGaussian σ β (t - β * n)) := by
    have : ∀ n : ℤ, Continuous (fun t : ℝ ↦
        l2Inner f (fun u : ℝ ↦ (gaussianGen σ (u - β * n) : ℂ)) *
          dualGaussian σ β (t - β * n)) := fun n ↦
      continuous_const.mul (hcont_dual.comp (by fun_prop))
    fun_prop
  have hcont_on : ContinuousOn f (Metric.closedBall x 1) :=
    hunif.continuousOn (Eventually.of_forall fun s ↦ (hcont_sum s).continuousOn).frequently
  exact hcont_on.continuousAt (Metric.closedBall_mem_nhds x zero_lt_one)

/-- Essential boundedness (`MemLp f ⊤ volume`) of every signal `f ∈ V_β^∞(φ)` for `σ > 0` and
`β > 0`. -/
theorem memLp_top_of_memShiftInvariantInfty {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) :
    MemLp f ⊤ volume := by
  have hcont := continuous_of_memShiftInvariantInfty hσ hβ hf
  obtain ⟨c, hc, hf_eq⟩ := (memShiftInvariantInfty_iff_exists_memℓp hσ hβ).mp hf
  obtain ⟨M, _, _, hbound⟩ :=
    summable_and_bound_shiftInvariantSeries_of_memWiener (memWienerShiftSpace_gaussianGen hσ) hβ hc
  exact memLp_top_of_bound hcont.aestronglyMeasurable M
    (Eventually.of_forall fun t ↦ by rw [hf_eq]; exact hbound t)

/-! ### Shift-Invariance of `f_ξ` -/

/-- Expansion coefficients of `f_ξ` in the `(β / 2)`-shifted tensor-Gaussian basis `φ_ξ`. -/
def tensorShiftCoeff (σ β ξ : ℝ) (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    ∑' m : ℤ, c (n - m) * star (c m) *
      ((Real.exp (-((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ)

theorem tensorShiftCoeff_def (σ β ξ : ℝ) (c : ℤ → ℂ) (n : ℤ) :
    tensorShiftCoeff σ β ξ c n =
      ((Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
        ∑' m : ℤ, c (n - m) * star (c m) *
          ((Real.exp (-((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ) := by
  rfl

private lemma gaussian_mul_eq_tensorGaussian_shift {σ : ℝ} (hσ : 0 < σ) (β ξ t : ℝ) (k m : ℤ) :
    (gaussianGen σ (t - ξ - β * k) : ℂ) * star (gaussianGen σ (t - β * m) : ℂ) =
      ((Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
        Real.exp (-((β * (((k + m : ℤ) : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ) *
        tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * ((k + m : ℤ) : ℝ)) := by
  rw [tensorProd_apply, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    gaussianGen_apply, gaussianGen_apply, gaussianGen_apply, gaussianGen_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  push_cast
  field_simp [hσ.ne']
  ring

/-- Auxiliary shift-invariance property: if `f ∈ V_β^∞(φ)` with `σ > 0` and `β > 0`, then for every
`ξ : ℝ` the shifted conjugate product `f_ξ` belongs to `V_{β / 2}^∞(φ_ξ)`. -/
theorem memGenShiftInvariantInfty_tensorProd {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) (ξ : ℝ) :
    MemGenShiftInvariantInfty
      (tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ) (β / 2) (tensorProd f ξ) := by
  obtain ⟨c, hc, hf_eq⟩ := (memShiftInvariantInfty_iff_exists_memℓp hσ hβ).mp hf
  obtain ⟨B, hB⟩ := memℓp_infty_iff.mp hc
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  have hc_le (k : ℤ) : ‖c k‖ ≤ M := (hB (Set.mem_range_self k)).trans (le_max_left B 0)
  have hrate : 0 < β ^ 2 / σ ^ 2 := by positivity
  have hcoeff_dom (n : ℤ) :
      Summable (fun m : ℤ ↦
        M ^ 2 * Real.exp (-(β ^ 2 / σ ^ 2) *
          ((m : ℝ) + (-(n : ℝ) / 2 - ξ / (2 * β))) ^ 2)) ∧
      (∑' m : ℤ,
        M ^ 2 * Real.exp (-(β ^ 2 / σ ^ 2) *
          ((m : ℝ) + (-(n : ℝ) / 2 - ξ / (2 * β))) ^ 2)) ≤
        M ^ 2 * (1 + Real.sqrt (Real.pi / (β ^ 2 / σ ^ 2))) := by
    obtain ⟨hs, hle⟩ := summable_and_tsum_exp_neg_mul_add_sq_le hrate (-(n : ℝ) / 2 - ξ / (2 * β))
    refine ⟨hs.mul_left (M ^ 2), ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg M)
  have hterm_le (n m : ℤ) :
      ‖c (n - m) * star (c m) *
          ((Real.exp (-((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ)‖ ≤
        M ^ 2 * Real.exp (-(β ^ 2 / σ ^ 2) *
          ((m : ℝ) + (-(n : ℝ) / 2 - ξ / (2 * β))) ^ 2) := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp_eq :
        -((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2) =
          -(β ^ 2 / σ ^ 2) * ((m : ℝ) + (-(n : ℝ) / 2 - ξ / (2 * β))) ^ 2 := by
      field_simp [hσ.ne', hβ.ne']; ring
    rw [hexp_eq]
    have hcm : ‖c (n - m)‖ * ‖c m‖ ≤ M ^ 2 := by
      calc ‖c (n - m)‖ * ‖c m‖ ≤ M * M :=
            mul_le_mul (hc_le (n - m)) (hc_le m) (norm_nonneg _) hM0
        _ = M ^ 2 := (sq M).symm
    exact mul_le_mul_of_nonneg_right hcm (Real.exp_nonneg _)
  have hd_mem : Memℓp (tensorShiftCoeff σ β ξ c) ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
      (M ^ 2 * (1 + Real.sqrt (Real.pi / (β ^ 2 / σ ^ 2)))), ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [tensorShiftCoeff_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hs_inner : Summable fun m : ℤ ↦
        ‖c (n - m) * star (c m) *
          ((Real.exp (-((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le n) (hcoeff_dom n).1
    exact (norm_tsum_le_tsum_norm hs_inner).trans
      ((hs_inner.tsum_le_tsum (hterm_le n) (hcoeff_dom n).1).trans (hcoeff_dom n).2)
  rw [memGenShiftInvariantInfty_tensorGaussian_iff hσ hβ ξ]
  refine ⟨tensorShiftCoeff σ β ξ c, hd_mem, ?_⟩
  funext t
  obtain ⟨_, _, hsum_norm, _⟩ :=
    summable_and_bound_shiftInvariantSeries_of_memWiener (memWienerShiftSpace_gaussianGen hσ) hβ hc
  have hsum1 : Summable fun k : ℤ ↦ c k * (gaussianGen σ (t - ξ - β * k) : ℂ) :=
    (hsum_norm (t - ξ)).of_norm
  have hsum2 : Summable fun m : ℤ ↦ star (c m) * star (gaussianGen σ (t - β * m) : ℂ) := by
    have hs := (hsum_norm t).of_norm.star
    exact hs.congr fun m ↦ by simp [mul_comm]
  have hprod_norm :
      Summable fun p : ℤ × ℤ ↦
        ‖(c p.1 * (gaussianGen σ (t - ξ - β * p.1) : ℂ)) *
          (star (c p.2) * star (gaussianGen σ (t - β * p.2) : ℂ))‖ := by
    refine ((hsum_norm (t - ξ)).mul_of_nonneg (hsum_norm t)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ ?_
    simp only [norm_mul, norm_star]
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - p.2, p.2)
      invFun := fun q ↦ (q.1 + q.2, q.2)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
  have hprod_shear :
      Summable fun q : ℤ × ℤ ↦
        (c (q.1 - q.2) * (gaussianGen σ (t - ξ - β * ((q.1 - q.2 : ℤ) : ℝ)) : ℂ)) *
          (star (c q.2) * star (gaussianGen σ (t - β * q.2) : ℂ)) :=
    (shear.summable_iff.mpr hprod_norm.of_norm).congr fun q ↦ rfl
  have hstar_sum :
      star (∑' m : ℤ, c m * (gaussianGen σ (t - β * m) : ℂ)) =
        ∑' m : ℤ, star (c m) * star (gaussianGen σ (t - β * m) : ℂ) := by
    rw [Complex.star_def, Complex.conj_tsum]
    exact tsum_congr fun m ↦ by rw [map_mul, ← Complex.star_def]
  rw [tensorProd_apply, hf_eq, shiftInvariantSeries_apply, shiftInvariantSeries_apply,
    hstar_sum, hsum1.tsum_mul_tsum hsum2 hprod_norm.of_norm, ← shear.tsum_eq]
  dsimp only [shear, Equiv.coe_fn_mk]
  rw [hprod_shear.tsum_prod, shiftInvariantSeries_apply]
  refine tsum_congr fun n ↦ ?_
  rw [tensorShiftCoeff_def, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only
  have hid := gaussian_mul_eq_tensorGaussian_shift hσ β ξ t (n - m) m
  have hkm : (n - m + m : ℤ) = n := sub_add_cancel n m
  rw [hkm] at hid
  calc (c (n - m) * (gaussianGen σ (t - ξ - β * ((n - m : ℤ) : ℝ)) : ℂ)) *
        (star (c m) * star (gaussianGen σ (t - β * m) : ℂ))
      = c (n - m) * star (c m) *
          ((gaussianGen σ (t - ξ - β * ((n - m : ℤ) : ℝ)) : ℂ) *
            star (gaussianGen σ (t - β * m) : ℂ)) := by ring
    _ = c (n - m) * star (c m) *
          (((Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ) *
            tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * (n : ℝ))) := by
        rw [hid]
    _ = ((Real.exp (ξ ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
          (c (n - m) * star (c m) *
            ((Real.exp (-((β * ((n : ℝ) - 2 * (m : ℝ)) + ξ) ^ 2) / (4 * σ ^ 2)) : ℝ) : ℂ) *
            tensorProd (fun s : ℝ ↦ (gaussianGen σ s : ℂ)) ξ (t - (β / 2) * (n : ℝ))) := by
        push_cast; ring

end Papers.arxiv_2605_07842
