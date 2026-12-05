module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, Edgar Dobriban, Eric
   Tchetgen Tchetgen, "Sharp Minimax Theory for Randomized Experiments", arXiv:2608.13822,
   https://arxiv.org/abs/2608.13822. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13822.AiryGroundState
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Stein's Lemma for Rademacher Sums and Second-Order Minimax Upper Bound

Formalization of `lemma:stein_rademacher_sums` and
`thm:second_order_minimax_risk_behavior_detailed_upper_bound` from Section 6 and Appendix C of
`arXiv:2608.13822`, proving finite support, exact first and second moments, $L^1$ moment bound,
and Stein's identity for Rademacher sums (both via `rademacherSumPMF` and for general i.i.d.
Rademacher random variables), together with the uniform $O(n^{-3/2})$ remainder bound and
$1/n - C_A n^{-4/3} + o(n^{-4/3})$ minimax risk upper bound for `airyEstimator`.

## Source correspondence

* `main.tex`:
  - `lemma:stein_rademacher_sums` (lines 1047–1056): `rademacherSumPMF_toReal_ne_zero_mem_Icc`,
    `rademacherSumPMF_first_moment`, `rademacherSumPMF_second_moment`,
    `rademacherSumPMF_abs_moment_le`, `stein_rademacherSumPMF`, `stein_rademacher_sums`.
  - `thm:second_order_minimax_risk_behavior_detailed_upper_bound` (lines 632–638 and 739–770):
    `secondOrderRisk_airyEstimator_uniform_bound`, `second_order_minimax_risk_upper_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Asymptotics Topology

namespace Papers.arxiv_2608_13822

/-! ### Part 1: Rademacher Sums, Finite Support, Moments, and Stein's Lemma -/

private def radBoolSum (r : ℕ) (b : Fin r → Bool) : ℤ :=
  ∑ i : Fin r, if b i then (1 : ℤ) else -1

private lemma radBoolSum_mem_Icc (r : ℕ) (b : Fin r → Bool) :
    radBoolSum r b ∈ Finset.Icc (-(r : ℤ)) r := by
  rw [Finset.mem_Icc, ← abs_le]
  calc |radBoolSum r b|
      ≤ ∑ i : Fin r, |if b i then (1 : ℤ) else -1| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin r, (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ by cases b i <;> simp
    _ = r := by simp

private def boolHalfPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    simp only [Fintype.sum_bool]
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private lemma boolHalfPMF_apply (c : Bool) : boolHalfPMF c = (2 : ℝ≥0∞)⁻¹ := by
  simp only [boolHalfPMF, PMF.ofFintype_apply]

private lemma rademacherStepPMF_eq_map_bool :
    rademacherStepPMF = boolHalfPMF.map fun c : Bool ↦ if c then (1 : ℤ) else -1 := by
  ext z
  rw [rademacherStepPMF_apply, PMF.map_apply, tsum_fintype]
  simp only [boolHalfPMF_apply, Fintype.sum_bool]
  rcases eq_or_ne z 1 with rfl | hz1
  · simp
  · rcases eq_or_ne z (-1) with rfl | hzn1
    · simp
    · simp [hz1, hzn1]

private lemma rademacherSumPMF_eq_map_breDesign (r : ℕ) :
    rademacherSumPMF r = (breDesign r).map (radBoolSum r) := by
  induction r with
  | zero =>
    ext z
    rw [rademacherSumPMF_zero, PMF.map_apply, tsum_fintype, PMF.pure_apply]
    have huniq : ∀ a : Fin 0 → Bool, radBoolSum 0 a = 0 := fun a ↦ by simp [radBoolSum]
    simp [breDesign_apply, huniq]
  | succ r ih =>
    have hstep :
        rademacherSumPMF (r + 1) =
          (breDesign r).bind fun b ↦
            boolHalfPMF.map fun c ↦ radBoolSum r b + if c then (1 : ℤ) else -1 := by
      rw [rademacherSumPMF_succ, ih, PMF.bind_map]
      congr 1; ext b; dsimp only [Function.comp_def]
      rw [rademacherStepPMF_eq_map_bool, PMF.map_comp]; rfl
    rw [hstep]
    ext z
    rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    let e := Fin.snocEquiv (fun _ : Fin (r + 1) ↦ Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hrad : radBoolSum (r + 1) (e (c, b)) =
        radBoolSum r b + if c then (1 : ℤ) else -1 := by
      change radBoolSum (r + 1) (Fin.snoc b c) = _
      simp only [radBoolSum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hwt : breDesign (r + 1) (e (c, b)) = breDesign r b * boolHalfPMF c := by
      simp only [breDesign_apply, boolHalfPMF_apply]
      rw [pow_succ, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    rw [hrad, hwt]
    simp only [mul_ite, mul_zero]
    split_ifs <;> simp

/-- Finite support of `rademacherSumPMF r`:
any point with positive probability lies in `[-r, r]`. -/
theorem rademacherSumPMF_toReal_ne_zero_mem_Icc (r : ℕ) {x : ℤ}
    (hx : (rademacherSumPMF r x).toReal ≠ 0) :
    x ∈ Finset.Icc (-(r : ℤ)) r := by
  rw [rademacherSumPMF_eq_map_breDesign, PMF.map_apply, tsum_fintype] at hx
  by_contra hnot
  have hzero : ∀ a : Fin r → Bool, x ≠ radBoolSum r a :=
    fun a heq ↦ hnot (heq ▸ radBoolSum_mem_Icc r a)
  simp [hzero] at hx

private lemma rademacherSumPMF_tsum_eq_sum (r : ℕ) (g : ℤ → ℝ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * g u =
      ∑ u ∈ Finset.Icc (-(r : ℤ)) r, (rademacherSumPMF r u).toReal * g u := by
  refine tsum_eq_sum fun u hu ↦ ?_
  have hzero : (rademacherSumPMF r u).toReal = 0 := by
    by_contra hne
    exact hu (rademacherSumPMF_toReal_ne_zero_mem_Icc r hne)
  simp [hzero]

private lemma rademacherSumPMF_tsum_eq_breDesign (r : ℕ) (g : ℤ → ℝ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * g u =
      ∑ b : Fin r → Bool, (breDesign r b).toReal * g (radBoolSum r b) := by
  rw [rademacherSumPMF_tsum_eq_sum]
  have htoReal : ∀ u : ℤ, (rademacherSumPMF r u).toReal =
      ∑ b : Fin r → Bool, if radBoolSum r b = u then (breDesign r b).toReal else 0 := fun u ↦ by
    rw [rademacherSumPMF_eq_map_breDesign, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases heq : radBoolSum r b = u
      · simp [heq]
      · simp [heq, Ne.symm heq]
    · intro b _
      split_ifs <;> [exact PMF.apply_ne_top _ _; simp]
  calc ∑ u ∈ Finset.Icc (-(r : ℤ)) r, (rademacherSumPMF r u).toReal * g u
      = ∑ u ∈ Finset.Icc (-(r : ℤ)) r, ∑ b : Fin r → Bool,
          if radBoolSum r b = u then (breDesign r b).toReal * g u else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [htoReal u, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    _ = ∑ b : Fin r → Bool, ∑ u ∈ Finset.Icc (-(r : ℤ)) r,
          if u = radBoolSum r b then (breDesign r b).toReal * g (radBoolSum r b) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases heq : radBoolSum r b = u
        · subst heq; simp
        · simp [heq, Ne.symm heq]
    _ = ∑ b : Fin r → Bool, (breDesign r b).toReal * g (radBoolSum r b) :=
        Finset.sum_congr rfl fun b _ ↦ by simp [radBoolSum_mem_Icc r b]

private lemma rademacherSumPMF_tsum_one (r : ℕ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal = 1 := by
  have h1 : (fun u : ℤ ↦ (rademacherSumPMF r u).toReal) =
      fun u ↦ (rademacherSumPMF r u).toReal * (1 : ℝ) := by ext u; ring
  rw [h1, rademacherSumPMF_tsum_eq_breDesign]
  simp only [mul_one, breDesign_toReal_apply]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (by positivity)

/-- Stein's lemma for Rademacher sums in PMF form (`lemma:stein_rademacher_sums`). -/
theorem stein_rademacherSumPMF (r : ℕ) (f : ℝ → ℝ) :
    ∑' u : ℤ, (rademacherSumPMF (r + 1) u).toReal * ((u : ℝ) * f (u : ℝ)) =
      ((r + 1 : ℝ) / 2) *
        ∑' u : ℤ, (rademacherSumPMF r u).toReal * (f (u + 1 : ℝ) - f (u - 1 : ℝ)) := by
  rw [rademacherSumPMF_tsum_eq_breDesign (r + 1) (fun u ↦ (u : ℝ) * f (u : ℝ)),
    rademacherSumPMF_tsum_eq_breDesign r (fun u ↦ f (u + 1 : ℝ) - f (u - 1 : ℝ))]
  have hcast : ∀ (n : ℕ) (b : Fin n → Bool),
      (radBoolSum n b : ℝ) = ∑ i : Fin n, if b i then (1 : ℝ) else -1 := fun n b ↦ by
    simp only [radBoolSum, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by cases b i <;> simp
  have hlhs :
      ∑ b : Fin (r + 1) → Bool, (breDesign (r + 1) b).toReal *
          ((radBoolSum (r + 1) b : ℝ) * f (radBoolSum (r + 1) b : ℝ)) =
        ∑ i : Fin (r + 1), ∑ b : Fin (r + 1) → Bool, (breDesign (r + 1) b).toReal *
          ((if b i then (1 : ℝ) else -1) * f (radBoolSum (r + 1) b : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hcast (r + 1) b, Finset.sum_mul, Finset.mul_sum]
  rw [hlhs]
  have heach : ∀ i : Fin (r + 1),
      ∑ b : Fin (r + 1) → Bool, (breDesign (r + 1) b).toReal *
          ((if b i then (1 : ℝ) else -1) * f (radBoolSum (r + 1) b : ℝ)) =
        (1 / 2 : ℝ) * ∑ b' : Fin r → Bool, (breDesign r b').toReal *
          (f ((radBoolSum r b' : ℝ) + 1) - f ((radBoolSum r b' : ℝ) - 1)) := fun i ↦ by
    let e := Fin.insertNthEquiv (fun _ : Fin (r + 1) ↦ Bool) i
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Fintype.sum_bool]
    have hsum_step : ∀ c : Bool, (radBoolSum (r + 1) (e (c, b')) : ℝ) =
        (radBoolSum r b' : ℝ) + if c then 1 else -1 := fun c ↦ by
      simp only [e, Fin.insertNthEquiv_apply]
      rw [hcast, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove]
      rw [← hcast r b']
      cases c <;> simp <;> ring
    have hval : ∀ c : Bool, e (c, b') i = c := fun c ↦ by simp [e, Fin.insertNthEquiv_apply]
    have hwt : ∀ b : Fin (r + 1) → Bool,
        (breDesign (r + 1) b).toReal = (1 / 2 : ℝ) * (breDesign r b').toReal := fun b ↦ by
      rw [breDesign_toReal_apply, breDesign_toReal_apply, Nat.cast_succ, neg_add,
        zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    rw [hwt (e (true, b')), hwt (e (false, b')), hval true, hval false,
      hsum_step true, hsum_step false]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ heach i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Mean of a Rademacher sum: `E[U_r] = 0`. -/
theorem rademacherSumPMF_first_moment (r : ℕ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * (u : ℝ) = 0 := by
  cases r with
  | zero => rw [rademacherSumPMF_tsum_eq_sum]; simp
  | succ r => simpa using stein_rademacherSumPMF r (fun _ ↦ (1 : ℝ))

/-- Second moment of a Rademacher sum: `E[U_r^2] = r`. -/
theorem rademacherSumPMF_second_moment (r : ℕ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * (u : ℝ) ^ 2 = r := by
  cases r with
  | zero => rw [rademacherSumPMF_tsum_eq_sum]; simp
  | succ r =>
    have h := stein_rademacherSumPMF r id
    have h1 : ∀ u : ℤ, ((u : ℝ) * id (u : ℝ)) = (u : ℝ) ^ 2 := fun u ↦ by simp [pow_two]
    have h2 : ∀ u : ℤ, (id (u + 1 : ℝ) - id (u - 1 : ℝ)) = 2 := fun u ↦ by simp; ring
    simp_rw [h1, h2] at h
    rw [h, tsum_mul_right, rademacherSumPMF_tsum_one]
    push_cast; ring

/-- First absolute moment bound: `E[|U_r|] ≤ √r`. -/
theorem rademacherSumPMF_abs_moment_le (r : ℕ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * |(u : ℝ)| ≤ Real.sqrt r := by
  rw [rademacherSumPMF_tsum_eq_sum]
  let S := Finset.Icc (-(r : ℤ)) r
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun u ↦ Real.sqrt (rademacherSumPMF r u).toReal)
    (fun u ↦ Real.sqrt (rademacherSumPMF r u).toReal * |(u : ℝ)|)
  have hL :
      (∑ u ∈ S, Real.sqrt (rademacherSumPMF r u).toReal *
          (Real.sqrt (rademacherSumPMF r u).toReal * |(u : ℝ)|)) =
        ∑ u ∈ S, (rademacherSumPMF r u).toReal * |(u : ℝ)| :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hR1 : ∑ u ∈ S, Real.sqrt (rademacherSumPMF r u).toReal ^ 2 = 1 := by
    have hsum1 := rademacherSumPMF_tsum_one r
    have hpt : (fun u : ℤ ↦ (rademacherSumPMF r u).toReal) =
        fun u ↦ (rademacherSumPMF r u).toReal * 1 := by ext u; ring
    rw [hpt, rademacherSumPMF_tsum_eq_sum] at hsum1
    simp only [mul_one] at hsum1
    calc ∑ u ∈ S, Real.sqrt (rademacherSumPMF r u).toReal ^ 2
        = ∑ u ∈ S, (rademacherSumPMF r u).toReal :=
          Finset.sum_congr rfl fun u _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
      _ = 1 := hsum1
  have hR2 :
      ∑ u ∈ S, (Real.sqrt (rademacherSumPMF r u).toReal * |(u : ℝ)|) ^ 2 = r := by
    have hsum2 := rademacherSumPMF_second_moment r
    rw [rademacherSumPMF_tsum_eq_sum] at hsum2
    calc ∑ u ∈ S, (Real.sqrt (rademacherSumPMF r u).toReal * |(u : ℝ)|) ^ 2
        = ∑ u ∈ S, (rademacherSumPMF r u).toReal * (u : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
      _ = r := hsum2
  rw [hL, hR1, hR2, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

private lemma breDesign_map_eq_pi_rademacherMeasure (m : ℕ) :
    (breDesign m).toMeasure.map (fun (b : Fin m → Bool) i ↦ if b i then (1 : ℝ) else -1) =
      Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure) := by
  classical
  let Y : (Fin m → Bool) → (Fin m → ℝ) := fun b i ↦ if b i then 1 else -1
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hY_meas (MeasurableSet.univ_pi hs)]
  have hpre :
      Y ⁻¹' (Set.univ.pi s) = {b : Fin m → Bool | ∀ i, (if b i then (1 : ℝ) else -1) ∈ s i} := by
    ext b; simp [Y]
  rw [hpre, PMF.toMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hsum :
      ∑ b : Fin m → Bool, (if ∀ i : Fin m, (if b i then (1 : ℝ) else -1) ∈ s i then
          breDesign m b else 0) =
        ∑ b : Fin m → Bool, ∏ i : Fin m,
          (if (if b i then (1 : ℝ) else -1) ∈ s i then (2 : ℝ≥0∞)⁻¹ else 0) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb
    · rw [breDesign_apply, Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr (fun hna ↦
          absurd (hb i) hna), Finset.prod_const, Finset.card_fin, ENNReal.inv_pow]
    · push Not at hb
      rcases hb with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi)).symm
  rw [hsum, ← Fintype.prod_sum fun (i : Fin m) (c : Bool) ↦
    if (if c then (1 : ℝ) else -1) ∈ s i then (2 : ℝ≥0∞)⁻¹ else 0]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.rademacherMeasure_eq]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ (hs i), Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  have h12 : ((1 / 2 : NNReal) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, h12]
  simp only [Set.indicator_apply]
  split_ifs <;> simp [add_comm]

private lemma aestronglyMeasurable_pi_rademacher (m : ℕ) (G : (Fin m → ℝ) → ℝ) :
    AEStronglyMeasurable G
      (Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)) := by
  let Y : (Fin m → Bool) → (Fin m → ℝ) := fun b i ↦ if b i then 1 else -1
  let S : Finset (Fin m → ℝ) := Finset.univ.image Y
  let μpi := Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)
  let G0 : (Fin m → ℝ) → ℝ := ∑ w ∈ S, ({w} : Set (Fin m → ℝ)).indicator (fun _ ↦ G w)
  have hG0_sm : StronglyMeasurable G0 :=
    Finset.stronglyMeasurable_sum S fun w _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton w)
  have hcompl : μpi (S : Set (Fin m → ℝ))ᶜ = 0 := by
    dsimp only [μpi]
    rw [← breDesign_map_eq_pi_rademacherMeasure m]
    have hY_meas : Measurable Y := measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
    have hmeas_set : MeasurableSet (S : Set (Fin m → ℝ))ᶜ := S.measurableSet.compl
    rw [Measure.map_apply hY_meas hmeas_set]
    have hempty : Y ⁻¹' (S : Set (Fin m → ℝ))ᶜ = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_image,
        Finset.mem_univ, true_and, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨b, rfl⟩
    rw [hempty, measure_empty]
  have hG_ae : G =ᵐ[μpi] G0 := by
    have hsub : {v : Fin m → ℝ | G v ≠ G0 v} ⊆ (S : Set (Fin m → ℝ))ᶜ := by
      intro v hv hvS
      apply hv
      dsimp only [G0]
      rw [Finset.sum_apply, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm)]
      · exact fun hvnot ↦ absurd (Finset.mem_coe.mp hvS) hvnot
    exact MeasureTheory.ae_iff.mpr (measure_mono_null hsub hcompl)
  exact hG0_sm.aestronglyMeasurable.congr hG_ae.symm

private lemma integral_pi_rademacher_eq_breDesign (m : ℕ) (G : (Fin m → ℝ) → ℝ) :
    ∫ v : Fin m → ℝ, G v ∂(Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure)) =
      ∑ b : Fin m → Bool, (breDesign m b).toReal * G (fun i ↦ if b i then 1 else -1) := by
  have hG_asm := aestronglyMeasurable_pi_rademacher m G
  rw [← breDesign_map_eq_pi_rademacherMeasure m] at hG_asm ⊢
  have hY_meas : Measurable (fun (b : Fin m → Bool) i ↦ if b i then (1 : ℝ) else -1) :=
    measurable_pi_iff.mpr fun _ ↦ Measurable.of_discrete
  rw [MeasureTheory.integral_map hY_meas.aemeasurable hG_asm, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Stein's lemma for i.i.d. Rademacher random variables (`lemma:stein_rademacher_sums`). -/
theorem stein_rademacher_sums {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (n : ℕ) (ε : Fin (n + 1) → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ε i))
    (hlaw : ∀ i, μ.map (ε i) = TauCeti.Probability.rademacherMeasure)
    (hind : ProbabilityTheory.iIndepFun ε μ) (f : ℝ → ℝ) :
    ∫ ω, (∑ i, ε i ω) * f (∑ i, ε i ω) ∂μ =
      ((n + 1 : ℝ) / 2) *
        (∫ ω, f ((∑ i : Fin n, ε i.castSucc ω) + 1) ∂μ -
          ∫ ω, f ((∑ i : Fin n, ε i.castSucc ω) - 1) ∂μ) := by
  let X : Ω → (Fin (n + 1) → ℝ) := fun ω i ↦ ε i ω
  have hX_meas : Measurable X := measurable_pi_iff.mpr hmeas
  have hmap_X :
      μ.map X = Measure.pi (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) := by
    rw [hind.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
    congr 1; exact funext hlaw
  let gL : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ (∑ i, v i) * f (∑ i, v i)
  have hL_int : ∫ ω, (∑ i, ε i ω) * f (∑ i, ε i ω) ∂μ =
      ∑ b : Fin (n + 1) → Bool, (breDesign (n + 1) b).toReal *
        ((radBoolSum (n + 1) b : ℝ) * f (radBoolSum (n + 1) b : ℝ)) := by
    change ∫ ω, gL (X ω) ∂μ = _
    have hasm : AEStronglyMeasurable gL (μ.map X) := by
      rw [hmap_X]; exact aestronglyMeasurable_pi_rademacher (n + 1) gL
    rw [← MeasureTheory.integral_map hX_meas.aemeasurable hasm, hmap_X,
      integral_pi_rademacher_eq_breDesign]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsum : (∑ i : Fin (n + 1), if b i then (1 : ℝ) else -1) = (radBoolSum (n + 1) b : ℝ) := by
      simp only [radBoolSum, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by cases b i <;> simp
    simp only [gL, hsum]
  have hR_int : ∀ (g : ℝ → ℝ),
      ∫ ω, g (∑ i : Fin n, ε i.castSucc ω) ∂μ =
        ∑ b : Fin n → Bool, (breDesign n b).toReal * g (radBoolSum n b : ℝ) := fun g ↦ by
    let gG : (Fin (n + 1) → ℝ) → ℝ := fun v ↦ g (∑ i : Fin n, v i.castSucc)
    change ∫ ω, gG (X ω) ∂μ = _
    have hasm : AEStronglyMeasurable gG (μ.map X) := by
      rw [hmap_X]; exact aestronglyMeasurable_pi_rademacher (n + 1) gG
    rw [← MeasureTheory.integral_map hX_meas.aemeasurable hasm, hmap_X,
      integral_pi_rademacher_eq_breDesign]
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Fintype.sum_bool]
    have hcast : ∀ c : Bool, (∑ i : Fin n, if e (c, b') i.castSucc then (1 : ℝ) else -1) =
        (radBoolSum n b' : ℝ) := fun c ↦ by
      simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc, radBoolSum, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by cases b' i <;> simp
    have hwt : ∀ c : Bool, (breDesign (n + 1) (e (c, b'))).toReal =
        (1 / 2 : ℝ) * (breDesign n b').toReal := fun _ ↦ by
      rw [breDesign_toReal_apply, breDesign_toReal_apply, Nat.cast_succ, neg_add,
        zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    simp only [gG, hcast, hwt]
    ring
  rw [hL_int, hR_int (fun x ↦ f (x + 1)), hR_int (fun x ↦ f (x - 1))]
  have hstein := stein_rademacherSumPMF n f
  rw [rademacherSumPMF_tsum_eq_breDesign (n + 1) (fun u ↦ (u : ℝ) * f (u : ℝ)),
    rademacherSumPMF_tsum_eq_breDesign n (fun u ↦ f (u + 1 : ℝ) - f (u - 1 : ℝ))] at hstein
  rw [hstein, ← Finset.sum_sub_distrib]
  refine congrArg (((n + 1 : ℝ) / 2) * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
  have heq1 : f (↑(radBoolSum n b) + 1 : ℝ) = f ((radBoolSum n b : ℝ) + 1) := rfl
  have heq2 : f (↑(radBoolSum n b) - 1 : ℝ) = f ((radBoolSum n b : ℝ) - 1) := rfl
  rw [heq1, heq2]; ring

/-! ### Part 2: Uniform $O(n^{-3/2})$ Bound and Second-Order Minimax Upper Bound -/

private lemma secondOrderObsPMF_tsum_eq (n : ℕ) (p : SignedPoint n) (F : ℤ → ℝ) :
    ∑' x : ℤ, (secondOrderObsPMF p x).toReal * F x =
      ∑' u : ℤ, (rademacherSumPMF p.r u).toReal * F (p.theta + u) := by
  have hpmf : ∀ x : ℤ, secondOrderObsPMF p x = rademacherSumPMF p.r (x - p.theta) := fun x ↦ by
    rw [secondOrderObsPMF_def, PMF.map_apply]
    refine (tsum_congr fun u ↦ ?_).trans (tsum_ite_eq _ _)
    split_ifs <;> first | rfl | omega
  simp_rw [hpmf]
  refine ((Equiv.addLeft p.theta).tsum_eq
      (fun x ↦ (rademacherSumPMF p.r (x - p.theta)).toReal * F x)).symm.trans ?_
  refine tsum_congr fun u ↦ ?_
  change (rademacherSumPMF p.r (p.theta + u - p.theta)).toReal * F (p.theta + u) = _
  rw [add_sub_cancel_left]

private lemma rademacherSumPMF_summable_mul (r : ℕ) (g : ℤ → ℝ) :
    Summable (fun u : ℤ ↦ (rademacherSumPMF r u).toReal * g u) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(r : ℤ)) r) fun u hu ↦ ?_
  have h0 : (rademacherSumPMF r u).toReal = 0 := by
    by_contra hne
    exact hu (rademacherSumPMF_toReal_ne_zero_mem_Icc r hne)
  simp [h0]

private lemma rademacherSumPMF_tsum_const_mul (r : ℕ) (c : ℝ) (g : ℤ → ℝ) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * (c * g u) =
      c * ∑' u : ℤ, (rademacherSumPMF r u).toReal * g u := by
  rw [← tsum_mul_left]
  exact tsum_congr fun u ↦ by ring

private lemma rademacherSumPMF_sq_error_bound (r : ℕ) (tθ a : ℝ) (ha : 0 < a)
    (Lsq : NNReal) (hLip : LipschitzWith Lsq (fun t : ℝ ↦ airyShrinkage t ^ 2)) :
    ∑' u : ℤ, (rademacherSumPMF r u).toReal * airyShrinkage (tθ + (u : ℝ) / a) ^ 2 ≤
      airyShrinkage tθ ^ 2 + (Lsq : ℝ) * (Real.sqrt r / a) := by
  have hs1 := rademacherSumPMF_summable_mul r (fun u ↦ airyShrinkage (tθ + (u : ℝ) / a) ^ 2)
  have hs2 := rademacherSumPMF_summable_mul r (fun _ ↦ airyShrinkage tθ ^ 2)
  have hs3 := rademacherSumPMF_summable_mul r (fun u ↦ (Lsq : ℝ) * (|(u : ℝ)| / a))
  have hconst : ∑' u : ℤ, (rademacherSumPMF r u).toReal * airyShrinkage tθ ^ 2 =
      airyShrinkage tθ ^ 2 := by
    rw [tsum_mul_right, rademacherSumPMF_tsum_one, one_mul]
  have hdiff :
      ∑' u : ℤ, (rademacherSumPMF r u).toReal * airyShrinkage (tθ + (u : ℝ) / a) ^ 2 -
        airyShrinkage tθ ^ 2 =
      ∑' u : ℤ, (rademacherSumPMF r u).toReal *
        (airyShrinkage (tθ + (u : ℝ) / a) ^ 2 - airyShrinkage tθ ^ 2) := by
    conv_lhs => rw [← hconst, ← hs1.tsum_sub hs2]
    exact tsum_congr fun u ↦ by ring
  have hle :
      ∑' u : ℤ, (rademacherSumPMF r u).toReal *
          (airyShrinkage (tθ + (u : ℝ) / a) ^ 2 - airyShrinkage tθ ^ 2) ≤
        ∑' u : ℤ, (rademacherSumPMF r u).toReal * ((Lsq : ℝ) * (|(u : ℝ)| / a)) := by
    refine ((hs1.sub hs2).congr fun u ↦ by ring).tsum_le_tsum (fun u ↦ ?_) hs3
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hd := hLip.dist_le_mul (tθ + (u : ℝ) / a) tθ
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_div, abs_of_pos ha] at hd
    exact (le_abs_self _).trans hd
  have hlin :
      ∑' u : ℤ, (rademacherSumPMF r u).toReal * ((Lsq : ℝ) * (|(u : ℝ)| / a)) =
        (Lsq : ℝ) / a * ∑' u : ℤ, (rademacherSumPMF r u).toReal * |(u : ℝ)| := by
    simp_rw [div_eq_mul_inv, ← mul_assoc]
    rw [← tsum_mul_left]
    exact tsum_congr fun u ↦ by ring
  have hmom := mul_le_mul_of_nonneg_left (rademacherSumPMF_abs_moment_le r)
    (div_nonneg Lsq.coe_nonneg ha.le)
  linarith [hdiff, hle, hlin,
    show ((Lsq : ℝ) / a) * Real.sqrt r = (Lsq : ℝ) * (Real.sqrt r / a) by ring]

private lemma rademacherSumPMF_stein_deriv_bound (r : ℕ) (tθ a : ℝ) (ha : 0 < a)
    (Ld : NNReal) (hLip : LipschitzWith Ld (deriv airyShrinkage)) :
    -(∑' u : ℤ, (rademacherSumPMF r u).toReal * ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a))) ≤
      -((r : ℝ) / a) * deriv airyShrinkage tθ +
        (r : ℝ) / a ^ 2 * ((Ld : ℝ) * (Real.sqrt r + 1)) := by
  cases r with
  | zero =>
    have h0 : ∑' u : ℤ, (rademacherSumPMF 0 u).toReal *
        ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)) = 0 := by
      rw [rademacherSumPMF_tsum_eq_sum]; simp
    rw [h0]; simp
  | succ r' =>
    have hstein := stein_rademacherSumPMF r' (fun x ↦ airyShrinkage (tθ + x / a))
    have hftc : ∀ u : ℤ,
        airyShrinkage (tθ + (u + 1 : ℝ) / a) - airyShrinkage (tθ + (u - 1 : ℝ) / a) =
          a⁻¹ * ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) := fun u ↦ by
      let g : ℝ → ℝ := fun s ↦ airyShrinkage (tθ + ((u : ℝ) + s) / a)
      have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt g (a⁻¹ * deriv airyShrinkage (tθ + ((u : ℝ) + s) / a)) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ tθ + ((u : ℝ) + x) / a) a⁻¹ s := by
          have hd := (((hasDerivAt_id s).const_add (u : ℝ)).div_const a).const_add tθ
          simpa [div_eq_mul_inv] using hd
        exact ((differentiable_airyShrinkage _).hasDerivAt.comp s hlin).congr_deriv (by ring)
      have hint : IntervalIntegrable
          (fun s ↦ a⁻¹ * deriv airyShrinkage (tθ + ((u : ℝ) + s) / a)) volume (-1) 1 :=
        (continuous_const.mul (continuous_deriv_airyShrinkage.comp (continuous_const.add
          ((continuous_const.add continuous_id).div_const a)))).intervalIntegrable (-1) 1
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have he2 : g (-1) = airyShrinkage (tθ + (u - 1 : ℝ) / a) := by dsimp only [g]; ring_nf
      change g 1 - airyShrinkage (tθ + (u - 1 : ℝ) / a) = _
      rw [← he2, ← hsub, intervalIntegral.integral_const_mul]
    have hstein2 :
        ∑' u : ℤ, (rademacherSumPMF (r' + 1) u).toReal *
            ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)) =
          ((r' + 1 : ℝ) / (2 * a)) * ∑' u : ℤ, (rademacherSumPMF r' u).toReal *
            ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) := by
      rw [hstein]
      simp_rw [hftc, rademacherSumPMF_tsum_const_mul]
      ring
    have hint_diff : ∀ u : ℤ,
        |(∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a)) -
            2 * deriv airyShrinkage tθ| ≤
          2 * ((Ld : ℝ) / a * (|(u : ℝ)| + 1)) := fun u ↦ by
      have h2 : 2 * deriv airyShrinkage tθ = ∫ _s in (-1 : ℝ)..1, deriv airyShrinkage tθ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hint1 : IntervalIntegrable
          (fun s ↦ deriv airyShrinkage (tθ + ((u : ℝ) + s) / a)) volume (-1) 1 :=
        (continuous_deriv_airyShrinkage.comp (continuous_const.add
          ((continuous_const.add continuous_id).div_const a))).intervalIntegrable (-1) 1
      have hint2 : IntervalIntegrable (fun _s : ℝ ↦ deriv airyShrinkage tθ) volume (-1) 1 :=
        intervalIntegrable_const
      rw [h2, ← intervalIntegral.integral_sub hint1 hint2]
      calc |∫ s in (-1 : ℝ)..1,
              (deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) - deriv airyShrinkage tθ)|
          ≤ ∫ s in (-1 : ℝ)..1,
              |deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) - deriv airyShrinkage tθ| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _s in (-1 : ℝ)..1, (Ld : ℝ) / a * (|(u : ℝ)| + 1) := by
            refine intervalIntegral.integral_mono_on (by norm_num) (hint1.sub hint2).abs
              intervalIntegrable_const fun s hs ↦ ?_
            have hd := hLip.dist_le_mul (tθ + ((u : ℝ) + s) / a) tθ
            rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_div, abs_of_pos ha] at hd
            have htri : |(u : ℝ) + s| ≤ |(u : ℝ)| + 1 :=
              (abs_add_le (u : ℝ) s).trans (add_le_add le_rfl (abs_le.mpr hs))
            calc |deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) - deriv airyShrinkage tθ|
                ≤ (Ld : ℝ) * (|(u : ℝ) + s| / a) := hd
              _ = (Ld : ℝ) / a * |(u : ℝ) + s| := by ring
              _ ≤ (Ld : ℝ) / a * (|(u : ℝ)| + 1) :=
                  mul_le_mul_of_nonneg_left htri (div_nonneg Ld.coe_nonneg ha.le)
        _ = 2 * ((Ld : ℝ) / a * (|(u : ℝ)| + 1)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hs_int := rademacherSumPMF_summable_mul r'
      (fun u ↦ ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a))
    have hs_const := rademacherSumPMF_summable_mul r' (fun _ ↦ 2 * deriv airyShrinkage tθ)
    have hs_bnd := rademacherSumPMF_summable_mul r'
      (fun u ↦ 2 * ((Ld : ℝ) / a * (|(u : ℝ)| + 1)))
    have hconst_sum : ∑' u : ℤ, (rademacherSumPMF r' u).toReal * (2 * deriv airyShrinkage tθ) =
        2 * deriv airyShrinkage tθ := by
      rw [tsum_mul_right, rademacherSumPMF_tsum_one, one_mul]
    have havg :
        2 * deriv airyShrinkage tθ -
            ∑' u : ℤ, (rademacherSumPMF r' u).toReal *
              ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) ≤
          2 * ((Ld : ℝ) / a * (Real.sqrt r' + 1)) := by
      rw [← hconst_sum, ← hs_const.tsum_sub hs_int]
      have h1 :
          ∑' u : ℤ, ((rademacherSumPMF r' u).toReal * (2 * deriv airyShrinkage tθ) -
              (rademacherSumPMF r' u).toReal *
                ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a)) ≤
            ∑' u : ℤ, (rademacherSumPMF r' u).toReal *
              (2 * ((Ld : ℝ) / a * (|(u : ℝ)| + 1))) := by
        refine (hs_const.sub hs_int).tsum_le_tsum (fun u ↦ ?_) hs_bnd
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← neg_sub]
        exact (neg_le_abs _).trans (hint_diff u)
      have h2 :
          ∑' u : ℤ, (rademacherSumPMF r' u).toReal * (2 * ((Ld : ℝ) / a * (|(u : ℝ)| + 1))) =
            2 * ((Ld : ℝ) / a) * (∑' u : ℤ, (rademacherSumPMF r' u).toReal * |(u : ℝ)| + 1) := by
        have hs_abs := rademacherSumPMF_summable_mul r' (fun u ↦ |(u : ℝ)|)
        have hs_1 := rademacherSumPMF_summable_mul r' (fun _ ↦ (1 : ℝ))
        simp_rw [← mul_assoc (2 : ℝ) ((Ld : ℝ) / a)]
        rw [rademacherSumPMF_tsum_const_mul r' (2 * ((Ld : ℝ) / a)) (fun u ↦ |(u : ℝ)| + 1)]
        congr 1
        simp_rw [mul_add]
        rw [hs_abs.tsum_add hs_1]
        simp only [mul_one, rademacherSumPMF_tsum_one]
      have h3 : 2 * ((Ld : ℝ) / a) * (∑' u : ℤ, (rademacherSumPMF r' u).toReal * |(u : ℝ)| + 1) ≤
          2 * ((Ld : ℝ) / a * (Real.sqrt r' + 1)) := by
        have hc : 0 ≤ 2 * ((Ld : ℝ) / a) := by positivity
        nlinarith [rademacherSumPMF_abs_moment_le r']
      exact h1.trans (h2.trans_le h3)
    have hsqrt_le : Real.sqrt (r' : ℝ) ≤ Real.sqrt ((r' + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ r')
    have hcoeff : 0 ≤ ((r' + 1 : ℕ) : ℝ) / (2 * a) := by positivity
    rw [hstein2]
    have hr_cast : ((r' + 1 : ℕ) : ℝ) = (r' + 1 : ℝ) := by push_cast; ring
    rw [hr_cast] at hcoeff ⊢
    have hmul := mul_le_mul_of_nonneg_left havg hcoeff
    have heqL : ((r' + 1 : ℝ) / (2 * a)) * (2 * deriv airyShrinkage tθ -
        ∑' u : ℤ, (rademacherSumPMF r' u).toReal *
          ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a)) =
      ((r' + 1 : ℝ) / a) * deriv airyShrinkage tθ -
        ((r' + 1 : ℝ) / (2 * a)) * ∑' u : ℤ, (rademacherSumPMF r' u).toReal *
          ∫ s in (-1 : ℝ)..1, deriv airyShrinkage (tθ + ((u : ℝ) + s) / a) := by
      field_simp [ha.ne']
    have heqR : ((r' + 1 : ℝ) / (2 * a)) * (2 * ((Ld : ℝ) / a * (Real.sqrt r' + 1))) =
        (r' + 1 : ℝ) / a ^ 2 * ((Ld : ℝ) * (Real.sqrt r' + 1)) := by field_simp [ha.ne']
    rw [heqL, heqR] at hmul
    have hmono : (r' + 1 : ℝ) / a ^ 2 * ((Ld : ℝ) * (Real.sqrt r' + 1)) ≤
        (r' + 1 : ℝ) / a ^ 2 * ((Ld : ℝ) * (Real.sqrt (r' + 1 : ℝ) + 1)) := by
      rw [← hr_cast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) Ld.coe_nonneg)
        (by positivity)
    linarith

private lemma secondOrderRisk_airyEstimator_intermediate (n : ℕ) (hn : 1 ≤ n)
    (p : SignedPoint n) (Lsq Ld : NNReal)
    (hLsq : LipschitzWith Lsq (fun t : ℝ ↦ airyShrinkage t ^ 2))
    (hLd : LipschitzWith Ld (deriv airyShrinkage)) :
    let a : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
    let tθ : ℝ := (p.theta : ℝ) / a
    secondOrderRisk n (airyEstimator n) p ≤
      (p.r : ℝ) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / (n : ℝ) ^ (1 / 3 : ℝ)) +
        airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) +
        ((Lsq : ℝ) + 4 * (Ld : ℝ)) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  intro a tθ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  have hr_le_n : (p.r : ℝ) ≤ n := by exact_mod_cast p.r_le
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr_sqrt_le' : Real.sqrt (p.r : ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt hr_le_n
  have hr_sqrt_le : Real.sqrt (p.r : ℝ) + 1 ≤ 2 * Real.sqrt n := by linarith
  rw [secondOrderRisk_def, secondOrderObsPMF_tsum_eq]
  have hexpand : ∀ u : ℤ,
      (airyEstimator n ((p.theta + u : ℤ) : ℝ) - (p.theta : ℝ) / n) ^ 2 =
        (1 / (n : ℝ) ^ 2) * (u : ℝ) ^ 2 +
          (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * airyShrinkage (tθ + (u : ℝ) / a) ^ 2 +
          (-2 * (n : ℝ) ^ (-5 / 3 : ℝ)) * ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)) := fun u ↦ by
    rw [airyEstimator_def]
    have harg : ((p.theta + u : ℤ) : ℝ) / a = tθ + (u : ℝ) / a := by
      dsimp only [tθ]; push_cast; ring
    have hpow43 : (1 / (n : ℝ) ^ (4 / 3 : ℝ)) = ((n : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 := by
      rw [one_div, ← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num
    have hpow53 : (n : ℝ) ^ (-5 / 3 : ℝ) = (n : ℝ) ^ (-2 / 3 : ℝ) / n := by
      rw [show (-5 / 3 : ℝ) = -2 / 3 + (-1 : ℝ) by norm_num, Real.rpow_add hn_pos,
        Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [harg, hpow43, hpow53]; push_cast; ring
  simp_rw [hexpand]
  have hs1 := rademacherSumPMF_summable_mul p.r (fun u ↦ (1 / (n : ℝ) ^ 2) * (u : ℝ) ^ 2)
  have hs2 := rademacherSumPMF_summable_mul p.r
    (fun u ↦ (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * airyShrinkage (tθ + (u : ℝ) / a) ^ 2)
  have hs3 := rademacherSumPMF_summable_mul p.r
    (fun u ↦ (-2 * (n : ℝ) ^ (-5 / 3 : ℝ)) * ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)))
  have hsplit :
      (∑' u : ℤ, (rademacherSumPMF p.r u).toReal *
          ((1 / (n : ℝ) ^ 2) * (u : ℝ) ^ 2 +
            (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * airyShrinkage (tθ + (u : ℝ) / a) ^ 2 +
            (-2 * (n : ℝ) ^ (-5 / 3 : ℝ)) * ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)))) =
        (1 / (n : ℝ) ^ 2) * (∑' u : ℤ, (rademacherSumPMF p.r u).toReal * (u : ℝ) ^ 2) +
        (1 / (n : ℝ) ^ (4 / 3 : ℝ)) *
          (∑' u : ℤ, (rademacherSumPMF p.r u).toReal * airyShrinkage (tθ + (u : ℝ) / a) ^ 2) +
        (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) *
          (-(∑' u : ℤ, (rademacherSumPMF p.r u).toReal *
            ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)))) := by
    simp_rw [mul_add]
    rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2,
      rademacherSumPMF_tsum_const_mul, rademacherSumPMF_tsum_const_mul,
      rademacherSumPMF_tsum_const_mul]
    ring
  rw [hsplit, rademacherSumPMF_second_moment]
  have hb2 := rademacherSumPMF_sq_error_bound p.r tθ a ha_pos Lsq hLsq
  have hb3 := rademacherSumPMF_stein_deriv_bound p.r tθ a ha_pos Ld hLd
  have hterm2 :
      (1 / (n : ℝ) ^ (4 / 3 : ℝ)) *
          (∑' u : ℤ, (rademacherSumPMF p.r u).toReal * airyShrinkage (tθ + (u : ℝ) / a) ^ 2) ≤
        airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) + (Lsq : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ 1 / (n : ℝ) ^ (4 / 3 : ℝ))
    have hpow : (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * (Real.sqrt n / a) = (n : ℝ) ^ (-3 / 2 : ℝ) := by
      dsimp only [a]
      rw [one_div, div_eq_mul_inv (Real.sqrt n) ((n : ℝ) ^ (2 / 3 : ℝ)), Real.sqrt_eq_rpow,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have hrem2 : (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * ((Lsq : ℝ) * (Real.sqrt p.r / a)) ≤
        (Lsq : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      calc (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * ((Lsq : ℝ) * (Real.sqrt p.r / a))
          ≤ (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * ((Lsq : ℝ) * (Real.sqrt n / a)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr_sqrt_le' ha_pos.le)
                Lsq.coe_nonneg) (by positivity)
        _ = (Lsq : ℝ) * ((1 / (n : ℝ) ^ (4 / 3 : ℝ)) * (Real.sqrt n / a)) := by ring
        _ = (Lsq : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by rw [hpow]
    calc (1 / (n : ℝ) ^ (4 / 3 : ℝ)) *
          (∑' u : ℤ, (rademacherSumPMF p.r u).toReal * airyShrinkage (tθ + (u : ℝ) / a) ^ 2)
        ≤ (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * (airyShrinkage tθ ^ 2 + (Lsq : ℝ) * (Real.sqrt p.r / a)) :=
          hm
      _ = airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) +
            (1 / (n : ℝ) ^ (4 / 3 : ℝ)) * ((Lsq : ℝ) * (Real.sqrt p.r / a)) := by ring
      _ ≤ airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) + (Lsq : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) :=
          add_le_add le_rfl hrem2
  have hterm3 :
      (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) *
          (-(∑' u : ℤ, (rademacherSumPMF p.r u).toReal *
            ((u : ℝ) * airyShrinkage (tθ + (u : ℝ) / a)))) ≤
        -((p.r : ℝ) / (n : ℝ) ^ 2) * (2 * deriv airyShrinkage tθ / (n : ℝ) ^ (1 / 3 : ℝ)) +
          4 * (Ld : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ 2 * (n : ℝ) ^ (-5 / 3 : ℝ))
    have hmain : (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) * (-((p.r : ℝ) / a) * deriv airyShrinkage tθ) =
        -((p.r : ℝ) / (n : ℝ) ^ 2) * (2 * deriv airyShrinkage tθ / (n : ℝ) ^ (1 / 3 : ℝ)) := by
      have hpow : (n : ℝ) ^ (-5 / 3 : ℝ) / a = (n : ℝ) ^ (-2 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp only [a]
        rw [div_eq_mul_inv ((n : ℝ) ^ (-5 / 3 : ℝ)), div_eq_mul_inv ((n : ℝ) ^ (-2 : ℝ)),
          ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      have h2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_neg hn_pos.le]; norm_num
      calc (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) * (-((p.r : ℝ) / a) * deriv airyShrinkage tθ)
          = -2 * (p.r : ℝ) * ((n : ℝ) ^ (-5 / 3 : ℝ) / a) * deriv airyShrinkage tθ := by ring
        _ = -2 * (p.r : ℝ) * ((n : ℝ) ^ (-2 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) *
              deriv airyShrinkage tθ := by rw [hpow]
        _ = -((p.r : ℝ) / (n : ℝ) ^ 2) * (2 * deriv airyShrinkage tθ / (n : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [h2]; ring
    have hpow3 : (n : ℝ) ^ (-5 / 3 : ℝ) * ((n : ℝ) / a ^ 2 * Real.sqrt n) =
        (n : ℝ) ^ (-3 / 2 : ℝ) := by
      dsimp only [a]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv (n : ℝ) (((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have hrem3 : (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) *
          ((p.r : ℝ) / a ^ 2 * ((Ld : ℝ) * (Real.sqrt p.r + 1))) ≤
        4 * (Ld : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      have hfac1 : (p.r : ℝ) / a ^ 2 ≤ (n : ℝ) / a ^ 2 :=
        div_le_div_of_nonneg_right hr_le_n (by positivity)
      have hfac2 : (Ld : ℝ) * (Real.sqrt p.r + 1) ≤ (Ld : ℝ) * (2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hr_sqrt_le Ld.coe_nonneg
      calc (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) *
              ((p.r : ℝ) / a ^ 2 * ((Ld : ℝ) * (Real.sqrt p.r + 1)))
          ≤ (2 * (n : ℝ) ^ (-5 / 3 : ℝ)) *
              ((n : ℝ) / a ^ 2 * ((Ld : ℝ) * (2 * Real.sqrt n))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) (by positivity)
        _ = 4 * (Ld : ℝ) * ((n : ℝ) ^ (-5 / 3 : ℝ) * ((n : ℝ) / a ^ 2 * Real.sqrt n)) := by ring
        _ = 4 * (Ld : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by rw [hpow3]
    linarith [hm, hmain, hrem3]
  linarith [hterm2, hterm3,
    show (1 / (n : ℝ) ^ 2) * (p.r : ℝ) -
        ((p.r : ℝ) / (n : ℝ) ^ 2) * (2 * deriv airyShrinkage tθ / (n : ℝ) ^ (1 / 3 : ℝ)) =
      (p.r : ℝ) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / (n : ℝ) ^ (1 / 3 : ℝ)) by ring]

private lemma secondOrderRisk_airyEstimator_main_bound (n : ℕ) (hn : 1 ≤ n) (p : SignedPoint n)
    (K : ℝ) (hK_pos : 0 < K)
    (hbd : ∀ t : ℝ, |airyShrinkage t| ≤ K * (1 + Real.sqrt |t|) ∧
      |deriv airyShrinkage t| ≤ K / (1 + Real.sqrt |t|)) :
    let b : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
    let tθ : ℝ := (p.theta : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
    let C_small : ℝ :=
      (1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst) * (2 * K) ^ (9 / 2 : ℝ)
    (p.r : ℝ) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / b) +
        airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) ≤
      1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) +
        max (2 * K) C_small * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  intro b tθ C_small
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hn_pos _
  have hb_ge1 : 1 ≤ b := Real.one_le_rpow hn_ge1 (by norm_num)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  have ha_eq_b2 : a = b ^ 2 := by
    dsimp only [a, b]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hn_eq_b3 : (n : ℝ) = b ^ 3 := by
    dsimp only [b]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]; simp
  have hn43_eq_b4 : (n : ℝ) ^ (4 / 3 : ℝ) = b ^ 4 := by
    dsimp only [b]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hn53_eq_b5 : (n : ℝ) ^ (5 / 3 : ℝ) = b ^ 5 := by
    dsimp only [b]; rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hn2_eq_b6 : (n : ℝ) ^ 2 = b ^ 6 := by rw [hn_eq_b3]; ring
  have htθ_le : |tθ| ≤ b := by
    have habs_le : |p.theta| ≤ (n : ℤ) := by
      have := p.abs_add_le; have _ : (0 : ℤ) ≤ p.r := Int.natCast_nonneg _; omega
    have habs_real : |(p.theta : ℝ)| ≤ (n : ℝ) := by exact_mod_cast habs_le
    calc |tθ| = |(p.theta : ℝ)| / a := by dsimp only [tθ, a]; rw [abs_div, abs_of_pos ha_pos]
      _ ≤ (n : ℝ) / a := div_le_div_of_nonneg_right habs_real ha_pos.le
      _ = b := by rw [hn_eq_b3, ha_eq_b2]; field_simp [hb_pos.ne']
  have hd_bd : |deriv airyShrinkage tθ| ≤ K :=
    (hbd tθ).2.trans (div_le_self hK_pos.le (by linarith [Real.sqrt_nonneg |tθ|]))
  rcases le_or_gt (2 * K) b with hn_large | hn_small
  · have hfactor_nonneg : 0 ≤ 1 - 2 * deriv airyShrinkage tθ / b := by
      have hdiv_le : 2 * deriv airyShrinkage tθ / b ≤ 1 := by
        rw [div_le_one hb_pos]
        have h1 : deriv airyShrinkage tθ ≤ K := (le_abs_self _).trans hd_bd
        linarith only [h1, hn_large]
      linarith only [hdiv_le]
    have hr_le_sub : (p.r : ℝ) ≤ (n : ℝ) - |(p.theta : ℝ)| := by
      have hreal : |(p.theta : ℝ)| + (p.r : ℝ) ≤ (n : ℝ) := by exact_mod_cast p.abs_add_le
      linarith only [hreal]
    have hstep1 :
        (p.r : ℝ) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / b) ≤
          ((n : ℝ) - |(p.theta : ℝ)|) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / b) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr_le_sub (by positivity))
        hfactor_nonneg
    have halg :
        ((n : ℝ) - |(p.theta : ℝ)|) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / b) +
          airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) =
        1 / (n : ℝ) +
          (airyShrinkage tθ ^ 2 - 2 * deriv airyShrinkage tθ - |tθ|) / (n : ℝ) ^ (4 / 3 : ℝ) +
          2 * |tθ| * deriv airyShrinkage tθ / (n : ℝ) ^ (5 / 3 : ℝ) := by
      have hthet : |(p.theta : ℝ)| = |tθ| * a := by
        dsimp only [tθ, a]; rw [abs_div, abs_of_pos ha_pos, div_mul_cancel₀ _ ha_pos.ne']
      rw [hthet, ha_eq_b2, hn43_eq_b4, hn53_eq_b5, hn2_eq_b6, hn_eq_b3]
      field_simp [hb_pos.ne']; ring
    have hcross : 2 * |tθ| * deriv airyShrinkage tθ / (n : ℝ) ^ (5 / 3 : ℝ) ≤
        2 * K * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      have hquot : |tθ| / (1 + Real.sqrt |tθ|) ≤ Real.sqrt |tθ| := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.mul_self_sqrt (abs_nonneg tθ), Real.sqrt_nonneg |tθ|]
      have hnum_le : 2 * |tθ| * deriv airyShrinkage tθ ≤ 2 * K * Real.sqrt b := by
        have h1 : 2 * |tθ| * deriv airyShrinkage tθ ≤ 2 * |tθ| * |deriv airyShrinkage tθ| := by
          nlinarith [le_abs_self (deriv airyShrinkage tθ), abs_nonneg tθ]
        have h2 : |tθ| * |deriv airyShrinkage tθ| ≤ K * Real.sqrt |tθ| := by
          calc |tθ| * |deriv airyShrinkage tθ|
              ≤ |tθ| * (K / (1 + Real.sqrt |tθ|)) :=
                mul_le_mul_of_nonneg_left (hbd tθ).2 (abs_nonneg _)
            _ = K * (|tθ| / (1 + Real.sqrt |tθ|)) := by ring
            _ ≤ K * Real.sqrt |tθ| := mul_le_mul_of_nonneg_left hquot hK_pos.le
        have h3 : Real.sqrt |tθ| ≤ Real.sqrt b := Real.sqrt_le_sqrt htθ_le
        nlinarith
      have hpow : Real.sqrt b / (n : ℝ) ^ (5 / 3 : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := by
        dsimp only [b]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc 2 * |tθ| * deriv airyShrinkage tθ / (n : ℝ) ^ (5 / 3 : ℝ)
          ≤ 2 * K * Real.sqrt b / (n : ℝ) ^ (5 / 3 : ℝ) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 2 * K * (Real.sqrt b / (n : ℝ) ^ (5 / 3 : ℝ)) := by ring
        _ = 2 * K * (n : ℝ) ^ (-3 / 2 : ℝ) := by rw [hpow]
    have hmax : 2 * K * (n : ℝ) ^ (-3 / 2 : ℝ) ≤
        max (2 * K) C_small * (n : ℝ) ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    rw [airyShrinkage_ode tθ] at halg
    have hdiv_neg : -airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) =
        -(airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)) := by ring
    linarith only [hstep1, halg, hcross, hmax, hdiv_neg]
  · have htθ_small : |tθ| ≤ 2 * K := htθ_le.trans hn_small.le
    have h_one_le : (1 : ℝ) ≤ (2 * K) ^ (9 / 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      have hbr : b ^ (9 / 2 : ℝ) ≤ (2 * K) ^ (9 / 2 : ℝ) :=
        Real.rpow_le_rpow hb_pos.le hn_small.le (by norm_num)
      have hpow_32 : b ^ (9 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
        dsimp only [b]; rw [← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      have h1_le_mul : 1 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos, show (3 / 2 : ℝ) + -3 / 2 = 0 by norm_num, Real.rpow_zero]
      exact h1_le_mul.trans (mul_le_mul_of_nonneg_right (hpow_32 ▸ hbr) (by positivity))
    have h_t1 : (p.r : ℝ) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / b) ≤ 1 + 2 * K := by
      have hr_div : (p.r : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hrn : (p.r : ℝ) ≤ n := by exact_mod_cast p.r_le
        nlinarith [hrn, hn_ge1]
      have hfac_bd : 1 - 2 * deriv airyShrinkage tθ / b ≤ 1 + 2 * K := by
        have hdiv : -deriv airyShrinkage tθ / b ≤ K := (div_le_self hK_pos.le hb_ge1).trans'
          (div_le_div_of_nonneg_right ((neg_le_abs _).trans hd_bd) hb_pos.le)
        linarith only [hdiv, show -deriv airyShrinkage tθ / b = -(deriv airyShrinkage tθ / b)
          by ring, show 2 * deriv airyShrinkage tθ / b = 2 * (deriv airyShrinkage tθ / b) by ring]
      exact (mul_le_mul_of_nonneg_left hfac_bd (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hr_div (by positivity)).trans_eq (one_mul _))
    have h_t2 : airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) ≤
        (K * (1 + Real.sqrt (2 * K))) ^ 2 := by
      have hsh_bd : |airyShrinkage tθ| ≤ K * (1 + Real.sqrt (2 * K)) := by
        have h1 := (hbd tθ).1; have h2 := Real.sqrt_le_sqrt htθ_small; nlinarith
      rw [← sq_abs (airyShrinkage tθ)]
      exact (div_le_self (sq_nonneg _) (Real.one_le_rpow hn_ge1 (by norm_num))).trans
        (pow_le_pow_left₀ (abs_nonneg _) hsh_bd 2)
    have h_t3 : airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) ≤ airyMinimaxConst :=
      div_le_self airyMinimaxConst_pos.le (Real.one_le_rpow hn_ge1 (by norm_num))
    have h_t4 : 0 ≤ 1 / (n : ℝ) := by positivity
    have hsum_le :
        (p.r : ℝ) / (n : ℝ) ^ 2 * (1 - 2 * deriv airyShrinkage tθ / b) +
            airyShrinkage tθ ^ 2 / (n : ℝ) ^ (4 / 3 : ℝ) -
          (1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ)) ≤
          1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst := by
      linarith only [h_t1, h_t2, h_t3, h_t4]
    have hCsmall :
        1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst ≤
          C_small * (n : ℝ) ^ (-3 / 2 : ℝ) := by
      have hpos_sum : 0 ≤ 1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst := by
        have := airyMinimaxConst_pos; positivity
      calc 1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst
          = (1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst) * 1 :=
            (mul_one _).symm
        _ ≤ (1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst) *
              ((2 * K) ^ (9 / 2 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h_one_le hpos_sum
        _ = C_small * (n : ℝ) ^ (-3 / 2 : ℝ) := by dsimp only [C_small]; ring
    have hmax : C_small * (n : ℝ) ^ (-3 / 2 : ℝ) ≤
        max (2 * K) C_small * (n : ℝ) ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith only [hsum_le, hCsmall, hmax]

/-- Uniform $O(n^{-3/2})$ second-order risk upper bound for `airyEstimator`
(`thm:second_order_minimax_risk_behavior_detailed_upper_bound`). -/
theorem secondOrderRisk_airyEstimator_uniform_bound :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ p : SignedPoint n,
      secondOrderRisk n (airyEstimator n) p ≤
        1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) + C * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  obtain ⟨Lsq, hLsq⟩ := exists_lipschitz_airyShrinkage_sq
  obtain ⟨Ld, hLd⟩ := exists_lipschitz_deriv_airyShrinkage
  obtain ⟨K, hK_pos, hbd⟩ := exists_airyShrinkage_bounds
  let C_small : ℝ :=
    (1 + 2 * K + (K * (1 + Real.sqrt (2 * K))) ^ 2 + airyMinimaxConst) * (2 * K) ^ (9 / 2 : ℝ)
  let C : ℝ := (Lsq : ℝ) + 4 * (Ld : ℝ) + max (2 * K) C_small + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (Lsq : ℝ) + 4 * (Ld : ℝ) := by positivity
    have h2 : 0 < max (2 * K) C_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    linarith only [h1, h2]
  refine ⟨C, hC_pos, fun n hn p ↦ ?_⟩
  have hinter := secondOrderRisk_airyEstimator_intermediate n hn p Lsq Ld hLsq hLd
  have hmain := secondOrderRisk_airyEstimator_main_bound n hn p K hK_pos hbd
  dsimp only at hinter hmain
  have hC_le :
      ((Lsq : ℝ) + 4 * (Ld : ℝ) + max (2 * K) C_small) * (n : ℝ) ^ (-3 / 2 : ℝ) ≤
        C * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [C]; linarith only
  linarith only [hinter, hmain, hC_le]

/-- Second-order minimax upper bound
(`thm:second_order_minimax_risk_behavior_detailed_upper_bound`). -/
theorem second_order_minimax_risk_upper_bound :
    ∃ rem : ℕ → ℝ,
      (rem =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (-4 / 3 : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n →
          (⨆ p : SignedPoint n, secondOrderRisk n (airyEstimator n) p) ≤
            1 / (n : ℝ) - airyMinimaxConst / (n : ℝ) ^ (4 / 3 : ℝ) + rem n := by
  obtain ⟨C, _, hC⟩ := secondOrderRisk_airyEstimator_uniform_bound
  refine ⟨fun n : ℕ ↦ C * (n : ℝ) ^ (-3 / 2 : ℝ), ?_, fun n hn ↦ ?_⟩
  · have h_tend : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-1 / 6 : ℝ)) Filter.atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ ↦ x ^ (-1 / 6 : ℝ)) Filter.atTop (𝓝 0) := by
        simp_rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num]
        exact tendsto_rpow_neg_atTop (by norm_num)
      have hcomp := (hpow.comp tendsto_natCast_atTop_atTop).const_mul C
      rwa [mul_zero] at hcomp
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
      exact absurd h0 (Real.rpow_pos_of_pos hn_pos _).ne'
    · refine h_tend.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
      have hdiv : (n : ℝ) ^ (-3 / 2 : ℝ) / (n : ℝ) ^ (-4 / 3 : ℝ) = (n : ℝ) ^ (-1 / 6 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
        congr 1; norm_num
      rw [mul_div_assoc, hdiv]
  · exact ciSup_le (hC n hn)

end Papers.arxiv_2608_13822
