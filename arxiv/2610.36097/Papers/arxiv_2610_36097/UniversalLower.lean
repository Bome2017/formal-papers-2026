module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.PushReverseInvariants

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite-Horizon and Universal Lower Bounds (`prop:universal-finite`, `thm:universal-lower`)

Formalization of prefix marginalization (`prPrefixWeight_marginal_prefix`), generating-function
binomial domination (`prPrefixWeight_b0Count_gf`, `prPrefixWeight_expected_inv_b0Count`), expected
slack and conditional-mean-zero bounds (`prExpected_slack_le`, `prExpected_linear_zero`),
Proposition `prop:universal-finite` (`universal_finite_lower_bound`), and the universal lower
bound of Theorem `thm:universal-lower` (`hasSmallLossCoeffFor_lower_bound`,
`universal_lower_coeff_bound`) from `arXiv:2610.36097v1` (`olo_paper_p_core.tex:22-36`,
`olo_paper_p_dependence.tex:77-309`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Prefix Marginalization, Generating Function, and Inverse Binomial Bound -/

section PrefixMarginals

/-- Marginalization of `prPrefixWeight N₀ p π₀ T` down to prefix length `k ≤ T`. -/
theorem prPrefixWeight_marginal_prefix {N₀ T k : ℕ} {p π₀ : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)))
    (hk : k ≤ T) (f : (Fin k → Bool × Bool × Fin N₀) → ℝ) :
    ∑ coins : Fin T → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ T coins * f (fun i : Fin k ↦ coins ⟨i.1, i.2.trans_le hk⟩) =
      ∑ sub : Fin k → Bool × Bool × Fin N₀, prPrefixWeight N₀ p π₀ k sub * f sub := by
  have hN1 : 1 ≤ N₀ := by have := (universalN0_bounds hp hT).1; rw [← hN₀] at this; omega
  have hne := fun m hm sub ↦ (prPrefixState_nonempty hp hT hN₀ m hm sub).2
  suffices hrec : ∀ (m : ℕ) (hkm : k ≤ m), m ≤ T →
      ∑ coins : Fin m → Bool × Bool × Fin N₀,
        prPrefixWeight N₀ p π₀ m coins * f (fun i : Fin k ↦ coins ⟨i.1, i.2.trans_le hkm⟩) =
        ∑ sub : Fin k → Bool × Bool × Fin N₀, prPrefixWeight N₀ p π₀ k sub * f sub from
    hrec T hk le_rfl
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => intro _; rfl
  | @succ m hkm ih =>
    intro hm1
    have hm : m ≤ T := Nat.le_of_succ_le hm1
    rw [Fintype.sum_equiv (finSnocEquiv m (Bool × Bool × Fin N₀)) _
      (fun q : (Fin m → Bool × Bool × Fin N₀) × (Bool × Bool × Fin N₀) ↦
        prPrefixWeight N₀ p π₀ m q.1 * prStepWeight N₀ p π₀ (prPrefixState N₀ p m q.1).1 q.2 *
          f (fun i : Fin k ↦ q.1 ⟨i.1, i.2.trans_le hkm⟩))
      (fun coins ↦ by rw [prPrefixWeight_succ, finSnocEquiv_apply]; rfl),
      Fintype.sum_prod_type]
    have hfactor (sub : Fin m → Bool × Bool × Fin N₀) :
        ∑ c, prPrefixWeight N₀ p π₀ m sub *
          prStepWeight N₀ p π₀ (prPrefixState N₀ p m sub).1 c *
          f (fun i : Fin k ↦ sub ⟨i.1, i.2.trans_le hkm⟩) =
        prPrefixWeight N₀ p π₀ m sub * f (fun i : Fin k ↦ sub ⟨i.1, i.2.trans_le hkm⟩) := by
      simp_rw [fun c ↦ mul_right_comm (prPrefixWeight N₀ p π₀ m sub)
          (prStepWeight N₀ p π₀ (prPrefixState N₀ p m sub).1 c)
          (f (fun i : Fin k ↦ sub ⟨i.1, i.2.trans_le hkm⟩)),
        ← Finset.mul_sum, (prStepWeight_props hp hπ₀ (hne m hm sub) hN1).2.1, mul_one]
    simp_rw [hfactor]; exact ih hm

private lemma b0Count_prefix_eq {N₀ T k : ℕ} (hk : k ≤ T)
    (coins : Fin T → Bool × Bool × Fin N₀) (sub : Fin k → Bool × Bool × Fin N₀)
    (hsub : ∀ (j : ℕ) (hjk : j < k), sub ⟨j, hjk⟩ = coins ⟨j, hjk.trans_le hk⟩) :
    b0Count coins k = b0Count sub k := by
  rw [b0Count_apply, b0Count_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.1 hj
  simp only [hjk, hjk.trans_le hk, ↓reduceDIte, hsub j hjk]

/-- Generating function `E[v ^ B_k] = (1 - π₀ + π₀ v)^k` for `k ≤ T`. -/
theorem prPrefixWeight_b0Count_gf {N₀ T : ℕ} {p π₀ : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)))
    {k : ℕ} (hk : k ≤ T) (v : ℝ) :
    ∑ coins : Fin T → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ T coins * v ^ b0Count coins k = (1 - π₀ + π₀ * v) ^ k := by
  have hN1 : 1 ≤ N₀ := by have := (universalN0_bounds hp hT).1; rw [← hN₀] at this; omega
  have hne := fun m hm sub ↦ (prPrefixState_nonempty hp hT hN₀ m hm sub).2
  have hprefix : ∀ m ≤ T, ∑ sub : Fin m → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ m sub * v ^ b0Count sub m = (1 - π₀ + π₀ * v) ^ m := by
    intro m; induction m with
    | zero => intro _; simp [prPrefixWeight_zero, b0Count_zero]
    | succ m ih =>
      intro hm1
      have hm : m ≤ T := Nat.le_of_succ_le hm1
      rw [Fintype.sum_equiv (finSnocEquiv m (Bool × Bool × Fin N₀)) _
        (fun q : (Fin m → Bool × Bool × Fin N₀) × (Bool × Bool × Fin N₀) ↦
          prPrefixWeight N₀ p π₀ m q.1 * prStepWeight N₀ p π₀ (prPrefixState N₀ p m q.1).1 q.2 *
            (v ^ b0Count q.1 m * (if q.2.1 then v else 1)))
        (fun coins ↦ by
          rw [prPrefixWeight_succ, finSnocEquiv_apply]
          have hb : b0Count coins (m + 1) = b0Count (fun i : Fin m ↦ coins i.castSucc) m +
              if (coins (Fin.last m)).1 then 1 else 0 := by
            rw [b0Count_succ, b0Count_prefix_eq (Nat.le_succ m) coins
              (fun i ↦ coins i.castSucc) (fun _ _ ↦ rfl)]
            simp only [Nat.lt_succ_self m, ↓reduceDIte]; rfl
          rw [hb, pow_add]; cases (coins (Fin.last m)).1 <;> simp),
        Fintype.sum_prod_type]
      have hstep (sub : Fin m → Bool × Bool × Fin N₀) :
          ∑ c, prPrefixWeight N₀ p π₀ m sub *
            prStepWeight N₀ p π₀ (prPrefixState N₀ p m sub).1 c *
            (v ^ b0Count sub m * (if c.1 then v else 1)) =
          (prPrefixWeight N₀ p π₀ m sub * v ^ b0Count sub m) * (1 - π₀ + π₀ * v) := by
        simp_rw [fun c : Bool × Bool × Fin N₀ ↦ mul_mul_mul_comm (prPrefixWeight N₀ p π₀ m sub)
            (prStepWeight N₀ p π₀ (prPrefixState N₀ p m sub).1 c) (v ^ b0Count sub m)
            (if c.1 then v else 1), ← Finset.mul_sum]
        congr 1
        obtain ⟨_, _, hT_s, hF_s, _⟩ := prStepWeight_props hp hπ₀ (hne m hm sub) hN1
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, mul_one]
        rw [← Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, hT_s, hF_s]; ring
      simp_rw [hstep, ← Finset.sum_mul, ih hm, pow_succ]
  have heq : ∑ coins : Fin T → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ T coins * v ^ b0Count coins k =
      ∑ coins : Fin T → Bool × Bool × Fin N₀, prPrefixWeight N₀ p π₀ T coins *
        v ^ b0Count (fun i : Fin k ↦ coins ⟨i.1, i.2.trans_le hk⟩) k :=
    Finset.sum_congr rfl fun coins _ ↦ by
      rw [b0Count_prefix_eq hk coins (fun i : Fin k ↦ coins ⟨i.1, i.2.trans_le hk⟩) (fun _ _ ↦ rfl)]
  rw [heq, prPrefixWeight_marginal_prefix hp hT hN₀ hπ₀ hk (fun sub ↦ v ^ b0Count sub k)]
  exact hprefix k hk

/-- Inverse binomial-domination bound `E[1 / (1 + B_k)] ≤ 1 / ((k + 1) π₀)` for `k ≤ T`. -/
theorem prPrefixWeight_expected_inv_b0Count {N₀ T : ℕ} {p π₀ : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)))
    {k : ℕ} (hk : k ≤ T) :
    ∑ coins : Fin T → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ T coins * (1 / (1 + (b0Count coins k : ℝ))) ≤
      1 / (((k : ℝ) + 1) * π₀) := by
  have hpi_bd : 0 < π₀ ∧ π₀ ≤ 1 / 2 := by
    have hbd := universalPi0_bounds hp hT; rwa [universalPi0_apply, ← hN₀, ← hπ₀] at hbd
  have hint_pow (b : ℕ) : 1 / (1 + (b : ℝ)) = ∫ v in (0 : ℝ)..1, v ^ b := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero b), one_pow, sub_zero, add_comm (b : ℝ) 1]
  have hsum_int : ∑ coins : Fin T → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ T coins * (1 / (1 + (b0Count coins k : ℝ))) =
      ∫ v in (0 : ℝ)..1, (1 - π₀ + π₀ * v) ^ k := by
    have h2 : ∑ coins : Fin T → Bool × Bool × Fin N₀,
        ∫ v in (0 : ℝ)..1, prPrefixWeight N₀ p π₀ T coins * v ^ b0Count coins k =
        ∫ v in (0 : ℝ)..1, ∑ coins : Fin T → Bool × Bool × Fin N₀,
          prPrefixWeight N₀ p π₀ T coins * v ^ b0Count coins k :=
      (intervalIntegral.integral_finsetSum fun coins _ ↦
        (continuous_const.mul (continuous_pow (b0Count coins k))).intervalIntegrable 0 1).symm
    rw [Finset.sum_congr rfl fun coins _ ↦ by rw [hint_pow, ← intervalIntegral.integral_const_mul],
      h2]
    exact intervalIntegral.integral_congr fun v _ ↦ prPrefixWeight_b0Count_gf hp hT hN₀ hπ₀ hk v
  have hcomp : ∫ v in (0 : ℝ)..1, (1 - π₀ + π₀ * v) ^ k =
      π₀⁻¹ * ((1 - (1 - π₀) ^ (k + 1)) / ((k : ℝ) + 1)) := by
    rw [show (fun v : ℝ ↦ (1 - π₀ + π₀ * v) ^ k) = fun v ↦ (π₀ * v + (1 - π₀)) ^ k from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ k) hpi_bd.1.ne' (1 - π₀),
      mul_zero, zero_add, mul_one, add_sub_cancel, integral_pow, one_pow, smul_eq_mul]
  rw [hsum_int, hcomp]
  have hnum_le : 1 - (1 - π₀) ^ (k + 1) ≤ 1 := by
    linarith [pow_nonneg (by linarith : 0 ≤ 1 - π₀) (k + 1)]
  calc π₀⁻¹ * ((1 - (1 - π₀) ^ (k + 1)) / ((k : ℝ) + 1))
      ≤ π₀⁻¹ * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hnum_le (by positivity)) (inv_nonneg.2 hpi_bd.1.le)
    _ = 1 / (((k : ℝ) + 1) * π₀) := by rw [← one_div, one_div_mul_one_div, mul_comm π₀]

end PrefixMarginals

/-! ### 2. Expected Slack Bound and Martingale Linear Cancellation -/

section ExpectedSlackAndLinear

private lemma prExpected_step_avg {N₀ T : ℕ} {p π₀ : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p))) (k : Fin T) :
    let R_T : ℝ := (1 + Real.log (1 + (T : ℝ) ^ dualExp p)) / p + 3 / (p * (T : ℝ))
    ∑ coins : Fin T → Bool × Bool × Fin N₀, prPrefixWeight N₀ p π₀ T coins *
      (if ((coins k).1 || (coins k).2.1) = true then
        (1 / p) * Real.log (1 + 2 * (k.1 : ℝ) / (1 + (b0Count coins k.1 : ℝ))) else R_T) ≤
    (1 / p) * ((1 / 2 : ℝ) * Real.log (1 + 2 / π₀) +
      (1 - π₀) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p))) + 3 / (p * (T : ℝ)) := by
  intro R_T
  have hk1_le : k.1 + 1 ≤ T := k.2
  have hk_le : k.1 ≤ T := k.2.le
  have hpi_bd : 0 < π₀ ∧ π₀ ≤ 1 / 2 := by
    have hbd := universalPi0_bounds hp hT; rwa [universalPi0_apply, ← hN₀, ← hπ₀] at hbd
  have hw_props := prPrefixWeight_props (T := T) hp hT hN₀ hπ₀
  have hN1 : 1 ≤ N₀ := by have := (universalN0_bounds hp hT).1; rw [← hN₀] at this; omega
  have hne := fun m hm sub ↦ (prPrefixState_nonempty hp hT hN₀ m hm sub).2
  have hRT_nn : 0 ≤ R_T := by
    have : 0 ≤ Real.log (1 + (T : ℝ) ^ dualExp p) :=
      Real.log_nonneg (by linarith [Real.rpow_nonneg (Nat.cast_nonneg T) (dualExp p)])
    dsimp only [R_T]; positivity
  let arg (b : ℕ) : ℝ := 1 + 2 * (k.1 : ℝ) / (1 + (b : ℝ))
  let g : (Fin (k.1 + 1) → Bool × Bool × Fin N₀) → ℝ := fun sub1 ↦
    if ((sub1 (Fin.last k.1)).1 || (sub1 (Fin.last k.1)).2.1) = true then
      (1 / p) * Real.log (arg (b0Count (fun i ↦ sub1 i.castSucc) k.1))
    else R_T
  have heq_g (coins : Fin T → Bool × Bool × Fin N₀) :
      (if ((coins k).1 || (coins k).2.1) = true then
        (1 / p) * Real.log (arg (b0Count coins k.1)) else R_T) =
      g (fun i : Fin (k.1 + 1) ↦ coins ⟨i.1, i.2.trans_le hk1_le⟩) := by
    dsimp only [g]
    rw [b0Count_prefix_eq hk_le coins
      (fun i : Fin k.1 ↦ coins ⟨i.castSucc.1, i.castSucc.2.trans_le hk1_le⟩) (fun _ _ ↦ rfl)]; rfl
  have hmarg : ∑ coins : Fin T → Bool × Bool × Fin N₀, prPrefixWeight N₀ p π₀ T coins *
      (if ((coins k).1 || (coins k).2.1) = true then
        (1 / p) * Real.log (arg (b0Count coins k.1)) else R_T) =
      ∑ sub : Fin k.1 → Bool × Bool × Fin N₀, ∑ c, prPrefixWeight N₀ p π₀ k.1 sub *
        prStepWeight N₀ p π₀ (prPrefixState N₀ p k.1 sub).1 c *
        (if (c.1 || c.2.1) = true then (1 / p) * Real.log (arg (b0Count sub k.1)) else R_T) := by
    simp_rw [heq_g, prPrefixWeight_marginal_prefix hp hT hN₀ hπ₀ hk1_le]
    rw [Fintype.sum_equiv (finSnocEquiv k.1 (Bool × Bool × Fin N₀)) _
      (fun q : (Fin k.1 → Bool × Bool × Fin N₀) × (Bool × Bool × Fin N₀) ↦
        prPrefixWeight N₀ p π₀ k.1 q.1 * prStepWeight N₀ p π₀ (prPrefixState N₀ p k.1 q.1).1 q.2 *
          (if (q.2.1 || q.2.2.1) = true then (1 / p) * Real.log (arg (b0Count q.1 k.1)) else R_T))
      (fun sub1 ↦ by rw [prPrefixWeight_succ, finSnocEquiv_apply]), Fintype.sum_prod_type]
  have hsplit_sub (sub : Fin k.1 → Bool × Bool × Fin N₀) :
      ∑ c, prPrefixWeight N₀ p π₀ k.1 sub *
        prStepWeight N₀ p π₀ (prPrefixState N₀ p k.1 sub).1 c *
        (if (c.1 || c.2.1) = true then (1 / p) * Real.log (arg (b0Count sub k.1)) else R_T) ≤
      (1 / (2 * p)) * (prPrefixWeight N₀ p π₀ k.1 sub * Real.log (arg (b0Count sub k.1))) +
      prPrefixWeight N₀ p π₀ k.1 sub * (R_T * (1 - π₀)) := by
    let w := prPrefixWeight N₀ p π₀ k.1 sub
    let S := (prPrefixState N₀ p k.1 sub).1
    let v := (1 / p) * Real.log (arg (b0Count sub k.1))
    have hv_nn : 0 ≤ v :=
      mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    obtain ⟨_, _, _, _, hpush_s, hrev_s, _, hpi_half, hpi_ge⟩ :=
      prStepWeight_props hp hπ₀ (hne k.1 hk_le sub) hN1
    have hw_nn := hw_props.1 k.1 hk_le sub
    have hterm (c : Bool × Bool × Fin N₀) :
        w * prStepWeight N₀ p π₀ S c * (if (c.1 || c.2.1) = true then v else R_T) =
        (w * v) * (if (c.1 || c.2.1) = true then prStepWeight N₀ p π₀ S c else 0) +
        (w * R_T) * (if (!(c.1 || c.2.1)) = true then prStepWeight N₀ p π₀ S c else 0) := by
      cases c.1 || c.2.1 <;> (simp; ring)
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hpush_s, hrev_s]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left hpi_half (mul_nonneg hw_nn hv_nn)).trans_eq (by dsimp [v]; ring))
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left hpi_ge 1) (mul_nonneg hw_nn hRT_nn)).trans_eq
        (by ring))
  have hlog_sum : (1 / (2 * p)) * ∑ sub : Fin k.1 → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ k.1 sub * Real.log (arg (b0Count sub k.1)) ≤
      (1 / p) * ((1 / 2 : ℝ) * Real.log (1 + 2 / π₀)) := by
    have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := prPrefixWeight N₀ p π₀ k.1) (p := fun sub ↦ arg (b0Count sub k.1))
      (fun sub _ ↦ hw_props.1 k.1 hk_le sub) (hw_props.2.1 k.1 hk_le)
      (fun _ _ ↦ Set.mem_Ioi.2 (by dsimp only [arg]; positivity))
    simp only [smul_eq_mul] at hjensen
    have hinv_le : ∑ sub : Fin k.1 → Bool × Bool × Fin N₀,
        prPrefixWeight N₀ p π₀ k.1 sub * (1 / (1 + (b0Count sub k.1 : ℝ))) ≤
        1 / (((k.1 : ℝ) + 1) * π₀) := by
      rw [← prPrefixWeight_marginal_prefix hp hT hN₀ hπ₀ hk_le
        (fun sub ↦ 1 / (1 + (b0Count sub k.1 : ℝ)))]
      refine (Finset.sum_congr rfl fun coins _ ↦ ?_).trans_le
        (prPrefixWeight_expected_inv_b0Count hp hT hN₀ hπ₀ hk_le)
      rw [b0Count_prefix_eq hk_le coins
        (fun i : Fin k.1 ↦ coins ⟨i.1, i.2.trans_le hk_le⟩) (fun _ _ ↦ rfl)]
    have harg_le : ∑ sub : Fin k.1 → Bool × Bool × Fin N₀,
        prPrefixWeight N₀ p π₀ k.1 sub * arg (b0Count sub k.1) ≤ 1 + 2 / π₀ := by
      have hk1_pos : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
      have h2k : 2 * (k.1 : ℝ) * (1 / (((k.1 : ℝ) + 1) * π₀)) ≤ 2 / π₀ := by
        calc 2 * (k.1 : ℝ) * (1 / (((k.1 : ℝ) + 1) * π₀))
            = (2 / π₀) * ((k.1 : ℝ) / ((k.1 : ℝ) + 1)) := by
              field_simp [hpi_bd.1.ne', hk1_pos.ne']
          _ ≤ (2 / π₀) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one hk1_pos).2 (by linarith)) (div_nonneg zero_le_two hpi_bd.1.le)
          _ = 2 / π₀ := mul_one _
      simp_rw [fun sub ↦ show prPrefixWeight N₀ p π₀ k.1 sub * arg (b0Count sub k.1) =
          prPrefixWeight N₀ p π₀ k.1 sub + (2 * (k.1 : ℝ)) * (prPrefixWeight N₀ p π₀ k.1 sub *
            (1 / (1 + (b0Count sub k.1 : ℝ)))) from by dsimp only [arg]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hw_props.2.1 k.1 hk_le]
      nlinarith
    have harg_pos : 0 < ∑ sub, prPrefixWeight N₀ p π₀ k.1 sub * arg (b0Count sub k.1) := by
      have := Finset.sum_le_sum fun sub (_ : sub ∈ Finset.univ) ↦ le_mul_of_one_le_right
        (hw_props.1 k.1 hk_le sub)
        (show (1 : ℝ) ≤ arg (b0Count sub k.1) from le_add_of_nonneg_right (by positivity))
      linarith [hw_props.2.1 k.1 hk_le]
    exact (mul_le_mul_of_nonneg_left (hjensen.trans (Real.log_le_log harg_pos harg_le))
      (by positivity)).trans_eq (by ring)
  have hrev_sum : (∑ sub : Fin k.1 → Bool × Bool × Fin N₀,
        prPrefixWeight N₀ p π₀ k.1 sub * (R_T * (1 - π₀))) ≤
      (1 / p) * ((1 - π₀) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p))) + 3 / (p * (T : ℝ)) := by
    rw [← Finset.sum_mul, hw_props.2.1 k.1 hk_le, one_mul]
    have h1mp : (1 - π₀) * (3 / (p * (T : ℝ))) ≤ 3 / (p * (T : ℝ)) :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    dsimp only [R_T]; linarith [show R_T * (1 - π₀) =
      (1 / p) * ((1 - π₀) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p))) +
        (1 - π₀) * (3 / (p * (T : ℝ))) from by dsimp only [R_T]; ring]
  calc _ = ∑ sub, _ := hmarg
    _ ≤ ∑ sub, ((1 / (2 * p)) * (prPrefixWeight N₀ p π₀ k.1 sub *
            Real.log (arg (b0Count sub k.1))) +
          prPrefixWeight N₀ p π₀ k.1 sub * (R_T * (1 - π₀))) :=
        Finset.sum_le_sum fun sub _ ↦ hsplit_sub sub
    _ = (1 / (2 * p)) * (∑ sub, prPrefixWeight N₀ p π₀ k.1 sub * Real.log (arg (b0Count sub k.1))) +
          (∑ sub, prPrefixWeight N₀ p π₀ k.1 sub * (R_T * (1 - π₀))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := (add_le_add hlog_sum hrev_sum).trans_eq (by ring)

/-- Expected slack bound `E[Δ_{T+1}] ≤ universalSlackBound p T` for the push-reverse
construction. -/
theorem prExpected_slack_le {d N₀ T : ℕ} {hd : N₀ ≤ d} {p π₀ : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = universalPi0 p T) :
    ∑ σ : Fin N₀ → Bool, ∑ coins : Fin T → Bool × Bool × Fin N₀,
      (2 ^ N₀ : ℝ)⁻¹ * prPrefixWeight N₀ p π₀ T coins *
        slack p (prLossSeq d N₀ T hd p σ coins) (T + 1) ≤
      universalSlackBound p T := by
  have hp_pos : 0 < p := by linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  have hπ₀' : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)) := by rw [hπ₀, universalPi0_apply, ← hN₀]
  have hw_props := prPrefixWeight_props (T := T) hp hT hN₀ hπ₀'
  let R_T : ℝ := (1 + Real.log (1 + (T : ℝ) ^ dualExp p)) / p + 3 / (p * (T : ℝ))
  let stepBd (coins : Fin T → Bool × Bool × Fin N₀) (k : Fin T) : ℝ :=
    if ((coins k).1 || (coins k).2.1) = true then
      (1 / p) * Real.log (1 + 2 * (k.1 : ℝ) / (1 + (b0Count coins k.1 : ℝ))) else R_T
  have hpath_le (σ : Fin N₀ → Bool) (coins : Fin T → Bool × Bool × Fin N₀) :
      prPrefixWeight N₀ p π₀ T coins * slack p (prLossSeq d N₀ T hd p σ coins) (T + 1) ≤
      ∑ k : Fin T, prPrefixWeight N₀ p π₀ T coins * stepBd coins k := by
    let θ := prLossSeq d N₀ T hd p σ coins
    have hslack_one : slack p θ 1 = 0 := by
      simp [slack_apply, cumLossNorm_apply, negCumLoss_apply, supportFun_neg]
    have hslack_tel : slack p θ (T + 1) = ∑ k : Fin T, (supportFun p (θ (k.1 + 1)) -
        (supportFun p (negCumLoss θ (k.1 + 2)) - supportFun p (negCumLoss θ (k.1 + 1)))) := by
      have hsub := Finset.sum_range_sub (fun k ↦ slack p θ (k + 1)) T
      rw [hslack_one, sub_zero] at hsub
      rw [← hsub, Fin.sum_univ_eq_sum_range (fun k ↦ supportFun p (θ (k + 1)) -
        (supportFun p (negCumLoss θ (k + 2)) - supportFun p (negCumLoss θ (k + 1)))) T]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [slack_apply, slack_apply, cumLossNorm_succ]; ring
    rw [hslack_tel, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hw_nn := hw_props.1 T le_rfl coins
    rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
    · rw [← hw0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hsup_le := (prLossSeq_unit_props (hd := hd) hp hT hN₀ hπ₀' σ coins).1
        (k.1 + 1) (Nat.succ_lt_succ k.2)
      have hstep_w := hw_props.2.2 coins T le_rfl hw_pos k.1 k.2
      dsimp only [stepBd]
      by_cases hpush : ((coins k).1 || (coins k).2.1) = true
      · simp only [hpush, ↓reduceIte]
        have hps := prStepSlack_push_le (hd := hd) hp hT hN₀ σ coins k.1 k.2 hpush
        have hlog_mono : Real.log (1 + 2 * (k.1 : ℝ) / (1 + (pushCount coins k.1 : ℝ))) ≤
            Real.log (1 + 2 * (k.1 : ℝ) / (1 + (b0Count coins k.1 : ℝ))) := by
          refine Real.log_le_log (by positivity) ?_
          have hb : (b0Count coins k.1 : ℝ) ≤ pushCount coins k.1 :=
            Nat.cast_le.2 (b0Count_le_pushCount coins k.1)
          gcongr
        linarith [mul_le_mul_of_nonneg_left hlog_mono (by positivity : 0 ≤ 1 / p)]
      · have hpush_f : ((coins k).1 || (coins k).2.1) = false := Bool.eq_false_iff.2 hpush
        simp only [hpush_f, Bool.false_eq_true, ↓reduceIte]
        have hc1 : (coins k).1 = false := by cases h1 : (coins k).1 <;> simp_all
        have hc2 : (coins k).2.1 = false := by cases h2 : (coins k).2.1 <;> simp_all
        have hmem : (coins k).2.2 ∈
            (prPrefixState N₀ p k.1 fun i ↦ coins ⟨i.1, i.2.trans_le k.2.le⟩).1 := by
          by_contra hnm; rw [prStepWeight_apply] at hstep_w
          simp only [hc1, hc2, Bool.false_eq_true, hnm, ↓reduceIte] at hstep_w
          exact lt_irrefl 0 hstep_w
        have hrev := prStepSlack_rev_le (hd := hd) hp hT hN₀ σ coins k.1 k.2 hpush_f hmem
        dsimp only [R_T]; linarith
  have hσ_le (σ : Fin N₀ → Bool) :
      ∑ coins, prPrefixWeight N₀ p π₀ T coins * slack p (prLossSeq d N₀ T hd p σ coins) (T + 1) ≤
      universalSlackBound p T := by
    calc _ ≤ ∑ coins, ∑ k : Fin T, prPrefixWeight N₀ p π₀ T coins * stepBd coins k :=
          Finset.sum_le_sum fun coins _ ↦ hpath_le σ coins
      _ = ∑ k : Fin T, ∑ coins, prPrefixWeight N₀ p π₀ T coins * stepBd coins k := Finset.sum_comm
      _ ≤ ∑ _k : Fin T, ((1 / p) * ((1 / 2 : ℝ) * Real.log (1 + 2 / π₀) +
            (1 - π₀) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p))) + 3 / (p * (T : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ prExpected_step_avg hp hT hN₀ hπ₀' k
      _ = universalSlackBound p T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            universalSlackBound_apply, ← hπ₀]
          field_simp [hp_pos.ne', hT_pos.ne']
  calc ∑ σ : Fin N₀ → Bool, ∑ coins : Fin T → Bool × Bool × Fin N₀,
        (2 ^ N₀ : ℝ)⁻¹ * prPrefixWeight N₀ p π₀ T coins *
          slack p (prLossSeq d N₀ T hd p σ coins) (T + 1)
      = ∑ σ : Fin N₀ → Bool, (2 ^ N₀ : ℝ)⁻¹ * ∑ coins : Fin T → Bool × Bool × Fin N₀,
          prPrefixWeight N₀ p π₀ T coins * slack p (prLossSeq d N₀ T hd p σ coins) (T + 1) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ _σ : Fin N₀ → Bool, (2 ^ N₀ : ℝ)⁻¹ * universalSlackBound p T :=
        Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hσ_le σ) (by positivity)
    _ = universalSlackBound p T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Any causal learner has expected cumulative linear term zero under the push-reverse law. -/
theorem prExpected_linear_zero {d N₀ T : ℕ} {hd : N₀ ≤ d} {p π₀ : ℝ} (hp : 2 < p)
    (hT : 2 ≤ T) (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)))
    (L : RandomizedCausalLearner d (lpBall d p)) (ω : L.Ω) :
    ∑ σ : Fin N₀ → Bool, ∑ coins : Fin T → Bool × Bool × Fin N₀,
      (2 ^ N₀ : ℝ)⁻¹ * prPrefixWeight N₀ p π₀ T coins *
        (∑ t ∈ Finset.range (T + 1),
          ⟪L.eval ω t (prLossSeq d N₀ T hd p σ coins),
            prLossSeq d N₀ T hd p σ coins t⟫_ℝ) = 0 := by
  have hN0_pos : 0 < N₀ := by have := (universalN0_bounds hp hT).1; rw [← hN₀] at this; omega
  simp_rw [Finset.mul_sum]
  conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht_lt : t < T + 1 := Finset.mem_range.1 ht
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · let flipAll : (Fin N₀ → Bool) ≃ (Fin N₀ → Bool) :=
      ⟨fun σ j ↦ !σ j, fun σ j ↦ !σ j, fun _ ↦ funext fun _ ↦ Bool.not_not _,
        fun _ ↦ funext fun _ ↦ Bool.not_not _⟩
    have hneg_loss (σ coins) :
        prLossSeq d N₀ T hd p (flipAll σ) coins 0 = -prLossSeq d N₀ T hd p σ coins 0 := by
      rw [prLossSeq_zero, prLossSeq_zero, neg_smul, neg_smul, neg_neg, ← smul_neg]
      congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [flipAll]; cases hσ : σ j <;> simp [hσ]
    have heval0 (σ coins) : L.eval ω 0 (prLossSeq d N₀ T hd p (flipAll σ) coins) =
        L.eval ω 0 (prLossSeq d N₀ T hd p σ coins) := by
      rw [RandomizedCausalLearner.eval_apply, RandomizedCausalLearner.eval_apply]
      congr 1; ext i; exact i.elim0
    have hflip_sum :
        ∑ σ : Fin N₀ → Bool, ∑ coins : Fin T → Bool × Bool × Fin N₀,
          (2 ^ N₀ : ℝ)⁻¹ * prPrefixWeight N₀ p π₀ T coins *
            ⟪L.eval ω 0 (prLossSeq d N₀ T hd p σ coins), prLossSeq d N₀ T hd p σ coins 0⟫_ℝ =
        ∑ σ : Fin N₀ → Bool, ∑ coins : Fin T → Bool × Bool × Fin N₀,
          -((2 ^ N₀ : ℝ)⁻¹ * prPrefixWeight N₀ p π₀ T coins *
            ⟪L.eval ω 0 (prLossSeq d N₀ T hd p σ coins), prLossSeq d N₀ T hd p σ coins 0⟫_ℝ) := by
      rw [← Equiv.sum_comp flipAll]
      refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun coins _ ↦ ?_
      rw [heval0, hneg_loss, inner_neg_right, mul_neg]
    simp_rw [Finset.sum_neg_distrib] at hflip_sum; linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
    have hk : k < T := Nat.lt_of_succ_lt_succ ht_lt
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    suffices hcoins : ∑ coins : Fin T → Bool × Bool × Fin N₀,
        prPrefixWeight N₀ p π₀ T coins * ⟪L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ coins),
          prLossSeq d N₀ T hd p σ coins (k + 1)⟫_ℝ = 0 by rw [hcoins, mul_zero]
    let padSub : (Fin k → Bool × Bool × Fin N₀) → (Fin T → Bool × Bool × Fin N₀) :=
      fun sub i ↦ if hi : i.1 < k then sub ⟨i.1, hi⟩ else (false, false, ⟨0, hN0_pos⟩)
    have hcaus_k (coins : Fin T → Bool × Bool × Fin N₀) :
        L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ coins) =
          L.eval ω (k + 1)
            (prLossSeq d N₀ T hd p σ (padSub fun i ↦ coins ⟨i.1, i.2.trans hk⟩)) := by
      refine ((isCausalAction_def _ _ _).1 (L.isCausalAction_eval ω)).2 (k + 1) _ _ fun s hs ↦ ?_
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [prLossSeq_zero, prLossSeq_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
        have hm_k : m < k := Nat.lt_of_succ_lt_succ hs
        have hm_T : m < T := hm_k.trans hk
        rw [prLossSeq_succ, prLossSeq_succ]; simp only [hm_T, ↓reduceDIte]
        rw [show (fun i : Fin m ↦ coins ⟨i.1, i.2.trans hm_T⟩) =
            fun i : Fin m ↦ padSub (fun j ↦ coins ⟨j.1, j.2.trans hk⟩) ⟨i.1, i.2.trans hm_T⟩
            from funext fun i ↦ by simp only [padSub, i.2.trans hm_k, ↓reduceDIte],
          show coins ⟨m, hm_T⟩ =
            padSub (fun j ↦ coins ⟨j.1, j.2.trans hk⟩) ⟨m, hm_T⟩ from by
            simp only [padSub, hm_k, ↓reduceDIte]]
    let fStep : (Fin (k + 1) → Bool × Bool × Fin N₀) → ℝ := fun sub1 ↦
      let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ sub1 i.castSucc
      ⟪L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ (padSub sub)),
        prStepLoss d N₀ hd p σ (prPrefixState N₀ p k sub).1 (sub1 (Fin.last k))⟫_ℝ
    have heq_f (coins : Fin T → Bool × Bool × Fin N₀) :
        ⟪L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ coins),
          prLossSeq d N₀ T hd p σ coins (k + 1)⟫_ℝ =
        fStep (fun i : Fin (k + 1) ↦ coins ⟨i.1, i.2.trans_le hk⟩) := by
      dsimp only [fStep]; rw [hcaus_k coins, prLossSeq_succ]; simp only [hk, ↓reduceDIte]; rfl
    simp_rw [heq_f, prPrefixWeight_marginal_prefix hp hT hN₀ hπ₀ hk fStep]
    rw [Fintype.sum_equiv (finSnocEquiv k (Bool × Bool × Fin N₀)) _
      (fun q : (Fin k → Bool × Bool × Fin N₀) × (Bool × Bool × Fin N₀) ↦
        prPrefixWeight N₀ p π₀ k q.1 * prStepWeight N₀ p π₀ (prPrefixState N₀ p k q.1).1 q.2 *
          ⟪L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ (padSub q.1)),
            prStepLoss d N₀ hd p σ (prPrefixState N₀ p k q.1).1 q.2⟫_ℝ)
      (fun sub1 ↦ by rw [prPrefixWeight_succ, finSnocEquiv_apply]), Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun sub _ ↦ ?_
    have hmean := prStepLoss_mean_zero (hd := hd) hp hπ₀ σ
      (prPrefixState_nonempty hp hT hN₀ k hk.le sub).2
    simp_rw [fun c : Bool × Bool × Fin N₀ ↦ show prPrefixWeight N₀ p π₀ k sub *
        prStepWeight N₀ p π₀ (prPrefixState N₀ p k sub).1 c *
        ⟪L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ (padSub sub)),
          prStepLoss d N₀ hd p σ (prPrefixState N₀ p k sub).1 c⟫_ℝ =
        prPrefixWeight N₀ p π₀ k sub * ⟪L.eval ω (k + 1) (prLossSeq d N₀ T hd p σ (padSub sub)),
          prStepWeight N₀ p π₀ (prPrefixState N₀ p k sub).1 c •
            prStepLoss d N₀ hd p σ (prPrefixState N₀ p k sub).1 c⟫_ℝ from by
        rw [inner_smul_right]; ring,
      ← Finset.mul_sum, ← inner_sum, hmean, inner_zero_right, mul_zero]

end ExpectedSlackAndLinear

/-! ### 3. Finite-Horizon and Asymptotic Universal Lower Bounds -/

section UniversalLowerBounds

/-- Proposition `prop:universal-finite`: for `p > 2`, `T ≥ 2`, `d ≥ universalN0 p T`, any
causal learner with expected regret at most `C * (1 + W_p(Δ_{T+1}, d))` on unit-norm streams
satisfies `(T + 1 - U_p(T)) / (1 + U_p(T)^{1/r}) ≤ C`. -/
theorem universal_finite_lower_bound {d T : ℕ} {p C : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hd : universalN0 p T ≤ d) (L : RandomizedCausalLearner d (lpBall d p))
    (hreg : ∀ θ : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ t < T + 1, supportFun p (θ t) ≤ 1) →
      ∫ ω, regret p (fun t ↦ L.eval ω t θ) θ (T + 1) ∂L.prob ≤
        C * (1 + widthProfile p (slack p θ (T + 1)) d)) :
    ((T : ℝ) + 1 - universalSlackBound p T) /
      (1 + universalSlackBound p T ^ (1 / dualExp p)) ≤ C := by
  have hp1 : 1 < p := by linarith
  have hdr : dualExp p ≠ 0 := by rw [dualExp_apply]; exact div_ne_zero (by linarith) (by linarith)
  have hC0 : 0 ≤ C := by
    have h0 := hreg (fun _ ↦ 0) (fun _ _ ↦ by rw [supportFun_zero hp1]; exact zero_le_one)
    have hr0 (ω : L.Ω) : regret p (fun t ↦ L.eval ω t (fun _ ↦ 0)) (fun _ ↦ 0) (T + 1) = 0 := by
      simp [regret_apply, negCumLoss_apply, supportFun_zero hp1]
    have hs0 : slack p (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin d))) (T + 1) = 0 := by
      simp [slack_apply, cumLossNorm_apply, negCumLoss_apply, supportFun_zero hp1]
    have hw0 : widthProfile p 0 d = 0 := by
      rw [widthProfile_apply, Real.zero_rpow (one_div_ne_zero hdr), Real.sqrt_zero, mul_zero,
        min_self]
    simp_rw [hr0, hs0, hw0, add_zero, mul_one, integral_zero] at h0; exact h0
  let N₀ := universalN0 p T; let π₀ := universalPi0 p T
  have hN₀ : N₀ = universalN0 p T := rfl; have hπ₀ : π₀ = universalPi0 p T := rfl
  have hπ₀' : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)) := by rw [hπ₀, universalPi0_apply, ← hN₀]
  have hw_props := prPrefixWeight_props (T := T) hp hT hN₀ hπ₀'
  let w : (Fin N₀ → Bool) × (Fin T → Bool × Bool × Fin N₀) → ℝ :=
    fun q ↦ (2 ^ N₀ : ℝ)⁻¹ * prPrefixWeight N₀ p π₀ T q.2
  have hw_nn (q) : 0 ≤ w q := mul_nonneg (by positivity) (hw_props.1 T le_rfl q.2)
  have hw_sum : ∑ q, w q = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 (σ : Fin N₀ → Bool) : ∑ coins, w (σ, coins) = (2 ^ N₀ : ℝ)⁻¹ := by
      dsimp only [w]; rw [← Finset.mul_sum, hw_props.2.1 T le_rfl, mul_one]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let θq : (Fin N₀ → Bool) × (Fin T → Bool × Bool × Fin N₀) →
      ℕ → EuclideanSpace ℝ (Fin d) := fun q ↦ prLossSeq d N₀ T hd p q.1 q.2
  have hint_lin (q) : Integrable (fun ω : L.Ω ↦
      ∑ t ∈ Finset.range (T + 1), ⟪L.eval ω t (θq q), θq q t⟫_ℝ) L.prob := by
    have hunit := (prLossSeq_unit_props (hd := hd) hp hT hN₀ hπ₀' q.1 q.2).1
    have hmeas : Measurable (fun ω : L.Ω ↦
        ∑ t ∈ Finset.range (T + 1), ⟪L.eval ω t (θq q), θq q t⟫_ℝ) := by
      refine Finset.measurable_sum _ fun t _ ↦ ?_
      have heval_meas : Measurable (fun ω : L.Ω ↦ L.eval ω t (θq q)) := by
        rw [show (fun ω : L.Ω ↦ L.eval ω t (θq q)) =
          fun ω ↦ L.step t ω (fun i : Fin t ↦ (θq q) i.1) from
          funext fun ω ↦ RandomizedCausalLearner.eval_apply ..]
        exact (L.step_measurable t).comp (measurable_id.prodMk measurable_const)
      exact (continuous_inner (𝕜 := ℝ)).measurable.comp (heval_meas.prodMk measurable_const)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((T : ℝ) + 1)
      (Eventually.of_forall fun ω ↦ ?_)
    have hterm (t) (ht : t ∈ Finset.range (T + 1)) : |⟪L.eval ω t (θq q), θq q t⟫_ℝ| ≤ 1 := by
      have hmem : primalNorm p (L.eval ω t (θq q)) ≤ 1 :=
        mem_lpBall_iff.1 (((isCausalAction_def _ _ _).1 (L.isCausalAction_eval ω)).1 t (θq q))
      exact (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
        ((mul_le_mul hmem (hunit t (Finset.mem_range.1 ht)) (supportFun_nonneg p _)
          zero_le_one).trans_eq (mul_one _))
    rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm).trans_eq (by simp [Nat.cast_add]))
  have hreg_eq (q) : ∫ ω, regret p (fun t ↦ L.eval ω t (θq q)) (θq q) (T + 1) ∂L.prob =
      (∫ ω, ∑ t ∈ Finset.range (T + 1), ⟪L.eval ω t (θq q), θq q t⟫_ℝ ∂L.prob) +
        (cumLossNorm p (θq q) (T + 1) - slack p (θq q) (T + 1)) := by
    rw [show (fun ω : L.Ω ↦ regret p (fun t ↦ L.eval ω t (θq q)) (θq q) (T + 1)) =
        fun ω ↦ (∑ t ∈ Finset.range (T + 1), ⟪L.eval ω t (θq q), θq q t⟫_ℝ) +
          supportFun p (negCumLoss (θq q) (T + 1)) from funext fun ω ↦ regret_apply ..,
      MeasureTheory.integral_add (hint_lin q) (integrable_const _),
      MeasureTheory.integral_const, probReal_univ, one_smul, slack_apply]; ring
  have hlin_avg_zero :
      ∑ q, w q * ∫ ω, ∑ t ∈ Finset.range (T + 1), ⟪L.eval ω t (θq q), θq q t⟫_ℝ ∂L.prob = 0 := by
    rw [Finset.sum_congr rfl fun q _ ↦ (MeasureTheory.integral_const_mul (w q) _).symm,
      ← MeasureTheory.integral_finsetSum _ fun q _ ↦ (hint_lin q).const_mul (w q),
      show (fun ω : L.Ω ↦ ∑ q, w q * ∑ t ∈ Finset.range (T + 1),
        ⟪L.eval ω t (θq q), θq q t⟫_ℝ) = 0 from funext fun ω ↦ by
          rw [Fintype.sum_prod_type]; exact prExpected_linear_zero hp hT hN₀ hπ₀' L ω]
    exact integral_zero L.Ω ℝ
  have hcum_avg : ∑ q, w q * cumLossNorm p (θq q) (T + 1) = (T : ℝ) + 1 := by
    have hterm (q) : w q * cumLossNorm p (θq q) (T + 1) = w q * ((T : ℝ) + 1) := by
      rcases eq_or_lt_of_le (hw_props.1 T le_rfl q.2) with hw0 | hw_pos
      · dsimp only [w]; rw [← hw0, mul_zero, zero_mul, zero_mul]
      · have hunit := (prLossSeq_unit_props (hd := hd) hp hT hN₀ hπ₀' q.1 q.2).2 hw_pos
        rw [cumLossNorm_apply, Finset.sum_congr rfl fun t ht ↦ hunit t (Finset.mem_range.1 ht)]
        simp [Nat.cast_add]
    simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]
  have hslack_avg : ∑ q, w q * slack p (θq q) (T + 1) ≤ universalSlackBound p T := by
    rw [Fintype.sum_prod_type]; exact prExpected_slack_le hp hT hN₀ hπ₀
  have hslack_avg_nn : 0 ≤ ∑ q, w q * slack p (θq q) (T + 1) :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw_nn q) (slack_nonneg hp1 _ _)
  have hU_nn : 0 ≤ universalSlackBound p T := hslack_avg_nn.trans hslack_avg
  have hreg_avg_low : (T : ℝ) + 1 - universalSlackBound p T ≤
      ∑ q, w q * ∫ ω, regret p (fun t ↦ L.eval ω t (θq q)) (θq q) (T + 1) ∂L.prob := by
    simp_rw [hreg_eq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hlin_avg_zero, zero_add, hcum_avg]; linarith
  have hr1 : 1 < dualExp p := (one_lt_dualExp_le_two hp.le).1
  have h1r_nn : 0 ≤ 1 / dualExp p := by positivity
  have hjensen_pow := (Real.concaveOn_rpow h1r_nn
    ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)).le_map_sum (t := Finset.univ)
    (w := w) (p := fun q ↦ slack p (θq q) (T + 1)) (fun q _ ↦ hw_nn q) hw_sum
    (fun q _ ↦ Set.mem_Ici.2 (slack_nonneg hp1 _ _))
  simp only [smul_eq_mul] at hjensen_pow
  have hreg_avg_upp :
      ∑ q, w q * ∫ ω, regret p (fun t ↦ L.eval ω t (θq q)) (θq q) (T + 1) ∂L.prob ≤
        C * (1 + universalSlackBound p T ^ (1 / dualExp p)) := by
    have hpt (q) : w q * ∫ ω, regret p (fun t ↦ L.eval ω t (θq q)) (θq q) (T + 1) ∂L.prob ≤
        w q * (C * (1 + slack p (θq q) (T + 1) ^ (1 / dualExp p))) := by
      have h1 := hreg (θq q) (prLossSeq_unit_props (hd := hd) hp hT hN₀ hπ₀' q.1 q.2).1
      have h2 : widthProfile p (slack p (θq q) (T + 1)) d ≤
          slack p (θq q) (T + 1) ^ (1 / dualExp p) := by
        rw [widthProfile_apply]; exact min_le_left _ _
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC0))
        (hw_nn q)
    calc _ ≤ ∑ q, w q * (C * (1 + slack p (θq q) (T + 1) ^ (1 / dualExp p))) :=
          Finset.sum_le_sum fun q _ ↦ hpt q
      _ = C * (∑ q, w q) + C * (∑ q, w q * slack p (θq q) (T + 1) ^ (1 / dualExp p)) := by
          simp_rw [fun q ↦ show w q * (C * (1 + slack p (θq q) (T + 1) ^ (1 / dualExp p))) =
            C * w q + C * (w q * slack p (θq q) (T + 1) ^ (1 / dualExp p)) from by ring,
            Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ C * 1 + C * universalSlackBound p T ^ (1 / dualExp p) := by
          rw [hw_sum]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (hjensen_pow.trans (Real.rpow_le_rpow hslack_avg_nn hslack_avg h1r_nn)) hC0)
      _ = C * (1 + universalSlackBound p T ^ (1 / dualExp p)) := by ring
  have hden_pos : 0 < 1 + universalSlackBound p T ^ (1 / dualExp p) := by
    have := Real.rpow_nonneg hU_nn (1 / dualExp p); linarith
  exact (div_le_iff₀ hden_pos).2 (hreg_avg_low.trans hreg_avg_upp)

/-- For `1 < p`, the set of achievable small-loss coefficients is bounded below by `0`. -/
theorem bddBelow_hasSmallLossCoeff {p : ℝ} (hp : 1 < p) :
    BddBelow {C : ℝ | ∃ L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p),
      HasSmallLossCoeffFor p C L} :=
  ⟨0, fun _ ⟨_, hC⟩ ↦ nonneg_of_hasSmallLossCoeffFor hp hC⟩

private lemma exp_one_bounds : 2 < Real.exp 1 ∧ Real.exp 1 < 4 := by
  refine ⟨by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)], ?_⟩
  have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
  rw [Real.exp_neg] at hhalf
  have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have := mul_lt_mul_of_pos_left hhalf (Real.exp_pos (1 / 2 : ℝ))
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this; linarith
  rw [show Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 from by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma log_asymp_bounds {p : ℝ} (hp : 4096 ≤ p) :
    6 < Real.log p ∧ Real.log p ≤ 2 * Real.sqrt p ∧
    Real.log p / p ≤ 1 / 32 ∧ (Real.log p) ^ 2 / p ≤ 1 / 4 := by
  have hp_pos : 0 < p := by linarith
  have hlog_ge6 : 6 < Real.log p := by
    have hexp6 : Real.exp 6 < p := by
      rw [show Real.exp 6 = (Real.exp 1) ^ 6 from by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_lt_pow_left₀ exp_one_bounds.2 (Real.exp_pos 1).le (by norm_num)).trans_le
        (by norm_num; exact hp)
    exact (Real.log_exp 6).symm ▸ Real.log_lt_log (Real.exp_pos 6) hexp6
  have hsq_ge : 64 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_pos : 0 < Real.sqrt p := by linarith
  have hp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
  have hlog_sqrt : Real.log p ≤ 2 * Real.sqrt p := by
    have h2 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos (1 / 2 : ℝ))).trans
      (by linarith : p ^ (1 / 2 : ℝ) - 1 ≤ p ^ (1 / 2 : ℝ))
    rw [Real.log_rpow hp_pos, ← Real.sqrt_eq_rpow] at h2; linarith
  have hlog_div : Real.log p / p ≤ 1 / 32 := by
    calc Real.log p / p ≤ (2 * Real.sqrt p) / p := by gcongr
      _ = 2 / Real.sqrt p := by nth_rw 2 [← hp_sq]; field_simp [hsq_pos.ne']
      _ ≤ 1 / 32 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_ge).trans_eq
          (by norm_num)
  have hlog_sq : (Real.log p) ^ 2 / p ≤ 1 / 4 := by
    have h4 := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp_pos (1 / 4 : ℝ))).trans
      (by linarith : p ^ (1 / 4 : ℝ) - 1 ≤ p ^ (1 / 4 : ℝ))
    rw [Real.log_rpow hp_pos] at h4
    have hsq_le : (Real.log p) ^ 2 ≤ 16 * Real.sqrt p := by
      have hsq := pow_le_pow_left₀ (by linarith) (by linarith : Real.log p ≤ 4 * p ^ (1 / 4 : ℝ)) 2
      have hpow : (p ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt p := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]; norm_num
      nlinarith [hsq, hpow]
    calc (Real.log p) ^ 2 / p ≤ 16 * Real.sqrt p / p := by gcongr
      _ = 16 / Real.sqrt p := by nth_rw 2 [← hp_sq]; field_simp [hsq_pos.ne']
      _ ≤ 1 / 4 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_ge).trans_eq
          (by norm_num)
  exact ⟨hlog_ge6, hlog_sqrt, hlog_div, hlog_sq⟩

private lemma universalSlackBound_asymp_le {p : ℝ} (hp : 4096 ≤ p) :
    let T := Nat.ceil (2 * p)
    2 ≤ T ∧ (T : ℝ) + 1 ≥ 2 * p ∧ universalSlackBound p T ≤ Real.log p + 14 := by
  intro T
  have hp_pos : 0 < p := by linarith
  have hp2 : 2 < p := by linarith
  have hT_low : 2 * p ≤ (T : ℝ) := Nat.le_ceil (2 * p)
  have hT_upp : (T : ℝ) < 2 * p + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT2 : 2 ≤ T := by exact_mod_cast (by linarith : (2 : ℝ) ≤ T)
  obtain ⟨_, _, hlog_div, hlog_sq⟩ := log_asymp_bounds hp
  let N₀ := universalN0 p T
  have hN1 : (1 : ℝ) ≤ N₀ := by
    have := (universalN0_bounds hp2 hT2).1; exact_mod_cast (by omega : 1 ≤ N₀)
  have hN₀_le : (N₀ : ℝ) ≤ p ^ 7 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (T : ℝ) ≤ (5 / 2 : ℝ) * p) hp_pos.le
    have hprod : p * (T : ℝ) * ((T : ℝ) + 1) ≤ (15 / 2 : ℝ) * p ^ 3 := by
      have h2 := mul_le_mul h1 (by linarith : (T : ℝ) + 1 ≤ 3 * p) (by positivity) (by positivity)
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hprod 2
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (p * (T : ℝ) * ((T : ℝ) + 1)) ^ 2)
    have hp5 : (4 : ℝ) ≤ p ^ 5 := (by norm_num : (4 : ℝ) ≤ 4096).trans
      ((by simpa using hp : 4096 ≤ p ^ 1).trans (pow_le_pow_right₀ (by linarith) (by norm_num)))
    have h64 : (N₀ : ℝ) ≤ 64 * p ^ 6 := by
      dsimp only [N₀]; rw [universalN0_apply]; push_cast; nlinarith
    nlinarith [pow_pos hp_pos 6]
  let u : ℝ := 7 * (Real.log p / p)
  have hu_le : 0 ≤ u ∧ u ≤ 1 / 4 := ⟨by dsimp only [u]; positivity, by dsimp only [u]; linarith⟩
  have hexp_u : Real.exp u ≤ 1 + 2 * u := by
    have h1 := Real.add_one_le_exp (-u); rw [Real.exp_neg] at h1
    have h1mu : 0 < 1 - u := by linarith
    have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u)]; exact inv_anti₀ h1mu (by linarith)
    exact hinv.trans ((inv_le_iff_one_le_mul₀ h1mu).2 (by nlinarith))
  have hN_pow_le : (N₀ : ℝ) ^ (1 / p) ≤ 1 + 2 * u := by
    have hpow := Real.rpow_le_rpow (by positivity) hN₀_le (by positivity : 0 ≤ 1 / p)
    have heq : (p ^ 7) ^ (1 / p) = Real.exp u := by
      rw [Real.rpow_def_of_pos (pow_pos hp_pos 7), Real.log_pow]; congr 1; dsimp only [u]; ring
    rw [heq] at hpow; exact hpow.trans hexp_u
  let π₀ := universalPi0 p T
  have hpi_low : 1 / 3 ≤ π₀ := by
    dsimp only [π₀]; rw [universalPi0_apply, le_div_iff₀ (by positivity)]
    linarith [Real.one_le_rpow hN1 (by positivity : 0 ≤ 1 / p)]
  have h1mp_le : 1 - π₀ ≤ 1 / 2 + u / 2 := by
    dsimp only [π₀]; rw [universalPi0_apply]
    have hden_pos : 0 < 1 + (N₀ : ℝ) ^ (1 / p) := by positivity
    rw [show 1 - 1 / (1 + (N₀ : ℝ) ^ (1 / p)) =
        (N₀ : ℝ) ^ (1 / p) / (1 + (N₀ : ℝ) ^ (1 / p)) from by field_simp [hden_pos.ne']; ring,
      div_le_iff₀ hden_pos]; nlinarith
  have hlog_pi : (1 / 2 : ℝ) * Real.log (1 + 2 / π₀) ≤ 3 / 2 := by
    have harg : 1 + 2 / π₀ ≤ 7 := by
      linarith [(div_le_iff₀ (by linarith)).2 (by linarith : 2 ≤ 6 * π₀)]
    have h7e : (7 : ℝ) < Real.exp 3 := by
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 from by rw [← Real.exp_nat_mul]; norm_num]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_bounds.1 zero_le_two (by norm_num))
    have hlg := Real.log_le_log (by linarith [show 0 < 2 / π₀ by positivity]) (harg.trans h7e.le)
    rw [Real.log_exp] at hlg; linarith
  have hlog_T : 1 + Real.log (1 + (T : ℝ) ^ dualExp p) ≤ 5 + Real.log p := by
    have hTr_exp : (T : ℝ) ^ (1 / (p - 1)) ≤ 2 := by
      have h1 := Real.rpow_le_rpow (by positivity) (by nlinarith : (T : ℝ) ≤ p ^ 2)
        (div_nonneg zero_le_one (by linarith : 0 ≤ p - 1))
      have h2 : (p ^ 2) ^ (1 / (p - 1)) = Real.exp (2 * Real.log p / (p - 1)) := by
        rw [Real.rpow_def_of_pos (pow_pos hp_pos 2), Real.log_pow]; congr 1; ring
      have h3 : 2 * Real.log p / (p - 1) ≤ u := by
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.log p)
          (by positivity : 0 < p / 2) (by linarith : p / 2 ≤ p - 1)
        have heq : 2 * Real.log p / (p / 2) = 4 * (Real.log p / p) := by ring
        dsimp only [u]; linarith
      exact h1.trans (h2.symm ▸ (Real.exp_le_exp.2 h3).trans (by linarith))
    have hdr_split : dualExp p = 1 + 1 / (p - 1) := by
      rw [dualExp_apply]; field_simp [(by linarith : p - 1 ≠ 0)]; ring
    have hTr_le : (T : ℝ) ^ dualExp p ≤ 6 * p := by
      rw [hdr_split, Real.rpow_add (by linarith), Real.rpow_one]
      linarith [mul_le_mul (by linarith : (T : ℝ) ≤ 3 * p) hTr_exp
        (Real.rpow_nonneg (by positivity) _) (by positivity)]
    have h12e : (12 : ℝ) < Real.exp 4 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ 4 from by rw [← Real.exp_nat_mul]; norm_num]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_bounds.1 zero_le_two (by norm_num))
    have hlog12 : Real.log 12 ≤ 4 := by
      rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) h12e.le
    have hlog_le := Real.log_le_log (by positivity : 0 < 1 + (T : ℝ) ^ dualExp p)
      (by linarith : 1 + (T : ℝ) ^ dualExp p ≤ 12 * p)
    rw [Real.log_mul (by norm_num) hp_pos.ne'] at hlog_le; linarith
  have hbracket : (1 / 2 : ℝ) * Real.log (1 + 2 / π₀) +
      (1 - π₀) * (1 + Real.log (1 + (T : ℝ) ^ dualExp p)) ≤ 6 + (1 / 2 : ℝ) * Real.log p := by
    have hlogT_nn : 0 ≤ 1 + Real.log (1 + (T : ℝ) ^ dualExp p) := by
      linarith [Real.log_nonneg (by linarith [Real.rpow_nonneg (Nat.cast_nonneg T) (dualExp p)] :
        1 ≤ 1 + (T : ℝ) ^ dualExp p)]
    have hprod := mul_le_mul h1mp_le hlog_T hlogT_nn (by linarith)
    have hu_log : u * Real.log p ≤ 7 / 4 := by
      rw [show u * Real.log p = 7 * ((Real.log p) ^ 2 / p) from by dsimp only [u]; ring]; linarith
    have hexpand : (1 / 2 + u / 2) * (5 + Real.log p) =
        5 / 2 + (1 / 2) * Real.log p + (5 / 2) * u + (1 / 2) * (u * Real.log p) := by ring
    linarith
  have hT_div : (T : ℝ) / p ≤ 2 + 1 / p := by
    rw [div_le_iff₀ hp_pos]; field_simp [hp_pos.ne']; linarith
  have hTp_mul : (T : ℝ) / p * (6 + (1 / 2 : ℝ) * Real.log p) ≤ Real.log p + 13 := by
    have h1 := mul_le_mul_of_nonneg_right hT_div (by linarith : 0 ≤ 6 + (1 / 2 : ℝ) * Real.log p)
    have hexp : (2 + 1 / p) * (6 + (1 / 2 : ℝ) * Real.log p) =
        12 + Real.log p + 6 / p + (1 / 2 : ℝ) * (Real.log p / p) := by ring
    have h6p : 6 / p ≤ 1 / 2 := by rw [div_le_iff₀ hp_pos]; linarith
    linarith
  have hmul_full := mul_le_mul_of_nonneg_left hbracket (by positivity : 0 ≤ (T : ℝ) / p)
  have h3p : 3 / p ≤ 1 := by rw [div_le_iff₀ hp_pos]; linarith
  rw [universalSlackBound_apply]
  exact ⟨hT2, by linarith, by dsimp only [π₀] at hmul_full; linarith⟩

/-- Theorem `thm:universal-lower` (individual learner lower bound, explicit constants `C₀ = 40`,
`P₀ = 4096`): for `4096 ≤ p`, any learner family `L` with `HasSmallLossCoeffFor p C L` satisfies
`(2 - 40 / Real.log p) * (p / Real.log p) ≤ C`. -/
theorem hasSmallLossCoeffFor_lower_bound {p C : ℝ} (hp : 4096 ≤ p)
    {L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)}
    (hC : HasSmallLossCoeffFor p C L) :
    (2 - 40 / Real.log p) * (p / Real.log p) ≤ C := by
  have hp1 : 1 < p := by linarith
  have hp2 : 2 < p := by linarith
  have hC0 : 0 ≤ C := nonneg_of_hasSmallLossCoeffFor hp1 hC
  obtain ⟨_, hlog_sqrt, _, hlog_sq⟩ := log_asymp_bounds hp
  have hlp_pos : 0 < Real.log p := by linarith
  let T := Nat.ceil (2 * p)
  obtain ⟨hT2, hT1_ge, hU_le⟩ := universalSlackBound_asymp_le hp
  let d := universalN0 p T
  have hd1 : 1 ≤ d := Nat.one_le_of_lt ((Nat.succ_pos T).trans_le (universalN0_bounds hp2 hT2).1)
  have hfin := universal_finite_lower_bound hp2 hT2 le_rfl (L d (T + 1))
    (fun θ hθ ↦ ((HasSmallLossCoeffFor_iff p C L).1 hC) d (T + 1) hd1 θ hθ)
  let U := universalSlackBound p T
  have hU_nn : 0 ≤ U := by
    dsimp only [U]; rw [universalSlackBound_apply]
    have hpi := universalPi0_bounds hp2 hT2
    have h1 : 0 ≤ Real.log (1 + 2 / universalPi0 p T) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg zero_le_two hpi.1.le))
    have h2 : 0 ≤ Real.log (1 + (T : ℝ) ^ dualExp p) :=
      Real.log_nonneg (by linarith [Real.rpow_nonneg (Nat.cast_nonneg T) (dualExp p)])
    have h3 : 0 ≤ 1 - universalPi0 p T := by linarith
    positivity
  have hU_pow_le : U ^ (1 / dualExp p) ≤ 1 + U := by
    have hr1 := (one_lt_dualExp_le_two hp2.le).1
    rcases le_or_gt U 1 with hU1 | h1U
    · exact (Real.rpow_le_one hU_nn hU1 (by positivity)).trans (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le h1U.le
        ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)).trans (by rw [Real.rpow_one]; linarith)
  have hden_pos : 0 < 1 + U ^ (1 / dualExp p) := by
    have := Real.rpow_nonneg hU_nn (1 / dualExp p); linarith
  have hnum_ge : 2 * p - 4 * Real.log p ≤ (T : ℝ) + 1 - U := by dsimp only [U]; linarith
  have hnum_nn : 0 ≤ 2 * p - 4 * Real.log p := by
    have h64 : 64 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ p)]
  have hratio_ge : (2 * p - 4 * Real.log p) / (Real.log p + 16) ≤
      ((T : ℝ) + 1 - U) / (1 + U ^ (1 / dualExp p)) :=
    div_le_div₀ (by linarith) hnum_ge hden_pos (by linarith)
  by_cases hL16 : Real.log p < 16
  · have h1 : 2 - 40 / Real.log p ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hlp_pos]; linarith
    exact (mul_nonpos_of_nonpos_of_nonneg h1 (by positivity)).trans hC0
  · push Not at hL16
    have hinv_le : (1 - 16 / Real.log p) / Real.log p ≤ 1 / (Real.log p + 16) := by
      rw [div_le_div_iff₀ hlp_pos (by positivity),
        show (1 - 16 / Real.log p) * (Real.log p + 16) = Real.log p - 256 / Real.log p from by
          field_simp [hlp_pos.ne']; ring, one_mul]
      linarith [show 0 ≤ 256 / Real.log p by positivity]
    have hmul_low := (mul_le_mul_of_nonneg_left hinv_le hnum_nn).trans_eq (by ring :
      (2 * p - 4 * Real.log p) * (1 / (Real.log p + 16)) =
        (2 * p - 4 * Real.log p) / (Real.log p + 16))
    have heq_main : (2 * p - 4 * Real.log p) * ((1 - 16 / Real.log p) / Real.log p) =
        (2 - 32 / Real.log p - 4 * (Real.log p / p) + 64 / p) * (p / Real.log p) := by
      field_simp [hlp_pos.ne', (by linarith : p ≠ 0)]; ring
    have h4_le : 4 * (Real.log p / p) ≤ 1 / Real.log p := by
      rw [le_div_iff₀ hlp_pos,
        show 4 * (Real.log p / p) * Real.log p = 4 * ((Real.log p) ^ 2 / p) from by ring]
      linarith
    have hcoeff_ge : 2 - 40 / Real.log p ≤
        2 - 32 / Real.log p - 4 * (Real.log p / p) + 64 / p := by
      have h1 : 32 / Real.log p + 1 / Real.log p ≤ 40 / Real.log p := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hlp_pos.le
      linarith [show (0 : ℝ) ≤ 64 / p by positivity]
    have hlead : (2 - 40 / Real.log p) * (p / Real.log p) ≤
        (2 * p - 4 * Real.log p) * ((1 - 16 / Real.log p) / Real.log p) := by
      rw [heq_main]; exact mul_le_mul_of_nonneg_right hcoeff_ge (by positivity)
    exact hlead.trans (hmul_low.trans (hratio_ge.trans hfin))

/-- Theorem `thm:universal-lower` (universal infimum lower bound, explicit constants `C₀ = 40`,
`P₀ = 4096`): for `4096 ≤ p`, `(2 - 40 / Real.log p) * (p / Real.log p) ≤ infSmallLossCoeff p`. -/
theorem universal_lower_coeff_bound {p : ℝ} (hp : 4096 ≤ p) :
    (2 - 40 / Real.log p) * (p / Real.log p) ≤ infSmallLossCoeff p := by
  have hp2 : 2 ≤ p := by linarith
  let L_alg : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p) :=
    fun d _T ↦ if hd : 1 ≤ d then algOneClockLearner d hd p hp2 else zeroLearner d (by linarith)
  have hL_alg : HasSmallLossCoeffFor p (oneClockFiniteCoeff p) L_alg := by
    rw [HasSmallLossCoeffFor_iff]; intro d T hd θ hθ
    have hL_eq : L_alg d T = algOneClockLearner d hd p hp2 := by dsimp only [L_alg]; split_ifs; rfl
    have heq : (fun ω : (algOneClockLearner d hd p hp2).Ω ↦
        regret p (fun t ↦ (algOneClockLearner d hd p hp2).eval ω t θ) θ T) =
        fun _ ↦ regret p (algOneClockAction p θ) θ T := funext fun ω ↦ by
      rw [regret_apply, regret_apply]; congr 1
      exact Finset.sum_congr rfl fun t _ ↦ by rw [algOneClockLearner_eval hd hp2 ω t θ]
    rw [hL_eq, heq, MeasureTheory.integral_const, probReal_univ, one_smul]
    exact algOneClock_finite_regret hd hp2 θ T hθ
  have hne : {C : ℝ | ∃ L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p),
      HasSmallLossCoeffFor p C L}.Nonempty := ⟨oneClockFiniteCoeff p, L_alg, hL_alg⟩
  rw [infSmallLossCoeff_apply]
  exact le_csInf hne fun C ⟨L, hCL⟩ ↦ hasSmallLossCoeffFor_lower_bound hp hCL

end UniversalLowerBounds

end Papers.arxiv_2610_36097
