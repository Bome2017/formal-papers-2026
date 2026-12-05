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

public import Papers.arxiv_2610_36097.CollinearBias
public import Papers.arxiv_2610_36097.Switching
public import Papers.arxiv_2610_36097.QuadReduction
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2610_36097.MeasurableLearners

/-!
# Stochastic Signal Adaptation and Cancellation Rates

Formalization of `eq:stochastic-bregman-information`, `eq:stochastic-hindsight-decomposition`,
`eq:stochastic-profile-limit`, `eq:stochastic-norm-remainder`, and Theorem `thm:stochastic-signal`
(`eq:stochastic-cancellation-rate`) for FTL, Algorithm 1 (`algOneClockAction`), and Algorithm 2
(`algLpHybridAction`), along with reusable stochastic helper theorems (`integrable_of_meas_bd`,
`integral_inner_eq`, `integrable_inner_const`), from Jack J. Mayo, *Minimax-Optimal Small-Loss
Bounds for Online Linear Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`,
`olo_paper_stochastic_core.tex:1-77` and `olo_paper_stochastic_proofs.tex:1-251`), under
standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2610_36097

/-! ### 1. Generalized Harmonic Sum and Profile Comparison (`eq:stochastic-profile-limit`) -/

section HarmonicProfile

/-- Generalized harmonic sum $\mathcal H_r(T) = \sum_{n=1}^{T-1} n^{-r/2}$ with
$\mathcal H_r(1) = 0$. -/
def genHarmonicSum (r : ℝ) (T : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-(r / 2))

/-- Pointwise unfolding of `genHarmonicSum`. -/
theorem genHarmonicSum_apply (r : ℝ) (T : ℕ) :
    genHarmonicSum r T = ∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-(r / 2)) := by rfl

/-- Base value `genHarmonicSum r 0 = 0`. -/
@[simp] theorem genHarmonicSum_zero (r : ℝ) :
    genHarmonicSum r 0 = 0 := by simp [genHarmonicSum_apply]

/-- Base value `genHarmonicSum r 1 = 0`. -/
@[simp] theorem genHarmonicSum_one (r : ℝ) :
    genHarmonicSum r 1 = 0 := by simp [genHarmonicSum_apply]

/-- Nonnegativity of `genHarmonicSum`. -/
theorem genHarmonicSum_nonneg (r : ℝ) (T : ℕ) : 0 ≤ genHarmonicSum r T :=
  Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _

private lemma antitone_Ico_mvt {f F : ℝ → ℝ}
    (hf_anti : ∀ a b : ℝ, 0 < a → a ≤ b → f b ≤ f a)
    (hF_cont : ContinuousOn F (Set.Ici (1 : ℝ)))
    (hF_deriv : ∀ x : ℝ, 1 < x → HasDerivAt F (f x) x) {T : ℕ} (hT : 1 ≤ T) :
    F (T : ℝ) - F 1 ≤ ∑ n ∈ Finset.Ico 1 T, f (n : ℝ) ∧
      (2 ≤ T → ∑ n ∈ Finset.Ico 2 T, f (n : ℝ) ≤ F ((T - 1 : ℕ) : ℝ) - F 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → f ((k + 1 : ℕ) : ℝ) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ∧
      F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ≤ f (k : ℝ) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hsucc : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope F f (by linarith : (k : ℝ) < k + 1)
      (hF_cont.mono fun _ hx ↦ hk1.trans hx.1) fun x hx ↦ hF_deriv x (hk1.trans_lt hx.1)
    rw [show F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) = f ξ by
      rw [← hsucc, hs, add_sub_cancel_left, div_one]]
    exact ⟨hf_anti ξ _ (by linarith [hξ.1]) (hsucc ▸ hξ.2.le), hf_anti _ ξ (by linarith) hξ.1.le⟩
  have htele : ∀ a b : ℕ, a ≤ b →
      ∑ n ∈ Finset.Ico a b, (F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) = F (b : ℝ) - F (a : ℝ) := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  refine ⟨?_, fun hT2 ↦ ?_⟩
  · simpa [Nat.cast_one] using (htele 1 T hT).symm.trans_le
      (Finset.sum_le_sum fun n hn ↦ (hstep n (Finset.mem_Ico.1 hn).1).2)
  · have hsh : ∑ n ∈ Finset.Ico 2 T, f (n : ℝ) =
        ∑ k ∈ Finset.Ico 1 (T - 1), f ((k + 1 : ℕ) : ℝ) := by
      have h := (Finset.sum_Ico_add (fun n : ℕ ↦ f (n : ℝ)) 1 (T - 1) 1).symm
      rw [show 1 + 1 = 2 by omega, show T - 1 + 1 = T by omega] at h
      exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [add_comm])
    exact hsh ▸ (Finset.sum_le_sum fun k hk ↦ (hstep k (Finset.mem_Ico.1 hk).1).1).trans_eq
      (by simpa [Nat.cast_one] using htele 1 (T - 1) (by omega))

/-- Integral comparison bounds `eq:stochastic-profile-limit` for `genHarmonicSum`:
for `0 ≤ r ≤ 2` and `1 ≤ T`, if `r < 2` (`α = 1 - r / 2`) then
`(T^α - 1) / α ≤ genHarmonicSum r T ≤ (T^α - 1) / α + 1`; if `r = 2` then
`Real.log T ≤ genHarmonicSum 2 T ≤ Real.log T + 1`. -/
theorem genHarmonicSum_bounds {r : ℝ} (_hr0 : 0 ≤ r) (_hr2 : r ≤ 2) {T : ℕ} (hT : 1 ≤ T) :
    (r < 2 → let α := 1 - r / 2
      ((T : ℝ) ^ α - 1) / α ≤ genHarmonicSum r T ∧
        genHarmonicSum r T ≤ ((T : ℝ) ^ α - 1) / α + 1) ∧
    (r = 2 → Real.log (T : ℝ) ≤ genHarmonicSum 2 T ∧
      genHarmonicSum 2 T ≤ Real.log (T : ℝ) + 1) := by
  have hsplit : ∀ {s : ℝ} (hT2 : 2 ≤ T),
      genHarmonicSum s T = 1 + ∑ n ∈ Finset.Ico 2 T, (n : ℝ) ^ (-(s / 2)) := fun {s} hT2 ↦ by
    rw [genHarmonicSum_apply, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hT2,
      Nat.Ico_succ_singleton, Finset.sum_singleton]; simp
  refine ⟨fun hr_lt ↦ ?_, fun hr_eq ↦ ?_⟩
  · intro α; have hα : 0 < α := by dsimp [α]; linarith
    have hf_anti : ∀ a b : ℝ, 0 < a → a ≤ b → b ^ (-(r / 2)) ≤ a ^ (-(r / 2)) :=
      fun _ _ ha hab ↦ Real.rpow_le_rpow_of_nonpos ha hab (by linarith)
    obtain ⟨hlo, hhi2⟩ := antitone_Ico_mvt hf_anti
      ((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).div_const α).continuousOn
      (fun x hx ↦ ((hasDerivAt_id' x).rpow_const (p := α) (Or.inl (by linarith))).div_const α
        |>.congr_deriv (by
          dsimp [α]; rw [show 1 - r / 2 - 1 = -(r / 2) by ring]; field_simp [hα.ne'])) hT
    dsimp only [id_eq] at hlo hhi2; rw [Real.one_rpow, ← sub_div] at hlo
    refine ⟨by simpa [genHarmonicSum_apply] using hlo, ?_⟩
    rcases eq_or_lt_of_le hT with rfl | hT2
    · simp [genHarmonicSum_one]
    · have h2 := hhi2 hT2; rw [Real.one_rpow, ← sub_div] at h2
      have hmono : (((T - 1 : ℕ) : ℝ) ^ α - 1) / α ≤ ((T : ℝ) ^ α - 1) / α :=
        div_le_div_of_nonneg_right (sub_le_sub_right (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.sub_le T 1) hα.le) _) hα.le
      linarith [hsplit (s := r) hT2]
  · subst hr_eq
    obtain ⟨hlo, hhi2⟩ := antitone_Ico_mvt
      (fun _ _ ha hab ↦ Real.rpow_le_rpow_of_nonpos ha hab (by norm_num : (-(2 / 2 : ℝ)) ≤ 0))
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [Set.mem_Ici.1 hx]))
      (fun x hx ↦ (Real.hasDerivAt_log (by linarith : x ≠ 0)).congr_deriv (by
        rw [← Real.rpow_neg_one]; congr 1; norm_num)) hT
    refine ⟨by simpa [genHarmonicSum_apply, Real.log_one] using hlo, ?_⟩
    rcases eq_or_lt_of_le hT with rfl | hT2
    · simp [genHarmonicSum_one]
    · have hmono := Real.log_le_log (Nat.cast_pos.2 (by omega))
        (by exact_mod_cast Nat.sub_le T 1 : ((T - 1 : ℕ) : ℝ) ≤ T)
      have h2 := hhi2 hT2; rw [Real.log_one, sub_zero] at h2; linarith [hsplit (s := 2) hT2]

private lemma genHarmonicSum_ge_half_rpow {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) {T : ℕ}
    (hT : 2 ≤ T) : (T : ℝ) ^ (1 - r / 2) / 2 ≤ genHarmonicSum r T := by
  have hTm1 : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hhalf : (T : ℝ) / 2 ≤ ((T - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]; linarith
  have h1 := Real.rpow_le_rpow (by positivity) hhalf (by linarith : 0 ≤ 1 - r / 2)
  rw [Real.div_rpow (Nat.cast_nonneg T) zero_le_two] at h1
  have h2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith : 1 - r / 2 ≤ 1)).trans_eq (Real.rpow_one 2)
  refine ((div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    (Real.rpow_pos_of_pos zero_lt_two _) h2).trans h1).trans
      (le_trans ?_ (Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.2 (Finset.mem_Ico.1 hn).1)
        (by exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_Ico.1 hn).2 :
          (n : ℝ) ≤ ((T - 1 : ℕ) : ℝ)) (by linarith)))
  rw [show (1 - r / 2 : ℝ) = 1 + -(r / 2) by ring, Real.rpow_add hTm1, Real.rpow_one]
  simp [Nat.card_Ico]

/-- Integral comparison bound `∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-r) ≤ 1 + 1 / (r - 1)` for
`1 < r`. -/
theorem sum_Ico_rpow_neg_le {r : ℝ} (hr : 1 < r) (T : ℕ) :
    ∑ n ∈ Finset.Ico 1 T, (n : ℝ) ^ (-r) ≤ 1 + 1 / (r - 1) := by
  have hr1 : 0 < r - 1 := sub_pos.2 hr
  rcases le_or_gt T 1 with hT1 | hT2
  · rw [Finset.Ico_eq_empty_of_le hT1, Finset.sum_empty]; positivity
  · let F : ℝ → ℝ := fun x ↦ -x ^ (1 - r) / (r - 1)
    have hFc : ContinuousOn F (Set.Ici 1) := ((continuousOn_id.rpow_const fun x hx ↦ Or.inl
      (ne_of_gt (by change (0 : ℝ) < x; linarith [Set.mem_Ici.1 hx]))).neg).div_const _
    have hhi := (antitone_Ico_mvt (fun _ _ ha hab ↦ Real.rpow_le_rpow_of_nonpos ha hab
      (by linarith : -r ≤ 0)) hFc (fun x hx ↦ (((hasDerivAt_id' x).rpow_const (p := 1 - r)
        (Or.inl (by linarith))).neg |>.div_const (r - 1)).congr_deriv
          (by rw [show 1 - r - 1 = -r by ring]; field_simp [hr1.ne']; ring))
      (by omega : 1 ≤ T)).2 hT2
    have hF_np : F ((T - 1 : ℕ) : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hr1.le
    have hF1 : -F 1 = 1 / (r - 1) := by dsimp [F]; rw [Real.one_rpow]; ring
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hT2,
      Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
    linarith

/-- Geometric series tail bound `∑ n ∈ Finset.Ico 1 T, Real.exp (-(n : ℝ) * δ) ≤ δ⁻¹` for
`0 < δ`. -/
theorem sum_Ico_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ n ∈ Finset.Ico 1 T, Real.exp (-(n : ℝ) * δ) ≤ δ⁻¹ := by
  rcases le_or_gt T 1 with hT1 | hT2
  · rw [Finset.Ico_eq_empty_of_le hT1, Finset.sum_empty]; positivity
  · set u : ℝ := Real.exp (-δ); have hu1 : u < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ)
    have hshift : ∑ n ∈ Finset.Ico 1 T, Real.exp (-(n : ℝ) * δ) =
        u * ∑ k ∈ Finset.range (T - 1), u ^ k := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [u]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hgeom : ∑ k ∈ Finset.range (T - 1), u ^ k ≤ (1 - u)⁻¹ := by
      rw [geom_sum_eq hu1.ne, div_eq_mul_inv, show (u ^ (T - 1) - 1) * (u - 1)⁻¹ =
          (1 - u ^ (T - 1)) * (1 - u)⁻¹ by
        field_simp [(sub_pos.2 hu1).ne', sub_ne_zero.2 hu1.ne]; ring]
      exact mul_le_of_le_one_left (inv_nonneg.2 (sub_pos.2 hu1).le)
        (by linarith [pow_nonneg (Real.exp_pos (-δ)).le (T - 1)])
    have hinv : u * (1 - u)⁻¹ ≤ δ⁻¹ := by
      rw [show u * (1 - u)⁻¹ = (Real.exp δ - 1)⁻¹ by
        dsimp [u]; rw [Real.exp_neg]; field_simp [(Real.exp_pos δ).ne']]
      exact inv_anti₀ hδ (by linarith [Real.add_one_le_exp δ])
    exact hshift.symm ▸ (mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le).trans hinv

/-- Integral comparison bound `∑ n ∈ Finset.Ico 1 T, Real.exp (-c * Real.sqrt n) ≤ 2 / c ^ 2`
for `0 < c`. -/
theorem sum_Ico_exp_neg_sqrt_le {c : ℝ} (hc : 0 < c) (T : ℕ) :
    ∑ n ∈ Finset.Ico 1 T, Real.exp (-c * Real.sqrt n) ≤ 2 / c ^ 2 := by
  rcases le_or_gt T 1 with hT1 | hT2
  · rw [Finset.Ico_eq_empty_of_le hT1, Finset.sum_empty]; positivity
  · let g : ℝ → ℝ :=
      fun x ↦ ((-2 : ℝ) * (c * Real.sqrt x + 1) / c ^ 2) * Real.exp (-c * Real.sqrt x)
    have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (Real.exp (-c * Real.sqrt x)) x := fun x hx ↦ by
      have h2 := (((Real.hasDerivAt_sqrt hx.ne').const_mul c).add_const 1
        |>.const_mul (-2 : ℝ)).div_const (c ^ 2)
      have h3 := ((Real.hasDerivAt_sqrt hx.ne').const_mul (-c)).exp
      exact (h2.mul h3).congr_deriv (by field_simp [hc.ne', (Real.sqrt_pos.2 hx).ne']; ring)
    have hstep : ∀ k ∈ Finset.range (T - 1),
        Real.exp (-c * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ g ((k + 1 : ℕ) : ℝ) - g (k : ℝ) :=
      fun k _ ↦ by
        have hsucc : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
        obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ Real.exp (-c * Real.sqrt x))
          (by linarith : (k : ℝ) < k + 1) (by fun_prop : Continuous g).continuousOn
          fun x hx ↦ hg_deriv x (lt_of_le_of_lt (Nat.cast_nonneg k) hx.1)
        rw [show g ((k + 1 : ℕ) : ℝ) - g (k : ℝ) = Real.exp (-c * Real.sqrt ξ) by
          rw [← hsucc, hs, add_sub_cancel_left, div_one], Real.exp_le_exp]
        nlinarith [Real.sqrt_le_sqrt (hsucc ▸ hξ.2.le)]
    have hshift : ∑ n ∈ Finset.Ico 1 T, Real.exp (-c * Real.sqrt n) =
        ∑ k ∈ Finset.range (T - 1), Real.exp (-c * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by congr 3; push_cast; ring
    have htele : ∑ k ∈ Finset.range (T - 1), (g ((k + 1 : ℕ) : ℝ) - g (k : ℝ)) =
        g ((T - 1 : ℕ) : ℝ) - g 0 := by
      simpa [Nat.cast_zero] using Finset.sum_range_sub (fun k ↦ g (k : ℝ)) (T - 1)
    have hg_np : g ((T - 1 : ℕ) : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
        (sq_nonneg c)) (Real.exp_pos _).le
    have hg0 : g 0 = -(2 / c ^ 2) := by dsimp [g]; simp [Real.sqrt_zero]; ring
    rw [hshift]; linarith [Finset.sum_le_sum hstep]

end HarmonicProfile

/-! ### 2. Sample Decomposition, Bregman Information, and Hindsight Decomposition -/

section BregmanInformationAndHindsight

/-- Empirical mean $\bar\theta_T = T^{-1} \sum_{t < T} \theta_t$. -/
def empMean {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t

/-- Pointwise unfolding of `empMean`. -/
theorem empMean_apply {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    empMean θ T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, θ t := by rfl

/-- At `T = 0`, `empMean θ 0 = 0`. -/
@[simp]
theorem empMean_zero {d : ℕ} (θ : ℕ → EuclideanSpace ℝ (Fin d)) : empMean θ 0 = 0 := by
  simp [empMean_apply]

/-- Deterministic Bregman sample decomposition:
`slack p θ T = ∑ t < T, supportBregman p (θ t) (empMean θ T)` and
`∑ t < T, supportBregman p (θ t) μ = slack p θ T + T * supportBregman p (empMean θ T) μ`. -/
theorem supportBregman_sample_decomp {d : ℕ} {p : ℝ} (hp : 1 < p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (μ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    slack p θ T = ∑ t ∈ Finset.range T, supportBregman p (θ t) (empMean θ T) ∧
      ∑ t ∈ Finset.range T, supportBregman p (θ t) μ =
        slack p θ T + (T : ℝ) * supportBregman p (empMean θ T) μ := by
  rcases eq_or_ne T 0 with rfl | hT0
  · simp [slack_apply, supportFun_zero hp]
  · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)
    have hsum_eq : ∑ t ∈ Finset.range T, θ t = (T : ℝ) • empMean θ T := by
      rw [empMean_apply, smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul]
    have hY_norm : supportFun p (negCumLoss θ T) = (T : ℝ) * supportFun p (empMean θ T) := by
      rw [negCumLoss_apply, supportFun_neg, hsum_eq, supportFun_smul hp, abs_of_pos hT_pos]
    refine ⟨?_, ?_⟩
    · simp_rw [supportBregman_apply, Finset.sum_sub_distrib, ← inner_sum, hsum_eq,
        inner_smul_right, inner_ftlSelect_self hp, slack_apply, cumLossNorm_apply, hY_norm]
    · simp_rw [supportBregman_apply, Finset.sum_sub_distrib, ← inner_sum, hsum_eq,
        inner_smul_right, slack_apply, cumLossNorm_apply, hY_norm]; ring

private lemma supportFun_finset_sum_le {d : ℕ} {p : ℝ} (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    supportFun p (∑ t ∈ Finset.range T, v t) ≤ ∑ t ∈ Finset.range T, supportFun p (v t) := by
  induction T with
  | zero => simp [supportFun_zero hp]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (supportFun_add_le hp _ _).trans (add_le_add ih le_rfl)

private lemma supportFun_empMean_le_one {d : ℕ} {p : ℝ} (hp : 1 < p)
    {v : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ t, supportFun p (v t) ≤ 1) : supportFun p (empMean v n) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [empMean_apply, supportFun_smul hp, abs_of_pos (inv_pos.2 hn_pos)]
  exact (mul_le_mul_of_nonneg_left ((supportFun_finset_sum_le hp v n).trans
    ((Finset.sum_le_sum fun t _ ↦ hv t).trans_eq (by simp))) (by positivity)).trans_eq
    (inv_mul_cancel₀ hn_pos.ne')

private lemma continuous_transverseProj {d : ℕ} (p : ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    Continuous (transverseProj p μ) := by
  rw [show transverseProj p μ = fun z ↦ z - (⟪ftlSelect p μ, z⟫_ℝ / supportFun p μ) • μ from
    funext (transverseProj_apply p μ)]
  exact continuous_id.sub
    ((((innerSL ℝ (ftlSelect p μ)).continuous).div_const _).smul continuous_const)

/-- A measurable real-valued function bounded almost everywhere on a probability space is
integrable. -/
theorem integrable_of_meas_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hm : Measurable f) {C : ℝ}
    (hbd : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (by filter_upwards [hbd] with ω hω; simpa [Real.norm_eq_abs] using hω)

/-- Integrability of `θ t` when `supportFun p (θ t ω) ≤ 1` almost everywhere (`2 ≤ p`). -/
theorem integrable_theta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (t : ℕ) : Integrable (θ t) P :=
  Integrable.of_bound (hθm t).aestronglyMeasurable 1
    (by filter_upwards [hθb t] with ω hω; exact (norm_le_supportFun hp (θ t ω)).trans hω)

/-- Integrability of `supportFun p (θ t ω)` when `supportFun p (θ t ω) ≤ 1` almost everywhere
(`2 ≤ p`). -/
theorem integrable_supportFun_theta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (t : ℕ) :
    Integrable (fun ω ↦ supportFun p (θ t ω)) P :=
  integrable_of_meas_bd ((continuous_supportFun (by linarith)).measurable.comp (hθm t))
    (by filter_upwards [hθb t] with ω hω; rwa [abs_of_nonneg (supportFun_nonneg p _)])

/-- Linearity of Bochner expectation with respect to a fixed left inner-product vector. -/
theorem integral_inner_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {φ : Ω → EuclideanSpace ℝ (Fin d)}
    (hφ : Integrable φ P) : ∫ ω, ⟪v, φ ω⟫_ℝ ∂P = ⟪v, ∫ ω, φ ω ∂P⟫_ℝ := by
  simpa only [innerSL_apply_apply] using (innerSL ℝ v).integral_comp_comm hφ

/-- Integrability of `ω ↦ ⟪v, φ ω⟫_ℝ` for an integrable `φ`. -/
theorem integrable_inner_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {φ : Ω → EuclideanSpace ℝ (Fin d)}
    (hφ : Integrable φ P) : Integrable (fun ω ↦ ⟪v, φ ω⟫_ℝ) P := by
  simpa only [innerSL_apply_apply] using (innerSL ℝ v).integrable_comp hφ

/-- Linear growth bound `supportBregman p a b ≤ 2 * supportFun p a` for `1 < p`. -/
theorem supportBregman_le_two_mul_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p)
    (a b : EuclideanSpace ℝ (Fin d)) : supportBregman p a b ≤ 2 * supportFun p a := by
  rw [supportBregman_apply]
  have h1 := (abs_inner_le_primalNorm_mul_supportFun hp (ftlSelect p b) a).trans
    (mul_le_of_le_one_left (supportFun_nonneg p a) (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp b)))
  linarith [(abs_le.1 h1).1]

/-- Measurability of the empirical Bregman slack `ω ↦ slack p (fun t ↦ θ t ω) T`. -/
theorem measurable_slack {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ} (hp : 1 < p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t)) (T : ℕ) :
    Measurable (fun ω ↦ slack p (fun t ↦ θ t ω) T) := by
  have hs := (continuous_supportFun (d := d) hp).measurable
  simp_rw [slack_apply, cumLossNorm_apply, negCumLoss_apply]
  exact (Finset.measurable_sum _ fun t _ ↦ hs.comp (hθm t)).sub
    (hs.comp (Finset.measurable_sum _ fun t _ ↦ hθm t).neg)

/-- Integrability of the empirical Bregman slack `ω ↦ slack p (fun t ↦ θ t ω) T`. -/
theorem integrable_slack {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 1 < p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    Integrable (fun ω ↦ slack p (fun t ↦ θ t ω) T) P := by
  refine integrable_of_meas_bd (measurable_slack hp hθm T) (C := 2 * (T : ℝ)) ?_
  filter_upwards [ae_all_iff.2 hθb] with ω hω
  rw [abs_of_nonneg (slack_nonneg hp _ T), slack_apply, cumLossNorm_apply]
  have h1 := (Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp : ∑ _t ∈ range T, (1 : ℝ) = T)
  linarith [supportFun_nonneg p (negCumLoss (fun t ↦ θ t ω) T)]

/-- Integrability of `ω ↦ supportFun p (∑ t ∈ Finset.range T, θ t ω)`. -/
theorem integrable_supportFun_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 1 < p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    Integrable (fun ω ↦ supportFun p (∑ t ∈ Finset.range T, θ t ω)) P :=
  integrable_of_meas_bd ((continuous_supportFun (d := d) hp).measurable.comp
    (Finset.measurable_sum _ fun t _ ↦ hθm t)) (C := (T : ℝ)) (by
      filter_upwards [ae_all_iff.2 hθb] with ω hω
      rw [abs_of_nonneg (supportFun_nonneg p _)]
      exact (supportFun_finset_sum_le hp _ T).trans
        ((Finset.sum_le_sum fun t _ ↦ hω t).trans (by simp)))

/-- Bregman-information identity `eq:stochastic-bregman-information`:
`0 ≤ γ`, `γ = E[D_h(θ_0, μ)]`, and
`T * γ - E[Δ_T] = T * E[D_h(empMean θ T, μ)] = E[h(∑_{t<T} θ_t)] - T * h(μ)`. -/
theorem stochastic_bregman_information {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    0 ≤ γ ∧ γ = ∫ ω, supportBregman p (θ 0 ω) μ ∂P ∧
      ∀ T : ℕ, (T : ℝ) * γ - ∫ ω, slack p (fun t ↦ θ t ω) T ∂P =
        (T : ℝ) * ∫ ω, supportBregman p (empMean (fun t ↦ θ t ω) T) μ ∂P ∧
      (T : ℝ) * ∫ ω, supportBregman p (empMean (fun t ↦ θ t ω) T) μ ∂P =
        (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ := by
  have hp1 : 1 < p := by linarith
  have hsup := continuous_supportFun (d := d) hp1
  intro μ γ; have hint_t := fun t ↦ integrable_theta hp hθm hθb t
  have hγ_eq : γ = ∫ ω, supportBregman p (θ 0 ω) μ ∂P := by
    simp_rw [supportBregman_apply]
    rw [integral_sub (integrable_supportFun_theta hp hθm hθb 0) (integrable_inner_const _
      (hint_t 0)), integral_inner_eq _ (hint_t 0), inner_ftlSelect_self hp1 μ]
  refine ⟨hγ_eq ▸ integral_nonneg fun ω ↦ supportBregman_nonneg hp1 (θ 0 ω) μ, hγ_eq, fun T ↦ ?_⟩
  have hint_sb : ∀ t, Integrable (fun ω ↦ supportBregman p (θ t ω) μ) P := fun t ↦ by
    simp_rw [supportBregman_apply]
    exact (integrable_supportFun_theta hp hθm hθb t).sub (integrable_inner_const _ (hint_t t))
  have hid_sb : ∀ t, ∫ ω, supportBregman p (θ t ω) μ ∂P = γ := fun t ↦ by
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ supportBregman p z μ) := by
      simp_rw [supportBregman_apply]; exact hsup.measurable.sub (innerSL ℝ _).continuous.measurable
    exact ((hθid t).comp hm).integral_eq.trans hγ_eq.symm
  refine ⟨?_, ?_⟩
  · have hpt : (fun ω ↦ (T : ℝ) * supportBregman p (empMean (fun t ↦ θ t ω) T) μ) =
        fun ω ↦ (∑ t ∈ Finset.range T, supportBregman p (θ t ω) μ) -
          slack p (fun t ↦ θ t ω) T :=
      funext fun ω ↦ by linarith [(supportBregman_sample_decomp hp1 (fun t ↦ θ t ω) μ T).2]
    rw [← integral_const_mul, hpt, integral_sub (integrable_finsetSum _ fun t _ ↦ hint_sb t)
        (integrable_slack hp1 hθm hθb T), integral_finsetSum _ fun t _ ↦ hint_sb t]
    simp_rw [hid_sb, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rcases eq_or_ne T 0 with rfl | hT0
    · simp [supportFun_zero hp1]
    · have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)
      have hpt : (fun ω ↦ (T : ℝ) * supportBregman p (empMean (fun t ↦ θ t ω) T) μ) =
          fun ω ↦ supportFun p (∑ t ∈ Finset.range T, θ t ω) -
            ∑ t ∈ Finset.range T, ⟪ftlSelect p μ, θ t ω⟫_ℝ := funext fun ω ↦ by
        rw [supportBregman_apply, empMean_apply, supportFun_smul hp1,
          abs_of_pos (inv_pos.2 hT_pos), inner_smul_right, inner_sum]; field_simp [hT_pos.ne']
      have ht_eq : ∀ t, ∫ ω, ⟪ftlSelect p μ, θ t ω⟫_ℝ ∂P = supportFun p μ := fun t ↦ by
        rw [integral_inner_eq _ (hint_t t), (hθid t).integral_eq, inner_ftlSelect_self hp1 μ]
      rw [← integral_const_mul, hpt, integral_sub (integrable_supportFun_sum hp1 hθm hθb T)
          (integrable_finsetSum _ fun t _ ↦ integrable_inner_const _ (hint_t t)),
        integral_finsetSum _ fun t _ ↦ integrable_inner_const _ (hint_t t)]
      simp_rw [ht_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma measurable_ftlSelect' {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Measurable (ftlSelect (d := d) p) := by
  have hr : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  rw [show ftlSelect (d := d) p = fun y ↦ WithLp.toLp 2 (fun i : Fin d ↦
      Convex.lpPowerDeriv (dualExp p) (y.ofLp i) / supportFun p y ^ (dualExp p - 1)) by
    ext y i; simp [ftlSelect_apply, Convex.lpVecNormGrad_apply, ← supportFun_apply]]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i ↦
    (((Convex.continuous_lpPowerDeriv hr).comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).measurable).div
      ((continuous_supportFun hp).rpow_const fun _ ↦ Or.inr (sub_pos.2 hr).le).measurable)

/-- Causality, feasibility in `lpBall d p`, and history measurability for an action rule `x`. -/
def IsMeasurableCausalLP {d : ℕ} (p : ℝ)
    (x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t θ', x t θ' ∈ lpBall d p) ∧
  (∀ t θ₁ θ₂, (∀ s < t, θ₁ s = θ₂ s) → x t θ₁ = x t θ₂) ∧
  (∀ t, Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
    x t (fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0)))

/-- Measurability of `ω ↦ x t (fun s ↦ θ s ω)` for a measurable causal learner `x`. -/
theorem causal_meas_of {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {p : ℝ}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    {x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxc : IsMeasurableCausalLP p x) (t : ℕ) : Measurable (fun ω ↦ x t (fun s ↦ θ s ω)) := by
  rw [show (fun ω ↦ x t (fun s ↦ θ s ω)) =
      (fun hist ↦ x t (fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0)) ∘
        fun ω (i : Fin t) ↦ θ i.1 ω from funext fun ω ↦ hxc.2.1 t _ _ fun s hs ↦ by simp [hs]]
  exact (hxc.2.2 t).comp (measurable_pi_iff.2 fun i ↦ hθm i.1)

/-- `ftlSeq p` satisfies `IsMeasurableCausalLP p` for `1 < p`. -/
theorem ftlSeq_isMeasurableCausalLP {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsMeasurableCausalLP p (fun t θ' ↦ ftlSeq (d := d) p θ' t) := by
  refine ⟨fun t θ' ↦ by dsimp only; rw [ftlSeq_apply]; exact ftlSelect_mem_lpBall hp _,
    fun t θ₁ θ₂ h ↦ ?_, fun t ↦ ?_⟩
  · simp only [ftlSeq_apply, negCumLoss_apply]
    congr 2; exact Finset.sum_congr rfl fun s hs ↦ h s (Finset.mem_range.1 hs)
  · rw [show (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
        ftlSeq p (fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0) t) =
        fun hist ↦ ftlSelect p (- ∑ i : Fin t, hist i) from funext fun hist ↦ by
      rw [ftlSeq_apply, negCumLoss_apply, ← Fin.sum_univ_eq_sum_range]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]]
    exact (measurable_ftlSelect' hp).comp
      ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).neg)

/-- `algOneClockAction p` satisfies `IsMeasurableCausalLP p` for `1 ≤ d` and `2 ≤ p`. -/
theorem algOneClock_isMeasurableCausalLP {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    IsMeasurableCausalLP p (fun t θ' ↦ algOneClockAction (d := d) p θ' t) := by
  let L := algOneClockLearner d hd p hp
  obtain ⟨ω0⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure L.prob
  have hsp := algOneClock_state_spec (d := d) hd hp
  refine ⟨fun t θ' ↦ ((hsp θ').1 t).2.2.2, ((isCausalAction_def _ _ _).1 (hsp fun _ ↦ 0).2).2,
    fun t ↦ ?_⟩
  rw [show (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      algOneClockAction p (fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0) t) =
      fun hist ↦ L.step t ω0 hist from funext fun hist ↦ by
    let θ' : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0
    have hhist : (fun i : Fin t ↦ θ' i.1) = hist := funext fun i ↦ by simp [θ', i.2]
    rw [← algOneClockLearner_eval hd hp ω0 t θ', RandomizedCausalLearner.eval_apply, hhist]]
  exact (L.step_measurable t).comp (measurable_const.prodMk measurable_id)

private def hybridHistState {d : ℕ} (p : ℝ) :
    (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → HybridState d
  | 0, _ => ⟨0, 0, 0, 0, 0, .ftl⟩
  | t + 1, hist =>
      let prev := hybridHistState p t (fun i : Fin t ↦ hist i.castSucc)
      hybridStep p ⟨prev.y, prev.A, prev.Q, prev.M, max 0 prev.U, prev.mode⟩ (hist (Fin.last t))

private lemma hybridHistState_eq {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    hybridHistState p t (fun i : Fin t ↦ θ i.1) = algLpHybridState p θ t := by
  induction t with
  | zero => simp [hybridHistState, algLpHybridState_zero]
  | succ k ih =>
    have hU0 := ((algLpHybrid_state_spec hd hp θ).1 k).2.2.1
    have ih' : hybridHistState p k (fun i : Fin k ↦ θ i.castSucc.1) = algLpHybridState p θ k := ih
    rw [hybridHistState, algLpHybridState_succ, ih', max_eq_right hU0]; simp only [Fin.val_last]

private lemma measurable_hybridHistState {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ) :
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).y) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).A) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).Q) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).M) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).U) ∧
    MeasurableSet {hist : Fin t → EuclideanSpace ℝ (Fin d) |
      (hybridHistState p t hist).mode = .ftl} := by
  have hp1 : 1 < p := by linarith
  have hsup := (continuous_supportFun (d := d) hp1).measurable
  induction t with
  | zero => exact ⟨measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, by simp [hybridHistState]⟩
  | succ k ih =>
    obtain ⟨ihy, ihA, ihQ, ihM, ihU, ihmode⟩ := ih
    let Hk := Fin (k + 1) → EuclideanSpace ℝ (Fin d)
    have hproj : Measurable (fun hist : Hk ↦ fun i : Fin k ↦ hist i.castSucc) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc
    let s : Hk → HybridState d := fun h ↦ hybridHistState p k fun i ↦ h i.castSucc
    let θk : Hk → EuclideanSpace ℝ (Fin d) := fun h ↦ h (Fin.last k)
    have hy := ihy.comp hproj; have hA := ihA.comp hproj; have hQ := ihQ.comp hproj
    have hM := ihM.comp hproj; have hU := (measurable_const (a := (0 : ℝ))).max (ihU.comp hproj)
    have hset : MeasurableSet {h : Hk | (s h).mode = .ftl} := ihmode.preimage hproj
    have hlast : Measurable θk := measurable_pi_apply (Fin.last k)
    have hx_ftl := (measurable_ftlSelect' hp1).comp hy
    have hx_ftrl := (measurable_actionOf_nonneg hd hp).comp ((ihU.comp hproj).prodMk hy)
    have hdf := (hsup.comp (hy.sub hlast)).sub (hsup.comp hy)
    let A' : Hk → ℝ := fun h ↦ (s h).A +
      (supportFun p ((s h).y - θk h) - supportFun p (s h).y) + ⟪ftlSelect p (s h).y, θk h⟫_ℝ
    let Q' : Hk → ℝ := fun h ↦ (s h).Q + (supportFun p ((s h).y - θk h) - supportFun p (s h).y) +
      ⟪actionOf p (max 0 (s h).U) (s h).y, θk h⟫_ℝ
    have hA'm := (hA.add hdf).add
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hx_ftl.prodMk hlast))
    have hQ'm := (hQ.add hdf).add
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hx_ftrl.prodMk hlast))
    have hsl : Measurable (fun h ↦
        shiftedLoss p (actionOf p (max 0 (s h).U) (s h).y) (θk h)) := by
      simp_rw [shiftedLoss_apply]
      exact (hsup.comp hlast).add
        ((continuous_inner (𝕜 := ℝ)).measurable.comp (hx_ftrl.prodMk hlast))
    have hstep : ∀ h : Hk, hybridHistState p (k + 1) h =
        ⟨(s h).y - θk h, if (s h).mode = .ftl then A' h else (s h).A,
         if (s h).mode = .ftl then (s h).Q else Q' h,
         if (s h).mode = .ftl then (s h).M else max (s h).M (Q' h),
         if (s h).mode = .ftl then max 0 (s h).U
         else max 0 (s h).U + shiftedLoss p (actionOf p (max 0 (s h).U) (s h).y) (θk h),
         if (s h).mode = .ftl then (if 4 * (hybridC p + (s h).M) < A' h then .ftrl else .ftl)
         else (if (s h).A < 2 * (hybridC p + max (s h).M (Q' h)) then .ftl else .ftrl)⟩ :=
      fun h ↦ by cases hm : (s h).mode <;>
        simp [hybridHistState, s, θk, A', Q', hm, hybridStep_ftl, hybridStep_ftrl, add_sub_assoc]
    simp_rw [hstep]
    have hS1 := (measurableSet_lt ((hM.const_add (hybridC p)).const_mul 4) hA'm).compl
    have hS2 := measurableSet_lt hA (((hM.max hQ'm).const_add (hybridC p)).const_mul 2)
    refine ⟨hy.sub hlast, Measurable.ite hset hA'm hA, Measurable.ite hset hQ hQ'm,
      Measurable.ite hset hM (hM.max hQ'm), Measurable.ite hset hU (hU.add hsl), ?_⟩
    rw [show {h : Hk | (if (s h).mode = .ftl then
          if 4 * (hybridC p + (s h).M) < A' h then HybridMode.ftrl else HybridMode.ftl
          else if (s h).A < 2 * (hybridC p + max (s h).M (Q' h))
            then HybridMode.ftl else HybridMode.ftrl) = .ftl} =
        ({h | (s h).mode = .ftl} ∩ {h | 4 * (hybridC p + (s h).M) < A' h}ᶜ) ∪
        ({h | (s h).mode = .ftl}ᶜ ∩ {h | (s h).A < 2 * (hybridC p + max (s h).M (Q' h))}) from by
      ext h; by_cases hm : (s h).mode = .ftl <;> simp [hm]]
    exact (hset.inter hS1).union (hset.compl.inter hS2)

/-- `algLpHybridAction p` satisfies `IsMeasurableCausalLP p` for `1 ≤ d` and `2 ≤ p`. -/
theorem algLpHybrid_isMeasurableCausalLP {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) :
    IsMeasurableCausalLP p (fun t θ' ↦ algLpHybridAction (d := d) p θ' t) := by
  have hp1 : 1 < p := by linarith
  have hsp := algLpHybrid_state_spec (d := d) hd hp
  refine ⟨fun t θ' ↦ ((hsp θ').1 t).2.2.2, ((isCausalAction_def _ _ _).1 (hsp fun _ ↦ 0).2).2,
    fun t ↦ ?_⟩
  obtain ⟨hy, _, _, _, hU, hmode⟩ := measurable_hybridHistState (d := d) hd hp t
  rw [show (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      algLpHybridAction p (fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0) t) =
      fun hist ↦ if (hybridHistState p t hist).mode = .ftl then
        ftlSelect p (hybridHistState p t hist).y
      else actionOf p (max 0 (hybridHistState p t hist).U) (hybridHistState p t hist).y from
      funext fun hist ↦ by
        let θ' := fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0
        have hhist : (fun i : Fin t ↦ θ' i.1) = hist := funext fun i ↦ by simp [θ', i.2]
        have hst := hhist ▸ hybridHistState_eq hd hp θ' t
        rw [algLpHybridAction_apply, hybridStateAction_apply, hst,
          max_eq_right ((hsp θ').1 t).2.2.1]]
  exact Measurable.ite hmode ((measurable_ftlSelect' hp1).comp hy)
    ((measurable_actionOf_nonneg hd hp).comp (hU.prodMk hy))

/-- For independent losses `θ`, a measurable causal action at step `t` is independent of `θ t`. -/
theorem indepFun_causal_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθm : ∀ t, Measurable (θ t)) (hθind : ProbabilityTheory.iIndepFun θ P)
    {x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxc : IsMeasurableCausalLP p x) (t : ℕ) :
    (fun ω ↦ x t (fun s ↦ θ s ω)) ⟂ᵢ[P] (θ t) ∧ Measurable (fun ω ↦ x t (fun s ↦ θ s ω)) := by
  let g1 : (Finset.range t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      x t (fun s ↦ if h : s < t then hist ⟨s, h⟩ else 0)) ∘
      (fun u (i : Fin t) ↦ u ⟨i.1, Finset.mem_range.2 i.2⟩)
  have hind := (hθind.indepFun_finset (Finset.range t) {t}
    (by simp [Finset.disjoint_singleton_right]) hθm).comp ((hxc.2.2 t).comp (measurable_pi_iff.2
      fun i : Fin t ↦ measurable_pi_apply (⟨i.1, Finset.mem_range.2 i.2⟩ : _)))
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : _))
  rw [show g1 ∘ (fun ω (i : Finset.range t) ↦ θ i.1 ω) = fun ω ↦ x t (fun s ↦ θ s ω) from
    funext fun ω ↦ hxc.2.1 t _ _ fun s hs ↦ by simp [hs]] at hind
  exact ⟨hind, causal_meas_of hθm hxc t⟩

/-- Integrability of `regret p (fun t ↦ x t (fun s ↦ θ s ω)) (fun s ↦ θ s ω) T` for a
feasible measurable causal learner `x`. -/
theorem integrable_regret_of_causal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    {x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxf : ∀ t θ', x t θ' ∈ lpBall d p) (hxm : ∀ t, Measurable (fun ω ↦ x t (fun s ↦ θ s ω)))
    (T : ℕ) :
    Integrable (fun ω ↦ regret p (fun t ↦ x t (fun s ↦ θ s ω)) (fun s ↦ θ s ω) T) P := by
  have hp1 : 1 < p := by linarith
  have hmeas : Measurable (fun ω ↦ regret p (fun t ↦ x t (fun s ↦ θ s ω)) (fun s ↦ θ s ω) T) := by
    simp_rw [regret_apply, negCumLoss_apply]
    exact (Finset.measurable_sum _ fun t _ ↦
      (continuous_inner (𝕜 := ℝ)).measurable.comp ((hxm t).prodMk (hθm t))).add
      ((continuous_supportFun hp1).measurable.comp (Finset.measurable_sum _ fun t _ ↦ hθm t).neg)
  refine integrable_of_meas_bd hmeas (C := 2 * (T : ℝ)) ?_
  filter_upwards [ae_all_iff.2 hθb] with ω hω
  have h1 : |∑ t ∈ Finset.range T, ⟪x t (fun s ↦ θ s ω), θ t ω⟫_ℝ| ≤ (T : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦
      (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
        ((mul_le_of_le_one_left (supportFun_nonneg p _) (mem_lpBall_iff.1 (hxf t _))).trans
          (hω t))).trans (by simp))
  have h2 : supportFun p (negCumLoss (fun s ↦ θ s ω) T) ≤ (T : ℝ) := by
    rw [negCumLoss_apply, supportFun_neg]
    exact (supportFun_finset_sum_le hp1 _ T).trans
      ((Finset.sum_le_sum fun t _ ↦ hω t).trans (by simp))
  rw [regret_apply]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (supportFun_nonneg p _)]; linarith)

/-- Hindsight regret decomposition `eq:stochastic-hindsight-decomposition`:
for any bounded measurable causal learner `x`,
`E[regret p (x ·) (θ ·) T] = (∑ t < T, E[h(μ) + ⟪μ, x t⟫]) + E[h(∑_{t<T} θ_t)] - T * h(μ)`. -/
theorem stochastic_hindsight_decomposition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hxc : IsMeasurableCausalLP p x) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    ∫ ω, regret p (fun t ↦ x t (fun s ↦ θ s ω)) (fun s ↦ θ s ω) T ∂P =
      (∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ + ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ) ∂P) +
        (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ := by
  have hp1 : 1 < p := by linarith
  intro μ
  have hx_prop := fun t ↦ indepFun_causal_of_iIndepFun hθm hθind hxc t
  have hint_x : ∀ t, Integrable (fun ω ↦ x t (fun s ↦ θ s ω)) P := fun t ↦
    Integrable.of_bound (hx_prop t).2.aestronglyMeasurable ((d : ℝ) ^ (1 / 2 - 1 / p))
      (Eventually.of_forall fun ω ↦ (norm_le_dim_mul_primalNorm hp _).trans
        (mul_le_of_le_one_right (by positivity) (mem_lpBall_iff.1 (hxc.1 t _))))
  have hint_in : ∀ t, Integrable (fun ω ↦ ⟪x t (fun s ↦ θ s ω), θ t ω⟫_ℝ) P := fun t ↦
    integrable_of_meas_bd ((continuous_inner (𝕜 := ℝ)).measurable.comp
      ((hx_prop t).2.prodMk (hθm t))) (C := 1) (by
        filter_upwards [hθb t] with ω hω
        exact (abs_inner_le_primalNorm_mul_supportFun hp1 _ _).trans
          ((mul_le_of_le_one_left (supportFun_nonneg p _) (mem_lpBall_iff.1 (hxc.1 t _))).trans hω))
  have hind_in : ∀ t, ∫ ω, ⟪x t (fun s ↦ θ s ω), θ t ω⟫_ℝ ∂P =
      ∫ ω, ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ ∂P := fun t ↦ by
    have hbil := (hx_prop t).1.integral_bilin (hint_x t) (integrable_theta hp hθm hθb t) (innerSL ℝ)
    change ∫ ω, ⟪x t (fun s ↦ θ s ω), θ t ω⟫_ℝ ∂P =
      ⟪∫ ω, x t (fun s ↦ θ s ω) ∂P, ∫ ω, θ t ω ∂P⟫_ℝ at hbil
    rw [hbil, (hθid t).integral_eq, real_inner_comm]; exact (integral_inner_eq _ (hint_x t)).symm
  have hpop : ∑ t ∈ Finset.range T, ∫ ω, (supportFun p μ + ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ) ∂P =
      (T : ℝ) * supportFun p μ + ∑ t ∈ Finset.range T, ∫ ω, ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ ∂P := by
    have hterm : ∀ t, ∫ ω, (supportFun p μ + ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ) ∂P =
        supportFun p μ + ∫ ω, ⟪μ, x t (fun s ↦ θ s ω)⟫_ℝ ∂P := fun t ↦ by
      rw [integral_add (integrable_const _) (integrable_inner_const μ (hint_x t)),
        integral_const, smul_eq_mul]; simp [Measure.real]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show (fun ω ↦ regret p (fun t ↦ x t (fun s ↦ θ s ω)) (fun s ↦ θ s ω) T) =
      fun ω ↦ (∑ t ∈ Finset.range T, ⟪x t (fun s ↦ θ s ω), θ t ω⟫_ℝ) +
        supportFun p (∑ t ∈ Finset.range T, θ t ω) from
      funext fun ω ↦ by rw [regret_apply, negCumLoss_apply, supportFun_neg],
    integral_add (integrable_finsetSum _ fun t _ ↦ hint_in t)
      (integrable_supportFun_sum hp1 hθm hθb T), integral_finsetSum _ fun t _ ↦ hint_in t]
  simp_rw [hind_in]; linarith

end BregmanInformationAndHindsight

/-! ### 3. Norm Remainder Bounds (`eq:stochastic-norm-remainder`) -/

section NormRemainders

private lemma lpPowerSum_eq_supportFun_rpow_div {d : ℕ} {p : ℝ} (hp : 1 < p)
    (w : EuclideanSpace ℝ (Fin d)) :
    Convex.lpPowerSum (dualExp p) w.ofLp = supportFun p w ^ dualExp p / dualExp p := by
  have hr_pos : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  rw [Convex.lpPowerSum_apply, supportFun_apply, Convex.lpVecNorm_rpow hr_pos.ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ Convex.lpPower_apply (dualExp p) (w.ofLp i)

private lemma lpPowerSumBregman_ge_supportBregman {d : ℕ} {p : ℝ} (hp : 1 < p)
    (a b : EuclideanSpace ℝ (Fin d)) :
    supportFun p b ^ (dualExp p - 1) * supportBregman p a b ≤
      Convex.lpPowerSumBregman (dualExp p) a.ofLp b.ofLp := by
  have hr1 : 1 < dualExp p := (dualExp_holderConjugate hp).symm.lt
  have hr_pos : 0 < dualExp p := zero_lt_one.trans hr1
  let r := dualExp p; let ψ : ℝ → ℝ := fun t ↦ t ^ r / r
  have hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ := (convexOn_rpow hr1.le).smul
    (one_div_nonneg.2 hr_pos.le) |>.congr fun x _ ↦ by dsimp [ψ]; ring
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := fun x hx _ _ hxy ↦
    div_le_div_of_nonneg_right (Real.rpow_le_rpow hx hxy hr_pos.le) hr_pos.le
  have hψ_deriv : HasDerivWithinAt ψ (supportFun p b ^ (r - 1)) (Set.Ici 0) (supportFun p b) :=
    ((Real.hasDerivAt_rpow_const (x := supportFun p b) (p := r) (Or.inr hr1.le)).div_const r
      |>.congr_deriv (mul_div_cancel_left₀ _ hr_pos.ne')).hasDerivWithinAt
  have hfb : ∀ z, supportFun p z ≥ supportFun p b + ⟪ftlSelect p b, z - b⟫_ℝ := fun z ↦ by
    have hb := supportBregman_nonneg hp z b; rw [supportBregman_eq_sub hp z b] at hb; linarith
  obtain ⟨_, _, hcomp⟩ :=
    radial_bregman_composition (supportFun_nonneg p) hψ_conv hψ_mono hfb hψ_deriv
  have htan_nn : 0 ≤ ψ (supportFun p a) - ψ (supportFun p b) -
      supportFun p b ^ (r - 1) * (supportFun p a - supportFun p b) := by
    rcases lt_trichotomy (supportFun p a) (supportFun p b) with hlt | heq | hgt
    · have hs := hψ_conv.slope_le_of_hasDerivWithinAt (supportFun_nonneg p a)
        (supportFun_nonneg p b) hlt hψ_deriv
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hs; linarith
    · rw [heq]; ring_nf; exact le_rfl
    · have hs := hψ_conv.le_slope_of_hasDerivWithinAt (supportFun_nonneg p b)
        (supportFun_nonneg p a) hgt hψ_deriv
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hs; linarith
  have hrad_eq : ψ (supportFun p a) - ψ (supportFun p b) -
      ⟪supportFun p b ^ (r - 1) • ftlSelect p b, a - b⟫_ℝ =
      Convex.lpPowerSumBregman r a.ofLp b.ofLp := by
    have hP : ∀ z : EuclideanSpace ℝ (Fin d), ψ (supportFun p z) = Convex.lpPowerSum r z.ofLp :=
      fun z ↦ (lpPowerSum_eq_supportFun_rpow_div hp z).symm
    have hg : supportFun p b ^ (r - 1) • ftlSelect p b =
        WithLp.toLp 2 (fun i : Fin d ↦ Convex.lpPowerDeriv r (b.ofLp i)) := by
      ext i; rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        ftlSelect_apply, WithLp.ofLp_toLp, Convex.lpVecNormGrad_apply, ← supportFun_apply]
      rcases eq_or_lt_of_le (supportFun_nonneg p b) with hb0 | hb_pos
      · have hbz : b = 0 := (supportFun_eq_zero_iff hp b).1 hb0.symm
        subst hbz; simp [Convex.lpPowerDeriv_zero]
      · exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hb_pos _).ne'
    rw [hP a, hP b, hg, Convex.lpPowerSumBregman_apply, Convex.lpPowerSum_apply,
      Convex.lpPowerSum_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Convex.lpPowerBregman_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
        PiLp.sub_apply]; ring
  rw [← hrad_eq, hcomp a, ← supportBregman_eq_sub hp a b]; linarith

/-- Forward norm remainder on the dual unit sphere: for `2 ≤ p` and `supportFun p u = 1`,
`supportBregman p (u + w) u ≤ 2 ^ (2 - dualExp p) / dualExp p * supportFun p w ^ dualExp p`. -/
theorem supportBregman_forward_remainder_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {u w : EuclideanSpace ℝ (Fin d)} (hu : supportFun p u = 1) :
    supportBregman p (u + w) u ≤
      2 ^ (2 - dualExp p) / dualExp p * supportFun p w ^ dualExp p := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  have h1 := lpPowerSumBregman_ge_supportBregman hp1 (u + w) u
  rw [hu, Real.one_rpow, one_mul] at h1
  have h2 := lpPowerSumBregman_add_le hr1 hr2 u.ofLp w.ofLp
  rw [← WithLp.ofLp_add, ← supportFun_apply] at h2; exact h1.trans (h2.trans_eq (by ring))

/-- Backward norm remainder on the dual unit sphere: for `2 ≤ p` and `supportFun p u = 1`,
`supportBregman p u a ≤ 2 ^ (dualExp p + 1) * supportFun p (a - u) ^ dualExp p`. -/
theorem supportBregman_backward_remainder_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {u a : EuclideanSpace ℝ (Fin d)} (hu : supportFun p u = 1) :
    supportBregman p u a ≤ 2 ^ (dualExp p + 1) * supportFun p (a - u) ^ dualExp p := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp
  set r := dualExp p; have hr_pos : 0 < r := zero_lt_one.trans hr1
  rcases le_or_gt (supportFun p (a - u)) (1 / 2) with hle | hgt
  · have ha_ge : 1 / 2 ≤ supportFun p a := by
      have ht := supportFun_add_le hp1 a (u - a)
      rw [add_sub_cancel, hu, show u - a = -(a - u) by abel, supportFun_neg] at ht; linarith
    have h2 : Convex.lpPowerSumBregman r u.ofLp a.ofLp ≤
        2 ^ (2 - r) * supportFun p (a - u) ^ r / r := by
      rw [show u.ofLp = a.ofLp + (u - a).ofLp from by ext i; simp]
      have hadd := lpPowerSumBregman_add_le hr1 hr2 a.ofLp (u - a).ofLp
      have hsym : supportFun p (u - a) = supportFun p (a - u) := by
        rw [show u - a = -(a - u) by abel, supportFun_neg]
      rw [← supportFun_apply, hsym] at hadd; exact hadd
    have hmul := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (by norm_num) ha_ge (sub_pos.2 hr1).le) (supportBregman_nonneg hp1 u a)).trans
        ((lpPowerSumBregman_ge_supportBregman hp1 u a).trans h2))
      (by positivity : 0 ≤ (2 : ℝ) ^ (r - 1))
    rw [← mul_assoc, one_div, Real.inv_rpow zero_le_two,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', one_mul] at hmul
    have hconst : (2 : ℝ) ^ (r - 1) * (2 ^ (2 - r) * supportFun p (a - u) ^ r / r) =
        (2 / r) * supportFun p (a - u) ^ r := by
      rw [show (2 : ℝ) ^ (r - 1) * (2 ^ (2 - r) * supportFun p (a - u) ^ r / r) =
          (2 ^ (r - 1) * 2 ^ (2 - r)) / r * supportFun p (a - u) ^ r by ring,
        ← Real.rpow_add zero_lt_two, show r - 1 + (2 - r) = 1 by ring, Real.rpow_one]
    have hc_le : 2 / r ≤ 2 ^ (r + 1) := (div_le_self zero_le_two hr1.le).trans
      ((Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) ≤ r + 1)))
    exact hmul.trans (hconst.symm ▸ mul_le_mul_of_nonneg_right hc_le
      (Real.rpow_nonneg (supportFun_nonneg p _) _))
  · have hsb2 := (supportBregman_le_two_mul_supportFun hp1 u a).trans_eq (by rw [hu, mul_one])
    have heq : (2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ r = 2 := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos zero_lt_two r).ne']
    exact hsb2.trans (heq.symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hgt.le hr_pos.le) (Real.rpow_nonneg zero_le_two _)))

/-- Normalized transverse remainder bound `eq:stochastic-norm-remainder`:
for `2 ≤ p`, `μ ≠ 0`, and `A := ⟪ftlSelect p μ, a⟫_ℝ > 0`,
`supportBregman p μ a ≤ 2 ^ (dualExp p + 1) * supportFun p μ * A ^ (-dualExp p) *
  supportFun p (transverseProj p μ a) ^ dualExp p`. -/
theorem stochastic_norm_remainder_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {μ a : EuclideanSpace ℝ (Fin d)} (hμ : μ ≠ 0) (hA : 0 < ⟪ftlSelect p μ, a⟫_ℝ) :
    let A := ⟪ftlSelect p μ, a⟫_ℝ
    supportBregman p μ a ≤
      2 ^ (dualExp p + 1) * supportFun p μ * A ^ (-dualExp p) *
        supportFun p (transverseProj p μ a) ^ dualExp p := by
  have hp1 : 1 < p := by linarith
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).mpr hμ
  intro A; rw [supportBregman_normalisation_right hp1 hμ hA]
  set u := (supportFun p μ)⁻¹ • μ
  have hu : supportFun p u = 1 := by
    rw [supportFun_smul hp1, abs_of_pos (inv_pos.2 hμ_pos), inv_mul_cancel₀ hμ_pos.ne']
  have hback := supportBregman_backward_remainder_le hp hu (a := A⁻¹ • a)
  have hdiff : A⁻¹ • a - u = A⁻¹ • transverseProj p μ a := by
    dsimp [u, A]; rw [transverseProj_apply, smul_sub, smul_smul]; congr 1
    field_simp [hA.ne', hμ_pos.ne']
  rw [hdiff, supportFun_smul hp1, abs_of_pos (inv_pos.2 hA),
    Real.mul_rpow (inv_pos.2 hA).le (supportFun_nonneg p _), Real.inv_rpow hA.le,
    ← Real.rpow_neg hA.le] at hback
  exact (mul_le_mul_of_nonneg_left hback hμ_pos.le).trans_eq (by ring)

end NormRemainders

/-! ### 4. Transverse Moments, Hoeffding Tail, and Hindsight Correction -/

section TransverseMomentsAndHoeffding

private lemma transverseProj_add {d : ℕ} (p : ℝ) (μ x y : EuclideanSpace ℝ (Fin d)) :
    transverseProj p μ (x + y) = transverseProj p μ x + transverseProj p μ y := by
  simp only [transverseProj_apply, inner_add_right, add_div, add_smul]; abel

private lemma transverseProj_smul {d : ℕ} (p : ℝ) (μ : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    transverseProj p μ (c • x) = c • transverseProj p μ x := by
  simp only [transverseProj_apply, inner_smul_right, mul_div_assoc, smul_smul, smul_sub]

private lemma transverseProj_finset_sum {d : ℕ} (p : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (s : Finset ℕ) :
    transverseProj p μ (∑ t ∈ s, X t) = ∑ t ∈ s, transverseProj p μ (X t) := by
  induction s using Finset.induction_on with
  | empty => simp [transverseProj_apply]
  | @insert t s hts ih => rw [Finset.sum_insert hts, Finset.sum_insert hts, transverseProj_add, ih]

private lemma integrable_coord_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {f : Ω → EuclideanSpace ℝ (Fin d)}
    (hm : Measurable f) {C : ℝ} (hbd : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) (i : Fin d) :
    Integrable (fun ω ↦ ((f ω).ofLp i) ^ 2) P :=
  integrable_of_meas_bd ((((continuous_apply i).comp
    (PiLp.continuous_ofLp 2 _)).measurable.comp hm).pow_const 2) (C := C ^ 2) (by
    filter_upwards [hbd] with ω hω
    have hi := PiLp.norm_apply_le (f ω) i; rw [Real.norm_eq_abs] at hi
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hi.trans hω) 2)

private lemma integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {f : Ω → EuclideanSpace ℝ (Fin d)}
    (hm : Measurable f) {C : ℝ} (hbd : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  integrable_of_meas_bd (hm.norm.pow_const 2) (C := C ^ 2) (by
    filter_upwards [hbd] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)

/-- Second-moment bound for a sum of centered i.i.d. coordinates in `EuclideanSpace ℝ (Fin d)`. -/
theorem iid_sum_coord_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ t, Measurable (X t)) (hXind : ProbabilityTheory.iIndepFun X P)
    (hXid : ∀ t, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    {C : ℝ} (_hC : 0 ≤ C) (hXbd : ∀ t, ∀ᵐ ω ∂P, ‖X t ω‖ ≤ C) (n : ℕ) (i : Fin d) :
    ∫ ω, ((∑ t ∈ Finset.range n, (X t ω - ∫ ω', X 0 ω' ∂P)).ofLp i) ^ 2 ∂P ≤
      (n : ℝ) * ∫ ω, ((X 0 ω).ofLp i) ^ 2 ∂P := by
  let μX := ∫ ω', X 0 ω' ∂P
  have hX_int : ∀ t, Integrable (X t) P := fun t ↦
    Integrable.of_bound (hXm t).aestronglyMeasurable C (hXbd t)
  have hμ_bd : ‖μX‖ ≤ C := (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hX_int 0).norm (integrable_const C) (hXbd 0)).trans_eq (by simp))
  let Y : ℕ → Ω → ℝ := fun t ω ↦ (X t ω).ofLp i - μX.ofLp i
  have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i - μX.ofLp i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.sub measurable_const
  have hY_m : ∀ t, Measurable (Y t) := fun t ↦ hcoord.comp (hXm t)
  have hY_ind := hXind.comp (fun _ v ↦ v.ofLp i - μX.ofLp i) fun _ ↦ hcoord
  have hY_Lp : ∀ t, MemLp (Y t) 2 P := fun t ↦
    MemLp.of_bound (hY_m t).aestronglyMeasurable (2 * C) (by
      filter_upwards [hXbd t] with ω hω
      have h1 : |(X t ω).ofLp i| ≤ C := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (X t ω) i).trans hω
      have h2 : |μX.ofLp i| ≤ C := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le μX i).trans hμ_bd
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith))
  have hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0 := fun t ↦ by
    let proj : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj i
    have hp := proj.integral_comp_comm (hX_int t)
    have hY_eq : Y = fun t ω ↦ proj (X t ω) - μX.ofLp i := by
      ext t' ω; simp [Y, proj]
    rw [hY_eq, integral_sub (proj.integrable_comp (hX_int t)) (integrable_const _), hp,
      (hXid t).integral_eq, integral_const, smul_eq_mul]; simp [proj, μX, Measure.real]
  have hsum_m : Measurable (∑ t ∈ Finset.range n, Y t) := by
    rw [show (∑ t ∈ Finset.range n, Y t) = fun ω ↦ ∑ t ∈ Finset.range n, Y t ω from
      funext fun ω ↦ Finset.sum_apply ω (Finset.range n) Y]
    exact Finset.measurable_fun_sum (Finset.range n) fun t _ ↦ hY_m t
  have hsum_mean : ∫ ω, (∑ t ∈ Finset.range n, Y t) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun t _ ↦ (hY_Lp t).integrable one_le_two]; simp [hY_mean]
  have hvar := ProbabilityTheory.IndepFun.variance_sum (s := Finset.range n)
    (fun t _ ↦ hY_Lp t) (fun s _ t _ hst ↦ hY_ind.indepFun hst)
  have hvar_eq := ProbabilityTheory.variance_of_integral_eq_zero hsum_m.aemeasurable hsum_mean
  simp only [Finset.sum_apply] at hvar_eq
  have hvar_t : ∀ t, Var[Y t; P] ≤ ∫ ω, ((X 0 ω).ofLp i) ^ 2 ∂P := fun t ↦ by
    have hX0m : Measurable (fun ω ↦ (X 0 ω).ofLp i) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp (hXm 0)
    have hid_sq : ∫ ω, Y t ω ^ 2 ∂P = ∫ ω, Y 0 ω ^ 2 ∂P := by
      simpa only [Function.comp_apply] using (((hXid t).comp hcoord).pow (n := 2)).integral_eq
    rw [ProbabilityTheory.variance_of_integral_eq_zero (hY_m t).aemeasurable (hY_mean t), hid_sq,
      ← ProbabilityTheory.variance_of_integral_eq_zero (hY_m 0).aemeasurable (hY_mean 0),
      show Y 0 = fun ω ↦ (X 0 ω).ofLp i - μX.ofLp i from rfl,
      ProbabilityTheory.variance_sub_const hX0m.aestronglyMeasurable]
    exact ProbabilityTheory.variance_le_expectation_sq hX0m.aestronglyMeasurable
  rw [show (fun ω ↦ ((∑ t ∈ Finset.range n, (X t ω - μX)).ofLp i) ^ 2) =
      fun ω ↦ (∑ t ∈ Finset.range n, Y t ω) ^ 2 from
        funext fun ω ↦ by simp [Y, WithLp.ofLp_sum], ← hvar_eq, hvar]
  exact (Finset.sum_le_sum fun t _ ↦ hvar_t t).trans_eq (by simp)

/-- Second-moment norm bound for a sum of centered i.i.d. vectors in `EuclideanSpace ℝ (Fin d)`. -/
theorem iid_sum_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ t, Measurable (X t)) (hXind : ProbabilityTheory.iIndepFun X P)
    (hXid : ∀ t, ProbabilityTheory.IdentDistrib (X t) (X 0) P P)
    {C : ℝ} (hC : 0 ≤ C) (hXbd : ∀ t, ∀ᵐ ω ∂P, ‖X t ω‖ ≤ C) (n : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range n, (X t ω - ∫ ω', X 0 ω' ∂P)‖ ^ 2 ∂P ≤
      (n : ℝ) * ∫ ω, ‖X 0 ω‖ ^ 2 ∂P := by
  let μX := ∫ ω', X 0 ω' ∂P
  have hS_m : Measurable (fun ω ↦ ∑ t ∈ Finset.range n, (X t ω - μX)) :=
    Finset.measurable_sum _ fun t _ ↦ (hXm t).sub measurable_const
  have hS_bd : ∀ᵐ ω ∂P, ‖∑ t ∈ Finset.range n, (X t ω - μX)‖ ≤ (n : ℝ) * (2 * C) := by
    have hμ_bd : ‖μX‖ ≤ C := (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (Integrable.of_bound (hXm 0).aestronglyMeasurable C (hXbd 0)).norm
      (integrable_const C) (hXbd 0)).trans_eq (by simp))
    filter_upwards [ae_all_iff.2 hXbd] with ω hω
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ ↦
      (norm_sub_le _ _).trans (by linarith [hω t, hμ_bd] : ‖X t ω‖ + ‖μX‖ ≤ 2 * C)).trans_eq
      (by simp))
  rw [show (fun ω ↦ ‖∑ t ∈ Finset.range n, (X t ω - μX)‖ ^ 2) =
      fun ω ↦ ∑ i : Fin d, ((∑ t ∈ Finset.range n, (X t ω - μX)).ofLp i) ^ 2 from
      funext fun ω ↦ EuclideanSpace.real_norm_sq_eq _,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_sq hS_m hS_bd i]
  refine (Finset.sum_le_sum fun i _ ↦
    iid_sum_coord_sq_le P X hXm hXind hXid hC hXbd n i).trans_eq ?_
  rw [← Finset.mul_sum, show (fun ω ↦ ‖X 0 ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, ((X 0 ω).ofLp i) ^ 2
      from funext fun ω ↦ EuclideanSpace.real_norm_sq_eq _,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_sq (hXm 0) (hXbd 0) i]

private lemma supportFun_transverseProj_sq_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {μ θ : EuclideanSpace ℝ (Fin d)} (hμ : μ ≠ 0) (hθ : supportFun p θ ≤ 1) :
    supportFun p (transverseProj p μ θ) ^ 2 ≤
      (8 / (dualExp p - 1)) * (supportFun p θ - ⟪ftlSelect p μ, θ⟫_ℝ) := by
  have hp1 : 1 < p := by linarith
  have hr_sub : 0 < dualExp p - 1 := sub_pos.2 (one_lt_dualExp_le_two hp).1
  have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hlin_nn : 0 ≤ supportFun p θ - ⟪ftlSelect p μ, θ⟫_ℝ :=
    sub_nonneg.2 (inner_le_supportFun_of_mem_lpBall hp1 (ftlSelect_mem_lpBall hp1 μ))
  rcases eq_or_lt_of_le (supportFun_nonneg p θ) with hs0 | hs_pos
  · rw [(supportFun_eq_zero_iff hp1 θ).1 hs0.symm]; simp [transverseProj_apply, supportFun_zero hp1]
  · set s := supportFun p θ; set u := s⁻¹ • θ; set v := (supportFun p μ)⁻¹ • μ
    have hu : supportFun p u = 1 := by
      rw [supportFun_smul hp1, abs_of_pos (inv_pos.2 hs_pos), inv_mul_cancel₀ hs_pos.ne']
    have hv : supportFun p v = 1 := by
      rw [supportFun_smul hp1, abs_of_pos (inv_pos.2 hμ_pos), inv_mul_cancel₀ hμ_pos.ne']
    have hPθ : transverseProj p μ θ = s • transverseProj p μ (u - v) := by
      have hPv : transverseProj p μ (-v) = 0 := by
        rw [← neg_one_smul ℝ v, transverseProj_smul, show transverseProj p μ v = 0 by
          dsimp [v]; rw [transverseProj_smul, transverseProj_self hp1 hμ, smul_zero], smul_zero]
      rw [sub_eq_add_neg, transverseProj_add, hPv, add_zero, transverseProj_smul, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul]
    have hdual := (dual_sphere_bregman_ge hp hv hu).2
    have hrp : 2 * (p - 1) = 2 / (dualExp p - 1) := by
      rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
    rw [hrp, supportBregman_apply, hu, ftlSelect_smul_pos hp1 (inv_pos.2 hμ_pos)] at hdual
    have h1 : supportFun p (transverseProj p μ θ) ^ 2 ≤ 4 * s ^ 2 * supportFun p (u - v) ^ 2 := by
      rw [hPθ, supportFun_smul hp1, abs_of_pos hs_pos, mul_pow]
      nlinarith [pow_le_pow_left₀ (supportFun_nonneg p _)
        (supportFun_transverseProj_le hp1 μ (u - v)) 2, sq_nonneg s]
    have hin : s * (1 - ⟪ftlSelect p μ, u⟫_ℝ) = s - ⟪ftlSelect p μ, θ⟫_ℝ := by
      dsimp [u]; rw [inner_smul_right, mul_sub, mul_one, mul_inv_cancel_left₀ hs_pos.ne']
    have h2 : 4 * s ^ 2 * supportFun p (u - v) ^ 2 ≤
        (8 / (dualExp p - 1)) * s * (s - ⟪ftlSelect p μ, θ⟫_ℝ) :=
      (mul_le_mul_of_nonneg_left hdual (by positivity)).trans_eq (by rw [← hin]; ring)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (div_nonneg (by norm_num) hr_sub.le) hθ) hlin_nn))

private lemma rpow_add_two_le_two_rpow {r : ℝ} (hr1 : 1 ≤ r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have hcv := (convexOn_rpow hr1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcv
  have hmul := mul_le_mul_of_nonneg_left hcv (Real.rpow_nonneg zero_le_two r)
  rw [← Real.mul_rpow zero_le_two (by linarith),
    show (2 : ℝ) * (1 / 2 * a + 1 / 2 * b) = a + b by ring] at hmul
  have hpow : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 ^ (1 : ℝ) := by
    rw [← Real.rpow_add zero_lt_two, sub_add_cancel]
  exact hmul.trans_eq (by rw [hpow, Real.rpow_one]; ring)

/-- Dual-norm `dualExp p` moment bound on the transverse projection of `empMean θ n` for `2 ≤ p`. -/
theorem empMean_transverseProj_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∀ n : ℕ, 1 ≤ n →
      ∫ ω, supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n)) ^ dualExp p ∂P ≤
        (8 * (p - 1)) * (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) *
          (n : ℝ) ^ (-(dualExp p / 2)) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  have hr_pos : 0 < r := zero_lt_one.trans hr1; have hr_hnn : 0 ≤ r / 2 := by positivity
  have hr_hle : r / 2 ≤ 1 := by linarith
  have hd_pos : (0 : ℝ) < d := by positivity
  intro μ γ n hn; have hn_pos : (0 : ℝ) < n := by positivity
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ transverseProj p μ (θ t ω)
  have hW_m : ∀ t, Measurable (W t) :=
    fun t ↦ (continuous_transverseProj p μ).measurable.comp (hθm t)
  have hW_ind := hθind.comp (fun _ ↦ transverseProj p μ)
    fun _ ↦ (continuous_transverseProj p μ).measurable
  have hW_id : ∀ t, ProbabilityTheory.IdentDistrib (W t) (W 0) P P :=
    fun t ↦ (hθid t).comp (continuous_transverseProj p μ).measurable
  have hW_bd : ∀ t, ∀ᵐ ω ∂P, ‖W t ω‖ ≤ 2 := fun t ↦ by
    filter_upwards [hθb t] with ω hω
    exact (norm_le_supportFun hp _).trans
      ((supportFun_transverseProj_le hp1 μ _).trans (by linarith))
  have hW_mean : ∫ ω, W 0 ω ∂P = 0 := by
    have ht := integrable_theta hp hθm hθb 0
    rw [show (fun ω ↦ W 0 ω) = fun ω ↦ θ 0 ω - ((supportFun p μ)⁻¹ * ⟪ftlSelect p μ, θ 0 ω⟫_ℝ) • μ
        from funext fun ω ↦ by simp [W, transverseProj_apply, div_eq_inv_mul],
      integral_sub ht (((integrable_inner_const _ ht).const_mul _).smul_const μ),
      integral_smul_const, integral_const_mul, integral_inner_eq (ftlSelect p μ) ht,
      inner_ftlSelect_self hp1 μ, inv_mul_cancel₀ ((supportFun_pos_iff hp1 μ).2 hμ).ne',
      one_smul, sub_self]
  let a : Fin d → ℝ := fun i ↦ ∫ ω, ((W 0 ω).ofLp i) ^ 2 ∂P
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hconc := Real.concaveOn_rpow hr_hnn hr_hle
  let Pemp := fun ω ↦ transverseProj p μ (empMean (fun t ↦ θ t ω) n)
  have hPemp_eq : ∀ ω, Pemp ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, W t ω := fun ω ↦ by
    rw [show Pemp ω = transverseProj p μ (empMean (fun t ↦ θ t ω) n) from rfl,
      empMean_apply, transverseProj_smul, transverseProj_finset_sum]
  have hPemp_m : Measurable Pemp := (continuous_transverseProj p μ).measurable.comp
    ((measurable_const_smul _).comp (Finset.measurable_sum _ fun t _ ↦ hθm t))
  have hPemp_bd : ∀ᵐ ω ∂P, ‖Pemp ω‖ ≤ 2 := by
    filter_upwards [ae_all_iff.2 hθb] with ω hω
    exact (norm_le_supportFun hp _).trans ((supportFun_transverseProj_le hp1 μ _).trans
      (by linarith [supportFun_empMean_le_one hp1 hn hω]))
  have hcm : ∀ i : Fin d, Measurable (fun ω ↦ (Pemp ω).ofLp i) := fun i ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hPemp_m
  have hci_bd : ∀ i : Fin d, ∀ᵐ ω ∂P, |(Pemp ω).ofLp i| ≤ 2 := fun i ↦ by
    filter_upwards [hPemp_bd] with ω hω
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (Pemp ω) i).trans hω
  have hjensen_i : ∀ i : Fin d, ∫ ω, |(Pemp ω).ofLp i| ^ r ∂P ≤
      (n : ℝ) ^ (-(r / 2)) * a i ^ (r / 2) := fun i ↦ by
    have hvar : ∫ ω, ((Pemp ω).ofLp i) ^ 2 ∂P ≤ (n : ℝ)⁻¹ * a i := by
      have hsq := iid_sum_coord_sq_le P W hW_m hW_ind hW_id zero_le_two hW_bd n i
      simp_rw [hW_mean, sub_zero] at hsq
      rw [show (fun ω ↦ ((Pemp ω).ofLp i) ^ 2) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
          ((∑ t ∈ Finset.range n, W t ω).ofLp i) ^ 2 from funext fun ω ↦ by
            rw [hPemp_eq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow],
        integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq
        (by dsimp [a]; field_simp [hn_pos.ne'])
    have hint_r := integrable_of_meas_bd (((hcm i).pow_const 2).pow_const (r / 2))
      (C := 4 ^ (r / 2)) (by
        filter_upwards [hci_bd i] with ω hi
        rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _), ← sq_abs]
        exact Real.rpow_le_rpow (sq_nonneg _) ((pow_le_pow_left₀ (abs_nonneg _) hi 2).trans_eq
          (by norm_num)) hr_hnn)
    have hjen := hconc.le_map_integral
      ((continuous_id.rpow_const fun _ ↦ Or.inr hr_hnn).continuousOn) isClosed_Ici
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_coord_sq hPemp_m hPemp_bd i) hint_r
    have heq_l : (fun ω ↦ (((Pemp ω).ofLp i) ^ 2) ^ (r / 2)) = fun ω ↦ |(Pemp ω).ofLp i| ^ r :=
      funext fun ω ↦ by rw [← sq_abs, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
        ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    change ∫ ω, (((Pemp ω).ofLp i) ^ 2) ^ (r / 2) ∂P ≤ _ at hjen; rw [heq_l] at hjen
    exact (hjen.trans (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hvar hr_hnn))
      |>.trans_eq (by rw [Real.mul_rpow (inv_pos.2 hn_pos).le (ha_nn i),
        Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le])
  have ha_sum : ∑ i : Fin d, a i ≤ (8 / (r - 1)) * γ := by
    have hγ_int : ∫ ω, (8 / (r - 1)) * (supportFun p (θ 0 ω) - ⟪ftlSelect p μ, θ 0 ω⟫_ℝ) ∂P =
        (8 / (r - 1)) * γ := by
      rw [integral_const_mul, integral_sub (integrable_supportFun_theta hp hθm hθb 0)
        (integrable_inner_const _ (integrable_theta hp hθm hθb 0)),
        integral_inner_eq _ (integrable_theta hp hθm hθb 0), inner_ftlSelect_self hp1 μ]
    rw [show ∑ i : Fin d, a i = ∫ ω, ‖W 0 ω‖ ^ 2 ∂P from by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_sq (hW_m 0) (hW_bd 0) i]
      congr 1; ext1 ω; exact (EuclideanSpace.real_norm_sq_eq (W 0 ω)).symm]
    exact (integral_mono_ae (integrable_norm_sq (hW_m 0) (hW_bd 0))
      (((integrable_supportFun_theta hp hθm hθb 0).sub (integrable_inner_const _
        (integrable_theta hp hθm hθb 0))).const_mul (8 / (r - 1)))
      (by filter_upwards [hθb 0] with ω hω
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_supportFun hp _) 2).trans
            (supportFun_transverseProj_sq_le hp hμ hω))).trans_eq hγ_int
  have hV_le : ∑ i : Fin d, a i ^ (r / 2) ≤
      (8 * (p - 1)) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) := by
    have hdisc := hconc.le_map_sum (t := Finset.univ) (w := fun _ : Fin d ↦ (d : ℝ)⁻¹)
      (p := a) (fun _ _ ↦ inv_nonneg.2 hd_pos.le)
      (by simp [Finset.sum_const, Finset.card_univ, hd_pos.ne']) (fun i _ ↦ ha_nn i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hdisc
    have h1 : ∑ i : Fin d, a i ^ (r / 2) ≤
        (d : ℝ) ^ (1 - r / 2) * (∑ i : Fin d, a i) ^ (r / 2) := by
      have hm := mul_le_mul_of_nonneg_left hdisc hd_pos.le
      have hpow_d : (d : ℝ) / (d : ℝ) ^ (r / 2) = (d : ℝ) ^ (1 - r / 2) := by
        rw [Real.rpow_sub hd_pos, Real.rpow_one]
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul,
        Real.mul_rpow (inv_pos.2 hd_pos).le (Finset.sum_nonneg fun i _ ↦ ha_nn i),
        Real.inv_rpow hd_pos.le, ← mul_assoc, ← div_eq_mul_inv, hpow_d] at hm
    have hrp : 8 / (r - 1) = 8 * (p - 1) := by
      dsimp [r]; rw [dualExp_apply]; field_simp [show p - 1 ≠ 0 by linarith]; ring
    have hγ_nn := (stochastic_bregman_information P hp θ hθm hθid hθb).1
    have h2 : (∑ i : Fin d, a i) ^ (r / 2) ≤ (8 * (p - 1)) * γ ^ (r / 2) :=
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ ha_nn i) (hrp ▸ ha_sum) hr_hnn).trans
        (by rw [Real.mul_rpow (by linarith) hγ_nn]
            gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 8 * (p - 1))
              hr_hle).trans_eq (Real.rpow_one _))
    exact h1.trans
      ((mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hd_pos.le _)).trans_eq (by ring))
  have hint_i : ∀ i : Fin d, Integrable (fun ω ↦ |(Pemp ω).ofLp i| ^ r) P := fun i ↦
    integrable_of_meas_bd (((hcm i).norm).pow_const r) (C := (2 : ℝ) ^ r) (by
      filter_upwards [hci_bd i] with ω hi
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hi hr_pos.le)
  rw [show (fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n)) ^ r) =
      fun ω ↦ ∑ i : Fin d, |(Pemp ω).ofLp i| ^ r from funext fun ω ↦ by
        rw [supportFun_apply, Convex.lpVecNorm_rpow hr_pos.ne'],
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  exact (Finset.sum_le_sum fun i _ ↦ hjensen_i i).trans ((Finset.mul_sum _ _ _).symm.trans_le
    ((mul_le_mul_of_nonneg_left hV_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by ring)))

/-- Hoeffding tail bound on the good event `supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean θ n⟫`. -/
theorem hoeffding_goodEvent_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    let μ := ∫ ω, θ 0 ω ∂P
    let G : Set Ω := {ω | supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) n⟫_ℝ}
    MeasurableSet G ∧ P.real Gᶜ ≤ Real.exp (-(n : ℝ) * supportFun p μ ^ 2 / 8) := by
  have hp1 : 1 < p := by linarith
  intro μ G
  have hG_m : MeasurableSet G := measurableSet_le measurable_const (by
    simp_rw [empMean_apply]
    exact (innerSL ℝ (ftlSelect p μ)).continuous.measurable.comp
      ((measurable_const_smul _).comp (Finset.measurable_sum _ fun t _ ↦ hθm t)))
  let X : ℕ → Ω → ℝ := fun t ω ↦ -⟪ftlSelect p μ, θ t ω⟫_ℝ
  let Y : ℕ → Ω → ℝ := fun t ω ↦ X t ω - P[X t]
  have hX_m : ∀ t, Measurable (X t) := fun t ↦
    ((innerSL ℝ (ftlSelect p μ)).continuous.measurable.comp (hθm t)).neg
  have hY_ind := hθind.comp (fun t z ↦ -⟪ftlSelect p μ, z⟫_ℝ - P[X t]) fun _ ↦
    ((innerSL ℝ (ftlSelect p μ)).continuous.measurable.neg).sub measurable_const
  have hX_mean : ∀ t, P[X t] = -supportFun p μ := fun t ↦ by
    dsimp [X]; rw [integral_neg, integral_inner_eq _ (integrable_theta hp hθm hθb t),
      (hθid t).integral_eq, inner_ftlSelect_self hp1 μ]
  have hY_subG : ∀ t < n, ProbabilityTheory.HasSubgaussianMGF (Y t) 1 P := fun t _ ↦ by
    have hbd : ∀ᵐ ω ∂P, X t ω ∈ Set.Icc (-1 : ℝ) 1 := by
      filter_upwards [hθb t] with ω hω
      have habs : |X t ω| ≤ 1 := by
        dsimp [X]
        rw [abs_neg]
        exact (abs_inner_le_primalNorm_mul_supportFun hp1 (ftlSelect p μ) (θ t ω)).trans
          ((mul_le_of_le_one_left (supportFun_nonneg p _)
            (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp1 μ))).trans hω)
      exact abs_le.1 habs
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hX_m t).aemeasurable hbd
    have hnorm : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      ext; norm_num [Real.nnNorm_of_nonneg]
    rw [hnorm] at hsg
    exact hsg
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsub : Gᶜ ⊆ {ω | (n : ℝ) * supportFun p μ / 2 ≤ ∑ t ∈ Finset.range n, Y t ω} := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G] at hω
    simp only [Set.mem_ofPred_eq, Y, X, hX_mean, sub_neg_eq_add, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [empMean_apply, inner_smul_right, inv_mul_eq_div, div_lt_iff₀ hn_pos, inner_sum] at hω
    linarith
  have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_ind
    hY_subG (ε := (n : ℝ) * supportFun p μ / 2)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (supportFun_nonneg p μ)) zero_le_two)
  rw [show -((n : ℝ) * supportFun p μ / 2) ^ 2 / (2 * (n : ℝ) * ((1 : ℝ≥0) : ℝ)) =
      -(n : ℝ) * supportFun p μ ^ 2 / 8 by simp only [NNReal.coe_one, mul_one]; field_simp; ring]
    at hhoeff
  exact ⟨hG_m, (measureReal_mono hsub).trans hhoeff⟩

private lemma x_mul_exp_neg_sq_le_one {x : ℝ} (hx : 0 ≤ x) : x * Real.exp (-x ^ 2) ≤ 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (mul_le_mul hx1 (Real.exp_le_exp.2 (neg_nonpos.2 (sq_nonneg x)))
      (Real.exp_pos _).le zero_le_one).trans_eq (by simp)
  · exact (mul_le_mul_of_nonneg_right (le_trans (by nlinarith : x ≤ x ^ 2)
      (by linarith [Real.add_one_le_exp (x ^ 2)] : x ^ 2 ≤ Real.exp (x ^ 2)))
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

/-- Hindsight correction upper bound `E[h(∑_{t<T} θ_t)] - T * h(μ)` in terms of `γ` and
`genHarmonicSum (dualExp p) T` for `2 ≤ p` and `μ ≠ 0`. -/
theorem hindsight_correction_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) {T : ℕ} (hT : 2 ≤ T) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ ≤
      8 * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ +
        32 * (p - 1) * (d : ℝ) ^ (1 - dualExp p / 2) * γ ^ (dualExp p / 2) /
          supportFun p μ ^ (dualExp p - 1) * genHarmonicSum (dualExp p) T := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  have hr_pos : 0 < r := zero_lt_one.trans hr1; have hsup := continuous_supportFun (d := d) hp1
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1p : 1 / p ≤ 1 / 2 := by simpa only [one_div] using one_div_le_one_div_of_le zero_lt_two hp
  have h2p : 2 / p = 2 * (1 / p) := div_eq_mul_one_div 2 p
  have hd_cmp : (d : ℝ) ^ (1 / 2 - 1 / p) ≤ (d : ℝ) ^ (1 - 2 / p) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
  intro μ γ; have hμ_pos : 0 < supportFun p μ := (supportFun_pos_iff hp1 μ).2 hμ
  have hT_pos : (0 : ℝ) < T := by positivity
  have hbreg_eq : (∫ ω, supportFun p (∑ t ∈ Finset.range T, θ t ω) ∂P) - (T : ℝ) * supportFun p μ =
      ∫ ω, supportBregman p (∑ t ∈ Finset.range T, θ t ω) μ ∂P := by
    have h1 := (stochastic_bregman_information P hp θ hθm hθid hθb).2.2 T; dsimp only [μ] at h1 ⊢
    rw [← h1.2, ← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp_rw [supportBregman_apply, empMean_apply, supportFun_smul hp1,
      abs_of_pos (inv_pos.2 hT_pos), inner_smul_right]; field_simp [hT_pos.ne']
  obtain ⟨hG_m, hG_tail⟩ := hoeffding_goodEvent_tail P hp θ hθm hθind hθid hθb (by omega : 1 ≤ T)
  set G : Set Ω := {ω | supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) T⟫_ℝ}
  let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∑ t ∈ Finset.range T, θ t ω
  let Z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ z ω - (T : ℝ) • μ
  have hz_m : Measurable z := Finset.measurable_sum _ fun t _ ↦ hθm t
  have hθ_all : ∀ᵐ ω ∂P, ∀ t, supportFun p (θ t ω) ≤ 1 := ae_all_iff.2 hθb
  have hsb_int : Integrable (fun ω ↦ supportBregman p (z ω) μ) P :=
    integrable_of_meas_bd (by simp_rw [supportBregman_apply]; exact
      (hsup.measurable.comp hz_m).sub ((innerSL ℝ _).continuous.measurable.comp hz_m))
      (C := 2 * (T : ℝ)) (by
        filter_upwards [hθ_all] with ω hω
        have hzn : supportFun p (z ω) ≤ (T : ℝ) := (supportFun_finset_sum_le hp1 _ T).trans
          ((Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp))
        rw [abs_of_nonneg (supportBregman_nonneg hp1 _ _)]
        exact (supportBregman_le_two_mul_supportFun hp1 _ _).trans (by linarith))
  have hG_bd : ∀ ω ∈ G, supportBregman p (z ω) μ ≤ 2 * (T : ℝ) * supportFun p μ ^ (1 - r) *
      supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) T)) ^ r := fun ω hω ↦ by
    have hA_ge : (T : ℝ) * supportFun p μ / 2 ≤ ⟪ftlSelect p μ, z ω⟫_ℝ := by
      have hmem : supportFun p μ / 2 ≤ ⟪ftlSelect p μ, empMean (fun t ↦ θ t ω) T⟫_ℝ := hω
      rw [empMean_apply, inner_smul_right, inv_mul_eq_div, le_div_iff₀ hT_pos] at hmem; linarith
    have hA_pos : 0 < ⟪ftlSelect p μ, z ω⟫_ℝ := lt_of_lt_of_le (by positivity) hA_ge
    set A := ⟪ftlSelect p μ, z ω⟫_ℝ; set u := (supportFun p μ)⁻¹ • μ
    have hu : supportFun p u = 1 := by
      rw [supportFun_smul hp1, abs_of_pos (inv_pos.2 hμ_pos), inv_mul_cancel₀ hμ_pos.ne']
    have heq_u : A⁻¹ • z ω = u + A⁻¹ • transverseProj p μ (z ω) := by
      dsimp [u]; rw [transverseProj_apply, smul_sub, smul_smul,
        show A⁻¹ * (⟪ftlSelect p μ, z ω⟫_ℝ / supportFun p μ) = (supportFun p μ)⁻¹ by
          rw [show ⟪ftlSelect p μ, z ω⟫_ℝ = A from rfl]; field_simp [hA_pos.ne', hμ_pos.ne']]; abel
    have hfwd := supportBregman_forward_remainder_le hp hu (w := A⁻¹ • transverseProj p μ (z ω))
    rw [← heq_u, supportFun_smul hp1, abs_of_pos (inv_pos.2 hA_pos),
      Real.mul_rpow (inv_pos.2 hA_pos).le (supportFun_nonneg p _), Real.inv_rpow hA_pos.le] at hfwd
    have h1 : supportBregman p (z ω) μ ≤
        (2 ^ (2 - r) / r) * A ^ (1 - r) * supportFun p (transverseProj p μ (z ω)) ^ r :=
      ((supportBregman_normalisation_left hp1 hμ hA_pos).symm ▸
        mul_le_mul_of_nonneg_left hfwd hA_pos.le).trans_eq
        (by rw [Real.rpow_sub hA_pos, Real.rpow_one, div_eq_mul_inv]; ring)
    have hA1r := Real.rpow_le_rpow_of_nonpos (by positivity) hA_ge (by linarith : 1 - r ≤ 0)
    have hdiv : ((T : ℝ) * supportFun p μ / 2) ^ (1 - r) =
        (T : ℝ) ^ (1 - r) * supportFun p μ ^ (1 - r) * 2 ^ (r - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hT_pos.le hμ_pos.le, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(1 - r) = r - 1 by ring]
    have hP_eq : supportFun p (transverseProj p μ (z ω)) ^ r =
        (T : ℝ) ^ r * supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) T)) ^ r := by
      rw [show transverseProj p μ (z ω) = (T : ℝ) • transverseProj p μ (empMean (fun t ↦ θ t ω) T)
          from by rw [empMean_apply, transverseProj_smul, smul_smul, mul_inv_cancel₀ hT_pos.ne',
            one_smul],
        supportFun_smul hp1, abs_of_pos hT_pos, Real.mul_rpow hT_pos.le (supportFun_nonneg p _)]
    have h2' := h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA1r (by positivity)) (Real.rpow_nonneg (supportFun_nonneg p _) _))
    rw [hdiv, hP_eq] at h2'
    have h2eq : (2 : ℝ) ^ (2 - r) * 2 ^ (r - 1) = 2 := by
      rw [← Real.rpow_add zero_lt_two, show 2 - r + (r - 1) = 1 by ring, Real.rpow_one]
    have hTeq : (T : ℝ) ^ (1 - r) * (T : ℝ) ^ r = T := by
      rw [← Real.rpow_add hT_pos, show 1 - r + r = 1 by ring, Real.rpow_one]
    rw [show (2 ^ (2 - r) / r) * ((T : ℝ) ^ (1 - r) * supportFun p μ ^ (1 - r) * 2 ^ (r - 1)) *
        ((T : ℝ) ^ r * supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) T)) ^ r) =
        (2 / r) * (T : ℝ) * supportFun p μ ^ (1 - r) *
          supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) T)) ^ r by
      calc _ = ((2 ^ (2 - r) * 2 ^ (r - 1)) / r) * ((T : ℝ) ^ (1 - r) * (T : ℝ) ^ r) *
            supportFun p μ ^ (1 - r) *
            supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) T)) ^ r := by ring
        _ = _ := by rw [h2eq, hTeq]] at h2'
    exact h2'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_self zero_le_two hr1.le) hT_pos.le)
      (Real.rpow_nonneg hμ_pos.le _)) (Real.rpow_nonneg (supportFun_nonneg p _) _))
  have hGc_bd : ∀ ω ∈ Gᶜ, supportBregman p (z ω) μ ≤ 2 * supportFun p (Z ω) := fun ω _ ↦ by
    have htri := supportFun_add_le hp1 ((T : ℝ) • μ) (Z ω)
    rw [show (T : ℝ) • μ + Z ω = z ω by simp [Z], supportFun_smul hp1, abs_of_pos hT_pos] at htri
    have hin : ⟪ftlSelect p μ, z ω⟫_ℝ = (T : ℝ) * supportFun p μ + ⟪ftlSelect p μ, Z ω⟫_ℝ := by
      rw [show z ω = (T : ℝ) • μ + Z ω by simp [Z], inner_add_right, inner_smul_right,
        inner_ftlSelect_self hp1 μ]
    have hZ_lo :=
      (abs_le.1 ((abs_inner_le_primalNorm_mul_supportFun hp1 (ftlSelect p μ) (Z ω)).trans
        (mul_le_of_le_one_left (supportFun_nonneg p _)
          (mem_lpBall_iff.1 (ftlSelect_mem_lpBall hp1 μ))))).1
    rw [supportBregman_apply, hin]; linarith
  have hθ_bd1 : ∀ t, ∀ᵐ ω ∂P, ‖θ t ω‖ ≤ 1 := fun t ↦ by
    filter_upwards [hθb t] with ω hω; exact (norm_le_supportFun hp _).trans hω
  have hZ_bd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ 2 * (T : ℝ) := by
    have hμ1 : ‖μ‖ ≤ 1 := (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (integrable_theta hp hθm hθb 0).norm (integrable_const 1) (hθ_bd1 0)).trans_eq (by simp))
    filter_upwards [hθ_all] with ω hω
    have hzn : ‖z ω‖ ≤ (T : ℝ) := (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ (norm_le_supportFun hp _).trans (hω t)).trans_eq (by simp))
    exact (norm_sub_le _ _).trans (by
      rw [norm_smul,
        Real.norm_of_nonneg hT_pos.le]; linarith [mul_le_mul_of_nonneg_left hμ1 hT_pos.le])
  have hZ_sup2_int : Integrable (fun ω ↦ supportFun p (Z ω) ^ 2) P :=
    integrable_of_meas_bd ((hsup.measurable.comp (hz_m.sub measurable_const)).pow_const 2)
      (C := ((d : ℝ) ^ (1 / 2 - 1 / p) * (2 * (T : ℝ))) ^ 2) (by
        filter_upwards [hZ_bd] with ω hω; rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (supportFun_nonneg p _)
          ((supportFun_le_dim_mul_norm hp (Z ω)).trans
            (mul_le_mul_of_nonneg_left hω (by positivity))) 2)
  have hZ2_exp : ∫ ω, supportFun p (Z ω) ^ 2 ∂P ≤ (d : ℝ) ^ (1 - 2 / p) * (T : ℝ) := by
    have h0_le1 : ∫ ω, ‖θ 0 ω‖ ^ 2 ∂P ≤ 1 :=
      (integral_mono_ae (integrable_norm_sq (hθm 0) (hθ_bd1 0)) (integrable_const 1) (by
        filter_upwards [hθ_bd1 0] with ω hω
        exact (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans_eq (one_pow 2))).trans_eq (by simp)
    have hZ_n2 : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ (T : ℝ) := by
      have hsq := iid_sum_norm_sq_le P θ hθm hθind hθid zero_le_one hθ_bd1 T
      rw [show (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ ‖∑ t ∈ Finset.range T, (θ t ω - μ)‖ ^ 2 from
        funext fun ω ↦ by simp [Z, z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          Nat.cast_smul_eq_nsmul ℝ T μ]]
      exact hsq.trans ((mul_le_mul_of_nonneg_left h0_le1 hT_pos.le).trans_eq (mul_one _))
    have hpt : ∀ ω, supportFun p (Z ω) ^ 2 ≤ (d : ℝ) ^ (1 - 2 / p) * ‖Z ω‖ ^ 2 := fun ω ↦ by
      have h1 := pow_le_pow_left₀ (supportFun_nonneg p _) (supportFun_le_dim_mul_norm hp (Z ω)) 2
      rwa [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 - 1 / p)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg d), show (1 / 2 - 1 / p) * (2 : ℕ) = 1 - 2 / p by ring]
        at h1
    have hint_mul : ∫ ω, (d : ℝ) ^ (1 - 2 / p) * ‖Z ω‖ ^ 2 ∂P =
        (d : ℝ) ^ (1 - 2 / p) * ∫ ω, ‖Z ω‖ ^ 2 ∂P :=
      integral_const_mul ((d : ℝ) ^ (1 - 2 / p)) (fun ω ↦ ‖Z ω‖ ^ 2)
    exact (integral_mono hZ_sup2_int ((integrable_norm_sq (hz_m.sub measurable_const)
      hZ_bd).const_mul _) hpt).trans
      (hint_mul.symm ▸ mul_le_mul_of_nonneg_left hZ_n2 (by positivity))
  have hG_part : ∫ ω in G, supportBregman p (z ω) μ ∂P ≤ 32 * (p - 1) * (d : ℝ) ^ (1 - r / 2) *
      γ ^ (r / 2) / supportFun p μ ^ (r - 1) * genHarmonicSum r T := by
    let Cg : ℝ := 2 * (T : ℝ) * supportFun p μ ^ (1 - r)
    let f0 : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) T)) ^ r
    have hf0_m : Measurable f0 :=
      (hsup.measurable.comp ((continuous_transverseProj p μ).measurable
        |>.comp ((measurable_const_smul _).comp
          (Finset.measurable_sum _ fun t _ ↦ hθm t)))).pow_const r
    have hf0_int : Integrable f0 P := integrable_of_meas_bd hf0_m (C := (2 : ℝ) ^ r) (by
      filter_upwards [hθ_all] with ω hω
      rw [abs_of_nonneg (Real.rpow_nonneg (supportFun_nonneg p _) _)]
      exact Real.rpow_le_rpow (supportFun_nonneg p _) ((supportFun_transverseProj_le hp1 μ _).trans
        (by linarith [supportFun_empMean_le_one hp1 (by omega : 1 ≤ T) hω])) hr_pos.le)
    have hCg_nn : 0 ≤ Cg := by dsimp [Cg]; positivity
    have hmom := empMean_transverseProj_moment P hd hp θ hθm hθind hθid hθb hμ T (by omega)
    have h3 := (setIntegral_mono_on hsb_int.integrableOn (hf0_int.const_mul Cg).integrableOn hG_m
      hG_bd).trans ((setIntegral_le_integral (hf0_int.const_mul Cg) (Eventually.of_forall fun ω ↦
        mul_nonneg hCg_nn (Real.rpow_nonneg (supportFun_nonneg p _) _))).trans
          ((integral_const_mul Cg f0).trans_le (mul_le_mul_of_nonneg_left hmom hCg_nn)))
    have hT_half := genHarmonicSum_ge_half_rpow (zero_le_one.trans hr1.le) hr2 hT
    have hpow_T : (T : ℝ) * (T : ℝ) ^ (-(r / 2)) = (T : ℝ) ^ (1 - r / 2) := by
      nth_rw 1 [← Real.rpow_one (T : ℝ)]; rw [← Real.rpow_add hT_pos, sub_eq_add_neg]
    have hμ_inv : supportFun p μ ^ (1 - r) = (supportFun p μ ^ (r - 1))⁻¹ := by
      rw [← Real.rpow_neg hμ_pos.le, neg_sub]
    have hγ_nn := (stochastic_bregman_information P hp θ hθm hθid hθb).1
    have h4 : Cg * ((8 * (p - 1)) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) * (T : ℝ) ^ (-(r / 2))) =
        16 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
          supportFun p μ ^ (r - 1) * (T : ℝ) ^ (1 - r / 2) := by
      dsimp [Cg]; rw [hμ_inv, div_eq_mul_inv (16 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2))]
      calc _ = 16 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) *
              (supportFun p μ ^ (r - 1))⁻¹ * ((T : ℝ) * (T : ℝ) ^ (-(r / 2))) := by ring
        _ = _ := by rw [hpow_T]
    have hT_le := mul_le_mul_of_nonneg_left
      (by linarith [hT_half] : (T : ℝ) ^ (1 - r / 2) ≤ 2 * genHarmonicSum r T)
      (by positivity : 0 ≤ 16 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) /
        supportFun p μ ^ (r - 1))
    exact (h3.trans_eq h4).trans (hT_le.trans_eq (by ring))
  have hGc_part : ∫ ω in Gᶜ, supportBregman p (z ω) μ ∂P ≤
      8 * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ := by
    let D : ℝ := (d : ℝ) ^ (1 - 2 / p) * (T : ℝ); have hD_pos : 0 < D := by positivity
    let E : ℝ := Real.exp (-(T : ℝ) * supportFun p μ ^ 2 / 8); have hE_pos : 0 < E := Real.exp_pos _
    let c : ℝ := Real.sqrt (E / D); have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hE_pos hD_pos)
    let f : Ω → ℝ := fun ω ↦ c * supportFun p (Z ω) ^ 2 + c⁻¹ * Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω
    have hind_int : Integrable (fun ω ↦ Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_const 1).indicator hG_m.compl
    have hf_int : Integrable f P := (hZ_sup2_int.const_mul c).add (hind_int.const_mul c⁻¹)
    have hpt : ∀ ω ∈ Gᶜ, supportBregman p (z ω) μ ≤ f ω := fun ω hω ↦ by
      have hsq : 0 ≤ (c * supportFun p (Z ω) - 1) ^ 2 := sq_nonneg _
      have h2 : 2 * supportFun p (Z ω) ≤ c * supportFun p (Z ω) ^ 2 + c⁻¹ := by
        have hm := mul_le_mul_of_nonneg_left (by nlinarith :
          2 * c * supportFun p (Z ω) ≤ c ^ 2 * supportFun p (Z ω) ^ 2 + 1) (inv_nonneg.2 hc_pos.le)
        calc 2 * supportFun p (Z ω) = c⁻¹ * (2 * c * supportFun p (Z ω)) := by
              field_simp [hc_pos.ne']
          _ ≤ c⁻¹ * (c ^ 2 * supportFun p (Z ω) ^ 2 + 1) := hm
          _ = c * supportFun p (Z ω) ^ 2 + c⁻¹ := by field_simp [hc_pos.ne']
      dsimp [f]; rw [Set.indicator_of_mem hω, mul_one]; exact (hGc_bd ω hω).trans h2
    have hf_exp : ∫ ω, f ω ∂P ≤ 2 * Real.sqrt (D * E) := by
      have hind_eq : ∫ ω, Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real Gᶜ := by
        rw [integral_indicator hG_m.compl, setIntegral_const, smul_eq_mul, mul_one]
      change ∫ ω, (c * supportFun p (Z ω) ^ 2 + c⁻¹ * Gᶜ.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P ≤ _
      rw [integral_add (hZ_sup2_int.const_mul c) (hind_int.const_mul c⁻¹),
        integral_const_mul, integral_const_mul, hind_eq]
      have h2 : c * D + c⁻¹ * E = 2 * Real.sqrt (D * E) := by
        rw [show c = Real.sqrt E / Real.sqrt D from Real.sqrt_div hE_pos.le D,
          Real.sqrt_mul hD_pos.le E]
        field_simp [(Real.sqrt_pos.2 hD_pos).ne', (Real.sqrt_pos.2 hE_pos).ne']
        nlinarith [Real.mul_self_sqrt hD_pos.le, Real.mul_self_sqrt hE_pos.le]
      exact (add_le_add (mul_le_mul_of_nonneg_left hZ2_exp hc_pos.le)
        (mul_le_mul_of_nonneg_left hG_tail (inv_nonneg.2 hc_pos.le))).trans_eq h2
    have hDE : Real.sqrt (D * E) = (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (T : ℝ) *
        Real.exp (-((supportFun p μ * Real.sqrt (T : ℝ) / 4) ^ 2)) := by
      have hd_eq : (d : ℝ) ^ (1 - 2 / p) = ((d : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 := by
        rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 - 1 / p)) 2, ← Real.rpow_mul (Nat.cast_nonneg d)]
        congr 1; ring
      have hE_eq : E = Real.exp (-((supportFun p μ * Real.sqrt (T : ℝ) / 4) ^ 2)) ^ 2 := by
        dsimp [E]; rw [← Real.exp_nat_mul]; congr 1
        rw [Nat.cast_ofNat, div_pow, mul_pow, Real.sq_sqrt hT_pos.le]; ring
      rw [show D * E = ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (T : ℝ) *
          Real.exp (-((supportFun p μ * Real.sqrt (T : ℝ) / 4) ^ 2))) ^ 2 by
        dsimp [D]; nth_rw 1 [← Real.sq_sqrt hT_pos.le]; rw [hd_eq, hE_eq]; ring]
      exact Real.sqrt_sq (by positivity)
    have hsqrt_bd : 2 * Real.sqrt (D * E) ≤ 8 * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ := by
      have hx := x_mul_exp_neg_sq_le_one (x :=
        supportFun p μ * Real.sqrt (T : ℝ) / 4) (by positivity)
      calc 2 * Real.sqrt (D * E)
          = (8 * (d : ℝ) ^ (1 / 2 - 1 / p) / supportFun p μ) *
              ((supportFun p μ * Real.sqrt (T : ℝ) / 4) *
                Real.exp (-((supportFun p μ * Real.sqrt (T : ℝ) / 4) ^ 2))) := by
            rw [hDE]; field_simp [hμ_pos.ne']; ring
        _ ≤ 8 * (d : ℝ) ^ (1 / 2 - 1 / p) / supportFun p μ :=
            (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (mul_one _)
        _ ≤ 8 * (d : ℝ) ^ (1 - 2 / p) / supportFun p μ := by gcongr
    exact (setIntegral_mono_on hsb_int.integrableOn hf_int.integrableOn hG_m.compl hpt).trans
      ((setIntegral_le_integral hf_int (Eventually.of_forall fun ω ↦ add_nonneg
        (mul_nonneg hc_pos.le (sq_nonneg _)) (mul_nonneg (inv_nonneg.2 hc_pos.le)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))).trans (hf_exp.trans hsqrt_bd))
  rw [hbreg_eq, ← integral_add_compl hG_m hsb_int]; linarith

end TransverseMomentsAndHoeffding

end Papers.arxiv_2610_36097
