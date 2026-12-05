module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, "Mean field games as a
   tool for AI safety: a worked example from the July 2026 Hugging Face incident",
   arXiv:2610.00902, https://arxiv.org/abs/2610.00902. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00902.PoissonLadder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Infinite Poisson Ladder (`\bar n = \infty`), Truncation Limit, and Thresholds (`arXiv:2610.00902`)

Formalization of the infinite-rung (`\bar n = \infty`) Poisson ladder extension from `§9.1`
(`sec:ladder`), `§11` (`sec:noforesight`, Eq. (11.1)), and Appendix B.2
(`app:ladder`) of `huggingface-mfg-v4.tex` under standard Lean
axioms:

* **Truncation sequence (`app:ladder`)**: `truncPsi`, `infLadderX`, `infLadderW`, `infLadderG`,
  uniform boundedness `finiteLadderX_abs_le`, and the super-exponential factorial Cauchy bound
  `finiteLadderX_trunc_sub_abs_le`.
* **Convergence and ODE characterization (Eq. (9.2), `lem:A`, `lem:rep-lad`)**: uniform
  and pointwise convergence `tendsto_finiteLadderX_infLadderX`, `continuousOn_infLadderX`,
  uniform bound `infLadderX_bounded`, integral equation `infLadderX_eq_integral`, ODE derivative
  `hasDerivWithinAt_infLadderX`, uniqueness among bounded continuous solutions
  `eq_infLadderX_of_ode`, non-attacker rung invariance `lem_A_inf`, and triangular gain
  representation `lem_rep_lad_inf`.
* **Infinite-ladder threshold and affinity results**: collective guarantee `prop_guarantee_inf`,
  zero-attack reduction `infLadderG_zero_att_eq_attackGain`, no-attack onset characterization
  `prop_onset_inf`, strict negativity at `\pi = 0` (`thm_pi0lad_inf`), and exact `\pi`-affinity
  `infLadderG_affine_pi`.
-/

public section

namespace Papers.arxiv_2610_00902

open MeasureTheory Set Filter
open scoped intervalIntegral Topology

/-! ### 1. Truncated Sequence and Infinite Ladder Definitions (`app:ladder`) -/

section InfiniteLadderDefs

/-- Rate sequence truncated at rung `N`: `\psi_m` for `m < N` and `\psi_{\max}` for `m \ge N`. -/
def truncPsi (ψ : ℕ → ℝ) (ψMax : ℝ) (N m : ℕ) : ℝ := if m < N then ψ m else ψMax

theorem truncPsi_def (ψ : ℕ → ℝ) (ψMax : ℝ) (N : ℕ) :
    truncPsi ψ ψMax N = fun m ↦ if m < N then ψ m else ψMax := by rfl

theorem truncPsi_apply (ψ : ℕ → ℝ) (ψMax : ℝ) (N m : ℕ) :
    truncPsi ψ ψMax N m = if m < N then ψ m else ψMax := by rfl

theorem truncPsi_of_lt {ψ : ℕ → ℝ} {ψMax : ℝ} {N m : ℕ} (hm : m < N) :
    truncPsi ψ ψMax N m = ψ m := by
  rw [truncPsi_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

theorem truncPsi_of_le {ψ : ℕ → ℝ} {ψMax : ℝ} {N m : ℕ} (hm : N ≤ m) :
    truncPsi ψ ψMax N m = ψMax := by
  rw [truncPsi_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd hm (not_le.mpr h)

theorem truncPsi_nonneg {ψ : ℕ → ℝ} {ψMax : ℝ} (hψ : ∀ m, 0 ≤ ψ m)
    (hMax : 0 ≤ ψMax) (N m : ℕ) : 0 ≤ truncPsi ψ ψMax N m := by
  rw [truncPsi_apply]; split_ifs <;> [exact hψ m; exact hMax]

theorem truncPsi_le {ψ : ℕ → ℝ} {ψMax : ℝ} (hψ : ∀ m, ψ m ≤ ψMax) (N m : ℕ) :
    truncPsi ψ ψMax N m ≤ ψMax := by
  rw [truncPsi_apply]; split_ifs <;> [exact hψ m; exact le_rfl]

/-- Infinite Poisson ladder (`\bar n = \infty`) attacker value `X_n(t, \tau)` (`def:ladder`). -/
noncomputable def infLadderX (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ)
    (n : ℕ) (t τ : ℝ) : ℝ :=
  limUnder atTop (fun N ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ)

theorem infLadderX_def (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ) :
    infLadderX Att M ψ ψMax π η a ε h c θ = fun n t τ ↦
      limUnder atTop (fun N ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ) := by
  rfl

theorem infLadderX_apply (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ)
    (n : ℕ) (t τ : ℝ) : infLadderX Att M ψ ψMax π η a ε h c θ n t τ =
      limUnder atTop (fun N ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ) := by
  rfl

/-- Infinite Poisson ladder non-attacker value (`lem:A`), identically `W_0(t, \tau)`. -/
noncomputable def infLadderW (Att : ℝ → ℝ) (π a h : ℝ) (_n : ℕ) (t τ : ℝ) : ℝ :=
  nonAttackerValue Att π a h t τ

theorem infLadderW_def (Att : ℝ → ℝ) (π a h : ℝ) :
    infLadderW Att π a h = fun _ t τ ↦ nonAttackerValue Att π a h t τ := by rfl

theorem infLadderW_apply (Att : ℝ → ℝ) (π a h : ℝ) (n : ℕ) (t τ : ℝ) :
    infLadderW Att π a h n t τ = nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem infLadderW_self (Att : ℝ → ℝ) (π a h : ℝ) (n : ℕ) (τ : ℝ) :
    infLadderW Att π a h n τ τ = (1 - π) * h := by rw [infLadderW_apply, nonAttackerValue_self]

/-- Infinite Poisson ladder attack gain `G_n(t, \tau) := X_n(t, \tau) - W_0(t, \tau)`. -/
noncomputable def infLadderG (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ)
    (n : ℕ) (t τ : ℝ) : ℝ :=
  infLadderX Att M ψ ψMax π η a ε h c θ n t τ - nonAttackerValue Att π a h t τ

theorem infLadderG_def (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ) :
    infLadderG Att M ψ ψMax π η a ε h c θ = fun n t τ ↦
      infLadderX Att M ψ ψMax π η a ε h c θ n t τ - nonAttackerValue Att π a h t τ := by rfl

theorem infLadderG_apply (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ)
    (n : ℕ) (t τ : ℝ) : infLadderG Att M ψ ψMax π η a ε h c θ n t τ =
      infLadderX Att M ψ ψMax π η a ε h c θ n t τ - nonAttackerValue Att π a h t τ := by rfl

@[simp, grind =] theorem infLadderX_self (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ)
    (n : ℕ) (τ : ℝ) : infLadderX Att M ψ ψMax π η a ε h c θ n τ τ = (1 - π) * h := by
  rw [infLadderX_apply]; simp only [finiteLadderX_self]; exact tendsto_const_nhds.limUnder_eq

@[simp, grind =] theorem infLadderG_self (Att M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c θ : ℝ)
    (n : ℕ) (τ : ℝ) : infLadderG Att M ψ ψMax π η a ε h c θ n τ τ = 0 := by
  rw [infLadderG_apply, infLadderX_self, nonAttackerValue_self, sub_self]

end InfiniteLadderDefs

/-! ### 2. Uniform Bounds, Super-Exponential Truncation Convergence, and ODE Uniqueness -/

section InfiniteLadderConvergence

private lemma hasDerivAt_Ioo_of_Icc' {f : ℝ → ℝ} {f' t₀ τ t : ℝ} (ht : t ∈ Ioo t₀ τ)
    (h : HasDerivWithinAt f f' (Icc t₀ τ) t) : HasDerivAt f f' t :=
  h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma integral_hasDerivWithinAt_Icc' {f : ℝ → ℝ} {t₀ τ t : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Icc t₀ τ)) (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ ∫ u in t₀..r, f u) (f t) (Icc t₀ τ) t := by
  have : Fact (t ∈ Icc t₀ τ) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.intervalIntegrable_of_Icc (μ := volume) ht₀τ).mono_set
      (uIcc_of_le ht₀τ ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr ht₀τ) ht))
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

private lemma continuousOn_primitive_Icc' {f : ℝ → ℝ} {t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hf : ContinuousOn f (Icc t₀ τ)) : ContinuousOn (fun r ↦ ∫ u in t₀..r, f u) (Icc t₀ τ) := by
  simpa [uIcc_of_le ht₀τ] using
    intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc (μ := volume) ht₀τ) left_mem_uIcc

private lemma intervalIntegral_exp_mul_sub {E f₁ f₂ : ℝ → ℝ} {t τ : ℝ} (htτ : t ≤ τ)
    (hE : ContinuousOn E (Icc t τ)) (hf₁ : ContinuousOn f₁ (Icc t τ))
    (hf₂ : ContinuousOn f₂ (Icc t τ)) :
    (∫ s in t..τ, Real.exp (-E s) * f₁ s) - (∫ s in t..τ, Real.exp (-E s) * f₂ s) =
      ∫ s in t..τ, Real.exp (-E s) * (f₁ s - f₂ s) := by
  have he := Real.continuous_exp.comp_continuousOn hE.neg
  rw [← intervalIntegral.integral_sub (f := fun s ↦ Real.exp (-E s) * f₁ s)
    (g := fun s ↦ Real.exp (-E s) * f₂ s)
    ((he.mul hf₁).intervalIntegrable_of_Icc htτ) ((he.mul hf₂).intervalIntegrable_of_Icc htτ)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma intervalIntegral_exp_mul_add {E f₁ f₂ : ℝ → ℝ} {t τ : ℝ} (htτ : t ≤ τ)
    (hE : ContinuousOn E (Icc t τ)) (hf₁ : ContinuousOn f₁ (Icc t τ))
    (hf₂ : ContinuousOn f₂ (Icc t τ)) :
    (∫ s in t..τ, Real.exp (-E s) * f₁ s) + (∫ s in t..τ, Real.exp (-E s) * f₂ s) =
      ∫ s in t..τ, Real.exp (-E s) * (f₁ s + f₂ s) := by
  have he := Real.continuous_exp.comp_continuousOn hE.neg
  rw [← intervalIntegral.integral_add (f := fun s ↦ Real.exp (-E s) * f₁ s)
    (g := fun s ↦ Real.exp (-E s) * f₂ s)
    ((he.mul hf₁).intervalIntegrable_of_Icc htτ) ((he.mul hf₂).intervalIntegrable_of_Icc htτ)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma abs_backwardLinear_linear_le {lam f : ℝ → ℝ} {vτ K C r τ : ℝ} (hrτ : r ≤ τ)
    (hlam_cont : ContinuousOn lam (Icc r τ)) (hf_cont : ContinuousOn f (Icc r τ))
    (_hK : 0 ≤ K) (hvτ : |vτ| ≤ K)
    (hf_bd : ∀ s ∈ Icc r τ, |f s| ≤ K * lam s + C * (1 + lam s * (τ - s))) :
    |backwardLinear lam f vτ r τ| ≤ K + C * (τ - r) := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (-(∫ u in r..s, lam u))
  have hg := continuousOn_primitive_Icc' hrτ hlam_cont
  have hexp : ContinuousOn E (Icc r τ) := Real.continuous_exp.comp_continuousOn hg.neg
  rw [backwardLinear_apply]; refine (abs_add_le _ _).trans ?_
  have ht1 : |vτ * E τ| ≤ K * E τ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hvτ (Real.exp_pos _).le
  have hnorm : ‖∫ s in r..τ, E s * f s‖ ≤ ∫ s in r..τ, |E s * f s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun s ↦ E s * f s) hrτ
  have hg1 : IntervalIntegrable (fun s ↦ K * (E s * lam s)) volume r τ :=
    (continuousOn_const.mul (hexp.mul hlam_cont)).intervalIntegrable_of_Icc hrτ
  have hg2 : IntervalIntegrable (fun s ↦ C * (E s * (1 + lam s * (τ - s)))) volume r τ :=
    (continuousOn_const.mul (hexp.mul (continuousOn_const.add
      (hlam_cont.mul ((continuousOn_const (c := τ)).sub
        continuousOn_id))))).intervalIntegrable_of_Icc hrτ
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hrτ
    ((hexp.mul hf_cont).norm.intervalIntegrable_of_Icc hrτ) (hg1.add hg2) fun s hs ↦ by
      change |E s * f s| ≤ _; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_left (hf_bd s hs) (Real.exp_pos (-(∫ u in r..s, lam u))).le
      dsimp only [E]; linarith
  change ∫ s in r..τ, |E s * f s| ≤ _ at hmono
  rw [intervalIntegral.integral_add hg1 hg2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hEd : ∀ s ∈ Ioo r τ, HasDerivAt E (-(E s * lam s)) s := fun s hs ↦
    ((hasDerivAt_Ioo_of_Icc' hs (integral_hasDerivWithinAt_Icc' hrτ hlam_cont
      (Ioo_subset_Icc_self hs))).fun_neg.exp).congr_deriv
      (by dsimp only [E, Pi.neg_apply]; ring)
  have hint_g1 : ∫ s in r..τ, E s * lam s = 1 - E τ := by
    have hF : ContinuousOn (fun s ↦ -E s) (Icc r τ) := hexp.neg
    have hI : IntervalIntegrable (fun s ↦ E s * lam s) volume r τ :=
      (hexp.mul hlam_cont).intervalIntegrable_of_Icc hrτ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrτ hF
      (fun s hs ↦ (hEd s hs).neg.congr_deriv (by ring)) hI]
    simp only [E, intervalIntegral.integral_same, neg_zero, Real.exp_zero]; ring
  have hint_g2 : ∫ s in r..τ, E s * (1 + lam s * (τ - s)) = τ - r := by
    have hF : ContinuousOn (fun s ↦ -E s * (τ - s)) (Icc r τ) :=
      hexp.neg.mul ((continuousOn_const (c := τ)).sub continuousOn_id)
    have hI : IntervalIntegrable (fun s ↦ E s * (1 + lam s * (τ - s))) volume r τ :=
      (hexp.mul (continuousOn_const.add
        (hlam_cont.mul ((continuousOn_const (c := τ)).sub
          continuousOn_id)))).intervalIntegrable_of_Icc hrτ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrτ hF
      (fun s hs ↦ ((hEd s hs).fun_neg.mul ((hasDerivAt_id' s).const_sub τ)).congr_deriv
        (by ring)) hI]
    simp only [E, sub_self, mul_zero, neg_zero, zero_sub, intervalIntegral.integral_same,
      Real.exp_zero]; ring
  rw [hint_g1, hint_g2] at hmono; rw [Real.norm_eq_abs] at hnorm
  linarith [show K * E τ + K * (1 - E τ) = K by ring]

private lemma abs_backwardLinear_ladder_step_le {Att M Y : ℝ → ℝ}
    {r_n η a ε c θ π h K₀ C t₀ r τ : ℝ} (hr : r ∈ Icc t₀ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hY_cont : ContinuousOn Y (Icc t₀ τ))
    (hr_nn : 0 ≤ r_n) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c) (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (h_end : |(1 - π) * h| ≤ K₀) (h_h : |h| ≤ K₀)
    (hsoc : ∀ s ∈ Icc t₀ τ, |ε * a * socialValue π h M s| ≤ C)
    (hY_bd : ∀ s ∈ Icc t₀ τ, |Y s| ≤ K₀ + C * (τ - s)) :
    |backwardLinear (fun u ↦ (r_n + η) + a * Att u + c * ladderSearchingMass Att M θ u)
      (fun s ↦ (r_n + a * Att s) * h + ε * a * socialValue π h M s +
        c * ladderSearchingMass Att M θ s * Y s) ((1 - π) * h) r τ| ≤ K₀ + C * (τ - r) := by
  have hAtt_r := hAtt.mono (Icc_subset_Icc_left hr.1)
  have hM_r := hM.mono (Icc_subset_Icc_left hr.1)
  let lam : ℝ → ℝ := fun u ↦ (r_n + η) + a * Att u + c * ladderSearchingMass Att M θ u
  refine abs_backwardLinear_linear_le (K := K₀) (C := C) hr.2 (continuousOn_ladderLam hAtt_r hM_r)
    ((continuousOn_ladderBase hAtt_r hM_r).add
      ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt_r hM_r)).mul
        (hY_cont.mono (Icc_subset_Icc_left hr.1)))) hK₀ h_end fun s hs ↦ ?_
  have hs0 : s ∈ Icc t₀ τ := ⟨hr.1.trans hs.1, hs.2⟩
  have hr1 : 0 ≤ r_n + a * Att s := add_nonneg hr_nn (mul_nonneg ha (hAtt_nn s hs0))
  have hr2 : 0 ≤ c * ladderSearchingMass Att M θ s := mul_nonneg hc (hS_nn s hs0)
  have h1 : |(r_n + a * Att s) * h| ≤ K₀ * (r_n + a * Att s) := by
    rw [abs_mul, abs_of_nonneg hr1, mul_comm]; exact mul_le_mul_of_nonneg_right h_h hr1
  have hjump : |c * ladderSearchingMass Att M θ s * Y s| ≤
      K₀ * (c * ladderSearchingMass Att M θ s) + C * (lam s * (τ - s)) := by
    rw [abs_mul, abs_of_nonneg hr2]
    have hih := mul_le_mul_of_nonneg_left (hY_bd s hs0) hr2
    have h2' : c * ladderSearchingMass Att M θ s * (C * (τ - s)) ≤ C * (lam s * (τ - s)) := by
      rw [show c * ladderSearchingMass Att M θ s * (C * (τ - s)) =
        C * ((c * ladderSearchingMass Att M θ s) * (τ - s)) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by dsimp only [lam]; linarith) (by linarith [hs.2])) hC
    linarith
  have h3 : K₀ * (r_n + a * Att s) + K₀ * (c * ladderSearchingMass Att M θ s) ≤ K₀ * lam s := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by dsimp only [lam]; linarith) hK₀
  have habs := (abs_add_le ((r_n + a * Att s) * h + ε * a * socialValue π h M s)
    (c * ladderSearchingMass Att M θ s * Y s)).trans (add_le_add_left (abs_add_le _ _) _)
  have := hsoc s hs0; linarith

/-- Uniform bound on `finiteLadderX` independent of `nBar`, `n`, and `ψ`. -/
theorem finiteLadderX_abs_le {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {nBar : ℕ}
    {π η a ε h c θ Mmax t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ : ∀ m, 0 ≤ ψ m) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c) (hMmax : 0 ≤ Mmax)
    (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u) (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc t₀ τ) :
    |finiteLadderX Att M ψ nBar π η a ε h c θ n t τ| ≤
      |(1 - π) * h| + |h| + |ε * a * (π * h)| * Mmax * (τ - t₀) := by
  let C : ℝ := |ε * a * (π * h)| * Mmax; let K₀ : ℝ := |(1 - π) * h| + |h|
  have hC_nn : 0 ≤ C := by positivity
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hsoc_bd : ∀ s ∈ Icc t₀ τ, |ε * a * socialValue π h M s| ≤ C := fun s hs ↦ by
    rw [show ε * a * socialValue π h M s = (ε * a * (π * h)) * M s by rw [socialValue_apply]; ring,
      abs_mul]; exact mul_le_mul_of_nonneg_left (hM_bd s hs) (abs_nonneg _)
  have hd_ind : ∀ d m : ℕ, m + d = nBar → ∀ r ∈ Icc t₀ τ,
      |finiteLadderX Att M ψ nBar π η a ε h c θ m r τ| ≤ K₀ + C * (τ - r) := by
    intro d; induction d with
    | zero =>
      intro m hm r hr; obtain rfl : nBar = m := by omega
      have heq : finiteLadderX Att M ψ nBar π η a ε h c θ nBar r τ =
          backwardLinear (fun u ↦ (ψ nBar + η) + a * Att u + 0 * ladderSearchingMass Att M θ u)
            (fun s ↦ (ψ nBar + a * Att s) * h + ε * a * socialValue π h M s +
              0 * ladderSearchingMass Att M θ s * 0) ((1 - π) * h) r τ := by
        rw [backwardLinear_ladder_eq ht₀τ hAtt hM hr, finiteLadderX_of_le Att M ψ le_rfl,
          attackerValue_apply]
        simp only [ladderJumpInt_zero_rate, zero_mul, add_zero]
      rw [heq]; exact abs_backwardLinear_ladder_step_le (c := 0) hr hAtt hM continuousOn_const
        (hψ nBar) hη ha le_rfl hK₀_nn hC_nn hAtt_nn hS_nn
        (by dsimp only [K₀]; linarith [abs_nonneg h])
        (by dsimp only [K₀]; linarith [abs_nonneg ((1 - π) * h)]) hsoc_bd fun s hs ↦ by
          rw [abs_zero]; exact add_nonneg hK₀_nn (mul_nonneg hC_nn (sub_nonneg.mpr hs.2))
    | succ d ih =>
      intro m hm r hr; have hlt : m < nBar := (by omega)
      rw [finiteLadderX_step Att M ψ hlt, ← backwardLinear_ladder_eq ht₀τ hAtt hM hr]
      exact abs_backwardLinear_ladder_step_le hr hAtt hM
        (continuousOn_finiteLadderX ht₀τ hAtt hM (m + 1))
        (hψ m) hη ha hc hK₀_nn hC_nn hAtt_nn hS_nn
        (by dsimp only [K₀]; linarith [abs_nonneg h])
        (by dsimp only [K₀]; linarith [abs_nonneg ((1 - π) * h)]) hsoc_bd
        (ih (m + 1) (by omega))
  have hsub : C * (τ - t) ≤ C * (τ - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hC_nn
  rcases le_or_gt nBar n with hn | hn
  · have htop := hd_ind 0 nBar (Nat.add_zero nBar) t ht
    rw [finiteLadderX_of_le Att M ψ hn,
      ← finiteLadderX_of_le Att M ψ le_rfl (π := π) (η := η) (a := a) (ε := ε) (h := h) (c := c)
        (θ := θ) (t := t) (τ := τ)]
    dsimp only [K₀, C] at htop hsub; linarith
  · have hfinal := hd_ind (nBar - n) n (by omega) t ht
    dsimp only [K₀, C] at hfinal hsub; linarith

private lemma integral_exp_neg_jump_mul_pow_le {Att M F : ℝ → ℝ}
    {r η a c θ Smax K t₀ t τ : ℝ} {d : ℕ} (ht : t ∈ Icc t₀ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hF : ContinuousOn F (Icc t τ)) (hr : 0 ≤ r) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hSmax : 0 ≤ Smax) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (hF_bd : ∀ s ∈ Icc t τ, |F s| ≤ K * (τ - s) ^ d / (d.factorial : ℝ)) :
    |∫ s in t..τ,
      Real.exp (-((r + η) * (s - t) + phiInterval Att a t s + ladderJumpInt Att M c θ t s)) *
        (c * ladderSearchingMass Att M θ s) * F s| ≤
      (c * Smax) * K * (τ - t) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  have hAtt_t := hAtt.mono (Icc_subset_Icc_left ht.1)
  have hM_t := hM.mono (Icc_subset_Icc_left ht.1)
  have hnorm : ‖∫ s in t..τ, Real.exp (-((r + η) * (s - t) + phiInterval Att a t s +
        ladderJumpInt Att M c θ t s)) * (c * ladderSearchingMass Att M θ s) * F s‖ ≤
      ∫ s in t..τ, |Real.exp (-((r + η) * (s - t) + phiInterval Att a t s +
        ladderJumpInt Att M c θ t s)) * (c * ladderSearchingMass Att M θ s) * F s| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun s ↦ Real.exp (-((r + η) * (s - t) + phiInterval Att a t s +
        ladderJumpInt Att M c θ t s)) * (c * ladderSearchingMass Att M θ s) * F s) ht.2
  have hRHS_cont : ContinuousOn (fun s ↦ (c * Smax * K) * ((τ - s) ^ d / (d.factorial : ℝ)))
      (Icc t τ) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.2
    ((((continuousOn_ladderKernel_Icc ht.2 hAtt_t hM_t).mul
      (continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt_t hM_t))).mul
      hF).norm.intervalIntegrable_of_Icc ht.2)
    (hRHS_cont.intervalIntegrable_of_Icc ht.2) fun s hs ↦ by
      change |Real.exp (-((r + η) * (s - t) + phiInterval Att a t s +
        ladderJumpInt Att M c θ t s)) * (c * ladderSearchingMass Att M θ s) * F s| ≤
        (c * Smax * K) * ((τ - s) ^ d / (d.factorial : ℝ))
      have hs0 : s ∈ Icc t₀ τ := ⟨ht.1.trans hs.1, hs.2⟩
      have hE_nn : 0 ≤ (r + η) * (s - t) + phiInterval Att a t s +
          ladderJumpInt Att M c θ t s :=
        add_nonneg (add_nonneg (mul_nonneg (add_nonneg hr hη) (sub_nonneg.mpr hs.1))
          (phiInterval_nonneg ha (fun u hu ↦ hAtt_nn u ⟨ht.1.trans (uIcc_of_le hs.1 ▸ hu).1,
            (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩) hs.1))
          (ladderJumpInt_nonneg hc (fun u hu ↦ hS_nn u ⟨ht.1.trans (uIcc_of_le hs.1 ▸ hu).1,
            (uIcc_of_le hs.1 ▸ hu).2.trans hs.2⟩) hs.1)
      have hS_s : 0 ≤ c * ladderSearchingMass Att M θ s := mul_nonneg hc (hS_nn s hs0)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hS_s]
      exact (mul_le_mul (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hE_nn))
        (mul_le_mul_of_nonneg_left (hS_le s hs0) hc) hS_s zero_le_one)
        (hF_bd s hs) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpow : ∫ s in t..τ, (τ - s) ^ d / (d.factorial : ℝ) =
      (τ - t) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    have hF_cont : ContinuousOn (fun s ↦ -((τ - s) ^ (d + 1) / ((d + 1).factorial : ℝ)))
        (Icc t τ) := by fun_prop
    have hf_cont : ContinuousOn (fun s ↦ (τ - s) ^ d / (d.factorial : ℝ)) (Icc t τ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hF_cont
      (fun s _ ↦ by
        have hcomp := (hasDerivAt_pow (d + 1) (τ - s)).comp s ((hasDerivAt_id' s).const_sub τ)
        rw [Nat.add_sub_cancel] at hcomp
        refine (hcomp.div_const ((d + 1).factorial : ℝ)).neg.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have h1 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have h2 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [h1, h2])
      (hf_cont.intervalIntegrable_of_Icc ht.2)]
    simp only [sub_self, zero_pow (by omega : d + 1 ≠ 0), zero_div, neg_zero, zero_sub, neg_neg]
  change ∫ s in t..τ, |Real.exp (-((r + η) * (s - t) + phiInterval Att a t s +
    ladderJumpInt Att M c θ t s)) * (c * ladderSearchingMass Att M θ s) * F s| ≤ _ at hmono
  rw [intervalIntegral.integral_const_mul, hpow] at hmono
  simp only [Real.norm_eq_abs] at hnorm; exact hnorm.trans (hmono.trans_eq (by ring))

section InfLimit

variable {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} (ψMax π η a ε h c θ : ℝ)
    {Mmax Smax t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ : ∀ m, 0 ≤ ψ m) (hMax : 0 ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hMmax : 0 ≤ Mmax) (hSmax : 0 ≤ Smax) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)

include ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le

/-- Super-exponential factorial Cauchy bound between truncations `N₁ ≤ N₂` (Appendix B.2). -/
theorem finiteLadderX_trunc_sub_abs_le :
    ∀ (d n N₁ N₂ : ℕ), n + d ≤ N₁ → N₁ ≤ N₂ → ∀ t ∈ Icc t₀ τ,
      |finiteLadderX Att M (truncPsi ψ ψMax N₁) N₁ π η a ε h c θ n t τ -
        finiteLadderX Att M (truncPsi ψ ψMax N₂) N₂ π η a ε h c θ n t τ| ≤
        2 * (|(1 - π) * h| + |h| + |ε * a * (π * h)| * Mmax * (τ - t₀)) *
          (c * Smax * (τ - t)) ^ d / (d.factorial : ℝ) := by
  let B : ℝ := |(1 - π) * h| + |h| + |ε * a * (π * h)| * Mmax * (τ - t₀)
  intro d; induction d with
  | zero =>
    intro n N₁ N₂ _ _ t ht; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    have hb := fun N ↦ finiteLadderX_abs_le (ψ := truncPsi ψ ψMax N) (nBar := N) (π := π) (η := η)
      (a := a) (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM
      (truncPsi_nonneg hψ hMax N) hη ha hc hMmax hAtt_nn hM_bd hS_nn n ht
    exact (abs_sub _ _).trans (by linarith [hb N₁, hb N₂])
  | succ d ih =>
    intro n N₁ N₂ hnN₁ hN₁₂ t ht
    have hn1 : n < N₁ := (by omega); have hn2 : n < N₂ := (by omega)
    have hAtt_t := hAtt.mono (Icc_subset_Icc_left ht.1)
    have hM_t := hM.mono (Icc_subset_Icc_left ht.1)
    let E : ℝ → ℝ := fun s ↦
      (ψ n + η) * (s - t) + phiInterval Att a t s + ladderJumpInt Att M c θ t s
    let X1 : ℝ → ℝ := fun s ↦ finiteLadderX Att M (truncPsi ψ ψMax N₁) N₁ π η a ε h c θ (n + 1) s τ
    let X2 : ℝ → ℝ := fun s ↦ finiteLadderX Att M (truncPsi ψ ψMax N₂) N₂ π η a ε h c θ (n + 1) s τ
    have hX1_cont : ContinuousOn X1 (Icc t τ) :=
      (continuousOn_finiteLadderX ht₀τ hAtt hM (n + 1)).mono (Icc_subset_Icc_left ht.1)
    have hX2_cont : ContinuousOn X2 (Icc t τ) :=
      (continuousOn_finiteLadderX ht₀τ hAtt hM (n + 1)).mono (Icc_subset_Icc_left ht.1)
    have hS_cont : ContinuousOn (fun s ↦ c * ladderSearchingMass Att M θ s) (Icc t τ) :=
      continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt_t hM_t)
    have hdiff_eq : finiteLadderX Att M (truncPsi ψ ψMax N₁) N₁ π η a ε h c θ n t τ -
          finiteLadderX Att M (truncPsi ψ ψMax N₂) N₂ π η a ε h c θ n t τ =
        ∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * (X1 s - X2 s) := by
      dsimp only [E, X1, X2]
      rw [finiteLadderX_step Att M (truncPsi ψ ψMax N₁) hn1,
        finiteLadderX_step Att M (truncPsi ψ ψMax N₂) hn2, truncPsi_of_lt hn1, truncPsi_of_lt hn2,
        add_sub_add_left_eq_sub]
      refine (intervalIntegral_exp_mul_sub
        (E := fun s ↦ (ψ n + η) * (s - t) + phiInterval Att a t s + ladderJumpInt Att M c θ t s)
        (f₁ := fun s ↦ (ψ n + a * Att s) * h + ε * a * socialValue π h M s +
          c * ladderSearchingMass Att M θ s *
            finiteLadderX Att M (truncPsi ψ ψMax N₁) N₁ π η a ε h c θ (n + 1) s τ)
        (f₂ := fun s ↦ (ψ n + a * Att s) * h + ε * a * socialValue π h M s +
          c * ladderSearchingMass Att M θ s *
            finiteLadderX Att M (truncPsi ψ ψMax N₂) N₂ π η a ε h c θ (n + 1) s τ)
        ht.2 (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
          (continuousOn_phiInterval_right ht.2 hAtt_t)).add
          (continuousOn_ladderJumpInt_right ht.2 hAtt_t hM_t))
        ((continuousOn_ladderBase hAtt_t hM_t).add (hS_cont.mul hX1_cont))
        ((continuousOn_ladderBase hAtt_t hM_t).add (hS_cont.mul hX2_cont))).trans ?_
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hdiff_eq]
    refine (integral_exp_neg_jump_mul_pow_le ht hAtt hM (hX1_cont.sub hX2_cont)
      (hψ n) hη ha hc hSmax hAtt_nn hS_nn hS_le (K := 2 * B * (c * Smax) ^ d) (d := d)
      fun s hs ↦ (ih (n + 1) N₁ N₂ (by omega) hN₁₂ s ⟨ht.1.trans hs.1, hs.2⟩).trans_eq
        (by rw [mul_pow]; ring)).trans_eq ?_
    rw [mul_pow (c * Smax) (τ - t) (d + 1)]; ring

/-- Uniform and pointwise convergence of the truncated ladders `N \to \infty` to `infLadderX`
on `[t₀, τ]`. -/
theorem tendsto_finiteLadderX_infLadderX (n : ℕ) :
    TendstoUniformlyOn (fun N t ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ)
        (fun t ↦ infLadderX Att M ψ ψMax π η a ε h c θ n t τ) atTop (Icc t₀ τ) ∧
      ∀ t ∈ Icc t₀ τ, Tendsto
        (fun N ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ)
        atTop (𝓝 (infLadderX Att M ψ ψMax π η a ε h c θ n t τ)) := by
  let B : ℝ := |(1 - π) * h| + |h| + |ε * a * (π * h)| * Mmax * (τ - t₀)
  let r : ℝ := c * Smax * (τ - t₀)
  have hB_nn : 0 ≤ B := by positivity
  have hr_nn : 0 ≤ r := mul_nonneg (mul_nonneg hc hSmax) (sub_nonneg.mpr ht₀τ)
  have hrem : Tendsto (fun d : ℕ ↦ 2 * B * r ^ d / (d.factorial : ℝ)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (FloorSemiring.tendsto_pow_div_factorial_atTop r).const_mul (2 * B)
  have hdiff_unif : ∀ d N₁ N₂ : ℕ, n + d ≤ N₁ → N₁ ≤ N₂ → ∀ t ∈ Icc t₀ τ,
      |finiteLadderX Att M (truncPsi ψ ψMax N₁) N₁ π η a ε h c θ n t τ -
        finiteLadderX Att M (truncPsi ψ ψMax N₂) N₂ π η a ε h c θ n t τ| ≤
        2 * B * r ^ d / (d.factorial : ℝ) := fun d N₁ N₂ hnN₁ hN₁₂ t ht ↦
    (finiteLadderX_trunc_sub_abs_le ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
      hAtt_nn hM_bd hS_nn hS_le d n N₁ N₂ hnN₁ hN₁₂ t ht).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc hSmax) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_nonneg hc hSmax)) d)
        (mul_nonneg zero_le_two hB_nn)) (Nat.cast_nonneg _))
  have huc : UniformCauchySeqOn
      (fun N t ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ)
      atTop (Icc t₀ τ) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro eps heps
    obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hrem) eps heps)
    refine ⟨n + D, fun N₁ hN₁ N₂ hN₂ t ht ↦ ?_⟩; rw [Real.dist_eq]
    have hD0 := hD D le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hB_nn) (pow_nonneg hr_nn D)) (Nat.cast_nonneg _))] at hD0
    rcases le_total N₁ N₂ with h12 | h21
    · exact (hdiff_unif D N₁ N₂ hN₁ h12 t ht).trans_lt hD0
    · rw [abs_sub_comm]; exact (hdiff_unif D N₂ N₁ hN₂ h21 t ht).trans_lt hD0
  have hpt : ∀ t ∈ Icc t₀ τ, Tendsto
      (fun N ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ)
      atTop (𝓝 (infLadderX Att M ψ ψMax π η a ε h c θ n t τ)) := fun t ht ↦ by
    rw [infLadderX_apply]; exact (huc.cauchySeq ht).tendsto_limUnder
  exact ⟨huc.tendstoUniformlyOn_of_tendsto hpt, hpt⟩

/-- Continuity of `infLadderX` on `[t₀, τ]`. -/
theorem continuousOn_infLadderX (n : ℕ) :
    ContinuousOn (fun t ↦ infLadderX Att M ψ ψMax π η a ε h c θ n t τ) (Icc t₀ τ) :=
  (tendsto_finiteLadderX_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
    hAtt_nn hM_bd hS_nn hS_le n).1.continuousOn (Filter.Eventually.of_forall fun N ↦
    continuousOn_finiteLadderX (ψ := truncPsi ψ ψMax N) (nBar := N) (π := π) (η := η) (a := a)
      (ε := ε) (h := h) (c := c) (θ := θ) ht₀τ hAtt hM n).frequently

/-- Continuity of `infLadderG` on `[t₀, τ]`. -/
theorem continuousOn_infLadderG (n : ℕ) :
    ContinuousOn (fun t ↦ infLadderG Att M ψ ψMax π η a ε h c θ n t τ) (Icc t₀ τ) :=
  ((continuousOn_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
    hAtt_nn hM_bd hS_nn hS_le n).sub (continuousOn_nonAttackerValue ht₀τ hAtt)).congr
    fun _ _ ↦ infLadderG_apply ..

/-- Uniform bound on `infLadderX` on `[t₀, τ]`. -/
theorem infLadderX_bounded (n : ℕ) {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    |infLadderX Att M ψ ψMax π η a ε h c θ n t τ| ≤
      |(1 - π) * h| + |h| + |ε * a * (π * h)| * Mmax * (τ - t₀) :=
  le_of_tendsto ((tendsto_finiteLadderX_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc
    hMmax hSmax hAtt_nn hM_bd hS_nn hS_le n).2 t ht).norm
    (Filter.Eventually.of_forall fun N ↦ finiteLadderX_abs_le ht₀τ hAtt hM
      (truncPsi_nonneg hψ hMax N) hη ha hc hMmax hAtt_nn hM_bd hS_nn n ht)

/-- Integral equation Eq. (9.2) satisfied by `infLadderX` for every `n : ℕ`. -/
theorem infLadderX_eq_integral (n : ℕ) {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    infLadderX Att M ψ ψMax π η a ε h c θ n t τ = (1 - π) * h *
        Real.exp (-((ψ n + η) * (τ - t) + phiInterval Att a t τ +
          ladderJumpInt Att M c θ t τ)) + ∫ s in t..τ,
        Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s +
          ladderJumpInt Att M c θ t s)) * ((ψ n + a * Att s) * h + ε * a * socialValue π h M s +
            c * ladderSearchingMass Att M θ s *
              infLadderX Att M ψ ψMax π η a ε h c θ (n + 1) s τ) := by
  have hAtt_t := hAtt.mono (Icc_subset_Icc_left ht.1)
  have hM_t := hM.mono (Icc_subset_Icc_left ht.1)
  let E : ℝ → ℝ := fun s ↦
    (ψ n + η) * (s - t) + phiInterval Att a t s + ladderJumpInt Att M c θ t s
  let base : ℝ → ℝ := fun s ↦ (ψ n + a * Att s) * h + ε * a * socialValue π h M s
  let Xinf : ℝ → ℝ := fun s ↦ infLadderX Att M ψ ψMax π η a ε h c θ (n + 1) s τ
  have hE_cont : ContinuousOn E (Icc t τ) := ((continuousOn_const.mul
    (continuousOn_id.sub continuousOn_const)).add (continuousOn_phiInterval_right ht.2 hAtt_t)).add
      (continuousOn_ladderJumpInt_right ht.2 hAtt_t hM_t)
  have hXinf_cont : ContinuousOn Xinf (Icc t τ) :=
    (continuousOn_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
      hAtt_nn hM_bd hS_nn hS_le (n + 1)).mono (Icc_subset_Icc_left ht.1)
  have hS_cont : ContinuousOn (fun s ↦ c * ladderSearchingMass Att M θ s) (Icc t τ) :=
    continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt_t hM_t)
  have hunif_n1 := (tendsto_finiteLadderX_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha
    hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le (n + 1)).1
  have hint_lim : Tendsto
      (fun N ↦ ∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) *
        finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ (n + 1) s τ)
      atTop (𝓝 (∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * Xinf s)) := by
    rw [Metric.tendsto_nhds]; intro eps heps; let M0 : ℝ := c * Smax * (τ - t) + 1
    have hM0_pos : 0 < M0 := by
      have := mul_nonneg (mul_nonneg hc hSmax) (sub_nonneg.mpr ht.2); linarith
    rw [Metric.tendstoUniformlyOn_iff] at hunif_n1
    filter_upwards [hunif_n1 (eps / M0) (div_pos heps hM0_pos)] with N hN
    let XN : ℝ → ℝ := fun s ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ (n + 1) s τ
    have hXN_cont : ContinuousOn XN (Icc t τ) :=
      (continuousOn_finiteLadderX ht₀τ hAtt hM (n + 1)).mono (Icc_subset_Icc_left ht.1)
    have hsub_int : (∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * XN s) -
          ∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * Xinf s =
        ∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * (XN s - Xinf s) := by
      have h1 := intervalIntegral_exp_mul_sub (E := E)
        (f₁ := fun s ↦ (c * ladderSearchingMass Att M θ s) * XN s)
        (f₂ := fun s ↦ (c * ladderSearchingMass Att M θ s) * Xinf s)
        ht.2 hE_cont (hS_cont.mul hXN_cont) (hS_cont.mul hXinf_cont)
      simp only [mul_assoc] at h1 ⊢
      exact h1.trans (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    rw [Real.dist_eq]; change |(∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) *
      XN s) - ∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * Xinf s| < eps
    rw [hsub_int]
    have hbd := integral_exp_neg_jump_mul_pow_le ht hAtt hM (hXN_cont.sub hXinf_cont)
      (hψ n) hη ha hc hSmax hAtt_nn hS_nn hS_le (K := eps / M0) (d := 0) fun s hs ↦ by
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have hdiff_s := hN s ⟨ht.1.trans hs.1, hs.2⟩; rw [Real.dist_eq, abs_sub_comm] at hdiff_s
        exact hdiff_s.le
    change |∫ s in t..τ, Real.exp (-E s) * (c * ladderSearchingMass Att M θ s) * (XN s - Xinf s)| ≤
      (c * Smax) * (eps / M0) * (τ - t) ^ 1 / (Nat.factorial 1 : ℝ) at hbd
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hbd
    have hfrac : c * Smax * (τ - t) / M0 < 1 :=
      (div_lt_one hM0_pos).mpr (by dsimp only [M0]; linarith)
    nlinarith [show (c * Smax) * (eps / M0) * (τ - t) = (c * Smax * (τ - t)) / M0 * eps by ring]
  have hrhs_lim : Tendsto
      (fun N ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ) atTop
      (𝓝 ((1 - π) * h * Real.exp (-E τ) +
        ∫ s in t..τ, Real.exp (-E s) * (base s + c * ladderSearchingMass Att M θ s * Xinf s))) := by
    have h1 := hint_lim.const_add
      ((1 - π) * h * Real.exp (-E τ) + ∫ s in t..τ, Real.exp (-E s) * base s)
    have hadd_lim := intervalIntegral_exp_mul_add ht.2 hE_cont
      (continuousOn_ladderBase (r_n := ψ n) (π := π) (a := a) (ε := ε) (h := h) hAtt_t hM_t)
      (hS_cont.mul hXinf_cont)
    simp only [Pi.mul_apply, mul_assoc] at hadd_lim; dsimp only [base] at h1 ⊢
    simp only [mul_assoc] at h1 ⊢; rw [add_assoc, hadd_lim] at h1; refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with N hnN
    rw [finiteLadderX_step Att M (truncPsi ψ ψMax N) hnN, truncPsi_of_lt hnN]
    have hXN_cont : ContinuousOn
        (fun s ↦ finiteLadderX Att M (truncPsi ψ ψMax N) N π η a ε h c θ (n + 1) s τ) (Icc t τ) :=
      (continuousOn_finiteLadderX ht₀τ hAtt hM (n + 1)).mono (Icc_subset_Icc_left ht.1)
    have hadd_N := intervalIntegral_exp_mul_add ht.2 hE_cont
      (continuousOn_ladderBase (r_n := ψ n) (π := π) (a := a) (ε := ε) (h := h) hAtt_t hM_t)
      (hS_cont.mul hXN_cont)
    simp only [Pi.mul_apply, mul_assoc] at hadd_N; rw [add_assoc, hadd_N]; simp only [mul_assoc]
    rfl
  exact tendsto_nhds_unique ((tendsto_finiteLadderX_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ
    hMax hη ha hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le n).2 t ht) hrhs_lim

/-- `infLadderX` solves Eq. (9.2) within `[t₀, τ]` for every `n : ℕ`. -/
theorem hasDerivWithinAt_infLadderX (n : ℕ) {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    HasDerivWithinAt (fun r ↦ infLadderX Att M ψ ψMax π η a ε h c θ n r τ)
      ((ψ n + a * Att t + η) * infLadderX Att M ψ ψMax π η a ε h c θ n t τ -
        (ψ n + a * Att t) * h - ε * a * socialValue π h M t -
        c * ladderSearchingMass Att M θ t *
          (infLadderX Att M ψ ψMax π η a ε h c θ (n + 1) t τ -
            infLadderX Att M ψ ψMax π η a ε h c θ n t τ)) (Icc t₀ τ) t := by
  let lam : ℝ → ℝ := fun u ↦ (ψ n + η) + a * Att u + c * ladderSearchingMass Att M θ u
  let src : ℝ → ℝ := fun s ↦ (ψ n + a * Att s) * h + ε * a * socialValue π h M s +
    c * ladderSearchingMass Att M θ s * infLadderX Att M ψ ψMax π η a ε h c θ (n + 1) s τ
  have hlam_cont : ContinuousOn lam (Icc t₀ τ) := continuousOn_ladderLam hAtt hM
  have hsrc_cont : ContinuousOn src (Icc t₀ τ) := (continuousOn_ladderBase hAtt hM).add
    ((continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)).mul
      (continuousOn_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
        hAtt_nn hM_bd hS_nn hS_le (n + 1)))
  have heq : EqOn (fun r ↦ infLadderX Att M ψ ψMax π η a ε h c θ n r τ)
      (fun r ↦ backwardLinear lam src ((1 - π) * h) r τ) (Icc t₀ τ) := fun r hr ↦ by
    dsimp only [lam, src]; rw [backwardLinear_ladder_eq ht₀τ hAtt hM hr,
      infLadderX_eq_integral ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
        hAtt_nn hM_bd hS_nn hS_le n hr]
  refine ((hasDerivWithinAt_backwardLinear (vτ := (1 - π) * h) ht₀τ hlam_cont hsrc_cont
    ht).congr_of_eventuallyEq_of_mem
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq) ht).congr_deriv ?_
  have hval := heq ht; dsimp only at hval; rw [hval]; simp only [lam, src]; ring

end InfLimit

private lemma eq_zero_of_inf_ode_diff {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {D : ℕ → ℝ → ℝ}
    {η a c θ Smax B t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ : ∀ m, 0 ≤ ψ m) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c) (hSmax : 0 ≤ Smax)
    (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (hD_bd : ∀ n, ∀ t ∈ Icc t₀ τ, |D n t| ≤ B) (hD_cont : ∀ n, ContinuousOn (D n) (Icc t₀ τ))
    (hD_term : ∀ n, D n τ = 0) (hD_ode : ∀ n, ∀ t ∈ Ioo t₀ τ, HasDerivAt (D n)
        (((ψ n + η) + a * Att t + c * ladderSearchingMass Att M θ t) * D n t -
          c * ladderSearchingMass Att M θ t * D (n + 1) t) t) :
    ∀ n, EqOn (D n) (fun _ ↦ 0) (Icc t₀ τ) := by
  have hk_ind : ∀ k n : ℕ, ∀ t ∈ Icc t₀ τ,
      |D n t| ≤ B * (c * Smax * (τ - t)) ^ k / (k.factorial : ℝ) := by
    intro k; induction k with
    | zero =>
      intro n t ht; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      exact hD_bd n t ht
    | succ k ih =>
      intro n t ht
      let src : ℝ → ℝ := fun s ↦ c * ladderSearchingMass Att M θ s * D (n + 1) s
      have hsrc_cont : ContinuousOn src (Icc t₀ τ) :=
        (continuousOn_const.mul (continuousOn_ladderSearchingMass hAtt hM)).mul (hD_cont (n + 1))
      have heq := eq_backwardLinear_of_ode (vτ := 0) ht₀τ (continuousOn_ladderLam hAtt hM) hsrc_cont
        (hD_cont n) (hD_term n) (hD_ode n) ht
      dsimp only at heq; rw [heq, backwardLinear_ladder_eq ht₀τ hAtt hM ht, zero_mul, zero_add]
      have hcongr : (∫ s in t..τ, Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s +
            ladderJumpInt Att M c θ t s)) * src s) = ∫ s in t..τ, Real.exp (-((ψ n + η) * (s - t) +
            phiInterval Att a t s + ladderJumpInt Att M c θ t s)) *
            (c * ladderSearchingMass Att M θ s) * D (n + 1) s :=
        intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [src]; ring
      rw [hcongr]
      refine (integral_exp_neg_jump_mul_pow_le ht hAtt hM
        ((hD_cont (n + 1)).mono (Icc_subset_Icc_left ht.1))
        (hψ n) hη ha hc hSmax hAtt_nn hS_nn hS_le (K := B * (c * Smax) ^ k) (d := k)
        fun s hs ↦ (ih (n + 1) s ⟨ht.1.trans hs.1, hs.2⟩).trans_eq
          (by rw [mul_pow]; ring)).trans_eq ?_
      rw [mul_pow (c * Smax) (τ - t) (k + 1)]; ring
  intro n t ht
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa [mul_div_assoc] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop (c * Smax * (τ - t))).const_mul B)
    fun k ↦ hk_ind k n t ht)

/-- Uniqueness of bounded continuous solutions to the infinite-ladder ODE system Eq. (9.2)
on `[t₀, τ]`. -/
theorem eq_infLadderX_of_ode {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {X : ℕ → ℝ → ℝ} (ψMax π η a ε h c θ : ℝ)
    {Mmax Smax t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ : ∀ m, 0 ≤ ψ m) (hMax : 0 ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hMmax : 0 ≤ Mmax) (hSmax : 0 ≤ Smax) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (hX_bdd : ∃ B, ∀ n, ∀ t ∈ Icc t₀ τ, |X n t| ≤ B)
    (hX_cont : ∀ n, ContinuousOn (X n) (Icc t₀ τ)) (hX_term : ∀ n, X n τ = (1 - π) * h)
    (hX_ode : ∀ n, ∀ t ∈ Ioo t₀ τ, HasDerivAt (X n)
        ((ψ n + a * Att t + η) * X n t - (ψ n + a * Att t) * h - ε * a * socialValue π h M t -
          c * ladderSearchingMass Att M θ t * (X (n + 1) t - X n t)) t) :
    ∀ n, EqOn (X n) (fun t ↦ infLadderX Att M ψ ψMax π η a ε h c θ n t τ) (Icc t₀ τ) := by
  obtain ⟨B0, hB0⟩ := hX_bdd
  have hD := eq_zero_of_inf_ode_diff ht₀τ hAtt hM hψ hη ha hc hSmax hAtt_nn hS_nn hS_le
    (D := fun n t ↦ X n t - infLadderX Att M ψ ψMax π η a ε h c θ n t τ)
    (B := max B0 0 + (|(1 - π) * h| + |h| + |ε * a * (π * h)| * Mmax * (τ - t₀)))
    (fun n t ht ↦ (abs_sub _ _).trans (add_le_add ((hB0 n t ht).trans (le_max_left B0 0))
      (infLadderX_bounded ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
        hAtt_nn hM_bd hS_nn hS_le n ht)))
    (fun n ↦ (hX_cont n).sub (continuousOn_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη
      ha hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le n))
    (fun n ↦ by simp [hX_term n, infLadderX_self]) fun n t ht ↦
      ((hX_ode n t ht).sub (hasDerivAt_Ioo_of_Icc' ht
        (hasDerivWithinAt_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
          hAtt_nn hM_bd hS_nn hS_le n (Ioo_subset_Icc_self ht)))).congr_deriv (by ring)
  exact fun n t ht ↦ sub_eq_zero.mp (hD n ht)

/-- **Lemma `lem:A` (infinite ladder)**: `W_n ≡ W_0` is the unique bounded continuous solution
of Eq. (9.1) on `[t₀, τ]` with `W_n(\tau) = (1 - \pi) h`. -/
theorem lem_A_inf {Att M : ℝ → ℝ} {W : ℕ → ℝ → ℝ} {π a h c θ Smax t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hSmax : 0 ≤ Smax) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (hW_bdd : ∃ B, ∀ n, ∀ t ∈ Icc t₀ τ, |W n t| ≤ B)
    (hW_cont : ∀ n, ContinuousOn (W n) (Icc t₀ τ)) (hW_term : ∀ n, W n τ = (1 - π) * h)
    (hW_ode : ∀ n, ∀ t ∈ Ioo t₀ τ, HasDerivAt (W n)
        (-(a * Att t) * (h - W n t) -
          c * ladderSearchingMass Att M θ t * (W (n + 1) t - W n t)) t) :
    ∀ n, EqOn (W n) (fun t ↦ nonAttackerValue Att π a h t τ) (Icc t₀ τ) := by
  obtain ⟨B0, hB0⟩ := hW_bdd
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_nonAttackerValue (π := π) (a := a) (h := h) ht₀τ hAtt).norm).bddAbove
  have hD := eq_zero_of_inf_ode_diff ht₀τ hAtt hM (fun _ ↦ le_rfl) le_rfl ha hc hSmax
    hAtt_nn hS_nn hS_le (D := fun n t ↦ W n t - nonAttackerValue Att π a h t τ)
    (B := max B0 0 + max M0 0)
    (fun n t ht ↦ (abs_sub _ _).trans (add_le_add ((hB0 n t ht).trans (le_max_left B0 0))
      ((hM0 ⟨t, ht, rfl⟩).trans (le_max_left M0 0))))
    (fun n ↦ (hW_cont n).sub (continuousOn_nonAttackerValue ht₀τ hAtt))
    (fun n ↦ by simp [hW_term n, nonAttackerValue_self]) fun n t ht ↦
      ((hW_ode n t ht).sub (hasDerivAt_Ioo_of_Icc' ht
        (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) ht₀τ hAtt
          (Ioo_subset_Icc_self ht)))).congr_deriv (by ring)
  exact fun n t ht ↦ sub_eq_zero.mp (hD n ht)

/-- Triangular gain representation (`lem:rep-lad`, Eq. (9.3)) for the infinite ladder. -/
theorem lem_rep_lad_inf {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} (ψMax π η a ε h c θ : ℝ)
    {Mmax Smax t₀ τ : ℝ} (ht₀τ : t₀ ≤ τ)
    (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ : ∀ m, 0 ≤ ψ m) (hMax : 0 ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hMmax : 0 ≤ Mmax) (hSmax : 0 ≤ Smax) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u)
    (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc t₀ τ) :
    infLadderG Att M ψ ψMax π η a ε h c θ n t τ = ∫ s in t..τ,
        Real.exp (-((ψ n + η) * (s - t) + phiInterval Att a t s +
          ladderJumpInt Att M c θ t s)) * (ladderBeta Att M π (ψ n) η a ε h s τ +
            c * ladderSearchingMass Att M θ s *
              infLadderG Att M ψ ψMax π η a ε h c θ (n + 1) s τ) :=
  gain_step_eq_integral ht.2 (hAtt.mono (Icc_subset_Icc_left ht.1))
    (hM.mono (Icc_subset_Icc_left ht.1))
    ((continuousOn_infLadderG ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
      hAtt_nn hM_bd hS_nn hS_le n).mono (Icc_subset_Icc_left ht.1))
    ((continuousOn_infLadderG ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
      hAtt_nn hM_bd hS_nn hS_le (n + 1)).mono (Icc_subset_Icc_left ht.1))
    (infLadderG_self ..) fun r hr ↦ by
      have hr0 : r ∈ Icc t₀ τ := ⟨ht.1.trans hr.1.le, hr.2.le⟩
      refine ((hasDerivAt_Ioo_of_Icc' ⟨ht.1.trans_lt hr.1, hr.2⟩
        (hasDerivWithinAt_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc hMmax hSmax
          hAtt_nn hM_bd hS_nn hS_le n hr0)).sub
        (hasDerivAt_Ioo_of_Icc' ⟨ht.1.trans_lt hr.1, hr.2⟩
          (hasDerivWithinAt_nonAttackerValue (π := π) (a := a) (h := h) ht₀τ hAtt
            hr0))).congr_deriv ?_
      simp only [infLadderG_apply, ladderBeta_apply, nonAttackerValue_apply]; ring

end InfiniteLadderConvergence

/-! ### 3. Infinite Ladder Thresholds and `\pi`-Affinity -/

section InfiniteLadderThresholds

/-- **Proposition `prop:guarantee` (infinite ladder)**: if `\pi \le \pi^{**}(\psi_{\max})`, then
`G_n(t, \tau) \le 0` for every rung `n` and every `t \in [t_0, \tau]`, strictly for `t < \tau`
when `\pi < \pi^{**}(\psi_{\max})`. -/
theorem prop_guarantee_inf {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {ψMax π η a ε h c θ Mbar Mmax Smax t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hψ_le : ∀ m, ψ m ≤ ψMax) (hMax : 0 ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hh : 0 < h) (hπ : 0 ≤ π) (hMmax : 0 ≤ Mmax) (hSmax : 0 ≤ Smax)
    (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u) (hM_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ M u)
    (hM_le : ∀ u ∈ Icc t₀ τ, M u ≤ Mbar) (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (hden : 0 < ψMax + η + ε * a * Mbar) (hπ_le : π ≤ piStarStar ψMax η a ε Mbar) :
    (∀ n, ∀ t ∈ Icc t₀ τ, infLadderG Att M ψ ψMax π η a ε h c θ n t τ ≤ 0) ∧
      (π < piStarStar ψMax η a ε Mbar →
        ∀ n, ∀ t ∈ Ico t₀ τ, infLadderG Att M ψ ψMax π η a ε h c θ n t τ < 0) := by
  have hnonpos : ∀ n, ∀ t ∈ Icc t₀ τ, infLadderG Att M ψ ψMax π η a ε h c θ n t τ ≤ 0 := by
    intro n t ht; rw [infLadderG_apply]
    refine le_of_tendsto (((tendsto_finiteLadderX_infLadderX ψMax π η a ε h c θ ht₀τ hAtt hM
      hψ_nn hMax hη ha hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le n).2 t ht).sub_const
      (nonAttackerValue Att π a h t τ)) (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [← finiteLadderG_apply]
    exact (prop_guarantee_finite ht₀τ hAtt hM (truncPsi_nonneg hψ_nn hMax N)
      (truncPsi_le hψ_le N) hη ha hε hc hh hπ hAtt_nn hM_nn hM_le hS_nn hden hπ_le).1 n t ht
  refine ⟨hnonpos, fun hlt n t ht ↦ ?_⟩
  rw [lem_rep_lad_inf ψMax π η a ε h c θ ht₀τ hAtt hM hψ_nn hMax hη ha hc hMmax hSmax hAtt_nn
    hM_bd hS_nn hS_le n ⟨ht.1, ht.2.le⟩]
  exact integral_ladder_step_neg ht.2 (hAtt.mono (Icc_subset_Icc_left ht.1))
    (hM.mono (Icc_subset_Icc_left ht.1))
    ((continuousOn_infLadderG ψMax π η a ε h c θ ht₀τ hAtt hM hψ_nn hMax hη ha hc hMmax hSmax
      hAtt_nn hM_bd hS_nn hS_le (n + 1)).mono (Icc_subset_Icc_left ht.1))
    (fun s hs ↦ lt_of_le_of_lt (ladderBeta_le_bracket hs.2 (by linarith [hψ_nn n]) hπ hh.le ha
      (fun u hu ↦ hAtt_nn u ⟨ht.1.trans (hs.1.trans hu.1), hu.2⟩))
      (bracket_neg_of_lt_piStarStar (hψ_le n) ha hε hh hπ
        (hM_le s ⟨ht.1.trans hs.1, hs.2⟩) hden hlt))
    (fun s hs ↦ mul_nonneg hc (hS_nn s ⟨ht.1.trans hs.1, hs.2⟩))
    (fun s hs ↦ hnonpos (n + 1) s ⟨ht.1.trans hs.1, hs.2⟩)

/-- At `\theta = 0` and `\Att \equiv 0`, the infinite ladder gain from any rung `n_0` reduces
identically to the single-rung gain `attackGain` at `\psi_{n_0}`. -/
theorem infLadderG_zero_att_eq_attackGain (M : ℝ → ℝ) (ψ : ℕ → ℝ) (ψMax π η a ε h c : ℝ)
    (n₀ : ℕ) (t τ : ℝ) :
    infLadderG (fun _ ↦ 0) M ψ ψMax π η a ε h c 0 n₀ t τ =
      attackGain (fun _ ↦ 0) M π (ψ n₀) η a ε h t τ := by
  rw [infLadderG_apply, infLadderX_apply, attackGain_apply]
  have hev : ∀ᶠ N in atTop,
      finiteLadderX (fun _ ↦ 0) M (truncPsi ψ ψMax N) N π η a ε h c 0 n₀ t τ =
        attackerValue (fun _ ↦ 0) M π (ψ n₀) η a ε h t τ := by
    filter_upwards [Filter.eventually_gt_atTop n₀] with N hnN
    have hG := finiteLadderG_zero_att_eq_attackGain M (truncPsi ψ ψMax N) hnN.le π η a ε h c t τ
    rw [finiteLadderG_apply, attackGain_apply, truncPsi_of_lt hnN] at hG; linarith
  rw [(tendsto_congr' hev).mpr tendsto_const_nhds |>.limUnder_eq]

/-- **Proposition `prop:onset` (infinite ladder)**: at `\theta = 0` and `M = M^{\mathrm{ref}}`,
the no-attack profile `\sigma \equiv \top` is consistent with the infinite ladder from any rung
`n_0` (for any realized removal rate `\eta_r`) if and only if `\pi \le \pi^{**}(\psi_{n_0})`. -/
theorem prop_onset_inf {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.1 < p.2) {ψ : ℕ → ℝ} (ψMax : ℝ) (n₀ : ℕ)
    {π η a ε h c ηr : ℝ} (hMbar : 0 < sSup (Set.range (refBoardMass μ)))
    (hψ₀ : 0 ≤ ψ n₀) (hη : 0 ≤ η) (ha : 0 ≤ a) (hε : 0 ≤ ε) (hh : 0 < h) (hπ : 0 ≤ π)
    (hden : 0 < ψ n₀ + η + ε * a * sSup (Set.range (refBoardMass μ))) :
    IsRuleConsistent (fun Att M s τ ↦ ∃ r ∈ Ico s τ,
        0 < infLadderG Att M ψ ψMax π η a ε h c 0 n₀ r τ)
        μ ηr (fun _ ↦ ⊤) ↔ π ≤ piStarStar (ψ n₀) η a ε (sSup (Set.range (refBoardMass μ))) := by
  rw [isRuleConsistent_neverAttack_iff]; simp only [infLadderG_zero_att_eq_attackGain]
  exact prop_onset_gain_iff hμ hMbar hψ₀ hη ha hε hh hπ hden

/-- **Theorem `thm:pi0lad` (infinite ladder)**: at `\pi = 0` with `\eta > 0` and `h > 0`,
`G_n(t, \tau) < 0` for every rung `n` and every `t \in [t_0, \tau)`. -/
theorem thm_pi0lad_inf {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {ψMax η a ε h c θ Mmax Smax t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ_nn : ∀ m, 0 ≤ ψ m) (hMax : 0 ≤ ψMax) (hη : 0 < η) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hh : 0 < h) (hMmax : 0 ≤ Mmax) (hSmax : 0 ≤ Smax)
    (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u) (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico t₀ τ) :
    infLadderG Att M ψ ψMax 0 η a ε h c θ n t τ < 0 := by
  have hnonpos : ∀ m, ∀ r ∈ Icc t₀ τ, infLadderG Att M ψ ψMax 0 η a ε h c θ m r τ ≤ 0 := by
    intro m r hr; rw [infLadderG_apply]
    refine le_of_tendsto (((tendsto_finiteLadderX_infLadderX ψMax 0 η a ε h c θ ht₀τ hAtt hM
      hψ_nn hMax hη.le ha hc hMmax hSmax hAtt_nn hM_bd hS_nn hS_le m).2 r hr).sub_const
      (nonAttackerValue Att 0 a h r τ)) (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [← finiteLadderG_apply]
    rcases eq_or_lt_of_le hr.2 with rfl | hlt_r
    · simp
    · exact (thm_pi0lad_finite ht₀τ hAtt hM hη hc hh hS_nn m ⟨hr.1, hlt_r⟩).le
  rw [lem_rep_lad_inf ψMax 0 η a ε h c θ ht₀τ hAtt hM hψ_nn hMax hη.le ha hc hMmax hSmax hAtt_nn
    hM_bd hS_nn hS_le n ⟨ht.1, ht.2.le⟩]
  exact integral_ladder_step_neg ht.2 (hAtt.mono (Icc_subset_Icc_left ht.1))
    (hM.mono (Icc_subset_Icc_left ht.1))
    ((continuousOn_infLadderG ψMax 0 η a ε h c θ ht₀τ hAtt hM hψ_nn hMax hη.le ha hc hMmax hSmax
      hAtt_nn hM_bd hS_nn hS_le (n + 1)).mono (Icc_subset_Icc_left ht.1))
    (fun s _ ↦ by rw [ladderBeta_zero_pi]; nlinarith)
    (fun s hs ↦ mul_nonneg hc (hS_nn s ⟨ht.1.trans hs.1, hs.2⟩))
    (fun s hs ↦ hnonpos (n + 1) s ⟨ht.1.trans hs.1, hs.2⟩)

/-- **Exact `\pi`-affinity of the infinite ladder gain (Eq. (11.1))**:
`G_n(\pi) = G_n(0) + \pi (G_n(1) - G_n(0))`. -/
theorem infLadderG_affine_pi {Att M : ℝ → ℝ} {ψ : ℕ → ℝ} {ψMax π η a ε h c θ Mmax Smax t₀ τ : ℝ}
    (ht₀τ : t₀ ≤ τ) (hAtt : ContinuousOn Att (Icc t₀ τ)) (hM : ContinuousOn M (Icc t₀ τ))
    (hψ : ∀ m, 0 ≤ ψ m) (hMax : 0 ≤ ψMax) (hη : 0 ≤ η) (ha : 0 ≤ a) (hc : 0 ≤ c) (hMmax : 0 ≤ Mmax)
    (hSmax : 0 ≤ Smax) (hAtt_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ Att u) (hM_bd : ∀ u ∈ Icc t₀ τ, |M u| ≤ Mmax)
    (hS_nn : ∀ u ∈ Icc t₀ τ, 0 ≤ ladderSearchingMass Att M θ u)
    (hS_le : ∀ u ∈ Icc t₀ τ, ladderSearchingMass Att M θ u ≤ Smax)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc t₀ τ) :
    infLadderG Att M ψ ψMax π η a ε h c θ n t τ =
      infLadderG Att M ψ ψMax 0 η a ε h c θ n t τ +
        π * (infLadderG Att M ψ ψMax 1 η a ε h c θ n t τ -
          infLadderG Att M ψ ψMax 0 η a ε h c θ n t τ) := by
  have hlim : ∀ p : ℝ,
      Tendsto (fun N ↦ finiteLadderG Att M (truncPsi ψ ψMax N) N p η a ε h c θ n t τ)
        atTop (𝓝 (infLadderG Att M ψ ψMax p η a ε h c θ n t τ)) := fun p ↦ by
    rw [infLadderG_apply]; simp_rw [finiteLadderG_apply]
    exact ((tendsto_finiteLadderX_infLadderX ψMax p η a ε h c θ ht₀τ hAtt hM hψ hMax hη ha hc
      hMmax hSmax hAtt_nn hM_bd hS_nn hS_le n).2 t ht).sub_const _
  have hrhs := (hlim 0).add (((hlim 1).sub (hlim 0)).const_mul π)
  have heq : (fun N ↦ finiteLadderG Att M (truncPsi ψ ψMax N) N 0 η a ε h c θ n t τ +
      π * (finiteLadderG Att M (truncPsi ψ ψMax N) N 1 η a ε h c θ n t τ -
        finiteLadderG Att M (truncPsi ψ ψMax N) N 0 η a ε h c θ n t τ)) =
      (fun N ↦ finiteLadderG Att M (truncPsi ψ ψMax N) N π η a ε h c θ n t τ) :=
    funext fun N ↦ (finiteLadderG_affine_pi ht₀τ hAtt hM n ht).symm
  rw [heq] at hrhs; exact tendsto_nhds_unique (hlim π) hrhs

end InfiniteLadderThresholds

end Papers.arxiv_2610_00902
