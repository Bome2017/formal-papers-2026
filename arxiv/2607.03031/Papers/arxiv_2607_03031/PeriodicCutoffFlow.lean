module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.CutoffStabilization

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2607_03031.EnergyEstimate
import Papers.arxiv_2607_03031.HeatMaxPrinciple
import Papers.arxiv_2607_03031.LinearHeat
import Papers.arxiv_2607_03031.RapidStabilization
import Papers.arxiv_2607_03031.WellPosednessL2
import Papers.arxiv_2607_03031.WellPosednessL2Existence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# T-Periodic Cut-Off Feedback Flow, Squeeze Cauchy Limit, and Proposition C.2

This module formalizes Appendix C (`\eqref{c-2}`, Proposition C.2
`\label{main-th-null-control-ne}`, and Step 3 Substep 1 global well-posedness via energy
estimates and the parabolic maximum principle) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_03031.dyadicTimeNode`, `Papers.arxiv_2607_03031.dyadicPieceIndex`,
  `Papers.arxiv_2607_03031.periodicFeedbackRate`,
  `Papers.arxiv_2607_03031.periodicCutoffFeedback`
* `Papers.arxiv_2607_03031.existsUnique_global_allenCahnMildSol_periodicCutoff`,
  `Papers.arxiv_2607_03031.periodicClosedLoopFlow`
* `Papers.arxiv_2607_03031.periodicControlRadiusConst`,
  `Papers.arxiv_2607_03031.periodicClosedLoopFlow_propC1_and_propC2`,
  `Papers.arxiv_2607_03031.exists_periodicCutoff_null_control_one_period`

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Appendix C (`\eqref{c-2}`, Proposition C.2 `\label{main-th-null-control-ne}`, Substep 1):
  `periodicCutoffFeedback`, `periodicClosedLoopFlow`, `periodicControlRadiusConst`,
  `periodicClosedLoopFlow_propC1_and_propC2`,
  `exists_periodicCutoff_null_control_one_period`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

public section

noncomputable section

namespace Papers.arxiv_2607_03031

/-! ### Section 3: $T$-Periodic Piecewise Cut-Off Feedback (`\eqref{c-2}`) -/

/-- Dyadic partition nodes `T_n = T (1 - (1 / 2)^n)` on `[0, T)`. -/
def dyadicTimeNode (T : ℝ) (n : ℕ) : ℝ := T * (1 - (1 / 2 : ℝ) ^ n)

/-- Definitional unfolding of `dyadicTimeNode`. -/
theorem dyadicTimeNode_def (T : ℝ) (n : ℕ) :
    dyadicTimeNode T n = T * (1 - (1 / 2 : ℝ) ^ n) := by rfl

@[simp]
theorem dyadicTimeNode_zero (T : ℝ) : dyadicTimeNode T 0 = 0 := by simp [dyadicTimeNode_def]

/-- Step width `T_{n+1} - T_n = T / 2^{n+1}`. -/
theorem dyadicTimeNode_succ_sub (T : ℝ) (n : ℕ) :
    dyadicTimeNode T (n + 1) - dyadicTimeNode T n = T / (2 : ℝ) ^ (n + 1) := by
  rw [dyadicTimeNode_def, dyadicTimeNode_def, pow_succ]; simp only [one_div, inv_pow]; ring

/-- Strict monotonicity `m < n → T_m < T_n` when `0 < T`. -/
theorem dyadicTimeNode_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (dyadicTimeNode T) := by
  intro m n hmn; rw [dyadicTimeNode_def, dyadicTimeNode_def]
  nlinarith [pow_lt_pow_right_of_lt_one₀ (by positivity : (0 : ℝ) < 1 / 2) (by norm_num) hmn]

/-- Monotonicity `m ≤ n → T_m ≤ T_n` when `0 ≤ T`. -/
theorem dyadicTimeNode_mono {T : ℝ} (hT : 0 ≤ T) : Monotone (dyadicTimeNode T) :=
  (eq_or_lt_of_le hT).elim (fun h _ _ _ ↦ by simp [← h, dyadicTimeNode_def])
    fun h ↦ (dyadicTimeNode_strictMono h).monotone

/-- Every dyadic node satisfies `0 ≤ T_n < T` when `0 < T`. -/
theorem dyadicTimeNode_mem_Ico {T : ℝ} (hT : 0 < T) (n : ℕ) : dyadicTimeNode T n ∈ Ico 0 T := by
  refine ⟨by rw [← dyadicTimeNode_zero T]; exact dyadicTimeNode_mono hT.le (Nat.zero_le n), ?_⟩
  rw [dyadicTimeNode_def]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]

private lemma exists_dyadicTimeNode_ge {T τ : ℝ} (hT : 0 < T) (hτ : τ < T) :
    ∃ n : ℕ, τ ≤ dyadicTimeNode T (n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (T - τ) / T by positivity)
  have hpow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := Nat.rec (by norm_num)
    (fun k ih ↦ by rw [Nat.cast_succ, pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) m
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [one_div, inv_pow, one_div]; exact inv_anti₀ (by positivity) (hpow n)
  exact ⟨n, by rw [dyadicTimeNode_def]; linarith [(lt_div_iff₀ hT).mp (hhalf.trans_lt hn)]⟩

/-- Unique dyadic piece index `n` with `T_n < τ ≤ T_{n+1}` for `τ ∈ (0, T)` (and `0` at `0`). -/
def dyadicPieceIndex (T τ : ℝ) : ℕ := by
  classical exact if h : ∃ n : ℕ, τ ≤ dyadicTimeNode T (n + 1) then Nat.find h else 0

/-- Definitional unfolding of `dyadicPieceIndex`. -/
theorem dyadicPieceIndex_def (T τ : ℝ) :
    dyadicPieceIndex T τ = by
      classical exact if h : ∃ n : ℕ, τ ≤ dyadicTimeNode T (n + 1) then Nat.find h else 0 := by
  rfl

private lemma dyadicPieceIndex_bounds {T τ : ℝ} (hT : 0 < T) (hτ0 : 0 ≤ τ) (hτT : τ < T) :
    let n := dyadicPieceIndex T τ
    dyadicTimeNode T n ≤ τ ∧ τ ≤ dyadicTimeNode T (n + 1) ∧
      (0 < n → dyadicTimeNode T n < τ) := by
  classical
  have hex := exists_dyadicTimeNode_ge hT hτT
  have hidx : dyadicPieceIndex T τ = Nat.find hex := by rw [dyadicPieceIndex_def]; split_ifs; rfl
  have hgt (m : ℕ) (hm : dyadicPieceIndex T τ = m + 1) : dyadicTimeNode T (m + 1) < τ :=
    lt_of_not_ge (Nat.find_min hex (by rw [← hidx, hm]; exact Nat.lt_succ_self m))
  refine ⟨?_, by rw [hidx]; exact Nat.find_spec hex, fun hpos ↦ ?_⟩
  · cases hn : dyadicPieceIndex T τ with
    | zero => simpa only [dyadicTimeNode_zero] using hτ0 | succ m => exact (hgt m hn).le
  · cases hn : dyadicPieceIndex T τ with | zero => omega | succ m => exact hgt m hn

private lemma dyadicPieceIndex_eq_of_Ioc {T τ : ℝ} (hT : 0 < T) {n : ℕ}
    (hmem : τ ∈ Ioc (dyadicTimeNode T n) (dyadicTimeNode T (n + 1))) :
    dyadicPieceIndex T τ = n := by
  classical
  have hex : ∃ k : ℕ, τ ≤ dyadicTimeNode T (k + 1) := ⟨n, hmem.2⟩
  rw [dyadicPieceIndex_def]; split_ifs
  exact (Nat.find_eq_iff hex).mpr ⟨hmem.2, fun k hk _ ↦ by
    linarith [hmem.1, dyadicTimeNode_mono hT.le (Nat.succ_le_of_lt hk)]⟩

/-- Prescribed decay rates `ℓ_n = Q^3 2^{3 n} / T^3` with `Q = 30 D'` on `(T_n, T_{n+1}]`. -/
def periodicFeedbackRate (D' T : ℝ) (n : ℕ) : ℝ :=
  if 0 < T then (30 * D') ^ 3 * (2 : ℝ) ^ (3 * n) / T ^ 3 else 0

/-- Definitional unfolding of `periodicFeedbackRate`. -/
theorem periodicFeedbackRate_def (D' T : ℝ) (n : ℕ) :
    periodicFeedbackRate D' T n =
      if 0 < T then (30 * D') ^ 3 * (2 : ℝ) ^ (3 * n) / T ^ 3 else 0 := by rfl

/-- Lower bound `2 π^2 < periodicFeedbackRate D' T n` for `D' ≥ 1` and `0 < T < 1`. -/
theorem two_pi_sq_lt_periodicFeedbackRate {D' T : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (n : ℕ) : 2 * Real.pi ^ 2 < periodicFeedbackRate D' T n := by
  rw [periodicFeedbackRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hT₀ h]
  have h32 : (32 : ℝ) ≤ (30 * D') ^ 3 * (2 : ℝ) ^ (3 * n) := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) (by linarith : (30 : ℝ) ≤ 30 * D') 3,
      one_le_pow₀ (n := 3 * n) (one_le_two : (1 : ℝ) ≤ 2)]
  exact (by nlinarith [Real.pi_lt_four, Real.pi_pos] : 2 * Real.pi ^ 2 < 32).trans_le
    (h32.trans (le_div_self (by positivity) (by positivity)
      (by nlinarith [pow_le_one₀ hT₀.le hT₁.le (n := 3)])))

/-- Exact evaluation `(periodicFeedbackRate D' T n)^{2/3} = (30 D')^2 4^n / T^2`. -/
theorem periodicFeedbackRate_rpow_two_thirds {D' T : ℝ} (hD' : 0 < D') (hT₀ : 0 < T) (n : ℕ) :
    periodicFeedbackRate D' T n ^ (2 / 3 : ℝ) = (30 * D') ^ 2 * (4 : ℝ) ^ n / T ^ 2 := by
  rw [periodicFeedbackRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hT₀ h,
    show (30 * D') ^ 3 * (2 : ℝ) ^ (3 * n) / T ^ 3 = (30 * D' * (2 : ℝ) ^ n / T) ^ (3 : ℝ) by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, mul_pow, mul_pow,
        ← pow_mul, mul_comm 3 n]; ring,
    ← Real.rpow_mul (by positivity),
    show (3 : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, mul_pow,
    ← pow_mul, show (2 : ℝ) ^ (n * 2) = 4 ^ n by rw [mul_comm, pow_mul]; norm_num]

/-- Explicit `T`-periodic piecewise cut-off feedback `U` (`\eqref{c-2}`). -/
def periodicCutoffFeedback (D' T t : ℝ) (ya : StateSpaceH) : ℝ :=
  if 0 < T ∧ 0 < D' then
    let lam := periodicFeedbackRate D' T (dyadicPieceIndex T (Int.fract (t / T) * T))
    cutoffOp (Real.exp (-D' * lam ^ (2 / 3 : ℝ))) (modalFeedbackLaw lam ya)
  else 0

/-- Definitional unfolding of `periodicCutoffFeedback`. -/
theorem periodicCutoffFeedback_def (D' T t : ℝ) (ya : StateSpaceH) :
    periodicCutoffFeedback D' T t ya =
      if 0 < T ∧ 0 < D' then
        let lam := periodicFeedbackRate D' T (dyadicPieceIndex T (Int.fract (t / T) * T))
        cutoffOp (Real.exp (-D' * lam ^ (2 / 3 : ℝ))) (modalFeedbackLaw lam ya)
      else 0 := by rfl

/-- `periodicCutoffFeedback D' T` is `T`-periodic in time for every `D', T : ℝ`. -/
theorem isTPeriodicFeedback_periodicCutoffFeedback (D' T : ℝ) :
    IsTPeriodicFeedback T (periodicCutoffFeedback D' T) := by
  rw [isTPeriodicFeedback_def]; intro t ya
  rw [periodicCutoffFeedback_def, periodicCutoffFeedback_def]; split_ifs with h
  · simp only [show (t + T) / T = t / T + 1 by field_simp [h.1.ne'], Int.fract_add_one]
  · rfl

@[simp]
theorem periodicCutoffFeedback_zero (D' T t : ℝ) : periodicCutoffFeedback D' T t 0 = 0 := by
  rw [periodicCutoffFeedback_def]; split_ifs <;> simp

/-- Uniform `L^∞` control bound `|U(t, ya)| ≤ 1` (`\eqref{F-boun}`) everywhere. -/
theorem abs_periodicCutoffFeedback_le_one {D' T : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (t : ℝ) (ya : StateSpaceH) : |periodicCutoffFeedback D' T t ya| ≤ 1 := by
  rw [periodicCutoffFeedback_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT₀, by linarith⟩ h]
  dsimp only; set n := dyadicPieceIndex T (Int.fract (t / T) * T)
  exact (abs_cutoffOp_le_two_mul (Real.exp_pos _) _).trans (by
    linarith [exp_neg_rpow_two_thirds_le_half hD'
      (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ n)])

/-- Piecewise modal cut-off evaluation on `(T_n, T_{n+1}]` for `0 < T` and `0 < D'`. -/
theorem periodicCutoffFeedback_eq_of_Ioc {D' T : ℝ} (hD' : 0 < D') (hT₀ : 0 < T) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioc (dyadicTimeNode T n) (dyadicTimeNode T (n + 1))) (ya : StateSpaceH) :
    periodicCutoffFeedback D' T t ya =
      cutoffOp (Real.exp (-D' * periodicFeedbackRate D' T n ^ (2 / 3 : ℝ)))
        (modalFeedbackLaw (periodicFeedbackRate D' T n) ya) := by
  rw [periodicCutoffFeedback_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT₀, hD'⟩ h]; dsimp only
  rw [Int.fract_eq_self.mpr ⟨div_nonneg ((dyadicTimeNode_mem_Ico hT₀ n).1.trans ht.1.le) hT₀.le,
    (div_lt_one hT₀).mpr (ht.2.trans_lt (dyadicTimeNode_mem_Ico hT₀ (n + 1)).2)⟩,
    div_mul_cancel₀ _ hT₀.ne', dyadicPieceIndex_eq_of_Ioc hT₀ ht]

private lemma periodicCutoffFeedback_add_int_mul (D' T : ℝ) (k : ℤ) (t : ℝ) (ya : StateSpaceH) :
    periodicCutoffFeedback D' T (t + (k : ℝ) * T) ya = periodicCutoffFeedback D' T t ya := by
  rw [periodicCutoffFeedback_def, periodicCutoffFeedback_def]; split_ifs with h
  · simp only [show (t + (k : ℝ) * T) / T = t / T + (k : ℝ) by field_simp [h.1.ne'],
      Int.fract_add_intCast]
  · rfl

private lemma Ioc_max_subset_Ioc {T s : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (max s (dyadicTimeNode T n)) (max s (dyadicTimeNode T (n + 1)))) :
    t ∈ Ioc (dyadicTimeNode T n) (dyadicTimeNode T (n + 1)) := by
  have hlt_s : s < dyadicTimeNode T (n + 1) :=
    (lt_max_iff.mp (((le_max_left s _).trans_lt ht.1).trans_le ht.2)).resolve_left (lt_irrefl s)
  exact ⟨(le_max_right s _).trans_lt ht.1, ht.2.trans_eq (max_eq_right hlt_s.le)⟩

/-! ### Section 4: Global Well-Posedness of the Closed-Loop Periodic Flow `Υ` (Substep 1) -/

private lemma eqOn_Icc_of_eqOn_Ico_continuousOn {E : Type*} [NormedAddCommGroup E]
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂) {f g : ℝ → E} (hf : ContinuousOn f (Icc t₁ t₂))
    (hg : ContinuousOn g (Icc t₁ t₂)) (heq : Set.EqOn f g (Ico t₁ t₂)) :
    Set.EqOn f g (Icc t₁ t₂) := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · have hmem := (((hf.sub hg).continuousWithinAt (right_mem_Icc.mpr hlt.le)).mono
      Ico_subset_Icc_self).mem_closure (t := ({0} : Set E))
      (by rw [closure_Ico hlt.ne]; exact right_mem_Icc.mpr hlt.le)
      fun x hx ↦ by simp only [mem_singleton_iff, Pi.sub_apply, sub_eq_zero]; exact heq hx
    rwa [isClosed_singleton.closure_eq, mem_singleton_iff, Pi.sub_apply, sub_eq_zero] at hmem
  · exact heq ⟨ht.1, ht_lt⟩

private lemma tendsto_dyadicTimeNode (T : ℝ) : Tendsto (dyadicTimeNode T) atTop (𝓝 T) := by
  have hsub := (tendsto_const_nhds (x := T)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
  simpa only [sub_zero, mul_one] using hsub.congr fun _ ↦ (dyadicTimeNode_def T _).symm

private lemma max_dyadicTimeNode_props {T s : ℝ} (hT₀ : 0 < T) (hs : s < T) :
    (∀ n, max s (dyadicTimeNode T n) < T) ∧ Monotone (fun n ↦ max s (dyadicTimeNode T n)) ∧
      Tendsto (fun n ↦ max s (dyadicTimeNode T n)) atTop (𝓝 T) :=
  ⟨fun n ↦ max_lt hs (dyadicTimeNode_mem_Ico hT₀ n).2,
    fun _ _ hmn ↦ max_le_max le_rfl (dyadicTimeNode_mono hT₀.le hmn),
    by simpa only [max_eq_right hs.le] using
      (tendsto_const_nhds (x := s)).max (tendsto_dyadicTimeNode T)⟩

private lemma unitIntervalL2_norm_le_of_nonneg_of_le {g h : UnitIntervalL2}
    (hg : 0 ≤ g) (hgh : g ≤ h) : ‖g‖ ≤ ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp h).eLpNorm_lt_top.ne
    (eLpNorm_mono_ae (Lp.aestronglyMeasurable g) ?_)
  filter_upwards [(Lp.coeFn_nonneg g).mpr hg, (Lp.coeFn_le g h).mpr hgh] with x hxg hxgh
  rw [Real.norm_of_nonneg hxg, Real.norm_of_nonneg (hxg.trans hxgh)]; exact hxgh

private lemma intervalIntegrable_exp_inner {t₁ t₂ t : ℝ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    {γ β : ℝ → ℝ} {f : ℝ → UnitIntervalL2} (hγ : IntegrableOn γ (Ioo t₁ t₂))
    (hβ : IntegrableOn β (Ioo t₁ t₂)) (hf : IntegrableOn f (Ioo t₁ t₂)) (k : ℕ) :
    IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * dirichletEigenvalue k) *
      (⟪f τ, dirichletSineL2 k⟫_ℝ + Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
        (γ τ - (-1 : ℝ) ^ (k + 1) * β τ))) volume t₁ t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁]
  have hsub : Ioo t₁ t ⊆ Ioo t₁ t₂ := Ioo_subset_Ioo_right ht₂
  have hf_in : IntegrableOn (fun τ ↦ ⟪f τ, dirichletSineL2 k⟫_ℝ) (Ioo t₁ t) := by
    rw [show (fun τ ↦ ⟪f τ, dirichletSineL2 k⟫_ℝ) = fun τ ↦ (innerSL ℝ (dirichletSineL2 k)) (f τ)
      from funext fun τ ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (dirichletSineL2 k)).integrable_comp (hf.mono_set hsub)
  have hcomb := hf_in.add (((hγ.mono_set hsub).sub
    ((hβ.mono_set hsub).const_mul ((-1 : ℝ) ^ (k + 1)))).const_mul
      (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi)))
  refine hcomb.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    hcomb.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (by nlinarith [(dirichletEigenvalue_pos k).le, sub_nonneg.mpr hτ.2.le]))

private lemma isInhomogHeatTranspositionSolOn_sub {t₁ t₂ : ℝ}
    {y₀₁ y₀₂ : UnitIntervalL2} {γ₁ γ₂ β₁ β₂ : ℝ → ℝ} {f₁ f₂ y₁ y₂ : ℝ → UnitIntervalL2}
    (hγ₁ : IntegrableOn γ₁ (Ioo t₁ t₂)) (hγ₂ : IntegrableOn γ₂ (Ioo t₁ t₂))
    (hβ₁ : IntegrableOn β₁ (Ioo t₁ t₂)) (hβ₂ : IntegrableOn β₂ (Ioo t₁ t₂))
    (hf₁ : IntegrableOn f₁ (Ioo t₁ t₂)) (hf₂ : IntegrableOn f₂ (Ioo t₁ t₂))
    (h₁ : IsInhomogHeatTranspositionSolOn t₁ t₂ y₀₁ γ₁ β₁ f₁ y₁)
    (h₂ : IsInhomogHeatTranspositionSolOn t₁ t₂ y₀₂ γ₂ β₂ f₂ y₂) :
    IsInhomogHeatTranspositionSolOn t₁ t₂ (y₀₁ - y₀₂) (γ₁ - γ₂) (β₁ - β₂) (f₁ - f₂)
      (y₁ - y₂) := by
  obtain ⟨hc₁, hm₁⟩ := (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp h₁
  obtain ⟨hc₂, hm₂⟩ := (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp h₂
  refine (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr ⟨hc₁.sub hc₂, fun t ht k ↦ ?_⟩
  set lam := dirichletEigenvalue k; set ω := ((k : ℝ) + 1) * Real.pi; set φ := dirichletSineL2 k
  have hsub := intervalIntegral.integral_sub
    (intervalIntegrable_exp_inner ht.1 ht.2 hγ₁ hβ₁ hf₁ k)
    (intervalIntegrable_exp_inner ht.1 ht.2 hγ₂ hβ₂ hf₂ k)
  rw [Pi.sub_apply, inner_sub_left, inner_sub_left, hm₁ t ht k, hm₂ t ht k, add_sub_add_comm,
    ← mul_sub, ← hsub]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr fun τ _ ↦ by
    dsimp only [lam, ω, φ]; simp only [Pi.sub_apply, inner_sub_left]; ring)

private lemma isInhomogHeatTranspositionSolOn_mono_right {t₁ t₂ t₂' : ℝ} (h₂ : t₂' ≤ t₂)
    {y₀ : UnitIntervalL2} {γ β : ℝ → ℝ} {f y : ℝ → UnitIntervalL2}
    (hsol : IsInhomogHeatTranspositionSolOn t₁ t₂ y₀ γ β f y) :
    IsInhomogHeatTranspositionSolOn t₁ t₂' y₀ γ β f y := by
  obtain ⟨hc, hm⟩ := (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp hsol
  exact (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr
    ⟨hc.mono (Icc_subset_Icc_right h₂), fun t ht k ↦ hm t ⟨ht.1, ht.2.trans h₂⟩ k⟩

private def affineForcedOdeSol (c t₀ a₀ t : ℝ) : ℝ :=
  let α := 1 - Real.pi ^ 2 / 4
  Real.exp (α * (t - t₀)) * a₀ + (c / α) * (Real.exp (α * (t - t₀)) - 1)

private lemma continuous_affineForcedOdeSol (c t₀ a₀ : ℝ) :
    Continuous (affineForcedOdeSol c t₀ a₀) := by unfold affineForcedOdeSol; fun_prop

private lemma pi_ode_rate_neg : 1 - Real.pi ^ 2 / 4 < 0 := by nlinarith [Real.pi_gt_three]

private lemma hasDerivAt_affineForcedOdeSol (c t₀ a₀ t : ℝ) :
    HasDerivAt (affineForcedOdeSol c t₀ a₀)
      ((1 - Real.pi ^ 2 / 4) * affineForcedOdeSol c t₀ a₀ t + c) t := by
  dsimp only [affineForcedOdeSol]; set α := 1 - Real.pi ^ 2 / 4
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (α * (x - t₀))) (α * Real.exp (α * (t - t₀))) t :=
    (((hasDerivAt_id' t).sub_const t₀).const_mul α).exp.congr_deriv (by ring)
  exact ((hexp.mul_const a₀).add ((hexp.sub_const 1).const_mul (c / α))).congr_deriv
    (by field_simp [show α ≠ 0 from pi_ode_rate_neg.ne]; ring)

private lemma affineForcedOdeSol_integral_eq (c t₀ a₀ t : ℝ) :
    affineForcedOdeSol c t₀ a₀ t =
      a₀ + ∫ τ in t₀..t, ((1 - Real.pi ^ 2 / 4) * affineForcedOdeSol c t₀ a₀ τ + c) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_affineForcedOdeSol c t₀ a₀ τ)
    (((continuous_const.mul (continuous_affineForcedOdeSol c t₀ a₀)).add
      continuous_const).intervalIntegrable t₀ t)
  have hself : affineForcedOdeSol c t₀ a₀ t₀ = a₀ := by dsimp only [affineForcedOdeSol]; simp
  rw [hself] at hftc; linarith

private lemma affineForcedOdeSol_pm_bounds {t₀ t : ℝ} (ht : t₀ ≤ t) (a₀ : ℝ) :
    0 ≤ affineForcedOdeSol 1 t₀ a₀ t - affineForcedOdeSol (-1) t₀ a₀ t ∧
      affineForcedOdeSol 1 t₀ a₀ t - affineForcedOdeSol (-1) t₀ a₀ t ≤ 2 * (t - t₀) := by
  dsimp only [affineForcedOdeSol]; set α := 1 - Real.pi ^ 2 / 4
  have hα_neg : α < 0 := pi_ode_rate_neg
  have h2α_nn : 0 ≤ 2 / (-α) := div_nonneg zero_le_two (neg_pos.mpr hα_neg).le
  rw [show (Real.exp (α * (t - t₀)) * a₀ + 1 / α * (Real.exp (α * (t - t₀)) - 1)) -
      (Real.exp (α * (t - t₀)) * a₀ + -1 / α * (Real.exp (α * (t - t₀)) - 1)) =
      (2 / (-α)) * (1 - Real.exp (α * (t - t₀))) by field_simp [hα_neg.ne]; ring]
  exact ⟨mul_nonneg h2α_nn (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hα_neg.le (sub_nonneg.mpr ht)))),
    (mul_le_mul_of_nonneg_left (show 1 - Real.exp (α * (t - t₀)) ≤ (-α) * (t - t₀) by
      linarith [Real.add_one_le_exp (α * (t - t₀))]) h2α_nn).trans_eq
      (by field_simp [hα_neg.ne])⟩

private lemma ode_sub_nonneg_of_bounded_forcing {t₀ t : ℝ} (ht : t₀ ≤ t)
    {d g : ℝ → ℝ} (hd_cont : ContinuousOn d (Icc t₀ t)) (hd₀ : d t₀ = 0)
    (hg_int : IntervalIntegrable g volume t₀ t)
    (hg_nn : ∀ᵐ τ ∂volume.restrict (Ioo t₀ t), 0 ≤ g τ)
    (hd_eq : ∀ s ∈ Icc t₀ t, d s = ∫ τ in t₀..s, ((1 - Real.pi ^ 2 / 4) * d τ + g τ)) :
    0 ≤ d t := by
  rcases eq_or_lt_of_le ht with rfl | hlt; · rw [hd₀]
  set α := 1 - Real.pi ^ 2 / 4; let E : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ)
  have hrhs_ii : IntervalIntegrable (fun τ ↦ α * d τ + g τ) volume t₀ t :=
    ((continuousOn_const.mul hd_cont).intervalIntegrable_of_Icc hlt.le).add hg_int
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ t :=
    (by fun_prop : ContDiff ℝ 1 E).contDiffOn.absolutelyContinuousOnInterval
  have hd_ac : AbsolutelyContinuousOnInterval d t₀ t :=
    (hrhs_ii.absolutelyContinuousOnInterval_intervalIntegral
      (uIcc_of_le hlt.le ▸ left_mem_Icc.mpr hlt.le)).congr
      fun s hs ↦ (hd_eq s (uIcc_of_le hlt.le ▸ hs)).symm
  have h_ae_deriv : ∀ᵐ τ : ℝ, τ ∈ uIoc t₀ t → HasDerivAt (fun x ↦ E x * d x) (E τ * g τ) τ := by
    filter_upwards [hrhs_ii.ae_hasDerivAt_integral, Measure.ae_ne volume t] with τ hτ hne ht_ioc
    rw [uIoc_of_le hlt.le] at ht_ioc
    have ht_ioo : τ ∈ Ioo t₀ t := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hne⟩
    have hd_der : HasDerivAt d (α * d τ + g τ) τ := (hτ (by
      rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self ht_ioo) t₀
      (uIcc_of_le hlt.le ▸ left_mem_Icc.mpr hlt.le)).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with x hx
      exact hd_eq x (Ioo_subset_Icc_self hx)
    have hE_der : HasDerivAt E (-α * E τ) τ :=
      ((hasDerivAt_id' τ).const_mul (-α)).exp.congr_deriv (by dsimp only [E]; ring)
    exact (hE_der.mul hd_der).congr_deriv (by ring)
  have hFTC := (hE_ac.mul hd_ac).integral_eq_sub_of_ae_hasDerivAt h_ae_deriv
  simp only [Pi.mul_apply, hd₀, mul_zero, sub_zero] at hFTC
  have hint_nn : 0 ≤ ∫ τ in t₀..t, E τ * g τ := by
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae (hg_nn.mono fun _ hτ ↦ mul_nonneg (Real.exp_pos _).le hτ)
  have hEt : 0 < E t := Real.exp_pos _; nlinarith

private lemma affineForcedOdeSol_transposition {t₀ T : ℝ} (_hlt : t₀ < T) (y₀ : UnitIntervalL2)
    (a₀ c : ℝ) {fy : ℝ → UnitIntervalL2} (hfy_int : IntegrableOn fy (Ioo t₀ T))
    (hf_int : IntegrableOn (fun τ ↦ fy τ - boundaryLiftOp (affineForcedOdeSol c t₀ a₀ τ + c))
      (Ioo t₀ T)) {z : ℝ → UnitIntervalL2}
    (hz_sol : IsDirichletHeatMildSolOn t₀ T (y₀ - boundaryLiftOp a₀)
      (fun τ ↦ fy τ - boundaryLiftOp (affineForcedOdeSol c t₀ a₀ τ + c)) z) :
    IsInhomogHeatTranspositionSolOn t₀ T y₀ (affineForcedOdeSol c t₀ a₀) 0 fy
      (fun t ↦ z t + boundaryLiftOp (affineForcedOdeSol c t₀ a₀ t)) := by
  have ha_cont := continuous_affineForcedOdeSol c t₀ a₀
  obtain ⟨hz_cont, hmild, _⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hz_sol
  refine (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr
    ⟨hz_cont.add (boundaryLiftOp.continuous.comp ha_cont).continuousOn, fun t ht k ↦ ?_⟩
  set φ := dirichletSineL2 k; set lam := dirichletEigenvalue k; set ψ := boundaryProfileL2
  set a_sol := affineForcedOdeSol c t₀ a₀; set z₀ := y₀ - boundaryLiftOp a₀
  have hz_k : ⟪z t, φ⟫_ℝ = Real.exp (-(t - t₀) * lam) * ⟪z₀, φ⟫_ℝ + ∫ τ in t₀..t,
      Real.exp (-(t - τ) * lam) * ⟪fy τ - boundaryLiftOp (a_sol τ + c), φ⟫_ℝ := by
    rw [hmild t ht]; exact inner_mildHeatCurve_dirichletSineL2 z₀ hf_int ht k
  have h_a_ii : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * a_sol τ)
      volume t₀ t := (Continuous.mul (by fun_prop) ha_cont).intervalIntegrable t₀ t
  have h_ac_ii :
      IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * (a_sol τ + c)) volume t₀ t :=
    (Continuous.mul (by fun_prop) (ha_cont.add continuous_const)).intervalIntegrable t₀ t
  have hfy_ii :
      IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ) volume t₀ t := by
    simpa only [Pi.zero_apply, mul_zero, sub_zero, add_zero] using
      intervalIntegrable_exp_inner ht.1 ht.2 integrableOn_zero integrableOn_zero hfy_int k
  have hibp : a_sol t - Real.exp (-(t - t₀) * lam) * a₀ =
      (lam - Real.pi ^ 2 / 4) * (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * a_sol τ) +
        ∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * (a_sol τ + c) := by
    have hder : ∀ τ ∈ uIcc t₀ t, HasDerivAt (fun x ↦ Real.exp (-(t - x) * lam) * a_sol x)
        ((lam - Real.pi ^ 2 / 4) * (Real.exp (-(t - τ) * lam) * a_sol τ) +
          Real.exp (-(t - τ) * lam) * (a_sol τ + c)) τ := fun τ _ ↦ by
      have hexp_der : HasDerivAt (fun x ↦ Real.exp (-(t - x) * lam))
          (lam * Real.exp (-(t - τ) * lam)) τ :=
        ((((hasDerivAt_id' τ).const_sub t).neg.mul_const lam).exp).congr_deriv
          (by simp only [Pi.neg_apply]; ring)
      exact (hexp_der.mul (hasDerivAt_affineForcedOdeSol c t₀ a₀ τ)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((h_a_ii.const_mul (lam - Real.pi ^ 2 / 4)).add h_ac_ii)
    rw [show a_sol t₀ = a₀ by dsimp only [a_sol, affineForcedOdeSol]; simp] at hftc
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h_a_ii.const_mul _) h_ac_ii]
    simpa only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul] using hftc.symm
  have h1 :
      ∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * ⟪fy τ - boundaryLiftOp (a_sol τ + c), φ⟫_ℝ =
      (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ) -
        (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * (a_sol τ + c)) * ⟪ψ, φ⟫_ℝ := by
    rw [← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hfy_ii (h_ac_ii.mul_const ⟪ψ, φ⟫_ℝ)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [boundaryLiftOp_apply,
      inner_sub_left, inner_smul_left, ψ, starRingEnd_apply, star_trivial]; ring
  have h3 : (a_sol t - Real.exp (-(t - t₀) * lam) * a₀) * ⟪ψ, φ⟫_ℝ = Real.sqrt 2 *
      (((k : ℝ) + 1) * Real.pi) * (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * a_sol τ) +
      (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * (a_sol τ + c)) * ⟪ψ, φ⟫_ℝ := by
    rw [hibp, add_mul, mul_assoc, mul_comm (∫ τ in t₀..t, _) ⟪ψ, φ⟫_ℝ, ← mul_assoc,
      eigenvalue_sub_pi_sq_div_four_mul_inner_boundaryProfile k]
  have h4 : ∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * (⟪fy τ, φ⟫_ℝ + Real.sqrt 2 *
        (((k : ℝ) + 1) * Real.pi) * (a_sol τ - (-1 : ℝ) ^ (k + 1) * (0 : ℝ → ℝ) τ)) =
      (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ) + Real.sqrt 2 *
        (((k : ℝ) + 1) * Real.pi) * (∫ τ in t₀..t, Real.exp (-(t - τ) * lam) * a_sol τ) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hfy_ii (h_a_ii.const_mul _)]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      simp only [Pi.zero_apply, mul_zero, sub_zero]; ring
  have hy_in : ⟪z t + boundaryLiftOp (a_sol t), φ⟫_ℝ = ⟪z t, φ⟫_ℝ + a_sol t * ⟪ψ, φ⟫_ℝ := by
    simp [boundaryLiftOp_apply, inner_add_left, inner_smul_left, ψ]
  have hz₀_in : ⟪z₀, φ⟫_ℝ = ⟪y₀, φ⟫_ℝ - a₀ * ⟪ψ, φ⟫_ℝ := by
    simp [z₀, boundaryLiftOp_apply, inner_sub_left, inner_smul_left, ψ]
  rw [hy_in, hz_k, hz₀_in, h1, h4]; linarith [h3]

private lemma exists_squeeze_upper_lower_transposition {t₀ T : ℝ} (hlt : t₀ < T)
    (y₀ : UnitIntervalL2) (a₀ : ℝ) {fy : ℝ → UnitIntervalL2}
    (hfy_int : IntegrableOn fy (Ioo t₀ T)) :
    ∃ yPlus yMinus : ℝ → UnitIntervalL2,
      IsInhomogHeatTranspositionSolOn t₀ T y₀ (affineForcedOdeSol 1 t₀ a₀) 0 fy yPlus ∧
      IsInhomogHeatTranspositionSolOn t₀ T y₀ (affineForcedOdeSol (-1) t₀ a₀) 0 fy yMinus ∧
      ∀ t ∈ Icc t₀ T, ‖yPlus t - yMinus t‖ ≤ (2 * (T - t₀) + 4) * (T - t₀) := by
  let aPlus := affineForcedOdeSol 1 t₀ a₀; let aMinus := affineForcedOdeSol (-1) t₀ a₀
  let fShift (c : ℝ) (a_sol : ℝ → ℝ) (τ : ℝ) := fy τ - boundaryLiftOp (a_sol τ + c)
  have hf_int (c : ℝ) : IntegrableOn (fShift c (affineForcedOdeSol c t₀ a₀)) (Ioo t₀ T) :=
    hfy_int.sub (boundaryLiftOp.integrable_comp ((((continuous_affineForcedOdeSol c t₀ a₀).add
      continuous_const).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self))
  obtain ⟨zPlus, hzPlus_sol, _⟩ :=
    existsUnique_dirichletHeatMildSolOn hlt (y₀ - boundaryLiftOp a₀) (hf_int 1)
  obtain ⟨zMinus, hzMinus_sol, _⟩ :=
    existsUnique_dirichletHeatMildSolOn hlt (y₀ - boundaryLiftOp a₀) (hf_int (-1))
  refine ⟨fun t ↦ zPlus t + boundaryLiftOp (aPlus t),
    fun t ↦ zMinus t + boundaryLiftOp (aMinus t),
    affineForcedOdeSol_transposition hlt y₀ a₀ 1 hfy_int (hf_int 1) hzPlus_sol,
    affineForcedOdeSol_transposition hlt y₀ a₀ (-1) hfy_int (hf_int (-1)) hzMinus_sol,
    fun t ht ↦ ?_⟩
  have hf_sub_int := (hf_int 1).sub (hf_int (-1))
  have hbd := (dirichletHeatMildSolOn_norm_bounds hlt hf_sub_int
    (hzPlus_sol.sub (hf_int 1) (hf_int (-1)) hzMinus_sol)).1 t ht
  rw [sub_self, norm_zero, zero_add] at hbd
  have hint_le : ∫ τ in t₀..t, ‖(fShift 1 aPlus - fShift (-1) aMinus) τ‖ ≤
      (2 * (T - t₀) + 2) * (T - t₀) :=
    (intervalIntegral.integral_mono_on ht.1
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (hf_sub_int.mono_set (Ioo_subset_Ioo_right ht.2)).norm)
      (intervalIntegrable_const (c := 2 * (T - t₀) + 2)) fun τ hτ ↦ by
        have hpmτ := affineForcedOdeSol_pm_bounds hτ.1 a₀
        rw [show (fShift 1 aPlus - fShift (-1) aMinus) τ = boundaryLiftOp (aMinus τ - aPlus τ - 2)
          by dsimp only [fShift, Pi.sub_apply]
             rw [sub_sub_sub_cancel_left, ← map_sub]; congr 1; ring]
        exact (norm_boundaryLiftOp_apply_le _).trans <| by
          rw [abs_of_nonpos (by linarith [hpmτ.1])]; linarith [hpmτ.2, hτ.2, ht.2]).trans <| by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith [ht.1, ht.2])
  have ha_diff : |aPlus t - aMinus t| ≤ 2 * (T - t₀) := by
    have hpm := affineForcedOdeSol_pm_bounds ht.1 a₀
    rw [abs_of_nonneg hpm.1]; linarith [hpm.2, ht.2]
  rw [show (zPlus t + boundaryLiftOp (aPlus t)) - (zMinus t + boundaryLiftOp (aMinus t)) =
    (zPlus - zMinus) t + boundaryLiftOp (aPlus t - aMinus t) by rw [Pi.sub_apply, map_sub]; abel]
  exact (norm_add_le _ _).trans (by linarith [norm_boundaryLiftOp_apply_le (aPlus t - aMinus t)])

private lemma affineForcedOdeSol_squeeze_on {t₀ t₂ : ℝ} (ht : t₀ ≤ t₂) {ya₀ : StateSpaceH}
    {u : ℝ → ℝ} {ya : ℝ → StateSpaceH} (hsol : IsAllenCahnMildSolOn t₀ t₂ ya₀ u ya)
    (hu_bdd : ∀ τ, |u τ| ≤ 1) : ∀ r ∈ Icc t₀ t₂,
      affineForcedOdeSol (-1) t₀ ya₀.snd r ≤ (ya r).snd ∧
      (ya r).snd ≤ affineForcedOdeSol 1 t₀ ya₀.snd r := by
  obtain ⟨hy_cont, hu_int, ha_eq, _, _⟩ := (isAllenCahnMildSolOn_def _ _ _ _ _).mp hsol
  have ha_cont : ContinuousOn (fun τ ↦ (ya τ).snd) (Icc t₀ t₂) :=
    continuous_snd.comp_continuousOn ((WithLp.prodContinuousLinearEquiv 1 ℝ
      UnitIntervalL2 ℝ).continuous.comp_continuousOn hy_cont)
  have hcmp (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (r : ℝ) (hr : r ∈ Icc t₀ t₂) :
      0 ≤ sgn * (affineForcedOdeSol sgn t₀ ya₀.snd r - (ya r).snd) := by
    have ha_s := continuous_affineForcedOdeSol sgn t₀ ya₀.snd
    refine ode_sub_nonneg_of_bounded_forcing hr.1
      (continuousOn_const.mul (ha_s.continuousOn.sub (ha_cont.mono (Icc_subset_Icc_right hr.2))))
      (by simp [affineForcedOdeSol, hsol.init ht])
      ((intervalIntegrable_const (c := (1 : ℝ))).sub ((hu_int.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hr.2)).const_mul sgn))
      (Eventually.of_forall fun τ ↦ ?_) (fun x hx ↦ ?_)
    · have habs : |sgn| = 1 := by nlinarith [sq_abs sgn, abs_nonneg sgn]
      have h1 := le_abs_self (sgn * u τ); rw [abs_mul, habs, one_mul] at h1; linarith [hu_bdd τ]
    · have hi1 : IntervalIntegrable (fun τ ↦ (1 - Real.pi ^ 2 / 4) *
            affineForcedOdeSol sgn t₀ ya₀.snd τ + sgn) volume t₀ x :=
        ((continuous_const.mul ha_s).add continuous_const).intervalIntegrable t₀ x
      have hi2 := intervalIntegrable_ode_rhs hx.1
        (hy_cont.mono (Icc_subset_Icc_right (hx.2.trans hr.2))) (hu_int.mono_set (by
          rw [uIcc_of_le hx.1, uIcc_of_le ht]; exact Icc_subset_Icc_right (hx.2.trans hr.2)))
      simp only [Pi.mul_apply, Pi.sub_apply]
      rw [affineForcedOdeSol_integral_eq sgn t₀ ya₀.snd x, ha_eq x (Icc_subset_Icc_right hr.2 hx),
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ by linear_combination hsgn
  exact fun r hr ↦ ⟨by linarith [hcmp (-1) (by norm_num) r hr],
    by linarith [hcmp 1 (by norm_num) r hr]⟩

private lemma transposition_le_of_boundary_le {t₀ t₂ : ℝ} (ht₀₂ : t₀ ≤ t₂) {y₀ : UnitIntervalL2}
    {a₁ a₂ : ℝ → ℝ} {fy y₁ y₂ : ℝ → UnitIntervalL2}
    (ha₁ : ContinuousOn a₁ (Icc t₀ t₂)) (ha₂ : ContinuousOn a₂ (Icc t₀ t₂))
    (hfy : IntegrableOn fy (Ioo t₀ t₂))
    (hy₁ : IsInhomogHeatTranspositionSolOn t₀ t₂ y₀ a₁ 0 fy y₁)
    (hy₂ : IsInhomogHeatTranspositionSolOn t₀ t₂ y₀ a₂ 0 fy y₂)
    (ha_le : ∀ r ∈ Icc t₀ t₂, a₁ r ≤ a₂ r) {t : ℝ} (ht : t ∈ Icc t₀ t₂) : y₁ t ≤ y₂ t := by
  have ha₁_int : IntegrableOn a₁ (Ioo t₀ t₂) := ha₁.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha₂_int : IntegrableOn a₂ (Ioo t₀ t₂) := ha₂.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact sub_nonneg.mp <| nonneg_inhomogHeatTranspositionSolOn ht₀₂ (ha₂_int.sub ha₁_int)
    (integrableOn_zero.sub integrableOn_zero) (hfy.sub hfy) (by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
      sub_nonneg.mpr (ha_le τ (Ioo_subset_Icc_self hτ)))
    (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp)
    (isInhomogHeatTranspositionSolOn_sub ha₂_int ha₁_int integrableOn_zero integrableOn_zero
      hfy hfy hy₂ hy₁) t ht

private lemma cutoffModalFeedback_lipschitz {L_chi ρ : ℝ} (hLchi_nn : 0 ≤ L_chi) (hρ : 0 < ρ)
    (hLchi : ∀ {r : ℝ}, 0 < r → ∀ u₁ u₂ : ℝ, |cutoffOp r u₁ - cutoffOp r u₂| ≤ L_chi * |u₁ - u₂|)
    (lam : ℝ) (z₁ z₂ : StateSpaceH) :
    |cutoffOp ρ (modalFeedbackLaw lam z₁) - cutoffOp ρ (modalFeedbackLaw lam z₂)| ≤
      (L_chi * ‖modalFeedbackLaw lam‖) * ‖z₁ - z₂‖ :=
  (hLchi hρ _ _).trans <| by
    rw [← Real.norm_eq_abs, ← map_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((modalFeedbackLaw lam).le_opNorm _) hLchi_nn

private lemma boundedControl_uniform_shifted_bounds {s t₂ T_end : ℝ} (hst₂ : s ≤ t₂)
    (ht₂T : t₂ ≤ T_end) {ya₀ : StateSpaceH} {u : ℝ → ℝ} {ya : ℝ → StateSpaceH}
    (hsol_y : IsAllenCahnMildSolOn s t₂ ya₀ u ya)
    (hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo s t₂), |u τ| ≤ 1) :
    let wa₀ := toShiftedStateH ya₀; let wa := fun τ ↦ toShiftedStateH (ya τ)
    let M_a := (|wa₀.snd| + (T_end - s)) * Real.exp (2 * (T_end - s))
    let K_en := (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2 : ℝ) * M_a ^ 4
    let C_w := (‖wa₀.fst‖ ^ 2 + K_en * (T_end - s)) * Real.exp (3 * (T_end - s))
    let C_grad := (1 / 2 : ℝ) * (‖wa₀.fst‖ ^ 2 + (3 * C_w + K_en) * (T_end - s))
    (∀ t ∈ Icc s t₂, |(wa t).snd| ≤ M_a) ∧ (∀ t ∈ Icc s t₂, ‖(wa t).fst‖ ^ 2 ≤ C_w) ∧
      ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo s t₂)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo s t₂),
          TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa t).fst) ∧
        ∫ t in s..t₂, ‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2 ≤ C_grad := by
  intro wa₀ wa M_a K_en C_w C_grad
  have hsol_w := (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hst₂ ya₀ u ya).mp hsol_y
  obtain ⟨hwa_cont, hu_int, ha_eq, hheat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol_w
  obtain ⟨_, _, wH1, hw_mem, hw_val⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hheat
  have hlen : t₂ - s ≤ T_end - s := sub_le_sub_right ht₂T s
  have hK_nn : 0 ≤ K_en := by dsimp only [K_en]; positivity
  have hTs_nn : 0 ≤ T_end - s := (sub_nonneg.mpr hst₂).trans hlen
  have ha_bdd : ∀ t ∈ Icc s t₂, |(wa t).snd| ≤ M_a := fun t ht ↦ by
    have h1 := shiftedMildSolOn_snd_bound_of_boundedControl hst₂ hwa_cont
      (fun r hr ↦ by rw [hsol_w.init hst₂]; exact ha_eq r hr) hu_int zero_le_one hu_bdd t ht
    rw [hsol_w.init hst₂] at h1
    exact h1.trans (mul_le_mul (add_le_add le_rfl (by linarith))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
  have hen := shiftedMildSolOn_uniform_energy_bound_of_boundedControl hst₂ hsol_w hu_bdd ha_bdd
    hw_mem hw_val
  have hCw_le : (‖wa₀.fst‖ ^ 2 + K_en * (t₂ - s)) * Real.exp (3 * (t₂ - s)) ≤ C_w :=
    mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlen hK_nn))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
  exact ⟨ha_bdd, fun t ht ↦ (hen.1 t ht).trans hCw_le, wH1, hw_mem, hw_val, hen.2.trans <|
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul (add_le_add
      (mul_le_mul_of_nonneg_left hCw_le (by norm_num)) le_rfl) hlen
      (sub_nonneg.mpr hst₂) (by positivity))) (by norm_num)⟩

private lemma exists_allenCahnMildSolOn_boundedLipschitzFeedback {L_F : ℝ} (hLF : 0 ≤ L_F)
    (F : StateSpaceH → ℝ) (hF0 : F 0 = 0)
    (hF_lip : ∀ ya₁ ya₂ : StateSpaceH, |F ya₁ - F ya₂| ≤ L_F * ‖ya₁ - ya₂‖)
    (hF_bdd : ∀ ya : StateSpaceH, |F ya| ≤ 1) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (ya₀ : StateSpaceH) :
    ∃ ya : ℝ → StateSpaceH, IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ F (ya τ)) ya := by
  obtain ⟨T_max, hT_pos, ya, hya_sol, _, hya_blow⟩ :=
    existsUnique_maximal_allenCahnMildSol_lipschitzFeedback hLF F hF0 hF_lip t₁ ya₀
  have hT_top : T_max = ⊤ := by
    by_contra hT_fin
    have hT_real_pos : 0 < T_max.toReal := ENNReal.toReal_pos hT_pos.ne' hT_fin
    set T_end := t₁ + T_max.toReal; let wa₀ := toShiftedStateH ya₀
    let M_a := (|wa₀.snd| + (T_end - t₁)) * Real.exp (2 * (T_end - t₁))
    let K_en := (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2 : ℝ) * M_a ^ 4
    let C_w := (‖wa₀.fst‖ ^ 2 + K_en * (T_end - t₁)) * Real.exp (3 * (T_end - t₁))
    let M_bd := 2 * (Real.sqrt C_w + M_a)
    have hbdd : ∀ t' ∈ Ico t₁ T_end, ‖ya t'‖ ≤ M_bd := fun t' ht' ↦ by
      obtain ⟨ha_bd, hw_sq, _⟩ := boundedControl_uniform_shifted_bounds ht'.1 ht'.2.le
        (hya_sol t' (by
          rw [← ENNReal.ofReal_toReal hT_fin, halfOpenHorizon_ofReal t₁ hT_real_pos]; exact ht'))
        (Eventually.of_forall fun τ ↦ hF_bdd (ya τ))
      have hwa_le : ‖toShiftedStateH (ya t')‖ ≤ Real.sqrt C_w + M_a := by
        rw [norm_stateSpaceH]; exact add_le_add
          (Real.le_sqrt_of_sq_le (hw_sq t' (right_mem_Icc.mpr ht'.1)))
          (ha_bd t' (right_mem_Icc.mpr ht'.1))
      rw [← toShiftedStateH.symm_apply_apply (ya t')]
      exact (norm_toShiftedStateH_symm_le _).trans (mul_le_mul_of_nonneg_left hwa_le zero_le_two)
    have hmem_ev : ∀ᶠ t' in 𝓝[<] T_end, t' ∈ Ico t₁ T_end :=
      Ico_mem_nhdsLT (by dsimp only [T_end]; linarith)
    have hev_gt : ∀ᶠ t' in 𝓝[<] T_end, M_bd + 1 ≤ ‖ya t'‖ :=
      (hya_blow hT_fin).eventually (Filter.eventually_ge_atTop (M_bd + 1))
    obtain ⟨t', ht'_ico, ht'_gt⟩ := (hmem_ev.and hev_gt).exists; linarith [hbdd t' ht'_ico]
  exact ⟨ya, hya_sol t₂ (by rw [hT_top, halfOpenHorizon_top]; exact ht)⟩

private lemma isAllenCahnMildSolOn_congr_sol {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {ya₀ : StateSpaceH}
    {u : ℝ → ℝ} {ya₁ ya₂ : ℝ → StateSpaceH} (heq : Set.EqOn ya₁ ya₂ (Icc t₁ t₂))
    (hsol : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya₁) : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya₂ := by
  rw [isAllenCahnMildSolOn_iff_isShiftedMildSolOn hle] at hsol ⊢
  exact hsol.congr_sol fun t ht ↦ congrArg toShiftedStateH (heq ht)

private lemma isAllenCahnMildSolOn_glue_feedback {t₁ t₂ t₃ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    {ya₀ : StateSpaceH} (U : ℝ → StateSpaceH → ℝ) {ya₁ ya₂ : ℝ → StateSpaceH}
    (h₁ : IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ U τ (ya₁ τ)) ya₁)
    (h₂ : IsAllenCahnMildSolOn t₂ t₃ (ya₁ t₂) (fun τ ↦ U τ (ya₂ τ)) ya₂) :
    let ya : ℝ → StateSpaceH := fun t ↦ if t ≤ t₂ then ya₁ t else ya₂ t
    IsAllenCahnMildSolOn t₁ t₃ ya₀ (fun τ ↦ U τ (ya τ)) ya := by
  intro ya
  have heq1 : Set.EqOn ya₁ ya (Icc t₁ t₂) := fun t ht ↦ by simp only [ya, ht.2, ↓reduceIte]
  have heq2 : Set.EqOn ya₂ ya (Icc t₂ t₃) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [ya, le_rfl, ↓reduceIte]; exact h₂.init h₂₃
    · simp only [ya, hlt.not_ge, ↓reduceIte]
  have h1' := isAllenCahnMildSolOn_congr_sol h₁₂ heq1 ((isAllenCahnMildSolOn_congr_control h₁₂
    ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
      congrArg (U τ) (heq1 (Ioo_subset_Icc_self hτ)))).mp h₁)
  rw [heq1 (right_mem_Icc.mpr h₁₂)] at h₂
  exact h1'.trans h₁₂ h₂₃ (isAllenCahnMildSolOn_congr_sol h₂₃ heq2
    ((isAllenCahnMildSolOn_congr_control h₂₃ ((ae_restrict_mem measurableSet_Ioo).mono
      fun τ hτ ↦ congrArg (U τ) (heq2 (Ioo_subset_Icc_self hτ)))).mp h₂))

private lemma isAllenCahnMildSolOn_refl (t₁ : ℝ) (ya₀ : StateSpaceH) (u : ℝ → ℝ) :
    IsAllenCahnMildSolOn t₁ t₁ ya₀ u (fun _ ↦ ya₀) := by
  have : IsFiniteMeasure (volume.restrict (Ioo t₁ t₁)) := ⟨by simp⟩
  rw [isAllenCahnMildSolOn_def]; refine ⟨continuousOn_const, IntervalIntegrable.refl,
    fun t ht ↦ by obtain rfl := le_antisymm ht.2 ht.1; simp,
    (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr
      ⟨continuousOn_const, fun t ht k ↦ by obtain rfl := le_antisymm ht.2 ht.1; simp⟩,
    ⟨fun _ ↦ 0, memLp_const (0 : UnitIntervalH10), by simp [Measure.restrict_empty]⟩⟩

private lemma glue_allenCahnMildSolOn_prefix_rec {s : ℝ} (U : ℝ → StateSpaceH → ℝ)
    (τ : ℕ → ℝ) (hτ₀ : s ≤ τ 0) (hτ_mono : Monotone τ) {ya₀ : StateSpaceH}
    {base : ℝ → StateSpaceH}
    (hbase : IsAllenCahnMildSolOn s (τ 0) ya₀ (fun t ↦ U t (base t)) base)
    (hstep : ∀ (n : ℕ) (z₀ : StateSpaceH), ∃ sol : ℝ → StateSpaceH,
      IsAllenCahnMildSolOn (τ n) (τ (n + 1)) z₀ (fun t ↦ U t (sol t)) sol) :
    ∃ pref : ℕ → ℝ → StateSpaceH,
      (∀ n, IsAllenCahnMildSolOn s (τ n) ya₀ (fun t ↦ U t (pref n t)) (pref n)) ∧
      (∀ {m n}, m ≤ n → Set.EqOn (pref n) (pref m) (Icc s (τ m))) := by
  let pref : ℕ → ℝ → StateSpaceH := Nat.rec base fun n sol_n t ↦
    if t ≤ τ n then sol_n t else (hstep n (sol_n (τ n))).choose t
  have hge (n : ℕ) : s ≤ τ n := hτ₀.trans (hτ_mono (Nat.zero_le n))
  have hsol (n : ℕ) : IsAllenCahnMildSolOn s (τ n) ya₀ (fun t ↦ U t (pref n t)) (pref n) :=
    Nat.rec hbase (fun n ih ↦ isAllenCahnMildSolOn_glue_feedback (hge n)
      (hτ_mono (Nat.le_succ n)) U ih (hstep n (pref n (τ n))).choose_spec) n
  refine ⟨pref, hsol, fun hmn ↦ ?_⟩
  induction hmn with
  | refl => exact fun _ _ ↦ rfl
  | @step k hmk ih =>
    intro t ht; have htk : t ≤ τ k := ht.2.trans (hτ_mono hmk)
    exact (by change (if t ≤ τ k then pref k t else _) = pref k t; simp [htk] :
      pref (k + 1) t = pref k t).trans (ih ht)

private lemma exists_allenCahnMildSolOn_Ico_T_of_periodicCutoff {D' T : ℝ} (hD' : 1 ≤ D')
    (hT₀ : 0 < T) (hT₁ : T < 1) {s : ℝ} (hs : s ∈ Ico 0 T) (ya₀ : StateSpaceH) :
    ∃ ya : ℝ → StateSpaceH, ∀ m : ℕ,
      IsAllenCahnMildSolOn s (max s (dyadicTimeNode T m)) ya₀
        (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya := by
  obtain ⟨L_chi, hLchi_nn, hLchi⟩ := exists_cutoffOp_lipschitz
  let U := periodicCutoffFeedback D' T; let τ_node : ℕ → ℝ := fun n ↦ max s (dyadicTimeNode T n)
  have hτ_zero : τ_node 0 = s := by simp only [τ_node, dyadicTimeNode_zero, max_eq_left hs.1]
  have hτ_ge (n : ℕ) : s ≤ τ_node n := le_max_left _ _
  have hτ_mono := (max_dyadicTimeNode_props hT₀ hs.2).2.1
  have hstep_ex (n : ℕ) (z₀ : StateSpaceH) : ∃ sol : ℝ → StateSpaceH,
      IsAllenCahnMildSolOn (τ_node n) (τ_node (n + 1)) z₀ (fun τ ↦ U τ (sol τ)) sol := by
    set lam := periodicFeedbackRate D' T n; set ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
    let F : StateSpaceH → ℝ := fun ya ↦ cutoffOp ρ (modalFeedbackLaw lam ya)
    obtain ⟨sol, hsol⟩ := exists_allenCahnMildSolOn_boundedLipschitzFeedback (by positivity) F
      (by simp [F]) (cutoffModalFeedback_lipschitz hLchi_nn (Real.exp_pos _) hLchi lam)
      (fun ya ↦ (abs_cutoffOp_le_two_mul (Real.exp_pos _) _).trans (by
        linarith [exp_neg_rpow_two_thirds_le_half hD'
          (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ n)])) (hτ_mono (Nat.le_succ n)) z₀
    exact ⟨sol, (isAllenCahnMildSolOn_congr_control (hτ_mono (Nat.le_succ n))
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
        (periodicCutoffFeedback_eq_of_Ioc (by linarith) hT₀ n
          (Ioc_max_subset_Ioc (Ioo_subset_Ioc_self hτ)) _).symm)).mp hsol⟩
  obtain ⟨ya_prefix, hprefix_sol, hprefix_agree⟩ := glue_allenCahnMildSolOn_prefix_rec U τ_node
    (hτ_ge 0) hτ_mono (by rw [hτ_zero]; exact isAllenCahnMildSolOn_refl s ya₀ _) hstep_ex
  let ya : ℝ → StateSpaceH := fun t ↦ ya_prefix (dyadicPieceIndex T t + 1) t
  refine ⟨ya, fun m ↦ ?_⟩
  have heq_m : Set.EqOn (ya_prefix m) ya (Icc s (τ_node m)) := fun t ht ↦ by
    have htk : t ≤ τ_node (dyadicPieceIndex T t + 1) :=
      (dyadicPieceIndex_bounds hT₀ (hs.1.trans ht.1) (ht.2.trans_lt
        (max_lt hs.2 (dyadicTimeNode_mem_Ico hT₀ m).2))).2.1.trans (le_max_right s _)
    exact (le_total m (dyadicPieceIndex T t + 1)).elim
      (fun h ↦ (hprefix_agree h ht).symm) (fun h ↦ hprefix_agree h ⟨ht.1, htk⟩)
  exact isAllenCahnMildSolOn_congr_sol (hτ_ge m) heq_m
    ((isAllenCahnMildSolOn_congr_control (hτ_ge m) ((ae_restrict_mem measurableSet_Ioo).mono
      fun τ hτ ↦ congrArg (U τ) (heq_m (Ioo_subset_Icc_self hτ)))).mp (hprefix_sol m))

private lemma glue_wH1_and_control_Ioo {D' T s : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (hs : s ∈ Ico 0 T) {ya₀ : StateSpaceH} {ya : ℝ → StateSpaceH}
    (hya_prefix : ∀ m : ℕ, IsAllenCahnMildSolOn s (max s (dyadicTimeNode T m)) ya₀
      (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya) :
    ContinuousOn ya (Ico s T) ∧
      IntervalIntegrable (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) volume s T ∧
      IntegrableOn (fun τ ↦ (ya τ).fst - cubicNemytskiiL2 (ya τ).fst) (Ioo s T) ∧
      ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo s T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo s T),
          TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (toShiftedStateH (ya t)).fst := by
  have hD_pos : 0 < D' := zero_lt_one.trans_le hD'; let U := periodicCutoffFeedback D' T
  let τ_node : ℕ → ℝ := fun n ↦ max s (dyadicTimeNode T n)
  have hτ_ge (n : ℕ) : s ≤ τ_node n := le_max_left _ _
  obtain ⟨hτ_lt, hτ_mono, hτ_tendsto⟩ := max_dyadicTimeNode_props hT₀ hs.2
  let wa₀ := toShiftedStateH ya₀; let wa := fun τ ↦ toShiftedStateH (ya τ)
  let u := fun τ ↦ U τ (ya τ)
  have hu_bdd (τ : ℝ) : |u τ| ≤ 1 := abs_periodicCutoffFeedback_le_one hD' hT₀ hT₁ τ (ya τ)
  have hTs_nn : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
  let M_a := (|wa₀.snd| + (T - s)) * Real.exp (2 * (T - s))
  let K_en := (1 / 2 : ℝ) * 1 ^ 2 + (1 / 2 : ℝ) * M_a ^ 4
  let C_w := (‖wa₀.fst‖ ^ 2 + K_en * (T - s)) * Real.exp (3 * (T - s))
  let C_grad := (1 / 2 : ℝ) * (‖wa₀.fst‖ ^ 2 + (3 * C_w + K_en) * (T - s))
  let M_wa := Real.sqrt C_w + M_a
  have hMwa_nn : 0 ≤ M_wa := add_nonneg (Real.sqrt_nonneg _) (by dsimp only [M_a]; positivity)
  have hen_all (m : ℕ) := boundedControl_uniform_shifted_bounds (hτ_ge m) (hτ_lt m).le
    (hya_prefix m) (Eventually.of_forall hu_bdd)
  let wH1_seq := fun m ↦ (hen_all m).2.2.choose
  have hwa_bdd : ∀ t ∈ Ico s T, ‖wa t‖ ≤ M_wa := fun t ht ↦ by
    obtain ⟨m, hm⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists; rw [norm_stateSpaceH]
    exact add_le_add (Real.le_sqrt_of_sq_le ((hen_all m).2.1 t ⟨ht.1, hm.le⟩))
      ((hen_all m).1 t ⟨ht.1, hm.le⟩)
  have hya_cont_Ico : ContinuousOn ya (Ico s T) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
    exact (((isAllenCahnMildSolOn_def _ _ _ _ _).mp (hya_prefix m)).1 t
      ⟨ht.1, hm.le⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio (τ_node m), isOpen_Iio.mem_nhds hm, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩
  let μ := volume.restrict (Ioo s T)
  let wH1 (t : ℝ) : UnitIntervalH10 :=
    if s < t ∧ t < T then wH1_seq (dyadicPieceIndex T t + 2) t else 0
  have hwH1_val : ∀ᵐ t ∂μ, TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa t).fst := by
    have hbad : { t | t ∈ Ioo s T ∧ TauCeti.W1p.value (wH1 t : UnitIntervalH1) ≠ (wa t).fst } ⊆
        ⋃ k : ℕ, { t | t ∈ Ioo s (τ_node (k + 2)) ∧
          TauCeti.W1p.value (wH1_seq (k + 2) t : UnitIntervalH1) ≠ (wa t).fst } := by
      rintro t ⟨ht, hne⟩; set k := dyadicPieceIndex T t
      have hlt2 : t < τ_node (k + 2) := ((dyadicPieceIndex_bounds hT₀ (hs.1.trans ht.1.le)
        ht.2).2.1.trans_lt (dyadicTimeNode_strictMono hT₀ (Nat.lt_succ_self _))).trans_le
          (le_max_right s _)
      exact mem_iUnion.mpr ⟨k, ⟨ht.1, hlt2⟩,
        by simpa only [wH1, k, ht.1, ht.2, and_self, ↓reduceIte] using hne⟩
    rw [ae_restrict_iff' measurableSet_Ioo]
    simpa only [ae_iff, not_imp, mem_ofPred_eq] using
      measure_mono_null hbad <| measure_iUnion_null fun k ↦ by
        have hae := (hen_all (k + 2)).2.2.choose_spec.2.1
        rw [ae_restrict_iff' measurableSet_Ioo] at hae
        simpa only [ae_iff, not_imp, mem_ofPred_eq] using hae
  have hwH1_ae_eq_seq (m : ℕ) : wH1 =ᵐ[volume.restrict (Ioo s (τ_node m))] wH1_seq m := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (hτ_lt m).le)
      hwH1_val, (hen_all m).2.2.choose_spec.2.1] with t ht1 ht2
    exact Subtype.ext (TauCeti.W1p.ext_value (ht1.trans ht2.symm))
  have hwH1_mem_prefix (m : ℕ) : MemLp wH1 2 (volume.restrict (Ioo s (τ_node m))) :=
    (hen_all m).2.2.choose_spec.1.ae_eq (hwH1_ae_eq_seq m).symm
  have hwH1_meas : AEStronglyMeasurable wH1 μ :=
    aestronglyMeasurable_of_tendsto_ae (f := fun n t ↦ (Ioo s (τ_node n)).indicator wH1 t)
      atTop (fun n ↦ by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioo_right (hτ_lt n).le)]
        exact (hwH1_mem_prefix n).aestronglyMeasurable) <|
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        obtain ⟨N, hN⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
          indicator_of_mem (⟨ht.1, hN.trans_le (hτ_mono hn)⟩ : t ∈ Ioo s (τ_node n)) wH1
  let g_grad : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioo s (τ_node n)).indicator
    (fun t ↦ ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2))
  have hwH1_grad_lint :
      ∫⁻ t, ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2) ∂μ ≤
        ENNReal.ofReal C_grad := by
    refine (lintegral_mono_ae ?_).trans <| (lintegral_iSup' (fun n ↦ by
      rw [aemeasurable_indicator_iff measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (hτ_lt n).le)]
      exact ENNReal.measurable_ofReal.comp_aemeasurable ((memLp_gradient_of_memLp_H10
        (hwH1_mem_prefix n)).aestronglyMeasurable.norm.pow 2).aemeasurable)
      (Eventually.of_forall fun t m n hmn ↦ indicator_le_indicator_of_subset
        (Ioo_subset_Ioo_right (hτ_mono hmn)) (fun _ ↦ bot_le) t)).trans_le (iSup_le fun n ↦ ?_)
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      obtain ⟨n, hn⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
      exact ((indicator_of_mem (⟨ht.1, hn⟩ : t ∈ Ioo s (τ_node n)) fun r ↦
        ENNReal.ofReal (‖TauCeti.W1p.gradient (wH1 r : UnitIntervalH1)‖ ^ 2)).symm).le.trans
        (le_iSup (fun m ↦ g_grad m t) n)
    · dsimp only [g_grad]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (hτ_lt n).le)]
      have hgrad_int : Integrable (fun t ↦ ‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2)
          (volume.restrict (Ioo s (τ_node n))) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memLp_gradient_of_memLp_H10
          (hwH1_mem_prefix n)).integrable_norm_rpow (by norm_num) (by norm_num)
      dsimp only [Function.comp_apply, Pi.pow_apply]
      rw [← ofReal_integral_eq_lintegral_ofReal hgrad_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hbd := (hen_all n).2.2.choose_spec.2.2
      rw [intervalIntegral.integral_of_le (hτ_ge n), integral_Ioc_eq_integral_Ioo] at hbd
      exact ENNReal.ofReal_le_ofReal ((integral_congr_ae
        ((hwH1_ae_eq_seq n).mono fun t ht ↦ by dsimp only; rw [ht])).trans_le hbd)
  have hwH1_mem : MemLp wH1 2 μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hwH1_meas, ENNReal.toReal_ofNat]
    refine (lintegral_mono fun t ↦ ?_).trans_lt <| (lintegral_const_mul'
      (ENNReal.ofReal (1 + 1 / Real.pi ^ 2)) _ ENNReal.ofReal_ne_top).trans_lt <|
      (mul_le_mul_of_nonneg_left hwH1_grad_lint (by positivity)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / Real.pi ^ 2)]
    exact ENNReal.ofReal_le_ofReal (norm_unitIntervalH10_sq_le_mul_norm_gradient_sq (wH1 t))
  have hu_meas : AEStronglyMeasurable u μ := by
    let piece (n : ℕ) := (Ioc (τ_node n) (τ_node (n + 1))).indicator
      (fun τ ↦ cutoffOp (Real.exp (-D' * periodicFeedbackRate D' T n ^ (2 / 3 : ℝ)))
        (modalFeedbackLaw (periodicFeedbackRate D' T n) (ya τ)))
    have hF_cont (r : ℝ) : Continuous (cutoffOp r) :=
      (show cutoffOp r = fun x ↦ x * chiCutoff r |x| from funext (cutoffOp_def r)) ▸
        continuous_id.mul ((contDiff_chiCutoff r).continuous.comp continuous_abs)
    refine aestronglyMeasurable_of_tendsto_ae (f := fun N t ↦ ∑ n ∈ Finset.range N, piece n t)
      atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr
            (show Ioc (τ_node n) (τ_node (n + 1)) ⊆ Ioo s T from
              fun τ hτ ↦ ⟨(hτ_ge n).trans_lt hτ.1, hτ.2.trans_lt (hτ_lt (n + 1))⟩)]
        exact ((((hF_cont _).comp (modalFeedbackLaw _).continuous).comp_continuousOn
          (hya_cont_Ico.mono (Icc_subset_Ico (hτ_ge n) (hτ_lt (n + 1))))).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    set k := dyadicPieceIndex T t
    have hbd := dyadicPieceIndex_bounds hT₀ (hs.1.trans ht.1.le) ht.2
    have hdk : dyadicTimeNode T k < t := Nat.eq_zero_or_pos k |>.elim
      (fun hk0 ↦ by rw [hk0, dyadicTimeNode_zero]; exact hs.1.trans_lt ht.1) hbd.2.2
    have hmem_k : t ∈ Ioc (τ_node k) (τ_node (k + 1)) :=
      ⟨max_lt ht.1 hdk, hbd.2.1.trans (le_max_right s _)⟩
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN ↦
      (Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)) fun n _ hnk ↦
        indicator_of_notMem (fun hm ↦
          hnk (dyadicPieceIndex_eq_of_Ioc hT₀ (Ioc_max_subset_Ioc hm)).symm) _).trans ?_
    exact (indicator_of_mem hmem_k _).trans
      (periodicCutoffFeedback_eq_of_Ioc hD_pos hT₀ k (Ioc_max_subset_Ioc hmem_k) (ya t)).symm
  have hu_int : IntervalIntegrable u volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr <|
      (integrableOn_const (C := 1) (hs := by simp [Real.volume_Ioo])).mono' hu_meas
        (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hu_bdd t)
  have hwa_ae_bdd : ∀ᵐ τ ∂μ, ‖wa τ‖ ≤ M_wa :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ hwa_bdd τ (Ioo_subset_Ico_self hτ)
  have hfst_int : IntegrableOn (fun τ ↦ (ya τ).fst) (Ioo s T) := by
    let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
    refine (integrableOn_const (C := 2 * M_wa) (hs := by simp [Real.volume_Ioo])).mono'
      (continuous_fst.comp_aestronglyMeasurable (eqv.continuous.comp_aestronglyMeasurable
        ((hya_cont_Ico.mono Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo))) ?_
    filter_upwards [hwa_ae_bdd] with τ hτ
    have h2 : ‖ya τ‖ ≤ 2 * M_wa := by
      rw [← toShiftedStateH.symm_apply_apply (ya τ)]
      exact (norm_toShiftedStateH_symm_le _).trans (mul_le_mul_of_nonneg_left hτ zero_le_two)
    exact (show ‖(ya τ).fst‖ ≤ ‖ya τ‖ by
      rw [norm_stateSpaceH]; exact le_add_of_nonneg_right (abs_nonneg _)).trans h2
  exact ⟨hya_cont_Ico, hu_int, hfst_int.sub (by
    simpa only [wa, Function.comp_apply, toShiftedStateH_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      add_sub_cancel] using integrableOn_cubicNemytskiiL2_shifted_of_bounded hs.2.le
      (((toShiftedStateH.continuous.comp_continuousOn hya_cont_Ico).mono
        Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo)
      hMwa_nn hwa_ae_bdd hwH1_mem hwH1_val), wH1, hwH1_mem, hwH1_val⟩

private lemma exists_tendsto_nhdsLT_of_bounded_Ico {T s : ℝ} (hT₀ : 0 < T) (hs : s ∈ Ico 0 T)
    {ya₀ : StateSpaceH} {u : ℝ → ℝ} {ya : ℝ → StateSpaceH}
    (hya_prefix : ∀ m : ℕ, IsAllenCahnMildSolOn s (max s (dyadicTimeNode T m)) ya₀ u ya)
    (hu_bdd : ∀ τ, |u τ| ≤ 1)
    (hfy_int : IntegrableOn (fun τ ↦ (ya τ).fst - cubicNemytskiiL2 (ya τ).fst) (Ioo s T)) :
    ∃ yaT : StateSpaceH, Tendsto ya (𝓝[<] T) (𝓝 yaT) := by
  let τ_node : ℕ → ℝ := fun n ↦ max s (dyadicTimeNode T n)
  obtain ⟨hτ_lt, _, hτ_tendsto⟩ := max_dyadicTimeNode_props hT₀ hs.2
  let fy : ℝ → UnitIntervalL2 := fun τ ↦ (ya τ).fst - cubicNemytskiiL2 (ya τ).fst
  have h_osc : ∀ ε > 0, ∃ t₁ ∈ Ico s T, ∀ t ∈ Ico t₁ T, ∀ t' ∈ Ico t₁ T, ‖ya t - ya t'‖ ≤ ε := by
    intro ε hε
    have h_min : 0 < min (1 / 2 : ℝ) (ε / 32) := lt_min (by norm_num) (by positivity)
    let t₀ : ℝ := max s (T - min (1 / 2) (ε / 32))
    have ht₀_mem : t₀ ∈ Ico s T := ⟨le_max_left _ _, max_lt hs.2 (by linarith)⟩
    have h_le : T - t₀ ≤ min (1 / 2) (ε / 32) := by
      linarith [le_max_right s (T - min (1 / 2) (ε / 32))]
    have hbd_eps : (2 * (T - t₀) + 4) * (T - t₀) + 2 * (T - t₀) ≤ ε / 4 := by
      nlinarith [sub_nonneg.mpr ht₀_mem.2.le, min_le_left (1 / 2) (ε / 32),
        min_le_right (1 / 2) (ε / 32)]
    obtain ⟨yPlus, yMinus, hyPlus, hyMinus, hy_pm_bd⟩ :=
      exists_squeeze_upper_lower_transposition ht₀_mem.2 (ya t₀).fst (ya t₀).snd
        (hfy_int.mono_set (Ioo_subset_Ioo_left ht₀_mem.1))
    let aPlus := affineForcedOdeSol 1 t₀ (ya t₀).snd
    let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
    let YP : ℝ → StateSpaceH := fun t ↦ WithLp.toLp 1 (yPlus t, aPlus t)
    have ha_cont (c : ℝ) := continuous_affineForcedOdeSol c t₀ (ya t₀).snd
    have hYP_cont : ContinuousOn YP (Icc t₀ T) := eqv.symm.continuous.comp_continuousOn
      (((isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp hyPlus).1.prodMk
        (ha_cont 1).continuousOn)
    have hclose_YP : ∀ t ∈ Ico t₀ T, ‖YP t - ya t‖ ≤ ε / 4 := fun t ht ↦ by
      obtain ⟨m, hm⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
      let t₂ := τ_node m; have ht₀_t₂ : t₀ ≤ t₂ := ht.1.trans hm.le
      have hsol_m := (hya_prefix m).mono_Icc ht₀_mem.1 ht₀_t₂ le_rfl
      obtain ⟨hy_cont_m, _, _, htrans_m, _⟩ := (isAllenCahnMildSolOn_def _ _ _ _ _).mp hsol_m
      have ha_sqz := affineForcedOdeSol_squeeze_on ht₀_t₂ hsol_m hu_bdd
      have ha_cont_m : ContinuousOn (fun τ ↦ (ya τ).snd) (Icc t₀ t₂) :=
        continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hy_cont_m)
      have hfy_m_int := hfy_int.mono_set (Ioo_subset_Ioo ht₀_mem.1 (hτ_lt m).le)
      have hy_le_plus := transposition_le_of_boundary_le ht₀_t₂ ha_cont_m (ha_cont 1).continuousOn
        hfy_m_int htrans_m (isInhomogHeatTranspositionSolOn_mono_right (hτ_lt m).le hyPlus)
        (fun r hr ↦ (ha_sqz r hr).2) ⟨ht.1, hm.le⟩
      have hy_ge_minus := transposition_le_of_boundary_le ht₀_t₂ (ha_cont (-1)).continuousOn
        ha_cont_m hfy_m_int (isInhomogHeatTranspositionSolOn_mono_right (hτ_lt m).le hyMinus)
        htrans_m (fun r hr ↦ (ha_sqz r hr).1) ⟨ht.1, hm.le⟩
      have hfst_le := (unitIntervalL2_norm_le_of_nonneg_of_le (sub_nonneg.mpr hy_le_plus)
        (sub_le_sub_left hy_ge_minus _)).trans (hy_pm_bd t ⟨ht.1, ht.2.le⟩)
      have hsnd_le : |aPlus t - (ya t).snd| ≤ 2 * (T - t₀) := by
        have h1 := ha_sqz t ⟨ht.1, hm.le⟩; rw [abs_of_nonneg (sub_nonneg.mpr h1.2)]
        linarith [h1.1, (affineForcedOdeSol_pm_bounds ht.1 (ya t₀).snd).2, ht.2]
      rw [norm_stateSpaceH]; change ‖yPlus t - (ya t).fst‖ + |aPlus t - (ya t).snd| ≤ ε / 4
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hYP_cont T (right_mem_Icc.mpr ht₀_mem.2.le)) (ε / 4) (by positivity)
    let t₁ : ℝ := max t₀ (T - δ / 2)
    have hYP_near : ∀ r ∈ Ico t₁ T, ‖YP r - YP T‖ < ε / 4 := fun r hr ↦ by
      rw [← dist_eq_norm]; refine hδ ⟨(le_max_left _ _).trans hr.1, hr.2.le⟩ ?_
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
      linarith [(le_max_right t₀ (T - δ / 2)).trans hr.1]
    refine ⟨t₁, ⟨ht₀_mem.1.trans (le_max_left _ _), max_lt ht₀_mem.2 (by linarith)⟩,
      fun t ht t' ht' ↦ ?_⟩
    calc ‖ya t - ya t'‖
        = ‖(ya t - YP t) + (YP t - YP T) + (YP T - YP t') + (YP t' - ya t')‖ := by congr 1; abel
      _ ≤ ‖ya t - YP t‖ + ‖YP t - YP T‖ + ‖YP T - YP t'‖ + ‖YP t' - ya t'‖ := norm_add₄_le
      _ ≤ ε := by
        rw [norm_sub_rev (ya t), norm_sub_rev (YP T)]
        linarith [hclose_YP t ⟨(le_max_left _ _).trans ht.1, ht.2⟩,
          hclose_YP t' ⟨(le_max_left _ _).trans ht'.1, ht'.2⟩, hYP_near t ht, hYP_near t' ht']
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨t₁, ht₁, hosc⟩ := h_osc (ε / 2) (half_pos hε)
  refine ⟨ya '' Ico t₁ T, Filter.mem_map.mpr (Filter.mem_of_superset (Ico_mem_nhdsLT ht₁.2)
    (Set.subset_preimage_image _ _)), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  rw [dist_eq_norm]; exact (hosc t ht t' ht').trans_lt (half_lt_self hε)

private lemma existsUnique_allenCahnMildSolOn_Icc_T_of_periodicCutoff {D' T : ℝ} (hD' : 1 ≤ D')
    (hT₀ : 0 < T) (hT₁ : T < 1) {s : ℝ} (hs : s ∈ Ico 0 T) (ya₀ : StateSpaceH) :
    ∃ ya : ℝ → StateSpaceH,
      IsAllenCahnMildSolOn s T ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya ∧
      ∀ ya' : ℝ → StateSpaceH,
        IsAllenCahnMildSolOn s T ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya' τ)) ya' →
        Set.EqOn ya' ya (Icc s T) := by
  have hD_pos : 0 < D' := zero_lt_one.trans_le hD'; let U := periodicCutoffFeedback D' T
  obtain ⟨ya, hya_prefix⟩ := exists_allenCahnMildSolOn_Ico_T_of_periodicCutoff hD' hT₀ hT₁ hs ya₀
  obtain ⟨hya_cont_Ico, hu_int, hfy_int, wH1, hwH1_mem, hwH1_val⟩ :=
    glue_wH1_and_control_Ioo hD' hT₀ hT₁ hs hya_prefix
  obtain ⟨yaT, hyaT_tendsto⟩ := exists_tendsto_nhdsLT_of_bounded_Ico hT₀ hs hya_prefix
    (fun τ ↦ abs_periodicCutoffFeedback_le_one hD' hT₀ hT₁ τ (ya τ)) hfy_int
  let τ_node : ℕ → ℝ := fun n ↦ max s (dyadicTimeNode T n)
  have hτ_ge (n : ℕ) : s ≤ τ_node n := le_max_left _ _
  obtain ⟨hτ_lt, hτ_mono, hτ_tendsto⟩ := max_dyadicTimeNode_props hT₀ hs.2
  let wa₀ := toShiftedStateH ya₀
  let ya_ext : ℝ → StateSpaceH := fun t ↦ if t < T then ya t else yaT
  have heq_Ico : Set.EqOn ya_ext ya (Ico s T) :=
    fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hya_ext_cont : ContinuousOn ya_ext (Icc s T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | htT
    · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hyaT_tendsto ε hε
      exact ⟨δ, hδ_pos, fun x hx hd ↦ (eq_or_lt_of_le hx.2).elim (fun h ↦ by simp [ya_ext, h, hε])
        fun hxT ↦ by simpa only [ya_ext, hxT, lt_irrefl, ↓reduceIte] using hδ hxT hd⟩
    · exact ((hya_cont_Ico t ⟨ht.1, htT⟩).congr_of_eventuallyEq (eventually_nhdsWithin_of_forall
        fun x hx ↦ heq_Ico hx) (heq_Ico ⟨ht.1, htT⟩)).mono_of_mem_nhdsWithin <|
          mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Iio T, isOpen_Iio.mem_nhds htT, fun x hx ↦ ⟨hx.2.1, hx.1⟩⟩
  let wa_ext := fun t ↦ toShiftedStateH (ya_ext t); let u_ext := fun τ ↦ U τ (ya_ext τ)
  have hwa_ext_cont : ContinuousOn wa_ext (Icc s T) :=
    toShiftedStateH.continuous.comp_continuousOn hya_ext_cont
  have hu_ext_int : IntervalIntegrable u_ext volume s T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp hu_int).congr_fun_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
          (congrArg (U τ) (heq_Ico (Ioo_subset_Ico_self hτ))).symm)
  have hwH1_ext_val : ∀ᵐ t ∂volume.restrict (Ioo s T),
      TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa_ext t).fst :=
    (hwH1_val.and (ae_restrict_mem measurableSet_Ioo)).mono fun t ⟨ht, ht_ioo⟩ ↦
      ht.trans (by dsimp only [wa_ext]; rw [heq_Ico (Ioo_subset_Ico_self ht_ioo)])
  have hsh_prefix (m : ℕ) := (isAllenCahnMildSolOn_iff_isShiftedMildSolOn (hτ_ge m) ya₀
    (fun τ ↦ U τ (ya τ)) ya).mp (hya_prefix m)
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hwa_ext_ode : ∀ t ∈ Icc s T, (wa_ext t).snd =
      wa₀.snd + ∫ τ in s..t, ((1 - Real.pi ^ 2 / 4) * (wa_ext τ).snd + u_ext τ) :=
    eqOn_Icc_of_eqOn_Ico_continuousOn hs.2
      (continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_ext_cont))
      (continuousOn_const.add (by
        simpa only [uIcc_of_le hs.2.le] using intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_ode_rhs hs.2.le hwa_ext_cont hu_ext_int) left_mem_uIcc))
      fun t ht ↦ by
        obtain ⟨m, hm⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
        dsimp only [wa_ext] at *; rw [heq_Ico ht]
        exact (((isShiftedMildSolOn_def _ _ _ _ _).mp (hsh_prefix m)).2.2.1 t
          ⟨ht.1, hm.le⟩).trans (congrArg (wa₀.snd + ·) (intervalIntegral.integral_congr
            fun τ hτ ↦ by simp only [u_ext, heq_Ico
              ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans_lt ht.2⟩]))
  obtain ⟨z, hz_sol, _⟩ := existsUnique_dirichletHeatMildSolOn hs.2 wa₀.fst (by
    simpa only [← shiftedForcing_def] using
      integrableOn_shiftedForcing hs.2.le hwa_ext_cont hu_ext_int hwH1_mem hwH1_ext_val)
  obtain ⟨hz_cont, hz_mild, _⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hz_sol
  have hwa_fst_eq : Set.EqOn (fun t ↦ (wa_ext t).fst) z (Icc s T) :=
    eqOn_Icc_of_eqOn_Ico_continuousOn hs.2
      (continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hwa_ext_cont))
      hz_cont fun t ht ↦ by
        obtain ⟨m, hm⟩ := (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
        obtain ⟨_, _, _, hh_m⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp (hsh_prefix m)
        dsimp only [wa_ext] at *; rw [heq_Ico ht, hz_mild t (Ico_subset_Icc_self ht)]
        exact (((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hh_m).2.1 t ⟨ht.1, hm.le⟩).trans
          (congrArg _ (intervalIntegral.integral_congr fun τ hτ ↦ by
            simp only [shiftedForcing_def, u_ext, heq_Ico
              ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans_lt ht.2⟩]))
  have hsol_ext : IsAllenCahnMildSolOn s T ya₀ u_ext ya_ext :=
    (isAllenCahnMildSolOn_iff_isShiftedMildSolOn hs.2.le ya₀ u_ext ya_ext).mpr
      ((isShiftedMildSolOn_def _ _ _ _ _).mpr ⟨hwa_ext_cont, hu_ext_int, hwa_ext_ode,
        (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr ⟨continuous_fst.comp_continuousOn
          (eqv.continuous.comp_continuousOn hwa_ext_cont), fun t ht ↦ by
            rw [show (wa_ext t).fst = z t from hwa_fst_eq ht, hz_mild t ht]
            simp_rw [shiftedForcing_def]; rfl,
          ⟨wH1, hwH1_mem, hwH1_ext_val⟩⟩⟩)
  refine ⟨ya_ext, hsol_ext, fun ya' hya' ↦ ?_⟩
  obtain ⟨L_chi, hLchi_nn, hLchi⟩ := exists_cutoffOp_lipschitz
  have huniq_prefix : ∀ m : ℕ, Set.EqOn ya' ya_ext (Icc s (τ_node m)) := fun m ↦ by
    induction m with
    | zero =>
      intro t ht; simp only [τ_node, dyadicTimeNode_zero, max_eq_left hs.1] at ht
      obtain rfl := le_antisymm ht.2 ht.1; rw [hya'.init hs.2.le, hsol_ext.init hs.2.le]
    | succ m ih =>
      intro t ht; rcases le_or_gt t (τ_node m) with hle | hgt
      · exact ih ⟨ht.1, hle⟩
      · have hle_m := hτ_mono (Nat.le_succ m); have hm1 := (hτ_lt (m + 1)).le
        have hsub' := hya'.mono_Icc (hτ_ge m) hle_m hm1
        rw [ih (right_mem_Icc.mpr (hτ_ge m))] at hsub'
        set lam := periodicFeedbackRate D' T m; set ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
        let F : StateSpaceH → ℝ := fun z ↦ cutoffOp ρ (modalFeedbackLaw lam z)
        have hctrl (f : ℝ → StateSpaceH) :
            ∀ᵐ τ ∂volume.restrict (Ioo (τ_node m) (τ_node (m + 1))), U τ (f τ) = F (f τ) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ periodicCutoffFeedback_eq_of_Ioc
            hD_pos hT₀ m (Ioc_max_subset_Ioc (Ioo_subset_Ioc_self hτ)) (f τ)
        exact eqOn_allenCahnMildSolOn_lipschitzFeedback hle_m (by positivity) F
          (cutoffModalFeedback_lipschitz hLchi_nn (Real.exp_pos _) hLchi lam)
          ((isAllenCahnMildSolOn_congr_control hle_m (hctrl ya')).mp hsub')
          ((isAllenCahnMildSolOn_congr_control hle_m (hctrl ya_ext)).mp
            (hsol_ext.mono_Icc (hτ_ge m) hle_m hm1)) ⟨hgt.le, ht.2⟩
  exact eqOn_Icc_of_eqOn_Ico_continuousOn hs.2
    ((isAllenCahnMildSolOn_def _ _ _ _ _).mp hya').1 hya_ext_cont fun t ht ↦
    Exists.elim (hτ_tendsto.eventually (Ioi_mem_nhds ht.2)).exists
      fun m hm ↦ huniq_prefix m ⟨ht.1, hm.le⟩

private lemma isAllenCahnMildSolOn_shift_add {t₁ t₂ c : ℝ} {ya₀ : StateSpaceH}
    {u : ℝ → ℝ} {ya : ℝ → StateSpaceH} (hsol : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya) :
    IsAllenCahnMildSolOn (t₁ + c) (t₂ + c) ya₀ (fun τ ↦ u (τ - c)) (fun t ↦ ya (t - c)) := by
  obtain ⟨hc, hu_int, ha, htrans, wH1, hw_mem, hw_val⟩ :=
    (isAllenCahnMildSolOn_def _ _ _ _ _).mp hsol
  obtain ⟨hy_cont, hm⟩ := (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp htrans
  have hsm {t : ℝ} (ht : t ∈ Icc (t₁ + c) (t₂ + c)) : t - c ∈ Icc t₁ t₂ :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpre : (fun τ : ℝ ↦ τ + -c) ⁻¹' Ioo t₁ t₂ = Ioo (t₁ + c) (t₂ + c) := by
    ext τ; simp [← sub_eq_add_neg]
  have hmp : MeasurePreserving (fun τ : ℝ ↦ τ + -c)
      (volume.restrict (Ioo (t₁ + c) (t₂ + c))) (volume.restrict (Ioo t₁ t₂)) :=
    hpre ▸ (measurePreserving_add_right volume (-c)).restrict_preimage_emb
      (MeasurableEquiv.addRight (-c)).measurableEmbedding (Ioo t₁ t₂)
  have hc_sub : ContinuousOn (fun t ↦ t - c) (Icc (t₁ + c) (t₂ + c)) :=
    (continuous_id.sub continuous_const).continuousOn
  refine (isAllenCahnMildSolOn_def _ _ _ _ _).mpr ⟨hc.comp hc_sub (fun _ ht ↦ hsm ht),
    by simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hu_int.comp_add_right (-c),
    fun t ht ↦ ?_, (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr
      ⟨hy_cont.comp hc_sub (fun _ ht ↦ hsm ht), fun t ht k ↦ ?_⟩, fun τ ↦ wH1 (τ - c),
    by simpa only [Function.comp_def, sub_eq_add_neg] using hw_mem.comp_measurePreserving hmp,
    by simpa only [sub_eq_add_neg] using hmp.quasiMeasurePreserving.ae hw_val⟩
  · have heq := intervalIntegral.integral_comp_add_right (-c) (a := t₁ + c) (b := t)
      (f := fun τ ↦ (1 - Real.pi ^ 2 / 4) * (ya τ).snd + u τ)
    rw [add_neg_cancel_right] at heq; simp only [← sub_eq_add_neg] at heq
    rw [ha (t - c) (hsm ht), ← heq]
  · have heq := intervalIntegral.integral_comp_add_right (-c) (a := t₁ + c) (b := t)
      (f := fun τ ↦ Real.exp (-((t - c) - τ) * dirichletEigenvalue k) *
        (⟪(ya τ).fst - cubicNemytskiiL2 (ya τ).fst, dirichletSineL2 k⟫_ℝ + Real.sqrt 2 *
          (((k : ℝ) + 1) * Real.pi) * ((ya τ).snd - (-1 : ℝ) ^ (k + 1) * (0 : ℝ → ℝ) τ)))
    rw [add_neg_cancel_right] at heq; have hm_t := hm (t - c) (hsm ht) k
    simp only [← sub_eq_add_neg, Pi.zero_apply] at hm_t heq ⊢
    rw [show t - c - t₁ = t - (t₁ + c) by ring] at hm_t; rw [hm_t, ← heq]
    exact congrArg _ (intervalIntegral.integral_congr fun τ _ ↦ by rw [sub_sub_sub_cancel_right])

private lemma isAllenCahnMildSolOn_shift_period (D' T : ℝ) (k : ℤ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {ya₀ : StateSpaceH} {ya : ℝ → StateSpaceH}
    (hsol : IsAllenCahnMildSolOn t₁ t₂ ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya) :
    IsAllenCahnMildSolOn (t₁ + (k : ℝ) * T) (t₂ + (k : ℝ) * T) ya₀
      (fun τ ↦ periodicCutoffFeedback D' T τ (ya (τ - (k : ℝ) * T)))
      (fun t ↦ ya (t - (k : ℝ) * T)) :=
  (isAllenCahnMildSolOn_congr_control (by linarith : t₁ + (k : ℝ) * T ≤ t₂ + (k : ℝ) * T)
    (Eventually.of_forall fun τ ↦ by
      simpa only [sub_add_cancel] using (periodicCutoffFeedback_add_int_mul D' T k
        (τ - (k : ℝ) * T) (ya (τ - (k : ℝ) * T))).symm)).mp
    (isAllenCahnMildSolOn_shift_add (c := (k : ℝ) * T) hsol)

private lemma existsUnique_global_Ico_T_of_periodicCutoff {D' T : ℝ} (hD' : 1 ≤ D')
    (hT₀ : 0 < T) (hT₁ : T < 1) {s : ℝ} (hs : s ∈ Ico 0 T) (ya₀ : StateSpaceH) :
    ∃ ya : ℝ → StateSpaceH,
      IsAllenCahnMildSolFrom s ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya ∧
      ∀ ya' : ℝ → StateSpaceH,
        IsAllenCahnMildSolFrom s ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya' τ)) ya' →
        Set.EqOn ya' ya (Ici s) := by
  let U := periodicCutoffFeedback D' T; let τ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * T
  have hτ_zero : τ 0 = T := (by simp [τ]); have hτ₀ : s ≤ τ 0 := hτ_zero.symm ▸ hs.2.le
  have hτ_mono : Monotone τ := fun _ _ hmn ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1) hT₀.le
  have hbase := existsUnique_allenCahnMildSolOn_Icc_T_of_periodicCutoff hD' hT₀ hT₁ hs ya₀
  have hstep_base :=
    existsUnique_allenCahnMildSolOn_Icc_T_of_periodicCutoff hD' hT₀ hT₁ ⟨le_rfl, hT₀⟩
  have hstep_ex (n : ℕ) (z₀ : StateSpaceH) : ∃ sol : ℝ → StateSpaceH,
      IsAllenCahnMildSolOn (τ n) (τ (n + 1)) z₀ (fun x ↦ U x (sol x)) sol := by
    obtain ⟨sol₀, hsol₀, _⟩ := hstep_base z₀; refine ⟨fun x ↦ sol₀ (x - τ n), ?_⟩
    simpa only [zero_add, show ((n + 1 : ℤ) : ℝ) * T = τ n by dsimp only [τ]; push_cast; ring,
      show T + τ n = τ (n + 1) by dsimp only [τ]; push_cast; ring] using
      isAllenCahnMildSolOn_shift_period D' T (n + 1 : ℤ) hT₀.le hsol₀
  have hshift_sol (n : ℕ) {z₀ : StateSpaceH} {sol : ℝ → StateSpaceH}
      (hsol : IsAllenCahnMildSolOn (τ n) (τ (n + 1)) z₀ (fun x ↦ U x (sol x)) sol) :
      IsAllenCahnMildSolOn 0 T z₀ (fun x ↦ U x (sol (x + τ n))) (fun x ↦ sol (x + τ n)) := by
    simpa only [show ((-(n + 1 : ℤ) : ℤ) : ℝ) * T = -τ n by dsimp only [τ]; push_cast; ring,
      add_neg_cancel, show τ (n + 1) + -τ n = T by dsimp only [τ]; push_cast; ring,
      sub_neg_eq_add] using
      isAllenCahnMildSolOn_shift_period D' T (-(n + 1 : ℤ)) (hτ_mono (Nat.le_succ n)) hsol
  obtain ⟨ya_prefix, hprefix_sol, hprefix_agree⟩ := glue_allenCahnMildSolOn_prefix_rec U τ hτ₀
    hτ_mono (by rw [hτ_zero]; exact hbase.choose_spec.1) hstep_ex
  let ya : ℝ → StateSpaceH := fun t ↦ ya_prefix (Nat.floor (max t 0 / T)) t
  have hfloor_bd (x : ℝ) : x ≤ τ (Nat.floor (max x 0 / T)) := (le_max_left x 0).trans <| by
    have h1 := (div_lt_iff₀ hT₀).mp (Nat.lt_floor_add_one (max x 0 / T))
    dsimp only [τ]; push_cast; linarith
  have hya_eq (n : ℕ) : Set.EqOn (ya_prefix n) ya (Icc s (τ n)) := fun t ht ↦
    (le_total n (Nat.floor (max t 0 / T))).elim
      (fun h ↦ (hprefix_agree h ht).symm) (fun h ↦ hprefix_agree h ⟨ht.1, hfloor_bd t⟩)
  have hya_sol_n (n : ℕ) : IsAllenCahnMildSolOn s (τ n) ya₀ (fun x ↦ U x (ya x)) ya :=
    have hsn := hτ₀.trans (hτ_mono (Nat.zero_le n))
    isAllenCahnMildSolOn_congr_sol hsn (hya_eq n) ((isAllenCahnMildSolOn_congr_control hsn
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        congrArg (U x) (hya_eq n (Ioo_subset_Icc_self hx)))).mp (hprefix_sol n))
  refine ⟨ya, (isAllenCahnMildSolFrom_def _ _ _ _).mpr fun M hM ↦ ?_, fun ya' hya' t ht ↦ ?_⟩
  · set n := Nat.floor (max M 0 / T); have hMn := hfloor_bd M
    have hm := (hya_sol_n n).mono_Icc le_rfl hM hMn; rwa [(hya_sol_n n).init (hM.trans hMn)] at hm
  · have huniq_n : ∀ n : ℕ, Set.EqOn ya' ya (Icc s (τ n)) := fun n ↦ by
      induction n with
      | zero =>
        intro x hx; rw [hτ_zero] at hx
        exact (hbase.choose_spec.2 ya' ((isAllenCahnMildSolFrom_def _ _ _ _).mp hya' T
          hs.2.le) hx).trans (hbase.choose_spec.2 ya (by
            simpa only [τ, Nat.zero_add, Nat.cast_one, one_mul] using hya_sol_n 0) hx).symm
      | succ n ih =>
        intro x hx; rcases le_or_gt x (τ n) with hle | hgt
        · exact ih ⟨hx.1, hle⟩
        · have hs_le := hτ₀.trans (hτ_mono (Nat.zero_le n))
          have hle_next := hτ_mono (Nat.le_succ n)
          have hsol' := ((isAllenCahnMildSolFrom_def _ _ _ _).mp hya'
            (τ (n + 1)) (hs_le.trans hle_next)).mono_Icc hs_le hle_next le_rfl
          rw [ih (right_mem_Icc.mpr hs_le)] at hsol'
          have hxt : x - τ n ∈ Icc 0 T := ⟨sub_nonneg.mpr hgt.le,
            by dsimp only [τ] at hx ⊢; push_cast at hx ⊢; linarith [hx.2]⟩
          simpa only [sub_add_cancel] using
            ((hstep_base _).choose_spec.2 _ (hshift_sol n hsol') hxt).trans
              ((hstep_base _).choose_spec.2 _ (hshift_sol n
                ((hya_sol_n (n + 1)).mono_Icc hs_le hle_next le_rfl)) hxt).symm
    exact huniq_n (Nat.floor (max t 0 / T)) ⟨ht, hfloor_bd t⟩

/-- Global existence and uniqueness on `[s, +∞)` for every `s ≥ 0` and `ya₀ ∈ \mathcal{H}` under
the `T`-periodic piecewise cut-off feedback `periodicCutoffFeedback D' T` (`\eqref{c-2}`). -/
theorem existsUnique_global_allenCahnMildSol_periodicCutoff {D' T : ℝ} (hD' : 1 ≤ D')
    (hT₀ : 0 < T) (hT₁ : T < 1) {s : ℝ} (_hs : 0 ≤ s) (ya₀ : StateSpaceH) :
    ∃ ya : ℝ → StateSpaceH,
      IsAllenCahnMildSolFrom s ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya ∧
      ∀ ya' : ℝ → StateSpaceH,
        IsAllenCahnMildSolFrom s ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya' τ)) ya' →
        Set.EqOn ya' ya (Ici s) := by
  let k : ℤ := Int.floor (s / T); let s₀ : ℝ := s - (k : ℝ) * T
  have hs₀_mem : s₀ ∈ Ico 0 T := by
    rw [show s₀ = Int.fract (s / T) * T by
      dsimp only [s₀, k]; rw [← Int.self_sub_floor, sub_mul, div_mul_cancel₀ _ hT₀.ne']]
    exact ⟨mul_nonneg (Int.fract_nonneg _) hT₀.le,
      (mul_lt_iff_lt_one_left hT₀).mpr (Int.fract_lt_one _)⟩
  obtain ⟨ya₀_sol, hsol₀, huniq₀⟩ :=
    existsUnique_global_Ico_T_of_periodicCutoff hD' hT₀ hT₁ hs₀_mem ya₀
  let c : ℝ := (k : ℝ) * T; let ya : ℝ → StateSpaceH := fun t ↦ ya₀_sol (t - c)
  have hs_eq : s₀ + c = s := by dsimp only [s₀, c]; ring
  refine ⟨ya, (isAllenCahnMildSolFrom_def _ _ _ _).mpr fun M hM ↦ ?_, fun ya' hya' t ht ↦ ?_⟩
  · simpa only [show (k : ℝ) * T = c from rfl, hs_eq, sub_add_cancel] using
      isAllenCahnMildSolOn_shift_period D' T k (by linarith)
        ((isAllenCahnMildSolFrom_def _ _ _ _).mp hsol₀ (M - c) (by linarith))
  · simpa only [ya, sub_add_cancel] using huniq₀ (fun τ ↦ ya' (τ + c))
      ((isAllenCahnMildSolFrom_def _ _ _ _).mpr fun M₀ hM₀ ↦ by
        simpa only [Int.cast_neg, neg_mul, show (k : ℝ) * T = c from rfl, ← hs_eq,
          add_neg_cancel_right, sub_neg_eq_add] using
          isAllenCahnMildSolOn_shift_period D' T (-k) (by linarith)
            ((isAllenCahnMildSolFrom_def _ _ _ _).mp hya' (M₀ + c) (by linarith)))
      (show s₀ ≤ t - c by dsimp only [s₀, c]; linarith [show s ≤ t from ht])

/-- Unique global closed-loop mild solution flow `t ↦ Υ(t, s; ya₀)` under the `T`-periodic
piecewise cut-off feedback `periodicCutoffFeedback D' T` (`\eqref{c-2}`). -/
def periodicClosedLoopFlow (D' T s : ℝ) (ya₀ : StateSpaceH) : ℝ → StateSpaceH :=
  if h : 1 ≤ D' ∧ 0 < T ∧ T < 1 ∧ 0 ≤ s then
    (existsUnique_global_allenCahnMildSol_periodicCutoff h.1 h.2.1 h.2.2.1 h.2.2.2 ya₀).choose
  else fun _ ↦ 0

/-- `periodicClosedLoopFlow D' T s ya₀` is a global mild solution on `[s, +∞)`. -/
theorem periodicClosedLoopFlow_isSol {D' T s : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (hs : 0 ≤ s) (ya₀ : StateSpaceH) :
    IsAllenCahnMildSolFrom s ya₀
      (fun τ ↦ periodicCutoffFeedback D' T τ (periodicClosedLoopFlow D' T s ya₀ τ))
      (periodicClosedLoopFlow D' T s ya₀) := by
  simp only [periodicClosedLoopFlow, hD', hT₀, hT₁, hs, and_self, ↓reduceDIte]
  exact (existsUnique_global_allenCahnMildSol_periodicCutoff hD' hT₀ hT₁ hs ya₀).choose_spec.1

/-- Global uniqueness on `[s, +∞)` for `periodicClosedLoopFlow D' T s ya₀`. -/
theorem periodicClosedLoopFlow_unique {D' T s : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (hs : 0 ≤ s) {ya₀ : StateSpaceH} {ya' : ℝ → StateSpaceH}
    (hya' : IsAllenCahnMildSolFrom s ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya' τ)) ya') :
    Set.EqOn ya' (periodicClosedLoopFlow D' T s ya₀) (Ici s) := by
  simp only [periodicClosedLoopFlow, hD', hT₀, hT₁, hs, and_self, ↓reduceDIte]
  exact (existsUnique_global_allenCahnMildSol_periodicCutoff hD' hT₀ hT₁ hs ya₀).choose_spec.2
    ya' hya'

/-- Initial condition `Υ(s, s; ya₀) = ya₀`. -/
theorem periodicClosedLoopFlow_init {D' T s : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (hs : 0 ≤ s) (ya₀ : StateSpaceH) : periodicClosedLoopFlow D' T s ya₀ s = ya₀ :=
  (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ hs ya₀).continuousOn_and_init.2

/-- Continuity `ContinuousOn (periodicClosedLoopFlow D' T s ya₀) (Ici s)`. -/
theorem periodicClosedLoopFlow_continuousOn {D' T s : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T)
    (hT₁ : T < 1) (hs : 0 ≤ s) (ya₀ : StateSpaceH) :
    ContinuousOn (periodicClosedLoopFlow D' T s ya₀) (Ici s) :=
  (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ hs ya₀).continuousOn_and_init.1

/-- Zero invariance `Υ(t, s; 0) = 0` for all `t ≥ s`. -/
theorem periodicClosedLoopFlow_zero {D' T s : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T) (hT₁ : T < 1)
    (hs : 0 ≤ s) {t : ℝ} (ht : s ≤ t) : periodicClosedLoopFlow D' T s 0 t = 0 := by
  have h0 : IsAllenCahnMildSolFrom s 0 (fun τ ↦ periodicCutoffFeedback D' T τ 0) (fun _ ↦ 0) :=
    (isAllenCahnMildSolFrom_def _ _ _ _).mpr fun M hM ↦ by
      have : IsFiniteMeasure (volume.restrict (Ioo s M)) := ⟨by simp [Real.volume_Ioo]⟩
      have hr : IsAllenCahnMildSolOn s M 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
        (isAllenCahnMildSolOn_def _ _ _ _ _).mpr ⟨continuousOn_const, IntervalIntegrable.zero,
          fun _ _ ↦ by simp, (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr
            ⟨continuousOn_const, fun _ _ _ ↦ by simp⟩,
          ⟨fun _ ↦ 0, memLp_const (0 : UnitIntervalH10), Eventually.of_forall fun _ ↦ by
            rw [← TauCeti.W1p.valueL_apply, ZeroMemClass.coe_zero, map_zero]; simp⟩⟩
      simpa only [periodicCutoffFeedback_zero] using hr
  exact (periodicClosedLoopFlow_unique hD' hT₀ hT₁ hs (hya' := h0) ht).symm

/-- Cocycle / semiflow property `Υ(t, r; Υ(r, s; ya₀)) = Υ(t, s; ya₀)` for `s ≤ r ≤ t`. -/
theorem periodicClosedLoopFlow_cocycle {D' T s r t : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T)
    (hT₁ : T < 1) (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (ya₀ : StateSpaceH) :
    periodicClosedLoopFlow D' T r (periodicClosedLoopFlow D' T s ya₀ r) t =
      periodicClosedLoopFlow D' T s ya₀ t :=
  (periodicClosedLoopFlow_unique hD' hT₀ hT₁ (hs.trans hsr)
    ((isAllenCahnMildSolFrom_def _ _ _ _).mpr fun M hM ↦
      ((isAllenCahnMildSolFrom_def _ _ _ _).mp
        (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ hs ya₀) M (hsr.trans hM)).mono_Icc hsr hM
        le_rfl) hrt).symm

/-- `T`-periodicity of the closed-loop flow `Υ(t + T, s + T; ya₀) = Υ(t, s; ya₀)`. -/
theorem periodicClosedLoopFlow_periodic_shift {D' T s t : ℝ} (hD' : 1 ≤ D') (hT₀ : 0 < T)
    (hT₁ : T < 1) (hs : 0 ≤ s) (hst : s ≤ t) (ya₀ : StateSpaceH) :
    periodicClosedLoopFlow D' T (s + T) ya₀ (t + T) = periodicClosedLoopFlow D' T s ya₀ t := by
  let ya := periodicClosedLoopFlow D' T s ya₀
  have hsol_shift : IsAllenCahnMildSolFrom (s + T) ya₀
      (fun τ ↦ periodicCutoffFeedback D' T τ (ya (τ - T))) (fun τ ↦ ya (τ - T)) :=
    (isAllenCahnMildSolFrom_def _ _ _ _).mpr fun M hM ↦ by
      simpa only [Int.cast_one, one_mul, sub_add_cancel] using
        isAllenCahnMildSolOn_shift_period D' T 1 (by linarith)
          ((isAllenCahnMildSolFrom_def _ _ _ _).mp
            (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ hs ya₀) (M - T) (by linarith))
  simpa only [add_sub_cancel_right] using (periodicClosedLoopFlow_unique hD' hT₀ hT₁
    (by linarith) hsol_shift (show s + T ≤ t + T by linarith)).symm

/-! ### Section 5: Proposition C.2 -/

/-- Radius exponent constant `\tilde{Q} = 7 (30 D')^3 / 45` from Proposition C.2. -/
def periodicControlRadiusConst (D' : ℝ) : ℝ := 7 * (30 * D') ^ 3 / 45

/-- Definitional unfolding of `periodicControlRadiusConst`. -/
theorem periodicControlRadiusConst_def (D' : ℝ) :
    periodicControlRadiusConst D' = 7 * (30 * D') ^ 3 / 45 := by rfl

/-- Quantitative lower bound `1 ≤ periodicControlRadiusConst D'` for `1 ≤ D'`. -/
theorem one_le_periodicControlRadiusConst {D' : ℝ} (hD' : 1 ≤ D') :
    1 ≤ periodicControlRadiusConst D' := by
  rw [periodicControlRadiusConst_def]
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) (by linarith : 30 ≤ 30 * D') 3]

/-- **Propositions C.1 & C.2**:
there exists `D' ≥ 1` such that `Q_tilde := periodicControlRadiusConst D' ≥ 1` satisfies both
the cut-off rapid stabilization estimates of Proposition C.1 and finite-time null controllability
`periodicClosedLoopFlow D' T 0 ya₀ T = 0` (and `= 0` for all `t ≥ T`) for every `T ∈ (0, 1)` and
every initial state `‖ya₀‖ ≤ exp(-Q_tilde / T^2)`. -/
theorem periodicClosedLoopFlow_propC1_and_propC2 :
    ∃ D' : ℝ, 1 ≤ D' ∧ 1 ≤ periodicControlRadiusConst D' ∧
      (∀ {lam : ℝ}, 2 * Real.pi ^ 2 < lam →
        let ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
        ρ ≤ 1 / 2 ∧ ‖modalFeedbackLaw lam‖ ≤ ρ⁻¹ ∧
        (∀ ya : StateSpaceH,
          |cutoffOp ρ (modalFeedbackLaw lam ya)| ≤ min 1 (Real.sqrt (2 * ‖ya‖))) ∧
        ∀ (s : ℝ) (ya₀ : StateSpaceH), ‖ya₀‖ < ρ ^ 3 →
          let F := fun ya : StateSpaceH ↦ cutoffOp ρ (modalFeedbackLaw lam ya)
          ∃ ya : ℝ → StateSpaceH,
            IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya t)) ya ∧
            (∀ ya' : ℝ → StateSpaceH,
              IsAllenCahnMildSolFrom s ya₀ (fun t ↦ F (ya' t)) ya' → Set.EqOn ya' ya (Ici s)) ∧
            ∀ t ≥ s, |F (ya t)| + ‖ya t‖ ≤
              Real.exp (D' * lam ^ (2 / 3 : ℝ)) * Real.exp (-lam * (t - s)) * ‖ya₀‖) ∧
      ∀ {T : ℝ}, 0 < T → T < 1 → ∀ {ya₀ : StateSpaceH},
        ‖ya₀‖ ≤ Real.exp (-periodicControlRadiusConst D' / T ^ 2) →
        periodicClosedLoopFlow D' T 0 ya₀ T = 0 ∧
          ∀ t ≥ T, periodicClosedLoopFlow D' T 0 ya₀ t = 0 := by
  obtain ⟨D', hD', hpropC1⟩ := cutoffFeedback_quantitative_stabilization
  have hQ_ge := one_le_periodicControlRadiusConst hD'
  refine ⟨D', hD', hQ_ge, hpropC1, fun {T} hT₀ hT₁ {ya₀} hya₀ ↦ ?_⟩
  let Q := 30 * D'; let Q_tilde := periodicControlRadiusConst D'
  let ya := periodicClosedLoopFlow D' T 0 ya₀
  have hD_pos : 0 < D' := zero_lt_one.trans_le hD'
  have hstep_bd : ∀ n : ℕ, ‖ya (dyadicTimeNode T n)‖ ≤
      Real.exp (-((4 : ℝ) ^ n - 1) * Q_tilde / T ^ 2) * ‖ya₀‖ := fun n ↦ by
    induction n with
    | zero =>
      simp only [dyadicTimeNode_zero, pow_zero, sub_self, neg_zero, zero_mul, zero_div,
        Real.exp_zero, one_mul, ya]; rw [periodicClosedLoopFlow_init hD' hT₀ hT₁ le_rfl ya₀]
    | succ n ih =>
      set lam := periodicFeedbackRate D' T n; set ρ := Real.exp (-D' * lam ^ (2 / 3 : ℝ))
      have hD_lam : D' * lam ^ (2 / 3 : ℝ) = Q ^ 3 * (4 : ℝ) ^ n / (30 * T ^ 2) := by
        rw [periodicFeedbackRate_rpow_two_thirds hD_pos hT₀ n]; dsimp only [Q]; ring
      have hρ3_lt : ‖ya (dyadicTimeNode T n)‖ < ρ ^ 3 := by
        have hya_le : ‖ya (dyadicTimeNode T n)‖ ≤ Real.exp (-((4 : ℝ) ^ n * Q_tilde / T ^ 2)) :=
          ih.trans ((mul_le_mul_of_nonneg_left hya₀ (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add]; congr 1; ring))
        have hexp_lt : -((4 : ℝ) ^ n * Q_tilde / T ^ 2) < -(3 * D' * lam ^ (2 / 3 : ℝ)) := by
          rw [mul_assoc 3 D' _, hD_lam, show Q_tilde = 7 * Q ^ 3 / 45 from rfl, ← sub_pos,
            show -(3 * (Q ^ 3 * (4 : ℝ) ^ n / (30 * T ^ 2))) -
              -((4 : ℝ) ^ n * (7 * Q ^ 3 / 45) / T ^ 2) =
              (1 / 18 : ℝ) * (Q ^ 3 * (4 : ℝ) ^ n / T ^ 2) by ring]; positivity
        rw [show ρ ^ 3 = Real.exp (-(3 * D' * lam ^ (2 / 3 : ℝ))) by
          dsimp only [ρ]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
        exact hya_le.trans_lt (Real.exp_lt_exp.mpr hexp_lt)
      obtain ⟨_, _, _, hstep_ex⟩ := hpropC1 (two_pi_sq_lt_periodicFeedbackRate hD' hT₀ hT₁ n)
      obtain ⟨ya_step, hstep_sol, _, hstep_decay⟩ :=
        hstep_ex (dyadicTimeNode T n) (ya (dyadicTimeNode T n)) hρ3_lt
      have hTn_le := dyadicTimeNode_mono hT₀.le (Nat.le_succ n)
      let F : StateSpaceH → ℝ := fun z ↦ cutoffOp ρ (modalFeedbackLaw lam z)
      have hya_on : IsAllenCahnMildSolOn (dyadicTimeNode T n) (dyadicTimeNode T (n + 1))
          (ya (dyadicTimeNode T n)) (fun τ ↦ F (ya τ)) ya :=
        (isAllenCahnMildSolOn_congr_control hTn_le ((ae_restrict_mem measurableSet_Ioo).mono
          fun τ hτ ↦ periodicCutoffFeedback_eq_of_Ioc hD_pos hT₀ n
            (Ioo_subset_Ioc_self hτ) (ya τ))).mp
          (((isAllenCahnMildSolFrom_def _ _ _ _).mp
            (periodicClosedLoopFlow_isSol hD' hT₀ hT₁ le_rfl ya₀) (dyadicTimeNode T (n + 1))
            (dyadicTimeNode_mem_Ico hT₀ (n + 1)).1).mono_Icc
              (dyadicTimeNode_mem_Ico hT₀ n).1 hTn_le le_rfl)
      obtain ⟨L_chi, hLchi_nn, hLchi⟩ := exists_cutoffOp_lipschitz
      have heq_next : ya (dyadicTimeNode T (n + 1)) = ya_step (dyadicTimeNode T (n + 1)) :=
        eqOn_allenCahnMildSolOn_lipschitzFeedback hTn_le (by positivity) F
          (cutoffModalFeedback_lipschitz hLchi_nn (Real.exp_pos _) hLchi lam) hya_on
          ((isAllenCahnMildSolFrom_def _ _ _ _).mp hstep_sol _ hTn_le) (right_mem_Icc.mpr hTn_le)
      have hexp_step : D' * lam ^ (2 / 3 : ℝ) -
          lam * (dyadicTimeNode T (n + 1) - dyadicTimeNode T n) =
          -((4 : ℝ) ^ (n + 1) - (4 : ℝ) ^ n) * Q_tilde / T ^ 2 := by
        have hpow : (2 : ℝ) ^ (3 * n) = (2 : ℝ) ^ n * (4 : ℝ) ^ n := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
        rw [hD_lam, dyadicTimeNode_succ_sub]; dsimp only [lam, Q_tilde, Q]
        rw [periodicFeedbackRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hT₀ h, hpow, pow_succ,
          pow_succ, periodicControlRadiusConst_def]
        field_simp [hT₀.ne', (by positivity : (2 : ℝ) ^ n ≠ 0)]; ring
      have hdec := (le_add_of_nonneg_left (abs_nonneg _)).trans
        (hstep_decay (dyadicTimeNode T (n + 1)) hTn_le)
      rw [← heq_next, ← Real.exp_add, neg_mul, ← sub_eq_add_neg,
        show periodicFeedbackRate D' T n = lam from rfl, hexp_step] at hdec
      exact hdec.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring))
  have hya_T : ya T = 0 := by
    have hlim_ya : Tendsto (fun n ↦ ya (dyadicTimeNode T n)) atTop (𝓝 (ya T)) :=
      ((periodicClosedLoopFlow_continuousOn hD' hT₀ hT₁ le_rfl ya₀) T hT₀.le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicTimeNode T)
          (Eventually.of_forall fun n ↦ (dyadicTimeNode_mem_Ico hT₀ n).1))
    refine tendsto_nhds_unique hlim_ya (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have h4 := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))
    have harg_lim :
        Tendsto (fun n : ℕ ↦ -((4 : ℝ) ^ n - 1) * Q_tilde / T ^ 2) atTop atBot :=
      (((tendsto_neg_atTop_atBot.comp h4).atBot_mul_const
        (zero_lt_one.trans_le hQ_ge)).atBot_mul_const (inv_pos.mpr (sq_pos_of_pos hT₀))).congr
        fun n ↦ by simp only [Function.comp_apply, div_eq_mul_inv]; ring
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hstep_bd <| by
      simpa only [Function.comp_apply, zero_mul] using
        (Real.tendsto_exp_atBot.comp harg_lim).mul_const ‖ya₀‖
  refine ⟨hya_T, fun t ht ↦ ?_⟩
  rw [← periodicClosedLoopFlow_cocycle hD' hT₀ hT₁ le_rfl hT₀.le ht ya₀,
    show periodicClosedLoopFlow D' T 0 ya₀ T = 0 from hya_T]
  exact periodicClosedLoopFlow_zero hD' hT₀ hT₁ hT₀.le ht

/-- **Proposition C.2 (`\label{main-th-null-control-ne}`, Finite-time null controllability
with periodic cut-off feedback)**: there exists `\tilde{Q} ≥ 1` and a `T`-periodic feedback law
`U : ℝ → \mathcal{H} → ℝ` such that for every `T ∈ (0, 1)` and initial state
`‖(y₀, a₀)‖_{\mathcal{H}} ≤ exp(-\tilde{Q} / T^2)`, the unique closed-loop mild solution satisfies
`ya(T) = 0` (and `ya(t) = 0` for all `t ≥ T`). -/
theorem exists_periodicCutoff_null_control_one_period :
    ∃ Q_tilde : ℝ, 1 ≤ Q_tilde ∧ ∃ D' : ℝ, 1 ≤ D' ∧ ∀ {T : ℝ}, 0 < T → T < 1 →
      IsTPeriodicFeedback T (periodicCutoffFeedback D' T) ∧
      ∀ {ya₀ : StateSpaceH}, ‖ya₀‖ ≤ Real.exp (-Q_tilde / T ^ 2) →
        ∃ ya : ℝ → StateSpaceH,
          IsAllenCahnMildSolFrom 0 ya₀ (fun τ ↦ periodicCutoffFeedback D' T τ (ya τ)) ya ∧
          (∀ ya' : ℝ → StateSpaceH, IsAllenCahnMildSolFrom 0 ya₀
            (fun τ ↦ periodicCutoffFeedback D' T τ (ya' τ)) ya' → Set.EqOn ya' ya (Ici 0)) ∧
          ya T = 0 ∧ ∀ t ≥ T, ya t = 0 := by
  obtain ⟨D', hD', hQ, _, hpropC2⟩ := periodicClosedLoopFlow_propC1_and_propC2
  exact ⟨periodicControlRadiusConst D', hQ, D', hD', fun {T} hT₀ hT₁ ↦
    ⟨isTPeriodicFeedback_periodicCutoffFeedback D' T, fun {ya₀} hya₀ ↦
      ⟨periodicClosedLoopFlow D' T 0 ya₀, periodicClosedLoopFlow_isSol hD' hT₀ hT₁ le_rfl ya₀,
        fun ya' hya' ↦ periodicClosedLoopFlow_unique hD' hT₀ hT₁ le_rfl hya',
        hpropC2 hT₀ hT₁ hya₀⟩⟩⟩

end Papers.arxiv_2607_03031
end
end
