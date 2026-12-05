module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20859.JumperMartingales
public import Papers.arxiv_2606_20859.ShiftedLegendre

/-!
# Simple Legendre Jumper Martingale and Parameter Space Bounds

Formalizes Section 4 (`\label{sec:slj}`) and the single-degree parameter bounds of Section 7
(`\label{sec:state-space}`) of Hallberg Szabadváry (`arXiv:2606.20859v2`) under standard Lean
axioms:

1. **Simple Legendre Jumper betting function (`\label{eq:SimleLegendreJumper-bf}`)**:
   `sljBettingFun k ε p = 1 + ε * \widetilde{P}_k(p)`, exact equivalence with `sjBettingFun`
   at `k = 1` via `\tilde{ε} = 2ε` (`\label{eq:legendre-betting-function-k1}`), and unit-interval
   integral `∫_0^1 f_ε^{(k)}(p) dp = 1` for `k ≥ 1`.
2. **Exact non-negativity characterization and Section 4 parameter bounds**:
   Repaired per-degree iff `-1 / M_k ≤ ε ∧ ε ≤ -1 / m_k` (`sljBettingFun_nonneg_iff`),
   counterexamples to the misprinted second inequality `ε ≥ -1 / m_k` (`main.tex` line 234),
   universal degree-independent characterization `ε ∈ [-1, 1]` (`sljBettingFun_nonneg_forall_iff`,
   Section 7 `main.tex` line 615), and validity on `stdGrid = {-1/2, -1/4, 0, 1/4, 1/2}`.
3. **Simple Legendre Jumper martingale (`\label{alg:SLJ}`)**:
   `sljMartingale`, exact recovery `sljMartingale 1 stdGrid = sjMartingale sjGrid`, conformal test
   martingale validity (`isTestMartingale_sljMartingale`), and strict weight positivity.
4. **Degree-1 vs. Degree-2 moment-shift behavior (`main.tex` lines 257, 313, 369–375)**:
   Exact first- and second-moment expectation formulas, boundary-vs-center behavior for `k = 2`
   (including counterexamples to the `ε > 1` typo at `main.tex` line 313), and an explicit
   mean-`1/2` variance-shift trajectory separating `k = 1` from exponential growth at `k = 2`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory intervalIntegral

namespace Papers.arxiv_2606_20859

/-! ### 1. Simple Legendre Jumper betting function -/

/-- Simple Legendre Jumper betting function `f_ε^{(k)}(p) = 1 + ε \widetilde{P}_k(p)`
(`\label{eq:SimleLegendreJumper-bf}`). -/
@[expose] noncomputable def sljBettingFun (k : ℕ) (ε p : ℝ) : ℝ :=
  1 + ε * paperShiftedLegendre k p

/-- Definitional expansion of `sljBettingFun`. -/
theorem sljBettingFun_def (k : ℕ) (ε : ℝ) :
    sljBettingFun k ε = fun p ↦ 1 + ε * paperShiftedLegendre k p :=
  rfl

/-- Pointwise evaluation of `sljBettingFun`. -/
@[simp]
theorem sljBettingFun_apply (k : ℕ) (ε p : ℝ) :
    sljBettingFun k ε p = 1 + ε * paperShiftedLegendre k p :=
  rfl

/-- At `ε = 0`, the SLJ betting function is identically `1`. -/
theorem sljBettingFun_zero_param (k : ℕ) (p : ℝ) :
    sljBettingFun k 0 p = 1 := by
  simp

/-- Equivalence between the Simple Jumper betting function with `\tilde{ε} = 2ε` and the
degree-1 SLJ betting function (`\label{eq:legendre-betting-function-k1}`). -/
theorem sjBettingFun_two_mul_eq_sljBettingFun (ε p : ℝ) :
    sjBettingFun (2 * ε) p = sljBettingFun 1 ε p := by
  simp only [sjBettingFun_apply, sljBettingFun_apply, paperShiftedLegendre_one]
  ring

/-- Unit-interval integral `\int_0^1 f_ε^{(k)}(p)\,dp = 1` for every `k ≥ 1` and `ε ∈ ℝ`. -/
theorem integral_sljBettingFun {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    ∫ p in (0 : ℝ)..1, sljBettingFun k ε p = 1 := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun p : ℝ ↦ ε * paperShiftedLegendre k p) volume 0 1 :=
    ((continuous_const.mul (continuous_paperShiftedLegendre k)).intervalIntegrable 0 1)
  simp only [sljBettingFun_apply]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_paperShiftedLegendre_eq_zero hk]
  simp

/-! ### 2. Non-negativity bounds, Section 4 parameter bounds, and standard grid validity -/

/-- Exact per-degree non-negativity characterization (`main.tex` lines 234 and 611):
for `k ≥ 1`, `f_ε^{(k)}(p) ≥ 0` on `[0, 1]` iff `-1 / M_k ≤ ε ≤ -1 / m_k`. -/
theorem sljBettingFun_nonneg_iff {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sljBettingFun k ε p) ↔
      -1 / shiftedLegendreMax k ≤ ε ∧ ε ≤ -1 / shiftedLegendreMin k := by
  have hM : shiftedLegendreMax k = 1 := shiftedLegendreMax_eq_one k
  have hm_neg : shiftedLegendreMin k < 0 := shiftedLegendreMin_lt_zero hk
  constructor
  · intro hnn
    obtain ⟨pmax, hpmax, heqmax⟩ := exists_mem_Icc_eq_shiftedLegendreMax k
    obtain ⟨pmin, hpmin, heqmin⟩ := exists_mem_Icc_eq_shiftedLegendreMin k
    have h1 := hnn pmax hpmax
    have h2 := hnn pmin hpmin
    simp only [sljBettingFun_apply, heqmax, heqmin, hM] at h1 h2
    rw [hM]
    refine ⟨by linarith [show (-1 : ℝ) / 1 = -1 by norm_num], ?_⟩
    rw [le_div_iff_of_neg hm_neg]
    linarith
  · rintro ⟨hlo, hhi⟩ p hp
    rw [hM] at hlo
    rw [le_div_iff_of_neg hm_neg] at hhi
    have hge_min : shiftedLegendreMin k ≤ paperShiftedLegendre k p :=
      shiftedLegendreMin_le_paperShiftedLegendre k hp
    have hle_max : paperShiftedLegendre k p ≤ 1 := by
      rw [← hM]
      exact paperShiftedLegendre_le_shiftedLegendreMax k hp
    simp only [sljBettingFun_apply]
    rcases le_total 0 ε with hε0 | hε0
    · nlinarith
    · nlinarith

/-- Counterexample witness for `main.tex` line 234: `ε = 1 / 2 ∈ stdGrid` yields a valid
non-negative degree-1 betting function yet violates the printed inequality `ε ≥ -1 / m_1`. -/
theorem slj_nonneg_valid_param_violates_printed_bound :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sljBettingFun 1 (1 / 2) p) ∧
      ¬ (-1 / shiftedLegendreMin 1 ≤ (1 / 2 : ℝ)) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have h := abs_le.mp (abs_paperShiftedLegendre_le_one 1 hp)
    simp only [sljBettingFun_apply]
    linarith [h.1]
  · rw [shiftedLegendreMin_one]
    norm_num

/-- Counterexample witness for `main.tex` line 234: `ε = 2` satisfies the printed inequality
`ε ≥ -1 / m_1 = 1` yet fails non-negativity at `p = 0`. -/
theorem slj_nonneg_printed_bound_violates_nonneg :
    -1 / shiftedLegendreMin 1 ≤ (2 : ℝ) ∧ sljBettingFun 1 2 0 < 0 := by
  rw [shiftedLegendreMin_one, sljBettingFun_apply, paperShiftedLegendre_eval_zero]
  norm_num

/-- Universal degree-independent non-negativity characterization (`main.tex` line 615):
`f_ε^{(k)}(p) ≥ 0` for all `p ∈ [0, 1]` and all degrees `k` iff `ε ∈ [-1, 1]`. -/
theorem sljBettingFun_nonneg_forall_iff (ε : ℝ) :
    (∀ (k : ℕ) (p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ sljBettingFun k ε p) ↔
      ε ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · intro h
    have h1 := h 1 1 ⟨zero_le_one, le_rfl⟩
    have h0 := h 1 0 ⟨le_rfl, zero_le_one⟩
    simp only [sljBettingFun_apply, paperShiftedLegendre_eval_one,
      paperShiftedLegendre_eval_zero] at h1 h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩ k p hp
    have habs := abs_le.mp (abs_paperShiftedLegendre_le_one k hp)
    simp only [sljBettingFun_apply]
    rcases le_total 0 ε with hε0 | hε0
    · nlinarith
    · nlinarith

/-- `sljBettingFun k ε` is a valid betting function for every `k ≥ 1` and `ε ∈ [-1, 1]`. -/
theorem isBettingFunction_sljBettingFun {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε ∈ Set.Icc (-1 : ℝ) 1) :
    IsBettingFunction (sljBettingFun k ε) := by
  refine ⟨measurable_const.add (measurable_const.mul (measurable_paperShiftedLegendre k)),
    fun p hp ↦ (sljBettingFun_nonneg_forall_iff ε).mpr hε k p hp,
    (continuous_const.add (continuous_const.mul (continuous_paperShiftedLegendre k)))
      |>.intervalIntegrable 0 1,
    integral_sljBettingFun hk ε⟩

/-- Every element of `stdGrid = {-1/2, -1/4, 0, 1/4, 1/2}` yields a valid SLJ betting function
for every degree `k ≥ 1` (`main.tex` lines 236 and 617). -/
theorem isBettingFunction_sljBettingFun_of_mem_stdGrid {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε ∈ stdGrid) :
    IsBettingFunction (sljBettingFun k ε) :=
  isBettingFunction_sljBettingFun hk (stdGrid_subset_Icc (Finset.mem_coe.mpr hε))

/-! ### 3. Simple Legendre Jumper martingale (`\label{alg:SLJ}`) -/

/-- Simple Legendre Jumper martingale trajectory (`\label{alg:SLJ}`). -/
@[expose] noncomputable def sljMartingale (k : ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    ℝ :=
  jumperMartingale E (sljBettingFun k) J p n

/-- Definitional expansion of `sljMartingale`. -/
theorem sljMartingale_def (k : ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) :
    sljMartingale k E J p = jumperMartingale E (sljBettingFun k) J p :=
  rfl

/-- Pointwise evaluation of `sljMartingale`. -/
@[simp]
theorem sljMartingale_apply (k : ℕ) (E : Finset ℝ) (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    sljMartingale k E J p n = jumperMartingale E (sljBettingFun k) J p n :=
  rfl

private lemma jumperWeights_slj_one_eq_sj (J : ℝ) (p : ℕ → ℝ) (n : ℕ) (ε : ℝ) :
    jumperWeights stdGrid (sljBettingFun 1) J p n ε =
      jumperWeights sjGrid sjBettingFun J p n (2 * ε) := by
  induction n generalizing ε with
  | zero =>
    simp only [jumperWeights_zero, jumperInitWeights_apply, stdGrid_card, sjGrid_card]
  | succ n ih =>
    simp only [jumperWeights_succ, jumperStepWeights_apply, jumperJumpWeights_apply,
      stdGrid_card, sjGrid_card]
    have hsum : ∑ ε' ∈ stdGrid, jumperWeights stdGrid (sljBettingFun 1) J p n ε' =
        ∑ η ∈ sjGrid, jumperWeights sjGrid sjBettingFun J p n η := by
      simp only [sum_stdGrid, sum_sjGrid, ih]
      norm_num
    rw [ih ε, hsum, sjBettingFun_two_mul_eq_sljBettingFun]

/-- Exact equivalence (`main.tex` line 170): the Simple Legendre Jumper of degree `k = 1`
on `stdGrid` recovers the standard Simple Jumper (`\label{alg:SJ}`) on `sjGrid`. -/
theorem sljMartingale_one_eq_sjMartingale (J : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    sljMartingale 1 stdGrid J p n = sjMartingale sjGrid J p n := by
  simp only [sljMartingale_apply, sjMartingale_apply, jumperMartingale_apply,
    sum_stdGrid, sum_sjGrid, jumperWeights_slj_one_eq_sj]
  norm_num

/-- Under `IsIIDUniformUnit`, the Simple Legendre Jumper on `stdGrid` is a conformal test
martingale for every degree `k ≥ 1` and jumping rate `J ∈ [0, 1]`. -/
theorem isTestMartingale_sljMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJ0 : 0 ≤ J) (hJ1 : J ≤ 1)
    {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    (hX : IsIIDUniformUnit X ℱ P) :
    ProbabilityTheory.IsTestMartingale
      (fun n ω ↦ sljMartingale k stdGrid J (fun i ↦ X i ω) n) ℱ P :=
  isTestMartingale_jumperMartingale stdGrid_nonempty
    (fun _ hε ↦ isBettingFunction_sljBettingFun_of_mem_stdGrid hk hε) hJ0 hJ1 hX

/-- Strict positivity of the zero-expert weight `C_{n, 0}` and total SLJ wealth `S_n` when
`J ∈ (0, 1]` and all inputs `p_i` lie in `[0, 1]`. -/
theorem sljMartingale_pos {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    {p : ℕ → ℝ} {n : ℕ} (hp : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1) :
    0 < jumperWeights stdGrid (sljBettingFun k) J p n 0 ∧ 0 < sljMartingale k stdGrid J p n := by
  have hg : ∀ ε ∈ stdGrid, ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sljBettingFun k ε q :=
    fun _ hε _ hq ↦ (isBettingFunction_sljBettingFun_of_mem_stdGrid hk hε).nonneg hq
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [jumperWeights_zero, jumperInitWeights_apply, stdGrid_card]
      norm_num
    · rw [sljMartingale_apply, jumperMartingale_zero stdGrid_nonempty]
      exact zero_lt_one
  | succ n ih =>
    have hp_prev : ∀ i < n, p i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ hp i (Nat.lt_succ_of_lt hi)
    obtain ⟨hw0_pos, hsum_pos⟩ := ih hp_prev
    have hw_nn : ∀ ε ∈ stdGrid, 0 ≤ jumperWeights stdGrid (sljBettingFun k) J p (n + 1) ε :=
      fun _ hε ↦ jumperWeights_nonneg hg hJ0.le hJ1 hp hε
    have hw0_succ : 0 < jumperWeights stdGrid (sljBettingFun k) J p (n + 1) 0 := by
      simp only [jumperWeights_succ, jumperStepWeights_apply, jumperJumpWeights_apply,
        sljBettingFun_zero_param, mul_one, stdGrid_card]
      have h1 : 0 ≤ (1 - J) * jumperWeights stdGrid (sljBettingFun k) J p n 0 :=
        mul_nonneg (sub_nonneg.mpr hJ1) hw0_pos.le
      have h2 : 0 < J / (5 : ℝ) *
          ∑ e' ∈ stdGrid, jumperWeights stdGrid (sljBettingFun k) J p n e' :=
        mul_pos (by positivity) hsum_pos
      linarith
    refine ⟨hw0_succ, ?_⟩
    rw [sljMartingale_apply, jumperMartingale_apply]
    exact Finset.sum_pos' (fun ε hε ↦ hw_nn ε hε) ⟨0, zero_mem_stdGrid, hw0_succ⟩

/-! ### 4. Degree-1 vs. Degree-2 moment-shift behavior -/

/-- Degree-1 reflection symmetry (`main.tex` line 257): `f_ε^{(1)}(1 - p) = f_{-ε}^{(1)}(p)`
and `f_{-ε}^{(1)}(p) + f_ε^{(1)}(p) = 2`. -/
theorem sljBettingFun_one_symm (ε p : ℝ) :
    sljBettingFun 1 ε (1 - p) = sljBettingFun 1 (-ε) p ∧
      sljBettingFun 1 (-ε) p + sljBettingFun 1 ε p = 2 := by
  simp only [sljBettingFun_apply, paperShiftedLegendre_one]
  constructor <;> ring

/-- Degree-2 reflection symmetry (`main.tex` line 313): `f_ε^{(2)}(1 - p) = f_ε^{(2)}(p)`. -/
theorem sljBettingFun_two_symm (ε p : ℝ) :
    sljBettingFun 2 ε (1 - p) = sljBettingFun 2 ε p := by
  simp only [sljBettingFun_apply, paperShiftedLegendre_two]
  ring

/-- Boundary and midpoint evaluations of the degree-2 betting function (`main.tex` line 313):
`f_ε^{(2)}(0) = f_ε^{(2)}(1) = 1 + ε` and `f_ε^{(2)}(1/2) = 1 - ε/2`. -/
theorem sljBettingFun_two_endpoints_and_midpoint (ε : ℝ) :
    sljBettingFun 2 ε 0 = 1 + ε ∧
      sljBettingFun 2 ε 1 = 1 + ε ∧
      sljBettingFun 2 ε (1 / 2) = 1 - ε / 2 := by
  simp only [sljBettingFun_apply, paperShiftedLegendre_two]
  refine ⟨by ring, by ring, by ring⟩

/-- Repaired regime characterization for `k = 2` (`main.tex` line 313):
`f_ε^{(2)}` favors the boundaries `{0, 1}` over the center `1/2` iff `0 < ε`
(rather than `ε > 1`). -/
theorem sljBettingFun_two_boundary_gt_center_iff (ε : ℝ) :
    sljBettingFun 2 ε (1 / 2) < sljBettingFun 2 ε 0 ↔ 0 < ε := by
  obtain ⟨h0, _, hmid⟩ := sljBettingFun_two_endpoints_and_midpoint ε
  rw [h0, hmid]
  constructor <;> intro h <;> linarith

/-- Counterexample witness for `main.tex` line 313: `ε = 1 / 2 ∈ stdGrid` gives a valid degree-2
betting function favoring boundaries over `1/2` even though `¬ (1 < ε)`, while `ε = 3 > 1`
violates non-negativity at `p = 1/2`. -/
theorem slj_two_boundary_regime_witness :
    (IsBettingFunction (sljBettingFun 2 (1 / 2)) ∧
      sljBettingFun 2 (1 / 2) (1 / 2) < sljBettingFun 2 (1 / 2) 0 ∧
      ¬ ((1 : ℝ) < 1 / 2)) ∧
    ((1 : ℝ) < 3 ∧ sljBettingFun 2 3 (1 / 2) < 0) := by
  have hmem : (1 / 2 : ℝ) ∈ stdGrid :=
    mem_stdGrid_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨⟨isBettingFunction_sljBettingFun_of_mem_stdGrid (by norm_num) hmem,
    (sljBettingFun_two_boundary_gt_center_iff (1 / 2)).mpr (by norm_num),
    by norm_num⟩, ⟨by norm_num, ?_⟩⟩
  rw [(sljBettingFun_two_endpoints_and_midpoint 3).2.2]
  norm_num

/-- Expected single-step multiplier of `f_ε^{(1)}` under any probability measure `ν` on `ℝ`
with finite first moment: `∫ f_ε^{(1)} dν = 1 + ε (2 μ - 1)`. -/
theorem integral_sljBettingFun_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun p : ℝ ↦ p) ν) (ε : ℝ) :
    ∫ p, sljBettingFun 1 ε p ∂ν = 1 + ε * (2 * (∫ p, p ∂ν) - 1) := by
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const 1
  have h2 : Integrable (fun p : ℝ ↦ ε * (2 * p - 1)) ν :=
    ((hint.const_mul 2).sub (integrable_const 1)).const_mul ε
  simp only [sljBettingFun_apply, paperShiftedLegendre_one]
  rw [integral_add h1 h2, integral_const_mul, integral_sub (hint.const_mul 2) (integrable_const 1),
    integral_const_mul]
  simp

/-- Expected single-step multiplier of `f_ε^{(2)}` under any probability measure `ν` on `ℝ`
with finite second moment: `∫ f_ε^{(2)} dν = 1 + ε (6 E[(p - 1/2)^2] - 1/2)`. -/
theorem integral_sljBettingFun_two (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hint2 : Integrable (fun p : ℝ ↦ (p - 1 / 2) ^ 2) ν) (ε : ℝ) :
    ∫ p, sljBettingFun 2 ε p ∂ν =
      1 + ε * (6 * (∫ p, (p - 1 / 2) ^ 2 ∂ν) - 1 / 2) := by
  have hid : (fun p : ℝ ↦ paperShiftedLegendre 2 p) =
      fun p : ℝ ↦ 6 * (p - 1 / 2) ^ 2 - 1 / 2 := by
    ext p
    rw [paperShiftedLegendre_two]
    ring
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const 1
  have h2 : Integrable (fun p : ℝ ↦ ε * (6 * (p - 1 / 2) ^ 2 - 1 / 2)) ν :=
    ((hint2.const_mul 6).sub (integrable_const (1 / 2 : ℝ))).const_mul ε
  simp only [sljBettingFun_apply, hid]
  rw [integral_add h1 h2, integral_const_mul,
    integral_sub (hint2.const_mul 6) (integrable_const (1 / 2 : ℝ)), integral_const_mul]
  simp

/-- Explicit mean-`1/2` boundary-oscillating sequence `p_n = if Even n then 0 else 1`
illustrating Section 4 (`\label{fig:SLJ-k1-vs-k2}`): at `J = 0`, `sljMartingale 1 stdGrid 0 p n ≤ 1`
for all `n`, whereas `sljMartingale 2 stdGrid 0 p n ≥ (1 / 5) * (3 / 2)^n` grows exponentially. -/
theorem slj_variance_shift_power_witness (n : ℕ) :
    let p : ℕ → ℝ := fun i ↦ if Even i then 0 else 1
    sljMartingale 1 stdGrid 0 p n ≤ 1 ∧
      (1 / 5 : ℝ) * (3 / 2 : ℝ) ^ n ≤ sljMartingale 2 stdGrid 0 p n := by
  intro p
  have hw_zero_J : ∀ (k : ℕ) (m : ℕ) (ε : ℝ),
      jumperWeights stdGrid (sljBettingFun k) 0 p m ε =
        (1 / 5 : ℝ) * ∏ i ∈ Finset.range m, sljBettingFun k ε (p i) := by
    intro k m ε
    induction m with
    | zero =>
      simp only [jumperWeights_zero, jumperInitWeights_apply, stdGrid_card, Finset.range_zero,
        Finset.prod_empty, mul_one]
      norm_num
    | succ m ih =>
      simp only [jumperWeights_succ, jumperStepWeights_apply, jumperJumpWeights_apply,
        sub_zero, one_mul, zero_div, zero_mul, add_zero, ih, Finset.prod_range_succ]
      ring
  have hp2 : ∀ i : ℕ, sljBettingFun 2 (1 / 2) (p i) = 3 / 2 := by
    intro i
    dsimp [p]
    split_ifs <;> simp only [paperShiftedLegendre_two] <;> norm_num
  have hdeg2 : (1 / 5 : ℝ) * (3 / 2 : ℝ) ^ n ≤ sljMartingale 2 stdGrid 0 p n := by
    rw [sljMartingale_apply, jumperMartingale_apply]
    have hmem : (1 / 2 : ℝ) ∈ stdGrid :=
      mem_stdGrid_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hle : jumperWeights stdGrid (sljBettingFun 2) 0 p n (1 / 2) ≤
        ∑ ε ∈ stdGrid, jumperWeights stdGrid (sljBettingFun 2) 0 p n ε :=
      Finset.single_le_sum (fun ε hε ↦ jumperWeights_nonneg
        (fun _ hε' _ hq ↦
          (isBettingFunction_sljBettingFun_of_mem_stdGrid (by norm_num) hε').nonneg hq)
        le_rfl zero_le_one (fun i _ ↦ by dsimp [p]; split_ifs <;> constructor <;> norm_num) hε) hmem
    rw [hw_zero_J] at hle
    simp_rw [hp2, Finset.prod_const, Finset.card_range] at hle
    exact hle
  have hprod1 : ∀ (ε : ℝ) (hε : ε ∈ stdGrid) (m : ℕ),
      ∏ i ∈ Finset.range m, sljBettingFun 1 ε (p i) ≤ if Even m then 1 else 1 - ε := by
    intro ε hε m
    have hε_bound := stdGrid_subset_Icc_half (Finset.mem_coe.mpr hε)
    have hpair : ∀ i : ℕ, sljBettingFun 1 ε (p i) * sljBettingFun 1 ε (p (i + 1)) = 1 - ε ^ 2 := by
      intro i
      dsimp [p]
      rcases Nat.even_or_odd i with hev | hodd
      · have hodd' : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr (hev.add_one)
        simp only [hev, ↓reduceIte, hodd', paperShiftedLegendre_one]
        ring
      · have hev' : Even (i + 1) := hodd.add_one
        have hnot : ¬ Even i := Nat.not_even_iff_odd.mpr hodd
        simp only [hnot, ↓reduceIte, hev', paperShiftedLegendre_one]
        ring
    have hsq_le : 1 - ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε]
    have hsq_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith [hε_bound.1, hε_bound.2]
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [Finset.range_one, Finset.prod_singleton, p, Even.zero, ↓reduceIte,
        Nat.not_even_one, sljBettingFun_apply, paperShiftedLegendre_one]
      linarith
    | more m ih _ =>
      have hpar : Even (m + 2) ↔ Even m := by
        constructor <;> intro h <;> obtain ⟨k, hk⟩ := h
        · exact ⟨k - 1, by omega⟩
        · exact ⟨k + 1, by omega⟩
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc, hpair m]
      have hprod_nn : 0 ≤ ∏ i ∈ Finset.range m, sljBettingFun 1 ε (p i) :=
        Finset.prod_nonneg fun i _ ↦
          (isBettingFunction_sljBettingFun_of_mem_stdGrid le_rfl hε).nonneg
            (by dsimp [p]; split_ifs <;> constructor <;> norm_num)
      by_cases hm : Even m
      · have hm2 : Even (m + 2) := hpar.mpr hm
        simp only [hm, hm2, ↓reduceIte] at ih ⊢
        nlinarith
      · have hm2 : ¬ Even (m + 2) := fun h ↦ hm (hpar.mp h)
        simp only [hm, hm2, ↓reduceIte] at ih ⊢
        nlinarith
  have hdeg1 : sljMartingale 1 stdGrid 0 p n ≤ 1 := by
    rw [sljMartingale_apply, jumperMartingale_apply]
    by_cases hn : Even n
    · calc
        ∑ ε ∈ stdGrid, jumperWeights stdGrid (sljBettingFun 1) 0 p n ε
          ≤ ∑ _ε ∈ stdGrid, (1 / 5 : ℝ) := by
            refine Finset.sum_le_sum fun ε hε ↦ ?_
            rw [hw_zero_J]
            have h1 := hprod1 ε hε n
            simp only [hn, ↓reduceIte] at h1
            nlinarith
        _ = 1 := by
          rw [Finset.sum_const, stdGrid_card, nsmul_eq_mul]
          norm_num
    · calc
        ∑ ε ∈ stdGrid, jumperWeights stdGrid (sljBettingFun 1) 0 p n ε
          ≤ ∑ ε ∈ stdGrid, (1 / 5 : ℝ) * (1 - ε) := by
            refine Finset.sum_le_sum fun ε hε ↦ ?_
            rw [hw_zero_J]
            have h1 := hprod1 ε hε n
            simp only [hn, ↓reduceIte] at h1
            nlinarith
        _ = 1 := by
          simp only [sum_stdGrid]
          norm_num
  exact ⟨hdeg1, hdeg2⟩

end Papers.arxiv_2606_20859
