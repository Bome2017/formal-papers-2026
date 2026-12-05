module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicAdvection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2603_15217.StructuredModel

/-!
# Section 3 (Part II) & Appendix A: Continuum Rescaling, Linear Rates & Fredholm Analysis

Formalization of the continuum grid rescaling, linear neighbouring transition rate specialization
(Section 3 and Subsection 3.1), and periodic Fredholm alternative with adjoint kernel analysis
(Appendix A) from Agostinelli, Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`):

1. **Continuum rescaling and Riemann-sum initial mass**: defines `gridCoord N n = n * N⁻¹`,
   proves convergence of open- and closed-endpoint Riemann sums to `∫ s in (0 : ℝ)..1, U s`
   (`tendsto_riemannSum_initialMass`, `tendsto_riemannSum_initialMass_closed`), and deduces
   uniform `O(1)` boundedness of the scaled initial mass `∑_{n=0}^N N⁻¹ U(n N⁻¹)` as `N → ∞`
   (`initialMass_scaled_bounded`).
2. **Linear neighbouring transition rates**: defines `linearKPlus`, `linearKMinus`, `linearBeta`,
   `linearRecruitLeft`, `linearRecruitRight`, and `linearInitProfile`, and proves endpoint
   vanishing, monotonicity, nonnegativity (`linearStructuredSol_nonneg`), and exact total-mass
   trajectories (`linearStructuredSol_totalMass_eq`, `linearStructuredSol_totalMass_eq_zero`).
3. **Appendix A periodic Fredholm alternative and adjoint kernel**: proves shift and operator
   adjoint identities (`appendixA_shift_adjoint`, `appendixA_operator_adjoint`), periodic
   solvability for constant forcing (`appendixA_fredholm_solvability`), the constant-vector
   inner product identity `⟪1, h⟫ = p * h` (`appendixA_inner_const_left`), and the adjoint
   kernel characterization via `(kMinus / kPlus) ^ n` (`appendixA_adjoint_kernel`).

## Main declarations

* Continuum rescaling and linear rates: `gridCoord`, `gridCoord_def`, `gridCoord_zero`,
  `gridCoord_self`, `gridCoord_mem_Icc`, `tendsto_riemannSum_initialMass`,
  `tendsto_riemannSum_initialMass_closed`, `initialMass_scaled_bounded`, `linearKPlus`,
  `linearKMinus`, `linearBeta`, `linearRecruitLeft`, `linearRecruitRight`, `linearInitProfile`,
  `linearKPlus_last`, `linearKPlus_antitone`, `linearKMinus_zero`, `linearKMinus_monotone`,
  `linearStructuredSol_totalMass_eq`, `linearStructuredSol_totalMass_eq_zero`,
  `linearStructuredSol_nonneg`.
* Fredholm alternative and adjoint kernel: `appendixA_shift_adjoint`,
  `appendixA_operator_adjoint`, `appendixA_fredholm_solvability`, `appendixA_inner_const_left`,
  `appendixA_adjoint_kernel`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`):
  - `\label{eq:definition of \cvar}`, `\label{eq:ICs slowly varying}`: `gridCoord`,
    `tendsto_riemannSum_initialMass`, `tendsto_riemannSum_initialMass_closed`,
    `initialMass_scaled_bounded`.
  - `\label{sec:numerical simulations}` (`\label{eq:linear_functions}`): `linearKPlus`,
    `linearKMinus`, `linearBeta`, `linearRecruitLeft`, `linearRecruitRight`, `linearInitProfile`,
    `linearKPlus_last`, `linearKPlus_antitone`, `linearKMinus_zero`, `linearKMinus_monotone`,
    `linearStructuredSol_totalMass_eq`, `linearStructuredSol_totalMass_eq_zero`,
    `linearStructuredSol_nonneg`.
  - `\label{app:FAT}` (`\label{eq:L operator}`, `\label{eq:adjoint operator}`):
    `appendixA_shift_adjoint`, `appendixA_operator_adjoint`, `appendixA_fredholm_solvability`,
    `appendixA_inner_const_left`, `appendixA_adjoint_kernel`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter MeasureTheory Metric Real Set
open scoped Nat NNReal Topology RealInnerProductSpace

/-! ## 1. Continuum Rescaling and Linear-Rate Model -/

section ContinuumAndLinearModel

/-- Rescaled continuum structure coordinate `s_n = n * N⁻¹` corresponding to discrete class
`n` out of `N`. -/
noncomputable def gridCoord (N n : ℕ) : ℝ := (n : ℝ) * (N : ℝ)⁻¹

/-- Definitional expansion of `gridCoord`. -/
theorem gridCoord_def (N n : ℕ) : gridCoord N n = (n : ℝ) * (N : ℝ)⁻¹ := by rfl

/-- Left endpoint value `gridCoord N 0 = 0`. -/
@[simp, grind =]
theorem gridCoord_zero (N : ℕ) : gridCoord N 0 = 0 := by
  simp [gridCoord_def]

/-- Right endpoint value `gridCoord N N = 1` for `N ≠ 0`. -/
@[simp, grind =]
theorem gridCoord_self {N : ℕ} (hN : N ≠ 0) : gridCoord N N = 1 := by
  simp [gridCoord_def, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hN)]

/-- Every rescaled grid coordinate `gridCoord N n` for `n ≤ N` lies in `[0, 1]`. -/
theorem gridCoord_mem_Icc {N n : ℕ} (hn : n ≤ N) : gridCoord N n ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    simp
  · refine ⟨mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr (Nat.cast_nonneg N)), ?_⟩
    have hle : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
    calc (n : ℝ) * (N : ℝ)⁻¹
      _ ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = 1 := mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hN)

/-- Convergence of uniform-mesh Riemann sums `(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, U (gridCoord N n)`
to `∫ s in (0 : ℝ)..1, U s` as `N → ∞` for any continuous profile `U` on `[0, 1]`. -/
theorem tendsto_riemannSum_initialMass {U : ℝ → ℝ} (hU : ContinuousOn U (Icc (0 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, U (gridCoord N n))
      atTop (𝓝 (∫ s in (0 : ℝ)..1, U s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn U (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hU
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (1 / δ))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_gt : max 1 (1 / δ) < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hN_gt)
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mp hN_pos.ne'
  have hinv_lt : (N : ℝ)⁻¹ < δ := by
    have h1d : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [inv_eq_one_div]
    exact (div_lt_comm₀ hδ hN_pos).mp h1d
  let a : ℕ → ℝ := gridCoord N
  have ha_step : ∀ k : ℕ, a (k + 1) - a k = (N : ℝ)⁻¹ := fun k ↦ by
    simp only [a, gridCoord_def, Nat.cast_add, Nat.cast_one]
    ring
  have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    linarith [ha_step k, inv_nonneg.mpr hN_pos.le]
  have hint : ∀ k < N, IntervalIntegrable U volume (a k) (a (k + 1)) := by
    intro k hk
    refine ContinuousOn.intervalIntegrable (hU.mono ?_)
    rw [uIcc_of_le (ha_le k)]
    exact Icc_subset_Icc (gridCoord_mem_Icc hk.le).1 (gridCoord_mem_Icc hk).2
  have hsum_int :
      ∑ k ∈ Finset.range N, ∫ s in a k..a (k + 1), U s = ∫ s in (0 : ℝ)..1, U s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    simp [a, gridCoord_self hN_ne]
  have hsum_riem : (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, U (a k) =
      ∑ k ∈ Finset.range N, ∫ s in a k..a (k + 1), U (a k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k]
  rw [Real.dist_eq, hsum_riem, ← hsum_int, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ k ∈ Finset.range N,
      ‖∫ s in a k..a (k + 1), (U (a k) - U s)‖ ≤ (N : ℝ)⁻¹ * (ε / 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ ε / 2) (ha_le k) ?_
      intervalIntegrable_const).trans ?_
    · filter_upwards with s hs
      have hs0 : 0 ≤ s := (gridCoord_mem_Icc hk.le).1.trans hs.1.le
      have hs1 : s ≤ 1 := hs.2.trans (gridCoord_mem_Icc hk).2
      have hdist : dist (a k) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
        have hle_inv : s - a k ≤ (N : ℝ)⁻¹ := by linarith [hs.2, ha_step k]
        exact lt_of_le_of_lt hle_inv hinv_lt
      simpa only [Real.norm_eq_abs, Real.dist_eq] using
        (hmod (a k) (gridCoord_mem_Icc hk.le) s ⟨hs0, hs1⟩ hdist).le
    · rw [intervalIntegral.integral_const, smul_eq_mul, ha_step k]
  calc ‖∑ k ∈ Finset.range N, ((∫ s in a k..a (k + 1), U (a k)) -
          ∫ s in a k..a (k + 1), U s)‖
    _ = ‖∑ k ∈ Finset.range N, ∫ s in a k..a (k + 1), (U (a k) - U s)‖ := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact (intervalIntegral.integral_sub intervalIntegrable_const
          (hint k (Finset.mem_range.mp hk))).symm
    _ ≤ ∑ k ∈ Finset.range N, ‖∫ s in a k..a (k + 1), (U (a k) - U s)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range N, (N : ℝ)⁻¹ * (ε / 2) := Finset.sum_le_sum hterm_le
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hN_pos.ne', one_mul]
    _ < ε := half_lt_self hε

/-- Convergence of closed-endpoint Riemann sums
`∑ n : Fin (N + 1), (N : ℝ)⁻¹ * U (gridCoord N n.val)` to `∫ s in (0 : ℝ)..1, U s` as `N → ∞`
for any continuous profile `U` on `[0, 1]`. -/
theorem tendsto_riemannSum_initialMass_closed {U : ℝ → ℝ}
    (hU : ContinuousOn U (Icc (0 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ ∑ n : Fin (N + 1), (N : ℝ)⁻¹ * U (gridCoord N n.val))
      atTop (𝓝 (∫ s in (0 : ℝ)..1, U s)) := by
  have htail : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * U 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using hinv.mul_const (U 1)
  have hsum : Tendsto
      (fun N : ℕ ↦ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, U (gridCoord N n)) + (N : ℝ)⁻¹ * U 1)
      atTop (𝓝 (∫ s in (0 : ℝ)..1, U s)) := by
    simpa only [add_zero] using (tendsto_riemannSum_initialMass hU).add htail
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : N ≠ 0 := by omega
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (N : ℝ)⁻¹ * U (gridCoord N n)),
    Finset.sum_range_succ, ← Finset.mul_sum, gridCoord_self hN_ne]

/-- For a discrete initial distribution scaled as `U_n = N⁻¹ * U (gridCoord N n)` from a
continuous profile `U` on `[0, 1]`, the closed Riemann sum converges to `∫ s in (0 : ℝ)..1, U s`
and hence remains uniformly bounded (`O(1)`) as `N → ∞`. -/
theorem initialMass_scaled_bounded {U : ℝ → ℝ} (hU : ContinuousOn U (Icc (0 : ℝ) 1)) :
    Tendsto (fun N : ℕ ↦ ∑ n : Fin (N + 1), (N : ℝ)⁻¹ * U (gridCoord N n.val))
        atTop (𝓝 (∫ s in (0 : ℝ)..1, U s)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
        |∑ n : Fin (N + 1), (N : ℝ)⁻¹ * U (gridCoord N n.val)| ≤ C := by
  have htend := tendsto_riemannSum_initialMass_closed hU
  refine ⟨htend, ?_⟩
  let f : ℕ → ℝ := fun N ↦ ∑ n : Fin (N + 1), (N : ℝ)⁻¹ * U (gridCoord N n.val)
  let L : ℝ := ∫ s in (0 : ℝ)..1, U s
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) 1 one_pos
  refine ⟨|L| + 1 + ∑ k ∈ Finset.range N₀, |f k|, by positivity, ?_⟩
  intro N
  change |f N| ≤ |L| + 1 + ∑ k ∈ Finset.range N₀, |f k|
  rcases le_or_gt N₀ N with hge | hlt
  · have hdist : dist (f N) L < 1 := hN₀ N hge
    rw [Real.dist_eq] at hdist
    have htri : |f N| ≤ |f N - L| + |L| := by
      have hadd := abs_add_le (f N - L) L
      rwa [sub_add_cancel] at hadd
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, |f k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  · have hle : |f N| ≤ ∑ k ∈ Finset.range N₀, |f k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k)) (Finset.mem_range.mpr hlt)
    have hpos : 0 ≤ |L| + 1 := by positivity
    linarith

/-- Linear forward transition rate `k_n^+(t) = kf * (1 - n / N)` for the numerical test
configuration. -/
noncomputable def linearKPlus (kf : ℝ) (N : ℕ) : ℕ → ℝ → ℝ :=
  fun n _ ↦ kf * (1 - (n : ℝ) / (N : ℝ))

/-- Definitional expansion of `linearKPlus`. -/
theorem linearKPlus_def (kf : ℝ) (N n : ℕ) (t : ℝ) :
    linearKPlus kf N n t = kf * (1 - (n : ℝ) / (N : ℝ)) := by rfl

/-- Evaluation of `linearKPlus`. -/
@[simp, grind =]
theorem linearKPlus_apply (kf : ℝ) (N n : ℕ) (t : ℝ) :
    linearKPlus kf N n t = kf * (1 - (n : ℝ) / (N : ℝ)) := by rfl

/-- Linear backward transition rate `k_n^-(t) = kb * (n / N)` for the numerical test
configuration. -/
noncomputable def linearKMinus (kb : ℝ) (N : ℕ) : ℕ → ℝ → ℝ :=
  fun n _ ↦ kb * ((n : ℝ) / (N : ℝ))

/-- Definitional expansion of `linearKMinus`. -/
theorem linearKMinus_def (kb : ℝ) (N n : ℕ) (t : ℝ) :
    linearKMinus kb N n t = kb * ((n : ℝ) / (N : ℝ)) := by rfl

/-- Evaluation of `linearKMinus`. -/
@[simp, grind =]
theorem linearKMinus_apply (kb : ℝ) (N n : ℕ) (t : ℝ) :
    linearKMinus kb N n t = kb * ((n : ℝ) / (N : ℝ)) := by rfl

/-- Constant removal rate `β_n(t) = γ` for the linear-rate test configuration. -/
def linearBeta (γ : ℝ) : ℕ → ℝ → ℝ :=
  fun _ _ ↦ γ

/-- Definitional expansion of `linearBeta`. -/
theorem linearBeta_def (γ : ℝ) (n : ℕ) (t : ℝ) :
    linearBeta γ n t = γ := by rfl

/-- Evaluation of `linearBeta`. -/
@[simp, grind =]
theorem linearBeta_apply (γ : ℝ) (n : ℕ) (t : ℝ) :
    linearBeta γ n t = γ := by rfl

/-- Constant left-endpoint recruitment rate `f(t) = 1 / 2` for the linear-rate test
configuration. -/
noncomputable def linearRecruitLeft : ℝ → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `linearRecruitLeft`. -/
theorem linearRecruitLeft_def (t : ℝ) :
    linearRecruitLeft t = 1 / 2 := by rfl

/-- Evaluation of `linearRecruitLeft`. -/
@[simp, grind =]
theorem linearRecruitLeft_apply (t : ℝ) :
    linearRecruitLeft t = 1 / 2 := by rfl

/-- Vanishing right-endpoint recruitment rate `g(t) = 0` for the linear-rate test
configuration. -/
def linearRecruitRight : ℝ → ℝ :=
  fun _ ↦ 0

/-- Definitional expansion of `linearRecruitRight`. -/
theorem linearRecruitRight_def (t : ℝ) :
    linearRecruitRight t = 0 := by rfl

/-- Evaluation of `linearRecruitRight`. -/
@[simp, grind =]
theorem linearRecruitRight_apply (t : ℝ) :
    linearRecruitRight t = 0 := by rfl

/-- Uniform initial population profile `U_n = N⁻¹` for the linear-rate test configuration. -/
noncomputable def linearInitProfile (N : ℕ) : ℕ → ℝ :=
  fun _ ↦ (N : ℝ)⁻¹

/-- Definitional expansion of `linearInitProfile`. -/
theorem linearInitProfile_def (N n : ℕ) :
    linearInitProfile N n = (N : ℝ)⁻¹ := by rfl

/-- Evaluation of `linearInitProfile`. -/
@[simp, grind =]
theorem linearInitProfile_apply (N n : ℕ) :
    linearInitProfile N n = (N : ℝ)⁻¹ := by rfl

/-- The linear forward transition rate vanishes at the upper boundary `n = N` (`N ≠ 0`). -/
theorem linearKPlus_last (kf : ℝ) {N : ℕ} (hN : N ≠ 0) (t : ℝ) :
    linearKPlus kf N N t = 0 := by
  simp [linearKPlus_apply, div_self ((Nat.cast_ne_zero (R := ℝ)).mpr hN)]

/-- When `0 ≤ kf`, the linear forward transition rate is antitone in the class index `n`. -/
theorem linearKPlus_antitone {kf : ℝ} (hkf : 0 ≤ kf) (N : ℕ) (t : ℝ) :
    Antitone (fun n : ℕ ↦ linearKPlus kf N n t) := by
  intro m n hmn
  simp only [linearKPlus_apply]
  have hdiv : (m : ℝ) / (N : ℝ) ≤ (n : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg N)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) hkf

/-- The linear backward transition rate vanishes at the lower boundary `n = 0`. -/
theorem linearKMinus_zero (kb : ℝ) (N : ℕ) (t : ℝ) :
    linearKMinus kb N 0 t = 0 := by
  simp [linearKMinus_apply]

/-- When `0 ≤ kb`, the linear backward transition rate is monotone in the class index `n`. -/
theorem linearKMinus_monotone {kb : ℝ} (hkb : 0 ≤ kb) (N : ℕ) (t : ℝ) :
    Monotone (fun n : ℕ ↦ linearKMinus kb N n t) := by
  intro m n hmn
  simp only [linearKMinus_apply]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) (Nat.cast_nonneg N)) hkb

private lemma linearInitProfile_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ n : Fin (N + 1), linearInitProfile N n.val = 1 + (N : ℝ)⁻¹ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [linearInitProfile_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul, mul_inv_cancel₀ hN_ne, one_mul]

private lemma eq_const_on_Icc_of_hasDerivAt_zero {T : ℝ} {y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t = y 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ y s • e₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hy_cont.smul continuousOn_const
  have hx_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt x 0 s := fun s hs ↦ by
    simpa only [zero_smul] using (hy_deriv s hs).smul_const e₀
  have hsum := ODE.sum_eq_const_of_sum_deriv_eq_zero hx_cont hx_deriv (fun _ _ ↦ by simp) t ht
  simpa [x, e₀] using hsum

/-- Exact closed-form exponential total mass trajectory for the linear-rate discrete structured
population model when `γ > 0`. -/
theorem linearStructuredSol_totalMass_eq (N : ℕ) (hN : 1 ≤ N) {kf kb γ T : ℝ} (hγ : 0 < γ)
    {u : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    (hu : IsDiscreteStructuredSol N (linearKPlus kf N) (linearKMinus kb N)
      (linearBeta γ) linearRecruitLeft linearRecruitRight (linearInitProfile N) T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ n : Fin (N + 1), u t n =
      1 / (2 * γ) + (1 + (N : ℝ)⁻¹ - 1 / (2 * γ)) * Real.exp (-γ * t) := by
  let M : ℝ → ℝ := fun s ↦ ∑ n : Fin (N + 1), u s n
  let c : ℝ := 1 / (2 * γ)
  let y : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * (M s - c)
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    have hcoord : ∀ n : Fin (N + 1), ContinuousOn (fun s ↦ u s n) (Icc 0 T) := fun n ↦
      (EuclideanSpace.proj n).continuous.comp_continuousOn
        ((isDiscreteStructuredSol_iff ..).mp hu).1
    change ContinuousOn (fun s ↦ ∑ n : Fin (N + 1), u s n) (Icc 0 T)
    fun_prop
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul (hM_cont.sub continuousOn_const)
  have hy_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt y 0 s := by
    intro s hs
    have hMs : HasDerivAt M (1 / 2 - γ * M s) s := by
      have hd := hasDerivAt_totalMass_discreteStructuredSol hu hs
      have hrhs : linearRecruitLeft s + linearRecruitRight s -
          ∑ n : Fin (N + 1), linearBeta γ n.val s * u s n = 1 / 2 - γ * M s := by
        simp only [linearRecruitLeft_apply, linearRecruitRight_apply, linearBeta_apply,
          ← Finset.mul_sum, M]
        ring
      rwa [hrhs] at hd
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (γ * r)) (γ * Real.exp (γ * s)) s := by
      have hid : HasDerivAt (fun r : ℝ ↦ γ * r) γ s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul γ
      simpa only [mul_comm (Real.exp (γ * s)) γ] using hid.exp
    have hprod := hexp.mul (hMs.sub_const c)
    have hzero : (γ * Real.exp (γ * s)) * (M s - c) +
        Real.exp (γ * s) * (1 / 2 - γ * M s) = 0 := by
      have hγc : γ * c = 1 / 2 := by dsimp [c]; field_simp
      calc (γ * Real.exp (γ * s)) * (M s - c) + Real.exp (γ * s) * (1 / 2 - γ * M s)
        _ = Real.exp (γ * s) * (1 / 2 - γ * c) := by ring
        _ = 0 := by rw [hγc, sub_self, mul_zero]
    rwa [hzero] at hprod
  have hy_eq : y t = y 0 := eq_const_on_Icc_of_hasDerivAt_zero hy_cont hy_deriv ht
  have hM0 : M 0 = 1 + (N : ℝ)⁻¹ := by
    dsimp [M]
    simp_rw [(isDiscreteStructuredSol_iff .. |>.mp hu).2.1]
    exact linearInitProfile_sum hN
  have hy0 : y 0 = 1 + (N : ℝ)⁻¹ - c := by
    simp [y, hM0]
  rw [hy0] at hy_eq
  calc M t
    _ = c + Real.exp (-γ * t) * y t := by
        dsimp [y]
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
          add_sub_cancel]
    _ = 1 / (2 * γ) + (1 + (N : ℝ)⁻¹ - 1 / (2 * γ)) * Real.exp (-γ * t) := by
        rw [hy_eq, mul_comm (Real.exp (-γ * t))]

/-- Exact linear total mass growth formula for the linear-rate discrete structured population
model when `γ = 0`. -/
theorem linearStructuredSol_totalMass_eq_zero (N : ℕ) (hN : 1 ≤ N) {kf kb T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    (hu : IsDiscreteStructuredSol N (linearKPlus kf N) (linearKMinus kb N)
      (linearBeta 0) linearRecruitLeft linearRecruitRight (linearInitProfile N) T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ n : Fin (N + 1), u t n = 1 + (N : ℝ)⁻¹ + t / 2 := by
  let M : ℝ → ℝ := fun s ↦ ∑ n : Fin (N + 1), u s n
  let y : ℝ → ℝ := fun s ↦ M s - (1 + (N : ℝ)⁻¹ + s / 2)
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    have hcoord : ∀ n : Fin (N + 1), ContinuousOn (fun s ↦ u s n) (Icc 0 T) := fun n ↦
      (EuclideanSpace.proj n).continuous.comp_continuousOn
        ((isDiscreteStructuredSol_iff ..).mp hu).1
    change ContinuousOn (fun s ↦ ∑ n : Fin (N + 1), u s n) (Icc 0 T)
    fun_prop
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    hM_cont.sub (Continuous.continuousOn (by fun_prop))
  have hy_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt y 0 s := by
    intro s hs
    have hMs : HasDerivAt M (1 / 2) s := by
      have hd := hasDerivAt_totalMass_discreteStructuredSol hu hs
      have hrhs : linearRecruitLeft s + linearRecruitRight s -
          ∑ n : Fin (N + 1), linearBeta 0 n.val s * u s n = 1 / 2 := by
        simp
      rwa [hrhs] at hd
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 + (N : ℝ)⁻¹ + r / 2) (1 / 2) s := by
      simpa only [zero_add, div_eq_mul_inv] using
        (hasDerivAt_const s (1 + (N : ℝ)⁻¹)).fun_add ((hasDerivAt_id' s).mul_const (2 : ℝ)⁻¹)
    simpa only [sub_self] using hMs.fun_sub hlin
  have hy_eq : y t = y 0 := eq_const_on_Icc_of_hasDerivAt_zero hy_cont hy_deriv ht
  have hM0 : M 0 = 1 + (N : ℝ)⁻¹ := by
    dsimp [M]
    simp_rw [(isDiscreteStructuredSol_iff .. |>.mp hu).2.1]
    exact linearInitProfile_sum hN
  have hy0 : y 0 = 0 := by simp [y, hM0]
  have hyt : y t = 0 := hy_eq.trans hy0
  dsimp [y, M] at hyt
  linarith

/-- Componentwise nonnegativity of solutions to the linear-rate discrete structured population
model when `kf ≥ 0` and `kb ≥ 0`. -/
theorem linearStructuredSol_nonneg (N : ℕ) (hN : 1 ≤ N) {kf kb γ T : ℝ}
    (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) {u : ℝ → EuclideanSpace ℝ (Fin (N + 1))}
    (hu : IsDiscreteStructuredSol N (linearKPlus kf N) (linearKMinus kb N)
      (linearBeta γ) linearRecruitLeft linearRecruitRight (linearInitProfile N) T u) :
    ∀ t ∈ Icc 0 T, ∀ n : Fin (N + 1), 0 ≤ u t n := by
  refine discreteStructuredSol_nonneg N (linearKPlus kf N) (linearKMinus kb N) (linearBeta γ)
    linearRecruitLeft linearRecruitRight (linearInitProfile N) hu
    (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const)
    (fun _ _ ↦ by simp only [linearInitProfile_apply]; positivity)
    (fun _ _ n hn ↦ ?_)
    (fun _ _ n _ ↦ by simp only [linearKMinus_apply]; positivity)
    (fun _ _ ↦ by simp only [linearRecruitLeft_apply]; norm_num)
    (fun _ _ ↦ by simp only [linearRecruitRight_apply]; exact le_rfl)
  simp only [linearKPlus_apply]
  exact mul_nonneg hkf
    (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hn)))

end ContinuumAndLinearModel

/-! ## 2. Appendix A: Periodic Fredholm Alternative and Adjoint Kernel Analysis -/

section AppendixAFredholm

/-- The Hilbert-space adjoint of the periodic forward cyclic shift on `EuclideanSpace ℂ (Fin p)`
coincides with the inverse cyclic shift. -/
theorem appendixA_shift_adjoint (p : ℕ) [NeZero p] :
    ContinuousLinearMap.adjoint (NumericalAnalysis.periodicShift ℂ p) =
      (NumericalAnalysis.periodicShiftIsometry ℂ p).symm.toContinuousLinearMap :=
  NumericalAnalysis.adjoint_periodicShift ℂ p

/-- Explicit formula for the Hilbert-space adjoint of the three-point periodic
advection-diffusion difference operator with real transition rates `kPlus` and `kMinus`. -/
theorem appendixA_operator_adjoint (p : ℕ) [NeZero p] (kPlus kMinus : ℝ) :
    ContinuousLinearMap.adjoint
        (NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus : ℂ) (kMinus : ℂ)) =
      (kMinus : ℂ) • (NumericalAnalysis.periodicShiftIsometry ℂ p).symm.toContinuousLinearMap -
        ((kPlus : ℂ) + (kMinus : ℂ)) • ContinuousLinearMap.id ℂ _ +
        (kPlus : ℂ) • NumericalAnalysis.periodicShift ℂ p := by
  simpa only [RCLike.star_def, Complex.conj_ofReal] using
    NumericalAnalysis.adjoint_periodicAdvDiffOp (p := p) (kPlus : ℂ) (kMinus : ℂ)

/-- Fredholm solvability criterion for constant forcing on `p`-periodic sequences: for `p ≥ 1`
and positive real transition rates `kPlus ≠ kMinus`, the equation `L v = h` admits a `p`-periodic
solution `v` if and only if `h = 0`. -/
theorem appendixA_fredholm_solvability (p : ℕ) [NeZero p] {kPlus kMinus : ℝ}
    (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus) (hne : kPlus ≠ kMinus) (h : ℝ) :
    (∃ v : EuclideanSpace ℝ (Fin p),
      NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus v =
        NumericalAnalysis.periodicConst ℝ p h) ↔ h = 0 :=
  NumericalAnalysis.periodicConst_mem_range_periodicAdvDiffOp_real_iff p hkPlus hkMinus hne h

/-- Inner product of the constant `1` vector with a constant forcing vector `h` on `Fin p`,
matching `⟨1, h[u]⟩ = p * h[u]`. -/
theorem appendixA_inner_const_left (p : ℕ) (h : ℝ) :
    inner ℝ (NumericalAnalysis.periodicConst ℝ p 1)
      (NumericalAnalysis.periodicConst ℝ p h) = (p : ℝ) * h := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin p,
      inner ℝ (NumericalAnalysis.periodicConst ℝ p 1 i)
        (NumericalAnalysis.periodicConst ℝ p h i) = h := fun i ↦ by
    rw [NumericalAnalysis.periodicConst_apply, NumericalAnalysis.periodicConst_apply,
      RCLike.inner_apply, map_one, mul_one]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Characterization of the kernel of the formal adjoint difference operator `L^*`: for `p ≥ 1`
and positive real rates `kPlus ≠ kMinus`, the kernel on `ℤ → ℝ` is spanned by `1` and
`n ↦ (kMinus / kPlus) ^ n`, while `(kMinus / kPlus) ^ p ≠ 1`, so on
`EuclideanSpace ℝ (Fin p)` the adjoint kernel is spanned by the constant vector `1`. -/
theorem appendixA_adjoint_kernel (p : ℕ) [NeZero p] {kPlus kMinus : ℝ}
    (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus) (hne : kPlus ≠ kMinus) :
    (∀ y : ℤ → ℝ, NumericalAnalysis.seqAdvDiffAdjoint kPlus kMinus y = 0 ↔
      ∃ A B : ℝ, ∀ n : ℤ, y n = A + B * (kMinus / kPlus) ^ n) ∧
    (kMinus / kPlus) ^ p ≠ 1 ∧
    LinearMap.ker (ContinuousLinearMap.adjoint
      (NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus) :
      EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) =
      Submodule.span ℝ {NumericalAnalysis.periodicConst ℝ p 1} := by
  have hpow : (kMinus / kPlus) ^ p ≠ 1 := by
    have hr_pos : 0 < kMinus / kPlus := div_pos hkMinus hkPlus
    have hr_ne : kMinus / kPlus ≠ 1 := fun hdiv ↦ hne ((div_eq_one_iff_eq hkPlus.ne').mp hdiv).symm
    exact fun hp ↦ hr_ne
      ((pow_left_inj₀ hr_pos.le zero_le_one (NeZero.ne p)).mp (hp.trans (one_pow p).symm))
  refine ⟨fun y ↦ ?_, hpow, ?_⟩
  · rw [funext_iff]
    exact NumericalAnalysis.seqAdvDiffAdjoint_eq_zero_iff_zpow hkPlus.ne' hkMinus.ne' hne y
  · refine NumericalAnalysis.ker_adjoint_periodicAdvDiffOp_eq_span hkPlus.ne' hkMinus.ne' ?_
    simpa only [star_trivial] using hpow

end AppendixAFredholm

end Papers.arxiv_2603_15217
