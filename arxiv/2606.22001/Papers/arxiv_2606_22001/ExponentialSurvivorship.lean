module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2606_22001.OpenGroupModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Generalized Exponential Survivorship and Canonical Reproductive Distributions

This module formalizes Section 3 (Subsections 3.1, 3.2, and 3.3) of Buescu, Elaydi, and Oliveira
(`arXiv:2606.22001v1`): the two-parameter generalized exponential survivorship family
$l_j = \exp(-\alpha ((j - 1)/(\omega - 1))^p)$, its geometric ($p = 1$), Gaussian ($p = 2$),
rectangular ($p \to \infty$), and singular ($p \to 0^+$) regimes, and the closed-form evolutionary
entropy formulas for canonical uniform, finite geometric, and infinite geometric reproductive
distributions.

## Main declarations

* `Papers.arxiv_2606_22001.expSurvivorship`, `Papers.arxiv_2606_22001.geomTransitionConst`,
  `Papers.arxiv_2606_22001.gaussianAlpha`, `Papers.arxiv_2606_22001.discreteHazard`:
  generalized exponential survivorship, constant geometric transition survivorship ($p = 1$),
  Gaussian life-expectancy scaling and linear discrete hazard ($p = 2$), and uniform convergence
  in the rectangular ($p \to \infty$) and singular ($p \to 0^+$) limits.
* `Papers.arxiv_2606_22001.windowLen`, `Papers.arxiv_2606_22001.windowMidpoint`,
  `Papers.arxiv_2606_22001.intervalEvolEntropy_of_const`: reproductive window length
  $n = D - A + 1$, midpoint $\mu = (A + D) / 2$, and uniform reproductive distribution entropy
  $H = \log n / \mu$.
* `Papers.arxiv_2606_22001.finiteGeomEntropyFormula`,
  `Papers.arxiv_2606_22001.intervalEvolEntropy_of_geom`: closed-form evolutionary entropy $H_n$
  for finite geometric reproductive distributions.
* `Papers.arxiv_2606_22001.infGeomDist`, `Papers.arxiv_2606_22001.infGeomGenTime`,
  `Papers.arxiv_2606_22001.infGeomShannon`, `Papers.arxiv_2606_22001.infGeomEntropyFormula`,
  `Papers.arxiv_2606_22001.infGeomShannon_div_infGeomGenTime`,
  `Papers.arxiv_2606_22001.openEvolEntropy_self_eq_infGeomEntropyFormula`,
  `Papers.arxiv_2606_22001.infGeom_tsum_evolEntropy_eq`: infinite geometric reproductive
  distribution and closed-form evolutionary entropy $H_\infty$ (for general scale $c > 0$).
* `Papers.arxiv_2606_22001.not_tendsto_expSurvivorship_one_exp_neg`,
  `Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_expSurvivorship_atTop`,
  `Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero`:
  birth-class discontinuity counterexample as $p \to 0^+$ and sharp stationary entropy limits.

## Source correspondence

* Section 3.1:
  `expSurvivorship`, `expSurvivorship_one`, `expSurvivorship_omega`, `geomTransitionConst`,
  `expSurvivorship_succ_div_p_one`, `cumSurvivorship_geomTransitionConst`, `gaussianAlpha`,
  `expSurvivorship_gaussian`, `gaussianTransition_div`, `discreteHazard`,
  `discreteHazard_gaussian`, `tendsto_rpow_ratio_atTop`, `tendsto_expSurvivorship_atTop`,
  `tendsto_uniform_expSurvivorship_atTop`, `tendsto_intervalEvolEntropy_expSurvivorship_atTop`.
* Section 3.2 (`\label{sub_canonical}`, Proposition 3.1 `\label{prop_uniform}`, Proposition 3.2
  `\label{prop_geometric}`, Proposition 3.3 `\label{eq_typeII_open_entropy_q_compact}`):
  `windowLen`, `windowMidpoint`, `intervalReprodDist_of_const`, `intervalGenTime_of_const`,
  `intervalShannonEntropy_of_const`, `intervalEvolEntropy_of_const`, `finiteGeomEntropyFormula`,
  `survMass_of_geom`, `intervalGenTime_of_geom`, `intervalShannonEntropy_of_geom`,
  `intervalEvolEntropy_of_geom`, `infGeomDist`, `infGeomGenTime`, `infGeomShannon`,
  `infGeomEntropyFormula`, `infGeomShannon_div_infGeomGenTime`,
  `openEvolEntropy_self_eq_infGeomEntropyFormula`, `infGeom_tsum_evolEntropy_eq`.
* Section 3.3 (`\label{eq_q_rho_lambda}` and singular limit / divergence analysis):
  `elWeight_expSurvivorship_p_one_add`, `tendsto_expSurvivorship_one_nhdsWithin_zero`,
  `not_tendsto_expSurvivorship_one_exp_neg`, `tendsto_expSurvivorship_nhdsWithin_zero`,
  `tendsto_uniform_expSurvivorship_nhdsWithin_zero`,
  `tendsto_elWeight_expSurvivorship_nhdsWithin_zero`,
  `tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero`, `not_summable_geom_of_one_le`,
  `not_summable_openGroupEl_of_one_le`.

## Formalization Notes

* Small-exponent limit (`evolutionary_entropy.tex:1475-1477, 1722-1739`, `arXiv:2606.22001v1`):
  the source states that $l_j \to e^{-\alpha}$ uniformly for all $j = 1, \dots, \omega$ as
  $p \to 0^+$. For $\alpha > 0$, $l_1(p) = 1$ for every $p > 0$ so $l_1(p) \not\to e^{-\alpha}$
  (`not_tendsto_expSurvivorship_one_exp_neg`). Uniform convergence $l_j \to e^{-\alpha}$ holds on
  $2 \le j \le \omega$ (`tendsto_uniform_expSurvivorship_nhdsWithin_zero`), giving convergence to
  the uniform entropy $\log n / \mu$ for reproductive intervals $2 \le A \le D \le \omega$
  (`tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_22001

open Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 3.1: Generalized exponential survivorship model -/

/-- Generalized exponential survivorship $l_j = \exp(-\alpha ((j - 1) / (\omega - 1))^p)$. -/
def expSurvivorship (ω : ℕ) (α p : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-α * (((j : ℝ) - 1) / ((ω : ℝ) - 1)) ^ p)

theorem expSurvivorship_def (ω : ℕ) (α p : ℝ) (j : ℕ) :
    expSurvivorship ω α p j = Real.exp (-α * (((j : ℝ) - 1) / ((ω : ℝ) - 1)) ^ p) := by rfl

/-- Boundary normalization at birth ($j = 1$): $l_1 = 1$ for every $p > 0$. -/
@[simp, grind =] theorem expSurvivorship_one (ω : ℕ) (α : ℝ) {p : ℝ} (hp : 0 < p) :
    expSurvivorship ω α p 1 = 1 := by
  rw [expSurvivorship_def]; simp [Real.zero_rpow (ne_of_gt hp)]

/-- Boundary normalization at maximum age ($j = \omega > 1$): $l_\omega = e^{-\alpha}$. -/
@[simp, grind =] theorem expSurvivorship_omega {ω : ℕ} (hω : 1 < ω) (α p : ℝ) :
    expSurvivorship ω α p ω = Real.exp (-α) := by
  have hω1 : ((ω : ℝ) - 1) ≠ 0 := by linarith [(Nat.one_lt_cast.mpr hω : (1 : ℝ) < (ω : ℝ))]
  rw [expSurvivorship_def, div_self hω1, Real.one_rpow, mul_one]

/-- Every generalized exponential survivorship weight $l_j$ is strictly positive. -/
theorem expSurvivorship_pos (ω : ℕ) (α p : ℝ) (j : ℕ) : 0 < expSurvivorship ω α p j :=
  Real.exp_pos _

/-- For $p = 1$, $l_j = \exp(-\alpha (j - 1) / (\omega - 1))$. -/
theorem expSurvivorship_p_one (ω : ℕ) (α : ℝ) (j : ℕ) :
    expSurvivorship ω α 1 j = Real.exp (-α * ((j : ℝ) - 1) / ((ω : ℝ) - 1)) := by
  rw [expSurvivorship_def, Real.rpow_one, mul_div_assoc]

/-- The constant transition survivorship $\rho = \exp(-\alpha / (\omega - 1))$ for $p = 1$. -/
def geomTransitionConst (ω : ℕ) (α : ℝ) : ℝ := Real.exp (-α / ((ω : ℝ) - 1))

@[simp, grind =] theorem geomTransitionConst_def (ω : ℕ) (α : ℝ) :
    geomTransitionConst ω α = Real.exp (-α / ((ω : ℝ) - 1)) := by rfl

/-- Constant transition survivorship in the $p = 1$ geometric regime:
$s_j = l_{j+1} / l_j = \rho$. -/
theorem expSurvivorship_succ_div_p_one (ω : ℕ) (α : ℝ) (j : ℕ) :
    expSurvivorship ω α 1 (j + 1) / expSurvivorship ω α 1 j = geomTransitionConst ω α := by
  rw [expSurvivorship_p_one, expSurvivorship_p_one, geomTransitionConst_def, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- Cumulative survivorship generated by constant transition survivorship $\rho$ coincides with
`expSurvivorship ω α 1 j` for all $j \ge 1$. -/
theorem cumSurvivorship_geomTransitionConst (ω : ℕ) (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    cumSurvivorship (fun _ ↦ geomTransitionConst ω α) j = expSurvivorship ω α 1 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => rw [Nat.add_zero, cumSurvivorship_one, expSurvivorship_p_one]; simp
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    rw [← Nat.add_assoc, cumSurvivorship_succ _ hk1, ih hk1,
      ← expSurvivorship_succ_div_p_one ω α (1 + k),
      mul_div_cancel₀ _ (ne_of_gt (expSurvivorship_pos ω α 1 (1 + k)))]

/-- Scale parameter $\alpha = \pi (\omega - 1)^2 / (4 e_0^2)$ for Gaussian survivorship. -/
def gaussianAlpha (ω : ℕ) (e₀ : ℝ) : ℝ := Real.pi * ((ω : ℝ) - 1) ^ 2 / (4 * e₀ ^ 2)

@[simp, grind =] theorem gaussianAlpha_def (ω : ℕ) (e₀ : ℝ) :
    gaussianAlpha ω e₀ = Real.pi * ((ω : ℝ) - 1) ^ 2 / (4 * e₀ ^ 2) := by rfl

/-- Gaussian survivorship ($p = 2$, $\omega > 1$): $l_j = \exp(-(\pi / (4 e_0^2)) (j - 1)^2)$. -/
theorem expSurvivorship_gaussian {ω : ℕ} (hω : 1 < ω) (e₀ : ℝ) (j : ℕ) :
    expSurvivorship ω (gaussianAlpha ω e₀) 2 j =
      Real.exp (-(Real.pi / (4 * e₀ ^ 2)) * ((j : ℝ) - 1) ^ 2) := by
  have hω1 : ((ω : ℝ) - 1) ≠ 0 := by linarith [(Nat.one_lt_cast.mpr hω : (1 : ℝ) < (ω : ℝ))]
  rw [expSurvivorship_def, gaussianAlpha_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, div_pow]
  congr 1; field_simp [hω1]

/-- Transition survivorship $s_j = l_{j+1} / l_j = \exp(-(\pi / (4 e_0^2)) (2 j - 1))$ ($p = 2$). -/
theorem gaussianTransition_div {ω : ℕ} (hω : 1 < ω) (e₀ : ℝ) (j : ℕ) :
    expSurvivorship ω (gaussianAlpha ω e₀) 2 (j + 1) /
        expSurvivorship ω (gaussianAlpha ω e₀) 2 j =
      Real.exp (-(Real.pi / (4 * e₀ ^ 2)) * (2 * (j : ℝ) - 1)) := by
  rw [expSurvivorship_gaussian hω, expSurvivorship_gaussian hω, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- The discrete hazard $h_j = -\log s_j$ associated with transition survivorships $s$. -/
def discreteHazard (s : ℕ → ℝ) (j : ℕ) : ℝ := -Real.log (s j)

@[simp, grind =] theorem discreteHazard_def (s : ℕ → ℝ) (j : ℕ) :
    discreteHazard s j = -Real.log (s j) := by rfl

/-- Linear discrete hazard $h_j = (\pi / (4 e_0^2)) (2 j - 1)$ in the Gaussian regime ($p = 2$). -/
theorem discreteHazard_gaussian {ω : ℕ} (hω : 1 < ω) (e₀ : ℝ) (j : ℕ) :
    discreteHazard (fun k ↦ expSurvivorship ω (gaussianAlpha ω e₀) 2 (k + 1) /
      expSurvivorship ω (gaussianAlpha ω e₀) 2 k) j =
      (Real.pi / (4 * e₀ ^ 2)) * (2 * (j : ℝ) - 1) := by
  rw [discreteHazard_def, gaussianTransition_div hω, Real.log_exp]; ring

private lemma tendsto_rpow_atTop_of_nonneg_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun p : ℝ ↦ r ^ p) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (Real.zero_rpow (ne_of_gt hp)).symm
  · have hmul : Tendsto (fun p : ℝ ↦ Real.log r * p) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (Real.log_neg hr_pos hr1) tendsto_id
    exact (Real.tendsto_exp_atBot.comp hmul).congr fun p ↦ by simp [Real.rpow_def_of_pos hr_pos]

/-- For every $1 \le j < \omega$, $((j - 1) / (\omega - 1))^p \to 0$ as $p \to \infty$. -/
theorem tendsto_rpow_ratio_atTop {ω j : ℕ} (hj1 : 1 ≤ j) (hjω : j < ω) :
    Tendsto (fun p : ℝ ↦ (((j : ℝ) - 1) / ((ω : ℝ) - 1)) ^ p) atTop (𝓝 0) := by
  have hj_ge : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
  have hj_lt : (j : ℝ) < (ω : ℝ) := Nat.cast_lt.mpr hjω
  have hω_pos : 0 < (ω : ℝ) - 1 := by linarith
  refine tendsto_rpow_atTop_of_nonneg_of_lt_one (div_nonneg (by linarith) (le_of_lt hω_pos)) ?_
  rw [div_lt_one hω_pos]; linarith

/-- Rectangular survivorship limit ($p \to \infty$): for $1 \le j < \omega$, $l_j \to 1$. -/
theorem tendsto_expSurvivorship_atTop {ω j : ℕ} (α : ℝ) (hj1 : 1 ≤ j) (hjω : j < ω) :
    Tendsto (fun p : ℝ ↦ expSurvivorship ω α p j) atTop (𝓝 1) := by
  have hmul : Tendsto (fun p : ℝ ↦ -α * (((j : ℝ) - 1) / ((ω : ℝ) - 1)) ^ p) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_ratio_atTop hj1 hjω).const_mul (-α)
  simpa [Function.comp_def, expSurvivorship_def] using (Real.continuous_exp.tendsto 0).comp hmul

/-- Uniform convergence $l_j \to 1$ on $j \in \{1, \dots, \omega - 1\}$ as $p \to \infty$. -/
theorem tendsto_uniform_expSurvivorship_atTop (ω : ℕ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop, ∀ j ∈ Finset.Ico 1 ω, |expSurvivorship ω α p j - 1| < ε := by
  rw [Finset.eventually_all]; intro j hj; rw [Finset.mem_Ico] at hj
  exact (Metric.tendsto_nhds.mp (tendsto_expSurvivorship_atTop α hj.1 hj.2)) ε hε

/-! ### Section 3.2: Canonical reproductive distributions -/

/-- Reproductive window length $n = D - A + 1$ for $[A, D]$. -/
def windowLen (A D : ℕ) : ℕ := D - A + 1

@[simp, grind =] theorem windowLen_def (A D : ℕ) : windowLen A D = D - A + 1 := by rfl

@[grind =] theorem windowLen_self (A : ℕ) : windowLen A A = 1 := by simp [windowLen]

/-- `windowLen A D` is strictly positive. -/
theorem windowLen_pos (A D : ℕ) : 0 < windowLen A D := by unfold windowLen; omega

/-- For $A \le D$, `(Finset.Icc A D).card = windowLen A D`. -/
theorem card_Icc_eq_windowLen {A D : ℕ} (hAD : A ≤ D) :
    (Finset.Icc A D).card = windowLen A D := by rw [Nat.card_Icc, windowLen]; omega

/-- Real cast of `windowLen A D` when $A \le D$. -/
theorem cast_windowLen {A D : ℕ} (hAD : A ≤ D) :
    (windowLen A D : ℝ) = (D : ℝ) - (A : ℝ) + 1 := by
  rw [windowLen_def, Nat.cast_add, Nat.cast_sub hAD, Nat.cast_one]

/-- Midpoint $\mu = (A + D) / 2$ of the reproductive interval $[A, D]$. -/
def windowMidpoint (A D : ℕ) : ℝ := ((A : ℝ) + (D : ℝ)) / 2

@[simp, grind =] theorem windowMidpoint_def (A D : ℕ) :
    windowMidpoint A D = ((A : ℝ) + (D : ℝ)) / 2 := by rfl

/-- When $A \ge 1$, `windowMidpoint A D` is strictly positive. -/
theorem windowMidpoint_pos {A D : ℕ} (hA : 1 ≤ A) : 0 < windowMidpoint A D := by
  rw [windowMidpoint_def]
  linarith [(Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (A : ℝ)), Nat.cast_nonneg (α := ℝ) D]

/-- Reindexing of a sum over `Finset.Icc A D` ($A \le D$) to `Finset.range (windowLen A D)`. -/
theorem sum_Icc_eq_sum_range_windowLen {A D : ℕ} (hAD : A ≤ D) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc A D, f j) = ∑ k ∈ Finset.range (windowLen A D), f (A + k) := by
  symm
  refine Finset.sum_nbij (fun k ↦ A + k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range, windowLen_def] at hk; rw [Finset.mem_Icc]; omega
  · dsimp only at h; omega
  · rw [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨j - A, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_range, windowLen_def]; omega

private lemma sum_Icc_cast_eq_windowMidpoint_mul {A D : ℕ} (hAD : A ≤ D) :
    (∑ j ∈ Finset.Icc A D, (j : ℝ)) = windowMidpoint A D * (windowLen A D : ℝ) := by
  rw [sum_Icc_eq_sum_range_windowLen hAD, windowMidpoint_def, cast_windowLen hAD]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAD; clear hAD
  have hlen : windowLen A (A + k) = k + 1 := by unfold windowLen; omega
  rw [hlen]; clear hlen
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- For constant survivorship weights $\ell_j = c$ on $[A, D]$ ($A \le D$), $S = c n$. -/
theorem survMass_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ} (hAD : A ≤ D)
    (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) :
    survMass ell A D = c * (windowLen A D : ℝ) := by
  rw [survMass_def, Finset.sum_congr rfl hconst, Finset.sum_const, card_Icc_eq_windowLen hAD,
    nsmul_eq_mul, mul_comm]

/-- For unit survivorship weights $\ell_j = 1$ on $[A, D]$ ($A \le D$), $S = n$. -/
theorem survMass_const_one {A D : ℕ} (hAD : A ≤ D) :
    survMass (fun _ ↦ (1 : ℝ)) A D = (windowLen A D : ℝ) := by
  simpa using survMass_of_const (ell := fun _ ↦ (1 : ℝ)) (c := 1) hAD (fun _ _ ↦ rfl)

/-- For constant survivorship weights $\ell_j = c$ on $[A, D]$ ($A \le D$), $M = c \mu n$. -/
theorem firstMoment_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ} (hAD : A ≤ D)
    (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) :
    firstMoment ell A D = c * (windowMidpoint A D * (windowLen A D : ℝ)) := by
  have hcongr : (∑ j ∈ Finset.Icc A D, (j : ℝ) * ell j) =
      (∑ j ∈ Finset.Icc A D, (j : ℝ)) * c := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦ by rw [hconst j hj]
  rw [firstMoment_def, hcongr, sum_Icc_cast_eq_windowMidpoint_mul hAD, mul_comm]

/-- For unit survivorship weights $\ell_j = 1$ on $[A, D]$ ($A \le D$), $M = \mu n$. -/
theorem firstMoment_const_one {A D : ℕ} (hAD : A ≤ D) :
    firstMoment (fun _ ↦ (1 : ℝ)) A D = windowMidpoint A D * (windowLen A D : ℝ) := by
  simpa using firstMoment_of_const (ell := fun _ ↦ (1 : ℝ)) (c := 1) hAD (fun _ _ ↦ rfl)

/-- For unit survivorship weights $\ell_j = 1$ on $[A, D]$, $C = 0$. -/
@[simp, grind =] theorem logDispersion_const_one (A D : ℕ) :
    logDispersion (fun _ ↦ (1 : ℝ)) A D = 0 := by rw [logDispersion_def]; simp

/-- Constant positive survivorship weights $\ell_j = c > 0$ on $[A, D]$ ($A \le D$) induce the
uniform reproductive distribution $p_j = 1 / n$. -/
theorem intervalReprodDist_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ} (hAD : A ≤ D) (hc : 0 < c)
    (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) {j : ℕ} (hj : j ∈ Finset.Icc A D) :
    intervalReprodDist ell A D j = 1 / (windowLen A D : ℝ) := by
  rw [intervalReprodDist_of_mem ell hj, hconst j hj, survMass_of_const hAD hconst]
  field_simp [ne_of_gt hc]

/-- Under constant positive survivorship weights $\ell_j = c > 0$ on $[A, D]$ ($A \le D$),
the generation time is $T = \mu = (A + D) / 2$. -/
theorem intervalGenTime_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ} (hAD : A ≤ D) (hc : 0 < c)
    (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) :
    intervalGenTime ell A D = windowMidpoint A D := by
  have hn : (windowLen A D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (windowLen_pos A D))
  rw [intervalGenTime_def, firstMoment_of_const hAD hconst, survMass_of_const hAD hconst]
  field_simp [ne_of_gt hc, hn]

/-- Under constant positive survivorship weights $\ell_j = c > 0$ on $[A, D]$ ($A \le D$),
the Shannon entropy is $\Psi = \log n = \log (D - A + 1)$. -/
theorem intervalShannonEntropy_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ} (hAD : A ≤ D)
    (hc : 0 < c) (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) :
    intervalShannonEntropy ell A D = Real.log (windowLen A D : ℝ) := by
  have hn : (windowLen A D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (windowLen_pos A D))
  have hterm : ∀ j ∈ Finset.Icc A D,
      (ell j / survMass ell A D) * Real.log (ell j / survMass ell A D) =
        -(Real.log (windowLen A D : ℝ) / (windowLen A D : ℝ)) := by
    intro j hj
    have hp : ell j / survMass ell A D = 1 / (windowLen A D : ℝ) := by
      rw [← intervalReprodDist_of_mem ell hj, intervalReprodDist_of_const hAD hc hconst hj]
    rw [hp, one_div, Real.log_inv]; ring
  rw [intervalShannonEntropy_def, Finset.sum_congr rfl hterm, Finset.sum_const,
    card_Icc_eq_windowLen hAD, nsmul_eq_mul]; field_simp [hn]

/-- Uniform reproductive distribution evolutionary entropy: for constant positive survivorship
weights $\ell_j = c > 0$ on $[A, D]$ ($A \le D$), $H = \log n / \mu$. -/
theorem intervalEvolEntropy_of_const {ell : ℕ → ℝ} {A D : ℕ} {c : ℝ} (hAD : A ≤ D)
    (hc : 0 < c) (hconst : ∀ j ∈ Finset.Icc A D, ell j = c) :
    intervalEvolEntropy ell A D = Real.log (windowLen A D : ℝ) / windowMidpoint A D := by
  have hS_pos : 0 < survMass ell A D := by
    rw [survMass_of_const hAD hconst]; exact mul_pos hc (Nat.cast_pos.mpr (windowLen_pos A D))
  rw [← intervalShannonEntropy_div_intervalGenTime_eq hS_pos,
    intervalShannonEntropy_of_const hAD hc hconst, intervalGenTime_of_const hAD hc hconst]

/-- Closed-form evolutionary entropy formula $H_n$ for a finite geometric reproductive distribution
with ratio $q$ on $[A, D]$ of length $n = D - A + 1$. -/
def finiteGeomEntropyFormula (A n : ℕ) (q : ℝ) : ℝ :=
  (-Real.log q * (q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n)) +
      Real.log ((1 - q ^ n) / (1 - q))) /
    ((A : ℝ) + q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n))

theorem finiteGeomEntropyFormula_def (A n : ℕ) (q : ℝ) :
    finiteGeomEntropyFormula A n q =
      (-Real.log q * (q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n)) +
          Real.log ((1 - q ^ n) / (1 - q))) /
        ((A : ℝ) + q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n)) := by rfl

private lemma sum_range_geom_eq (n : ℕ) {q : ℝ} (hq : q ≠ 1) :
    (∑ k ∈ Finset.range n, q ^ k) = (1 - q ^ n) / (1 - q) := by
  rw [geom_sum_eq hq, show q ^ n - 1 = -(1 - q ^ n) by ring,
    show q - 1 = -(1 - q) by ring, neg_div_neg_eq]

private lemma sum_range_mul_geom_mul_sq (n : ℕ) (q : ℝ) :
    (∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) * (1 - q) ^ 2 =
      q * (1 - q ^ n) - (n : ℝ) * q ^ n * (1 - q) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; push_cast; ring

private lemma sum_range_mul_geom_div {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) / ((1 - q ^ n) / (1 - q)) =
      q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qn : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  have h1q_ne : 1 - q ≠ 0 := ne_of_gt h1q
  have h1qn_ne : 1 - q ^ n ≠ 0 := ne_of_gt h1qn
  rw [div_eq_iff (ne_of_gt (div_pos h1qn h1q))]
  apply mul_right_cancel₀ h1q_ne; apply mul_right_cancel₀ h1qn_ne
  calc
    (∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) * (1 - q) * (1 - q ^ n)
        = (∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) * (1 - q) ^ 2 * ((1 - q ^ n) / (1 - q)) := by
      field_simp [h1q_ne]
    _ = (q * (1 - q ^ n) - (n : ℝ) * q ^ n * (1 - q)) * ((1 - q ^ n) / (1 - q)) := by
      rw [sum_range_mul_geom_mul_sq]
    _ = (q / (1 - q) - (n : ℝ) * q ^ n / (1 - q ^ n)) *
          ((1 - q ^ n) / (1 - q)) * (1 - q) * (1 - q ^ n) := by field_simp [h1q_ne, h1qn_ne]

/-- For $\ell_{A + k} = c q^k$ ($0 \le k < n$, $q \ne 1$) on $[A, D]$ ($A \le D$),
$S_n = c (1 - q^n) / (1 - q)$. -/
theorem survMass_of_geom {ell : ℕ → ℝ} {A D : ℕ} {c q : ℝ} (hAD : A ≤ D) (hq : q ≠ 1)
    (hgeom : ∀ k < windowLen A D, ell (A + k) = c * q ^ k) :
    survMass ell A D = c * ((1 - q ^ windowLen A D) / (1 - q)) := by
  rw [survMass_def, sum_Icc_eq_sum_range_windowLen hAD]
  have hcongr : (∑ k ∈ Finset.range (windowLen A D), ell (A + k)) =
      c * ∑ k ∈ Finset.range (windowLen A D), q ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ hgeom k (Finset.mem_range.mp hk)
  rw [hcongr, sum_range_geom_eq (windowLen A D) hq]

/-- For $\ell_{A + k} = c q^k$ ($c > 0$, $0 < q < 1$) on $[A, D]$ ($A \le D$),
$T_n = A + q / (1 - q) - n q^n / (1 - q^n)$. -/
theorem intervalGenTime_of_geom {ell : ℕ → ℝ} {A D : ℕ} {c q : ℝ} (hAD : A ≤ D) (hc : 0 < c)
    (hq0 : 0 < q) (hq1 : q < 1) (hgeom : ∀ k < windowLen A D, ell (A + k) = c * q ^ k) :
    intervalGenTime ell A D =
      (A : ℝ) + q / (1 - q) -
        (windowLen A D : ℝ) * q ^ windowLen A D / (1 - q ^ windowLen A D) := by
  set n := windowLen A D
  have hn_pos : 0 < n := windowLen_pos A D
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qn : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  have hS : survMass ell A D = c * ((1 - q ^ n) / (1 - q)) :=
    survMass_of_geom hAD (ne_of_lt hq1) hgeom
  have hM : firstMoment ell A D =
      c * ((A : ℝ) * ((1 - q ^ n) / (1 - q)) + ∑ k ∈ Finset.range n, (k : ℝ) * q ^ k) := by
    rw [firstMoment_def, sum_Icc_eq_sum_range_windowLen hAD]
    have hcongr : (∑ k ∈ Finset.range n, ((A + k : ℕ) : ℝ) * ell (A + k)) =
        ∑ k ∈ Finset.range n, (c * (A : ℝ) * q ^ k + c * ((k : ℝ) * q ^ k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hgeom k (Finset.mem_range.mp hk)]; push_cast; ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_range_geom_eq n (ne_of_lt hq1)]; ring
  have hZ_ne : (1 - q ^ n) / (1 - q) ≠ 0 := ne_of_gt (div_pos h1qn h1q)
  rw [intervalGenTime_def, hM, hS, mul_div_mul_left _ _ (ne_of_gt hc), add_div,
    mul_div_cancel_right₀ _ hZ_ne, sum_range_mul_geom_div hn_pos hq0 hq1, add_sub_assoc]

/-- For $\ell_{A + k} = c q^k$ ($c > 0$, $0 < q < 1$) on $[A, D]$ ($A \le D$),
$\Psi_n = -\log q (T_n - A) + \log ((1 - q^n) / (1 - q))$. -/
theorem intervalShannonEntropy_of_geom {ell : ℕ → ℝ} {A D : ℕ} {c q : ℝ} (hAD : A ≤ D)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hgeom : ∀ k < windowLen A D, ell (A + k) = c * q ^ k) :
    intervalShannonEntropy ell A D =
      -Real.log q * (intervalGenTime ell A D - (A : ℝ)) +
        Real.log ((1 - q ^ windowLen A D) / (1 - q)) := by
  have hn_pos : 0 < windowLen A D := windowLen_pos A D
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qn : 0 < 1 - q ^ windowLen A D :=
    sub_pos.mpr (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  have hZ_ne : (1 - q ^ windowLen A D) / (1 - q) ≠ 0 := ne_of_gt (div_pos h1qn h1q)
  have hS := survMass_of_geom hAD (ne_of_lt hq1) hgeom
  rw [intervalShannonEntropy_def, sum_Icc_eq_sum_range_windowLen hAD]
  have hcongr :
      (∑ k ∈ Finset.range (windowLen A D),
          (ell (A + k) / survMass ell A D) * Real.log (ell (A + k) / survMass ell A D)) =
        ∑ k ∈ Finset.range (windowLen A D),
          ((Real.log q / ((1 - q ^ windowLen A D) / (1 - q))) * ((k : ℝ) * q ^ k) -
            (Real.log ((1 - q ^ windowLen A D) / (1 - q)) /
              ((1 - q ^ windowLen A D) / (1 - q))) * q ^ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hp : ell (A + k) / survMass ell A D = q ^ k / ((1 - q ^ windowLen A D) / (1 - q)) := by
      rw [hgeom k (Finset.mem_range.mp hk), hS, mul_div_mul_left _ _ (ne_of_gt hc)]
    rw [hp, Real.log_div (ne_of_gt (pow_pos hq0 k)) hZ_ne, Real.log_pow]; ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    div_mul_eq_mul_div, mul_div_assoc, sum_range_mul_geom_div hn_pos hq0 hq1,
    sum_range_geom_eq (windowLen A D) (ne_of_lt hq1), div_mul_cancel₀ _ hZ_ne,
    intervalGenTime_of_geom hAD hc hq0 hq1 hgeom]; ring

/-- Finite geometric reproductive distribution evolutionary entropy: when
$\ell_{A + k} = c q^k$ ($c > 0$, $0 < q < 1$) on $[A, D]$ ($A \le D$),
`intervalEvolEntropy ell A D = finiteGeomEntropyFormula A (windowLen A D) q`. -/
theorem intervalEvolEntropy_of_geom {ell : ℕ → ℝ} {A D : ℕ} {c q : ℝ} (hAD : A ≤ D)
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1)
    (hgeom : ∀ k < windowLen A D, ell (A + k) = c * q ^ k) :
    intervalEvolEntropy ell A D = finiteGeomEntropyFormula A (windowLen A D) q := by
  have hn_pos : 0 < windowLen A D := windowLen_pos A D
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qn : 0 < 1 - q ^ windowLen A D :=
    sub_pos.mpr (pow_lt_one₀ (le_of_lt hq0) hq1 (by omega))
  have hS_pos : 0 < survMass ell A D := by
    rw [survMass_of_geom hAD (ne_of_lt hq1) hgeom]; exact mul_pos hc (div_pos h1qn h1q)
  rw [← intervalShannonEntropy_div_intervalGenTime_eq hS_pos,
    intervalShannonEntropy_of_geom hAD hc hq0 hq1 hgeom,
    intervalGenTime_of_geom hAD hc hq0 hq1 hgeom, finiteGeomEntropyFormula_def]
  congr 1; ring

/-- Infinite geometric reproductive distribution $p_k^{(\infty)} = (1 - q) q^k$ ($k \ge 0$). -/
def infGeomDist (q : ℝ) (k : ℕ) : ℝ := (1 - q) * q ^ k

@[simp, grind =] theorem infGeomDist_def (q : ℝ) (k : ℕ) : infGeomDist q k = (1 - q) * q ^ k := by
  rfl

/-- Generation time $T_\infty = A + q / (1 - q)$ of the infinite geometric distribution. -/
def infGeomGenTime (A q : ℝ) : ℝ := A + q / (1 - q)

@[simp, grind =] theorem infGeomGenTime_def (A q : ℝ) :
    infGeomGenTime A q = A + q / (1 - q) := by rfl

/-- Shannon entropy $\Psi_\infty = -\log(1 - q) - \frac{q}{1 - q} \log q$ of the infinite geometric
distribution. -/
def infGeomShannon (q : ℝ) : ℝ := -Real.log (1 - q) - (q / (1 - q)) * Real.log q

@[simp, grind =] theorem infGeomShannon_def (q : ℝ) :
    infGeomShannon q = -Real.log (1 - q) - (q / (1 - q)) * Real.log q := by rfl

/-- Closed-form evolutionary entropy formula
$H_\infty = -\frac{(1 - q) \log(1 - q) + q \log q}{A (1 - q) + q}$. -/
def infGeomEntropyFormula (A q : ℝ) : ℝ :=
  -((1 - q) * Real.log (1 - q) + q * Real.log q) / (A * (1 - q) + q)

theorem infGeomEntropyFormula_def (A q : ℝ) :
    infGeomEntropyFormula A q =
      -((1 - q) * Real.log (1 - q) + q * Real.log q) / (A * (1 - q) + q) := by rfl

private lemma summable_coe_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable

private lemma tsum_coe_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, (k : ℝ) * q ^ k) = q / (1 - q) ^ 2 := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq

/-- First temporal moment $M_\infty = \sum_{k=0}^\infty (A + k) q^k = A / (1 - q) + q / (1 - q)^2$
for $q \in [0, 1)$. -/
theorem tsum_age_mul_geom_weights (A : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, (A + (k : ℝ)) * q ^ k) = A / (1 - q) + q / (1 - q) ^ 2 := by
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hkgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := summable_coe_mul_geom hq0 hq1
  have hcongr : (fun k : ℕ ↦ (A + (k : ℝ)) * q ^ k) =
      fun k : ℕ ↦ A * q ^ k + (k : ℝ) * q ^ k := by ext k; ring
  rw [hcongr, (hgeom.mul_left A).tsum_add hkgeom, tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, tsum_coe_mul_geom hq0 hq1, ← div_eq_mul_inv]

/-- `infGeomDist q` sums to $1$ for $q \in [0, 1)$. -/
theorem tsum_infGeomDist {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, infGeomDist q k) = 1 := by
  simp only [infGeomDist_def]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hq1))]

/-- Generation time evaluation $\sum_{k=0}^\infty (A + k) p_k^{(\infty)} = A + q / (1 - q)$
for $q \in [0, 1)$. -/
theorem tsum_age_mul_infGeomDist (A : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, (A + (k : ℝ)) * infGeomDist q k) = infGeomGenTime A q := by
  have h1q : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hcongr : (fun k : ℕ ↦ (A + (k : ℝ)) * infGeomDist q k) =
      fun k : ℕ ↦ (1 - q) * ((A + (k : ℝ)) * q ^ k) := by ext k; simp only [infGeomDist_def]; ring
  rw [hcongr, tsum_mul_left, tsum_age_mul_geom_weights A hq0 hq1, infGeomGenTime_def]
  field_simp [h1q]

/-- Shannon entropy evaluation $-\sum_{k=0}^\infty p_k^{(\infty)} \log p_k^{(\infty)} =
-\log(1 - q) - \frac{q}{1 - q} \log q$ for $q \in (0, 1)$. -/
theorem tsum_shannon_infGeomDist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    -(∑' k : ℕ, infGeomDist q k * Real.log (infGeomDist q k)) = infGeomShannon q := by
  have hq_nonneg : 0 ≤ q := le_of_lt hq0
  have h1q_ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq_nonneg hq1
  have hkgeom : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := summable_coe_mul_geom hq_nonneg hq1
  have hcongr : (fun k : ℕ ↦ infGeomDist q k * Real.log (infGeomDist q k)) =
      fun k : ℕ ↦ ((1 - q) * Real.log (1 - q)) * q ^ k +
        ((1 - q) * Real.log q) * ((k : ℝ) * q ^ k) := by
    ext k; simp only [infGeomDist_def]
    rw [Real.log_mul h1q_ne (ne_of_gt (pow_pos hq0 k)), Real.log_pow]; ring
  rw [hcongr,
    (hgeom.mul_left ((1 - q) * Real.log (1 - q))).tsum_add
      (hkgeom.mul_left ((1 - q) * Real.log q)),
    tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq1,
    tsum_coe_mul_geom hq_nonneg hq1, infGeomShannon_def]; field_simp [h1q_ne]; ring

/-- Infinite geometric reproductive distribution evolutionary entropy: for $A > 0$ and
$0 < q < 1$, $\Psi_\infty / T_\infty = -\frac{(1 - q) \log(1 - q) + q \log q}{A (1 - q) + q}$. -/
theorem infGeomShannon_div_infGeomGenTime {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    infGeomShannon q / infGeomGenTime A q = infGeomEntropyFormula A q := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_ne : 1 - q ≠ 0 := ne_of_gt h1q_pos
  have hden_ne : A * (1 - q) + q ≠ 0 := ne_of_gt (by nlinarith)
  rw [infGeomShannon_def, infGeomGenTime_def, infGeomEntropyFormula_def]
  field_simp [h1q_ne, hden_ne]; ring

/-- `openEvolEntropy ell A A q` with $\ell_A > 0$ and $q < 1$ coincides with
`infGeomEntropyFormula (A : ℝ) q`. -/
theorem openEvolEntropy_self_eq_infGeomEntropyFormula {ell : ℕ → ℝ} (A : ℕ) {q : ℝ}
    (hq1 : q < 1) (hell : 0 < ell A) :
    openEvolEntropy ell A A q = infGeomEntropyFormula (A : ℝ) q := by
  have h1q_ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  have hell_ne : ell A ≠ 0 := ne_of_gt hell
  rw [openEvolEntropy_def, openSurvMass_def, openFirstMoment_def, openLogDispersion_def,
    infGeomEntropyFormula_def]
  simp only [Finset.Ico_self, Finset.sum_empty, zero_add, neg_zero, zero_sub]
  rw [Real.log_div hell_ne h1q_ne]
  have hnum : ell A / (1 - q) * (Real.log (ell A) - Real.log (1 - q)) +
      (-(ell A * Real.log (ell A) / (1 - q)) - ell A * q * Real.log q / (1 - q) ^ 2) =
      (ell A / (1 - q) ^ 2) * (-((1 - q) * Real.log (1 - q) + q * Real.log q)) := by
    field_simp [h1q_ne]; ring
  have hden : ell A * ((A : ℝ) / (1 - q) + q / (1 - q) ^ 2) =
      (ell A / (1 - q) ^ 2) * ((A : ℝ) * (1 - q) + q) := by field_simp [h1q_ne]
  have hfac_ne : ell A / (1 - q) ^ 2 ≠ 0 := div_ne_zero hell_ne (pow_ne_zero 2 h1q_ne)
  rw [hnum, hden, mul_div_mul_left _ _ hfac_ne]

/-! ### Section 3.3: From survivorship functions to reproductive distributions -/

/-- For the geometric survivorship model ($p = 1$), $\ell_{A + k} = \ell_A (\rho / \lambda)^k$. -/
theorem elWeight_expSurvivorship_p_one_add (ω : ℕ) (α lam : ℝ) (A k : ℕ) :
    elWeight (expSurvivorship ω α 1) lam (A + k) =
      elWeight (expSurvivorship ω α 1) lam A * (geomTransitionConst ω α / lam) ^ k := by
  rw [elWeight_def, elWeight_def, expSurvivorship_p_one, expSurvivorship_p_one,
    geomTransitionConst_def, div_pow, ← Real.exp_nat_mul]
  have hexp : -α * (((A + k : ℕ) : ℝ) - 1) / ((ω : ℝ) - 1) =
      -α * ((A : ℝ) - 1) / ((ω : ℝ) - 1) + (k : ℝ) * (-α / ((ω : ℝ) - 1)) := by push_cast; ring
  rw [hexp, Real.exp_add, pow_add]; ring

/-- Singular limit ($p \to 0^+$): for $1 < j \le \omega$, $l_j \to e^{-\alpha}$ as $p \to 0^+$. -/
theorem tendsto_expSurvivorship_nhdsWithin_zero {ω j : ℕ} (α : ℝ) (hj1 : 1 < j) (hjω : j ≤ ω) :
    Tendsto (fun p : ℝ ↦ expSurvivorship ω α p j) (𝓝[>] 0) (𝓝 (Real.exp (-α))) := by
  have hj_gt : (1 : ℝ) < (j : ℝ) := Nat.one_lt_cast.mpr hj1
  have hω_ge : (j : ℝ) ≤ (ω : ℝ) := Nat.cast_le.mpr hjω
  have hr_pos : 0 < ((j : ℝ) - 1) / ((ω : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hcont : Continuous fun p : ℝ ↦
      Real.exp (-α * Real.exp (Real.log (((j : ℝ) - 1) / ((ω : ℝ) - 1)) * p)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have h0 := hcont.tendsto 0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  refine (h0.congr fun p ↦ ?_).mono_left nhdsWithin_le_nhds
  rw [expSurvivorship_def, Real.rpow_def_of_pos hr_pos]

/-- Uniform convergence $l_j \to e^{-\alpha}$ across post-birth age classes
$j \in \{2, \dots, \omega\}$ in the singular limit $p \to 0^+$. -/
theorem tendsto_uniform_expSurvivorship_nhdsWithin_zero (ω : ℕ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.Icc 2 ω,
      |expSurvivorship ω α p j - Real.exp (-α)| < ε := by
  rw [Finset.eventually_all]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact (Metric.tendsto_nhds.mp
    (tendsto_expSurvivorship_nhdsWithin_zero α (by omega) hj.2)) ε hε

/-- In the singular limit $p \to 0^+$, $\ell_{A + k} \to (e^{-\alpha} / \lambda^A) (1 / \lambda)^k$
for $1 < A$ and $A + k \le \omega$. -/
theorem tendsto_elWeight_expSurvivorship_nhdsWithin_zero {ω A : ℕ} (α lam : ℝ)
    (hA1 : 1 < A) (k : ℕ) (hAkω : A + k ≤ ω) :
    Tendsto (fun p : ℝ ↦ elWeight (expSurvivorship ω α p) lam (A + k)) (𝓝[>] 0)
      (𝓝 ((Real.exp (-α) / lam ^ A) * (1 / lam) ^ k)) := by
  have hlim := (tendsto_expSurvivorship_nhdsWithin_zero α (by omega) hAkω).div_const (lam ^ (A + k))
  have hrhs : Real.exp (-α) / lam ^ (A + k) = (Real.exp (-α) / lam ^ A) * (1 / lam) ^ k := by
    rw [pow_add, one_div, inv_pow]; ring
  rw [← hrhs]; exact hlim.congr fun p ↦ (elWeight_def _ _ _).symm

/-- When $q \ge 1$, the geometric series $\sum_{k=0}^\infty q^k$ diverges. -/
theorem not_summable_geom_of_one_le {q : ℝ} (hq : 1 ≤ q) : ¬Summable (fun k : ℕ ↦ q ^ k) := by
  intro hsum
  linarith [ge_of_tendsto hsum.tendsto_atTop_zero (Eventually.of_forall fun k ↦ one_le_pow₀ hq)]

/-- In an open-group Leslie model with $\ell_\omega \ne 0$, the geometric tail
$\ell_{\omega + k} = \ell_\omega q^k$ is not summable whenever $q \ge 1$. -/
theorem not_summable_openGroupEl_of_one_le {ell : ℕ → ℝ} (ω : ℕ) {q : ℝ}
    (hell : ell ω ≠ 0) (hq : 1 ≤ q) :
    ¬Summable (fun k : ℕ ↦ openGroupEl ell ω q (ω + k)) := by
  intro hsum
  have hsum' : Summable (fun k : ℕ ↦ ell ω * q ^ k) :=
    hsum.congr fun k ↦ openGroupEl_add ell ω q k
  exact not_summable_geom_of_one_le hq ((summable_mul_left_iff hell).mp hsum')

/-- Proposition 3.3 for an arbitrary positive-scale
infinite geometric survivorship sequence $\ell_{A + k} = c q^k$ ($c > 0$, $0 < q < 1$): the
infinite-series evolutionary entropy $(S_\infty \log S_\infty - \sum_{k=0}^\infty \ell_{A+k} \log
\ell_{A+k}) / M_\infty$ equals `infGeomEntropyFormula (A : ℝ) q`. -/
theorem infGeom_tsum_evolEntropy_eq {ell : ℕ → ℝ} {A : ℕ} {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 < q) (hq1 : q < 1) (hgeom : ∀ k : ℕ, ell (A + k) = c * q ^ k) :
    ((∑' k : ℕ, ell (A + k)) * Real.log (∑' k : ℕ, ell (A + k)) -
        ∑' k : ℕ, ell (A + k) * Real.log (ell (A + k))) /
      (∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k)) = infGeomEntropyFormula (A : ℝ) q := by
  have hellA : ell A = c := by simpa using hgeom 0
  have hS : (∑' k : ℕ, ell (A + k)) = openSurvMass ell A A q := by
    have h := openSurvMass_eq_add_tsum ell A A hq0.le hq1
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at h
    rw [← h]; exact tsum_congr fun k ↦ by rw [hgeom k, hellA]
  have hM : (∑' k : ℕ, ((A + k : ℕ) : ℝ) * ell (A + k)) = openFirstMoment ell A A q := by
    have h := openFirstMoment_eq_add_tsum ell A A hq0.le hq1
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at h
    rw [← h]; exact tsum_congr fun k ↦ by rw [hgeom k, hellA]; push_cast; rfl
  have hC : -(∑' k : ℕ, ell (A + k) * Real.log (ell (A + k))) = openLogDispersion ell A A q := by
    have h := openLogDispersion_eq_sub_tsum ell A A hq0 hq1 (hellA ▸ hc.le)
    simp only [Finset.Ico_self, Finset.sum_empty, neg_zero, zero_sub] at h
    rw [← h]; congr 1; exact tsum_congr fun k ↦ by rw [hgeom k, hellA]
  rw [hS, hM, sub_eq_add_neg, hC, ← openEvolEntropy_def]
  exact openEvolEntropy_self_eq_infGeomEntropyFormula A hq1 (hellA ▸ hc)

/-- At birth ($j = 1$), $l_1(p) = 1$ for every $p > 0$, so $l_1(p) \to 1$ as $p \to 0^+$. -/
theorem tendsto_expSurvivorship_one_nhdsWithin_zero (ω : ℕ) (α : ℝ) :
    Tendsto (fun p : ℝ ↦ expSurvivorship ω α p 1) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (expSurvivorship_one ω α hp).symm

/-- Source-erratum counterexample (`evolutionary_entropy.tex:1475-1477, 1722-1739`): for every
$\alpha > 0$, the birth-class survivorship weight $l_1(p) = 1$ does not converge to $e^{-\alpha}$
as $p \to 0^+$, so uniform convergence $l_j \to e^{-\alpha}$ holds only on post-birth age classes
$2 \le j \le \omega$ (as established in `tendsto_uniform_expSurvivorship_nhdsWithin_zero`). -/
theorem not_tendsto_expSurvivorship_one_exp_neg (ω : ℕ) {α : ℝ} (hα : 0 < α) :
    ¬Tendsto (fun p : ℝ ↦ expSurvivorship ω α p 1) (𝓝[>] 0) (𝓝 (Real.exp (-α))) := by
  intro hlim
  have h1 : (1 : ℝ) = Real.exp (-α) :=
    tendsto_nhds_unique (tendsto_expSurvivorship_one_nhdsWithin_zero ω α) hlim
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  linarith

private lemma tendsto_finset_sum' {ι κ : Type*} {l : Filter ι} {s : Finset κ}
    {f : κ → ι → ℝ} {a : κ → ℝ} (h : ∀ k ∈ s, Tendsto (f k) l (𝓝 (a k))) :
    Tendsto (fun i ↦ ∑ k ∈ s, f k i) l (𝓝 (∑ k ∈ s, a k)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons k s hks ih =>
    simp only [Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add
      (ih fun m hm ↦ h m (Finset.mem_cons_of_mem hm))

private lemma tendsto_intervalEvolEntropy_of_tendsto_const {ι : Type*} {l : Filter ι}
    {f : ι → ℕ → ℝ} {A D : ℕ} {c : ℝ} (hA : 1 ≤ A) (hAD : A ≤ D) (hc : 0 < c)
    (hf : ∀ j ∈ Finset.Icc A D, Tendsto (fun i ↦ f i j) l (𝓝 c)) :
    Tendsto (fun i ↦ intervalEvolEntropy (f i) A D) l
      (𝓝 (Real.log (windowLen A D : ℝ) / windowMidpoint A D)) := by
  have hS : Tendsto (fun i ↦ survMass (f i) A D) l (𝓝 (survMass (fun _ ↦ c) A D)) := by
    simpa [survMass_def] using tendsto_finset_sum' hf
  have hM : Tendsto (fun i ↦ firstMoment (f i) A D) l (𝓝 (firstMoment (fun _ ↦ c) A D)) := by
    simpa [firstMoment_def] using
      tendsto_finset_sum' (s := Finset.Icc A D) fun j hj ↦ (hf j hj).const_mul (j : ℝ)
  have hC : Tendsto (fun i ↦ logDispersion (f i) A D) l (𝓝 (logDispersion (fun _ ↦ c) A D)) := by
    have hlog : ∀ j ∈ Finset.Icc A D,
        Tendsto (fun i ↦ f i j * Real.log (f i j)) l (𝓝 (c * Real.log c)) := fun j hj ↦
      (hf j hj).mul ((Real.continuousAt_log hc.ne').tendsto.comp (hf j hj))
    simpa [logDispersion_def] using (tendsto_finset_sum' hlog).neg
  have hS_pos : 0 < survMass (fun _ ↦ c) A D := by
    rw [survMass_of_const hAD (fun _ _ ↦ rfl)]
    exact mul_pos hc (Nat.cast_pos.mpr (windowLen_pos A D))
  have hM_pos : 0 < firstMoment (fun _ ↦ c) A D := by
    rw [firstMoment_of_const hAD (fun _ _ ↦ rfl)]
    exact mul_pos hc (mul_pos (windowMidpoint_pos hA) (Nat.cast_pos.mpr (windowLen_pos A D)))
  have hH_eq : intervalEvolEntropy (fun _ ↦ c) A D =
      Real.log (windowLen A D : ℝ) / windowMidpoint A D :=
    intervalEvolEntropy_of_const hAD hc (fun _ _ ↦ rfl)
  rw [← hH_eq, intervalEvolEntropy_def]
  have hlogS : Tendsto (fun i ↦ Real.log (survMass (f i) A D)) l
      (𝓝 (Real.log (survMass (fun _ ↦ c) A D))) :=
    (Real.continuousAt_log hS_pos.ne').tendsto.comp hS
  exact (((hS.mul hlogS).add hC).div hM hM_pos.ne').congr fun i ↦
    (intervalEvolEntropy_def (f i) A D).symm

/-- Stationary rectangular limit ($p \to \infty$, $\lambda = 1$): for $1 \le A \le D < \omega$,
the evolutionary entropy of `expSurvivorship ω α p` converges to the uniform entropy
$\log n / \mu$. -/
theorem tendsto_intervalEvolEntropy_expSurvivorship_atTop {ω A D : ℕ} (α : ℝ)
    (hA : 1 ≤ A) (hAD : A ≤ D) (hDω : D < ω) :
    Tendsto (fun p : ℝ ↦ intervalEvolEntropy (elWeight (expSurvivorship ω α p) 1) A D) atTop
      (𝓝 (Real.log (windowLen A D : ℝ) / windowMidpoint A D)) := by
  refine tendsto_intervalEvolEntropy_of_tendsto_const hA hAD zero_lt_one fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  simpa [elWeight_one] using tendsto_expSurvivorship_atTop α (by omega) (by omega)

/-- Sharp stationary small-exponent limit ($p \to 0^+$, $\lambda = 1$): for post-birth
reproductive intervals $2 \le A \le D \le \omega$, the evolutionary entropy of
`expSurvivorship ω α p` converges to the uniform entropy $\log n / \mu$. -/
theorem tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero {ω A D : ℕ} (α : ℝ)
    (hA : 2 ≤ A) (hAD : A ≤ D) (hDω : D ≤ ω) :
    Tendsto (fun p : ℝ ↦ intervalEvolEntropy (elWeight (expSurvivorship ω α p) 1) A D) (𝓝[>] 0)
      (𝓝 (Real.log (windowLen A D : ℝ) / windowMidpoint A D)) := by
  refine tendsto_intervalEvolEntropy_of_tendsto_const (by omega) hAD (Real.exp_pos (-α))
    fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  simpa [elWeight_one] using tendsto_expSurvivorship_nhdsWithin_zero α (by omega) (by omega)

/-- Small-exponent geometric entropy limit ($p \to 0^+$, $\lambda > 1$): for post-birth
reproductive intervals $2 \le A \le D \le \omega$ and $\lambda > 1$, the evolutionary entropy of
`elWeight (expSurvivorship ω α p) lam` converges to the finite geometric entropy formula with
effective ratio $q = 1 / \lambda$. -/
theorem tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero_of_one_lt_lam
    {ω A D : ℕ} (α : ℝ) {lam : ℝ} (hlam : 1 < lam)
    (hA : 2 ≤ A) (hAD : A ≤ D) (hDω : D ≤ ω) :
    Tendsto (fun p : ℝ ↦ intervalEvolEntropy (elWeight (expSurvivorship ω α p) lam) A D) (𝓝[>] 0)
      (𝓝 (finiteGeomEntropyFormula A (windowLen A D) (1 / lam))) := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hq0 : 0 < 1 / lam := one_div_pos.mpr hlam_pos
  have hq1 : 1 / lam < 1 := (div_lt_one hlam_pos).mpr hlam
  let ellLim : ℕ → ℝ := fun j ↦ (Real.exp (-α) / lam ^ A) * (1 / lam) ^ (j - A)
  have hf : ∀ j ∈ Finset.Icc A D,
      Tendsto (fun p : ℝ ↦ elWeight (expSurvivorship ω α p) lam j) (𝓝[>] 0) (𝓝 (ellLim j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    simpa [ellLim, Nat.add_sub_cancel_left] using
      tendsto_elWeight_expSurvivorship_nhdsWithin_zero (ω := ω) α lam (by omega) k
        (hj.2.trans hDω)
  have hS : Tendsto (fun p : ℝ ↦ survMass (elWeight (expSurvivorship ω α p) lam) A D) (𝓝[>] 0)
      (𝓝 (survMass ellLim A D)) := by
    simpa [survMass_def] using tendsto_finset_sum' hf
  have hM : Tendsto (fun p : ℝ ↦ firstMoment (elWeight (expSurvivorship ω α p) lam) A D) (𝓝[>] 0)
      (𝓝 (firstMoment ellLim A D)) := by
    simpa [firstMoment_def] using
      tendsto_finset_sum' (s := Finset.Icc A D) fun j hj ↦ (hf j hj).const_mul (j : ℝ)
  have hC : Tendsto (fun p : ℝ ↦ logDispersion (elWeight (expSurvivorship ω α p) lam) A D) (𝓝[>] 0)
      (𝓝 (logDispersion ellLim A D)) := by
    have hlog : ∀ j ∈ Finset.Icc A D,
        Tendsto (fun p : ℝ ↦ elWeight (expSurvivorship ω α p) lam j *
          Real.log (elWeight (expSurvivorship ω α p) lam j)) (𝓝[>] 0)
          (𝓝 (ellLim j * Real.log (ellLim j))) := by
      intro j hj
      have hpos : ellLim j ≠ 0 :=
        mul_ne_zero (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero A hlam_pos.ne'))
          (pow_ne_zero _ hq0.ne')
      exact (hf j hj).mul ((Real.continuousAt_log hpos).tendsto.comp (hf j hj))
    simpa [logDispersion_def] using (tendsto_finset_sum' hlog).neg
  have hgeom : ∀ k < windowLen A D, ellLim (A + k) = (Real.exp (-α) / lam ^ A) * (1 / lam) ^ k := by
    intro k _; simp [ellLim]
  have hc_pos : 0 < Real.exp (-α) / lam ^ A := div_pos (Real.exp_pos _) (pow_pos hlam_pos A)
  have h1q : 0 < 1 - 1 / lam := sub_pos.mpr hq1
  have h1qn : 0 < 1 - (1 / lam) ^ windowLen A D :=
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (windowLen_pos A D).ne')
  have hS_pos : 0 < survMass ellLim A D := by
    rw [survMass_of_geom hAD hq1.ne hgeom]; exact mul_pos hc_pos (div_pos h1qn h1q)
  have hM_pos : 0 < firstMoment ellLim A D := by
    rw [firstMoment_def]
    refine Finset.sum_pos (fun j hj ↦ ?_) ⟨A, Finset.left_mem_Icc.mpr hAD⟩
    rw [Finset.mem_Icc] at hj
    exact mul_pos (Nat.cast_pos.mpr (by omega))
      (mul_pos hc_pos (pow_pos hq0 _))
  have hH_eq : intervalEvolEntropy ellLim A D =
      finiteGeomEntropyFormula A (windowLen A D) (1 / lam) :=
    intervalEvolEntropy_of_geom hAD hc_pos hq0 hq1 hgeom
  rw [← hH_eq, intervalEvolEntropy_def]
  have hlogS : Tendsto (fun p : ℝ ↦ Real.log (survMass (elWeight (expSurvivorship ω α p) lam) A D))
      (𝓝[>] 0) (𝓝 (Real.log (survMass ellLim A D))) :=
    (Real.continuousAt_log hS_pos.ne').tendsto.comp hS
  exact (((hS.mul hlogS).add hC).div hM hM_pos.ne').congr fun p ↦
    (intervalEvolEntropy_def (elWeight (expSurvivorship ω α p) lam) A D).symm

end

end Papers.arxiv_2606_22001
