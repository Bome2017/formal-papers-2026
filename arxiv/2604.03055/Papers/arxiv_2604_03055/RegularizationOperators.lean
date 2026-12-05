module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_03055.AuxiliaryLemmas
public import Papers.arxiv_2604_03055.SourceIdentification
import Mathlib.MeasureTheory.Function.Holder

/-!
# Regularization Strategies and Convergent Source Identification Operators

This module formalizes Section 3.1 of `arXiv:2604.03055v1`, together with Proposition 3.4 of
Engl, Hanke, and Neubauer cited in its convergence proof, under standard Lean axioms. We
formulate regularization strategies and convergent regularization methods for unbounded linear
operators, prove existence of an a priori parameter choice rule for any regularization strategy
(and any finite family), construct the bounded $L^2(\mathbb{R})$ regularization operators
$R_\mu^i$ ($i \in \{0, 1, 2\}$) in the frequency and time domains, establish their norm bounds
and consistency as $\mu \to 0^+$, and prove convergence of the regularized source approximations.

## Main declarations

* `Papers.«arxiv-2604.03055».IsRegularizationStrategy`,
  `Papers.«arxiv-2604.03055».IsConvergentRegularizationMethod`,
  `Papers.«arxiv-2604.03055».isConvergentRegularizationMethod_of_tendsto_mul_norm`,
  `Papers.«arxiv-2604.03055».exists_simultaneous_apriori_convergentRegularizationMethod`,
  `Papers.«arxiv-2604.03055».exists_apriori_convergentRegularizationMethod`.
* `Papers.«arxiv-2604.03055».regFreqCLM`, `Papers.«arxiv-2604.03055».regSourceCLM`,
  `Papers.«arxiv-2604.03055».regularizedSourceFreq`,
  `Papers.«arxiv-2604.03055».regularizedSource`, `Papers.«arxiv-2604.03055».coeFn_regFreqCLM`,
  `Papers.«arxiv-2604.03055».norm_regFreqCLM_lt`,
  `Papers.«arxiv-2604.03055».norm_regSourceCLM_lt`.
* `Papers.«arxiv-2604.03055».isRegularizationStrategy_regFreqCLM`,
  `Papers.«arxiv-2604.03055».isRegularizationStrategy_regSourceCLM`,
  `Papers.«arxiv-2604.03055».isConvergentRegularizationMethod_min_rpow_quarter`,
  `Papers.«arxiv-2604.03055».convergent_regularization_operators`.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`):
  * Section 3.1, Definition 2, `\label{DefinitionR}` (lines 542--549), and Proposition 3.4 /
    Definition 3.1 of Engl, Hanke, and Neubauer (line 605): `IsRegularizationStrategy`,
    `IsConvergentRegularizationMethod`, `isConvergentRegularizationMethod_of_tendsto_mul_norm`,
    `exists_simultaneous_apriori_convergentRegularizationMethod`,
    `exists_apriori_convergentRegularizationMethod`.
  * Section 3.1, `\label{familyR}`, `\label{ffregtransf}` (lines 554--566, 609--615):
    `memLp_top_regSymbol`, `regFreqCLM`, `coeFn_regFreqCLM`, `norm_regFreqCLM_le_sSup`,
    `norm_regFreqCLM_lt`, `regSourceCLM`, `fourierL2_regSourceCLM`,
    `norm_regSourceCLM_eq_norm_regFreqCLM`, `norm_regSourceCLM_lt`, `regularizedSourceFreq`,
    `regularizedSource`, `fourierL2_regularizedSource`.
  * Section 3.1, Theorem 3, `\label{illpp}` (lines 568--607):
    `isRegularizationStrategy_regFreqCLM`, `isRegularizationStrategy_regSourceCLM`,
    `isConvergentRegularizationMethod_min_rpow_quarter`, `convergent_regularization_operators`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped ENNReal Topology

/-! ### Abstract Regularization Strategies and Convergent Methods -/

section AbstractRegularization

/-- A family of bounded linear operators $R_\mu : Y \to X$ ($\mu > 0$) between inner product
spaces is a regularization strategy for a partial linear operator $T : Y \to X$ if
$\lim_{\mu \to 0^+} R_\mu y = T y$ in $X$ for every $y$ in the domain of $T$. -/
def IsRegularizationStrategy {𝕜 : Type*} [RCLike 𝕜] {Y X : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (T : Y →ₗ.[𝕜] X) (R : ℝ → (Y →L[𝕜] X)) : Prop :=
  ∀ y : T.domain, Tendsto (fun μ : ℝ ↦ R μ y.1) (𝓝[>] 0) (𝓝 (T y))

/-- A pair $(R_\mu, \mu)$ of bounded linear operators $R_\mu : Y \to X$ between inner product
spaces and an a priori parameter choice rule $\mu : \mathbb{R} \to \mathbb{R}$ is a convergent
regularization method for $T : Y \to X$ if $\mu(\delta) > 0$ for $\delta > 0$,
$\lim_{\delta \to 0^+} \mu(\delta) = 0$, and for every $y$ in the domain of $T$ the worst-case
error over $y_\delta \in Y$ with $\|y - y_\delta\| \le \delta$ tends to $0$ as
$\delta \to 0^+$. -/
def IsConvergentRegularizationMethod {𝕜 : Type*} [RCLike 𝕜] {Y X : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (T : Y →ₗ.[𝕜] X) (R : ℝ → (Y →L[𝕜] X)) (μRule : ℝ → ℝ) : Prop :=
  (∀ δ > 0, 0 < μRule δ) ∧ Tendsto μRule (𝓝[>] 0) (𝓝 0) ∧
    ∀ y : T.domain, ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ yδ : Y,
      ‖y.1 - yδ‖ ≤ δ → ‖T y - R (μRule δ) yδ‖ < ε

variable {𝕜 : Type*} [RCLike 𝕜] {Y X : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

@[simp, grind =]
theorem isRegularizationStrategy_iff (T : Y →ₗ.[𝕜] X) (R : ℝ → (Y →L[𝕜] X)) :
    IsRegularizationStrategy T R ↔
      ∀ y : T.domain, Tendsto (fun μ : ℝ ↦ R μ y.1) (𝓝[>] 0) (𝓝 (T y)) := by
  unfold IsRegularizationStrategy; rfl

@[simp, grind =]
theorem isConvergentRegularizationMethod_iff (T : Y →ₗ.[𝕜] X) (R : ℝ → (Y →L[𝕜] X))
    (μRule : ℝ → ℝ) :
    IsConvergentRegularizationMethod T R μRule ↔
      (∀ δ > 0, 0 < μRule δ) ∧ Tendsto μRule (𝓝[>] 0) (𝓝 0) ∧
        ∀ y : T.domain, ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ yδ : Y,
          ‖y.1 - yδ‖ ≤ δ → ‖T y - R (μRule δ) yδ‖ < ε := by
  unfold IsConvergentRegularizationMethod; rfl

/-- Stability-plus-consistency criterion: if $R_\mu$ is a regularization strategy for $T$,
$\mu(\delta) > 0$ for $\delta > 0$, $\mu(\delta) \to 0^+$ as $\delta \to 0^+$, and
$\delta \|R_{\mu(\delta)}\| \to 0$ as $\delta \to 0^+$, then $(R_\mu, \mu)$ is a convergent
regularization method for $T$. -/
theorem isConvergentRegularizationMethod_of_tendsto_mul_norm
    {T : Y →ₗ.[𝕜] X} {R : ℝ → (Y →L[𝕜] X)} {μRule : ℝ → ℝ}
    (hR : IsRegularizationStrategy T R) (hμ_pos : ∀ δ > 0, 0 < μRule δ)
    (hμ_lim : Tendsto μRule (𝓝[>] 0) (𝓝 0))
    (hstab : Tendsto (fun δ : ℝ ↦ δ * ‖R (μRule δ)‖) (𝓝[>] 0) (𝓝 0)) :
    IsConvergentRegularizationMethod T R μRule := by
  rw [isConvergentRegularizationMethod_iff]
  refine ⟨hμ_pos, hμ_lim, fun y ε hε ↦ ?_⟩
  have hcons_tend := (isRegularizationStrategy_iff T R |>.mp hR y).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hμ_lim,
      Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hμ_pos δ hδ⟩)
  have hev_cons : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖T y - R (μRule δ) y.1‖ < ε / 2 := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hcons_tend).eventually
      (gt_mem_nhds (half_pos hε))] with δ hδ using norm_sub_rev (R (μRule δ) y.1) (T y) ▸ hδ
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hev_cons.and (hstab.eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨δ₀, hδ₀_pos, fun δ hδ yδ hyδ ↦ ?_⟩
  obtain ⟨hcons, hnoise⟩ := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]; exact hδ.2, hδ.1⟩
  have hsub : T y - R (μRule δ) yδ = (T y - R (μRule δ) y.1) + R (μRule δ) (y.1 - yδ) := by
    rw [map_sub]; abel
  have htri : ‖T y - R (μRule δ) yδ‖ ≤ ‖T y - R (μRule δ) y.1‖ + ‖R (μRule δ)‖ * ‖y.1 - yδ‖ :=
    hsub ▸ (norm_add_le _ _).trans (add_le_add le_rfl ((R (μRule δ)).le_opNorm _))
  nlinarith [mul_le_mul_of_nonneg_left hyδ (norm_nonneg (R (μRule δ)))]

private def aprioriThresholdSeq (B : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => min (aprioriThresholdSeq B n / 2)
      (1 / (((n + 1 : ℕ) : ℝ) * (1 + max (B (1 / ((n + 1 : ℕ) : ℝ))) 0)))

private lemma aprioriThresholdSeq_pos (B : ℝ → ℝ) : ∀ n : ℕ, 0 < aprioriThresholdSeq B n
  | 0 => one_pos
  | n + 1 => lt_min (half_pos (aprioriThresholdSeq_pos B n))
      (one_div_pos.mpr (mul_pos (by positivity) (by positivity)))

private lemma aprioriThresholdSeq_le_half_pow (B : ℝ → ℝ) :
    ∀ n : ℕ, aprioriThresholdSeq B n ≤ (1 / 2 : ℝ) ^ n
  | 0 => by simp [aprioriThresholdSeq]
  | n + 1 => (min_le_left _ _).trans (by
      linarith [aprioriThresholdSeq_le_half_pow B n, pow_succ (1 / 2 : ℝ) n])

private lemma exists_apriori_rule_of_nonneg_bound {B : ℝ → ℝ} (hB : ∀ μ > 0, 0 ≤ B μ) :
    ∃ μRule : ℝ → ℝ, (∀ δ > 0, 0 < μRule δ) ∧ Tendsto μRule (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ : ℝ ↦ δ * B (μRule δ)) (𝓝[>] 0) (𝓝 0) := by
  classical
  set d : ℕ → ℝ := aprioriThresholdSeq B
  have hd_pos : ∀ n, 0 < d n := aprioriThresholdSeq_pos B
  have hd_anti : StrictAnti d := strictAnti_nat_of_succ_lt fun n ↦
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hd_pos n))
  have hd_lim : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hd_pos n).le) (aprioriThresholdSeq_le_half_pow B)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hex_le : ∀ {δ : ℝ}, 0 < δ → ∃ k : ℕ, d k ≤ δ := fun {δ} hδ ↦
    let ⟨k, hk⟩ := (hd_lim.eventually (gt_mem_nhds hδ)).exists; ⟨k, hk.le⟩
  let μRule : ℝ → ℝ := fun δ ↦
    if h : 0 < δ ∧ δ < d 1 then 1 / ((max 1 (Nat.find (hex_le h.1) - 1) : ℕ) : ℝ) else 1
  have hμ_pos : ∀ δ > 0, 0 < μRule δ := fun δ _ ↦ by dsimp [μRule]; split_ifs <;> positivity
  have hstep : ∀ {M : ℕ} {δ : ℝ}, 0 < δ → δ < d (M + 1) →
      μRule δ ≤ 1 / ((M : ℝ) + 1) ∧ 0 ≤ δ * B (μRule δ) ∧
        δ * B (μRule δ) ≤ 1 / ((M : ℝ) + 1) := by
    intro M δ hδ hδM
    have hcond : 0 < δ ∧ δ < d 1 :=
      ⟨hδ, hδM.trans_le (hd_anti.antitone (Nat.succ_le_succ (Nat.zero_le M)))⟩
    set K : ℕ := Nat.find (hex_le hδ)
    have hK_spec : d K ≤ δ := Nat.find_spec (hex_le hδ)
    have hK_ge_two : 2 ≤ K := by
      by_contra hlt; have hd10 := hd_anti zero_lt_one; interval_cases K <;> linarith [hcond.2]
    set m : ℕ := K - 1
    have hδ_lt_dm : δ < d m := not_le.mp (Nat.find_min (hex_le hδ) (by omega))
    have hdm1_le : d (m + 1) ≤ δ := (show K = m + 1 by omega) ▸ hK_spec
    have hm_gt_M : M < m := by
      by_contra hle; linarith [hd_anti.antitone (show m + 1 ≤ M + 1 by omega)]
    have hm_ge_M1 : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show M + 1 ≤ m by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hμ_eq : μRule δ = 1 / (m : ℝ) := by
      dsimp only [μRule]
      rw [dite_eq_left_of_eq_true (eq_true hcond), max_eq_right (show 1 ≤ m by omega)]
    have hdm_def : d m ≤ 1 / ((m : ℝ) * (1 + max (B (1 / (m : ℝ))) 0)) := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hk]; exact min_le_right _ _
    set D : ℝ := 1 + max (B (1 / (m : ℝ))) 0
    have hD_pos : 0 < D := by dsimp [D]; positivity
    have hBD : B (1 / (m : ℝ)) ≤ D := by dsimp [D]; linarith [le_max_left (B (1 / (m : ℝ))) 0]
    refine ⟨hμ_eq ▸ one_div_le_one_div_of_le (by positivity) hm_ge_M1,
      hμ_eq ▸ mul_nonneg hδ.le (hB _ (one_div_pos.mpr hm_pos)), ?_⟩
    rw [hμ_eq]
    have h1 : δ * B (1 / (m : ℝ)) ≤ (1 / ((m : ℝ) * D)) * D :=
      ((mul_le_mul_of_nonneg_left hBD hδ.le).trans
        (mul_le_mul_of_nonneg_right hδ_lt_dm.le hD_pos.le)).trans
        (mul_le_mul_of_nonneg_right hdm_def hD_pos.le)
    rw [show (1 / ((m : ℝ) * D)) * D = 1 / (m : ℝ) by field_simp [hm_pos.ne', hD_pos.ne']] at h1
    exact h1.trans (one_div_le_one_div_of_le (by positivity) hm_ge_M1)
  refine ⟨μRule, hμ_pos, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_,
    Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨d (M + 1), hd_pos (M + 1), fun δ hδ_pos hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hdist
    rw [Real.dist_eq, sub_zero, abs_of_pos (hμ_pos δ hδ_pos)]
    exact (hstep hδ_pos hdist).1.trans_lt hM
  · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨d (M + 1), hd_pos (M + 1), fun δ hδ_pos hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hdist
    obtain ⟨_, hnonneg, hprod_le⟩ := hstep hδ_pos hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; exact hprod_le.trans_lt hM

/-- Given any finite family of regularization strategies $R^i_\mu : Y \to X$ ($i \in \iota$) for a
partial linear operator $T : Y \to X$ between inner product spaces, there exists a single a priori
parameter choice rule $\mu : \mathbb{R} \to \mathbb{R}$ such that $(R^i_\mu, \mu)$ is a convergent
regularization method for $T$ for every $i \in \iota$. -/
theorem exists_simultaneous_apriori_convergentRegularizationMethod
    {ι : Type*} [Finite ι] (T : Y →ₗ.[𝕜] X) (R : ι → ℝ → (Y →L[𝕜] X))
    (hR : ∀ i, IsRegularizationStrategy T (R i)) :
    ∃ μRule : ℝ → ℝ, (∀ δ > 0, 0 < μRule δ) ∧ Tendsto μRule (𝓝[>] 0) (𝓝 0) ∧
      ∀ i, IsConvergentRegularizationMethod T (R i) μRule := by
  cases nonempty_fintype ι
  obtain ⟨μRule, hμ_pos, hμ_lim, hB_lim⟩ := exists_apriori_rule_of_nonneg_bound
    (B := fun μ ↦ ∑ i : ι, ‖R i μ‖) fun μ _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg (R i μ)
  refine ⟨μRule, hμ_pos, hμ_lim, fun i ↦
    isConvergentRegularizationMethod_of_tendsto_mul_norm (hR i) hμ_pos hμ_lim
      (squeeze_zero' ?_ ?_ hB_lim)⟩
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_nonneg (mem_Ioi.mp hδ).le (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (R j (μRule δ))) (Finset.mem_univ i))
      (mem_Ioi.mp hδ).le

/-- For every regularization strategy $R_\mu : Y \to X$ of a partial linear operator $T : Y \to X$
between inner product spaces, there exists an a priori parameter choice rule
$\mu : \mathbb{R} \to \mathbb{R}$ such that $(R_\mu, \mu)$ is a convergent regularization method
for $T$. -/
theorem exists_apriori_convergentRegularizationMethod
    (T : Y →ₗ.[𝕜] X) (R : ℝ → (Y →L[𝕜] X)) (hR : IsRegularizationStrategy T R) :
    ∃ μRule : ℝ → ℝ, IsConvergentRegularizationMethod T R μRule :=
  let ⟨μRule, _, _, hall⟩ := exists_simultaneous_apriori_convergentRegularizationMethod
    (ι := Unit) T (fun _ ↦ R) (fun _ ↦ hR); ⟨μRule, hall ()⟩

end AbstractRegularization

/-! ### Bounded $L^2(\mathbb{R})$ Regularization Operators $R_\mu^i$ and Source Approximations -/

/-- Essential boundedness $R_\mu^i \in L^\infty(\mathbb{R}; \mathbb{C})$ of each regularization
frequency multiplier for $\omega, \beta, \nu, x_0, \mu > 0$ and $0 < \alpha \le 1$. -/
theorem memLp_top_regSymbol (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ) :
    MemLp (regSymbol i ω β ν x₀ α μ) ∞ volume :=
  let ⟨B, _, hB⟩ := exists_uniform_bound_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ
  memLp_top_of_bound
    (continuous_regSymbol i hω hβ hν hx₀ hα₀ hα₁).aestronglyMeasurable B (.of_forall hB)

/-- Bounded frequency-domain regularization operator
$R_\mu^i : L^2(\mathbb{R}; \mathbb{C}) \to L^2(\mathbb{R}; \mathbb{C})$ acting by pointwise
multiplication with `regSymbol i ω β ν x₀ α μ` for $\omega, \beta, \nu, x_0, \mu > 0$ and
$0 < \alpha \le 1$ (and $0$ outside the admissible parameter region). -/
def regFreqCLM (i : Fin 3) (ω β ν x₀ α μ : ℝ) :
    Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  if h : 0 < ω ∧ 0 < β ∧ 0 < ν ∧ 0 < x₀ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < μ then
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2
      ((memLp_top_regSymbol i h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2.1 h.2.2.2.2.2.2).toLp (regSymbol i ω β ν x₀ α μ))
  else 0

/-- Almost-everywhere evaluation `(R_\mu^i \widehat{y})(\xi) = R_\mu^i(\xi) \widehat{y}(\xi)` of
the frequency-domain regularization operator on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem coeFn_regFreqCLM (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ)
    (yHat : Lp (α := ℝ) ℂ 2 volume) :
    (regFreqCLM i ω β ν x₀ α μ yHat : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ regSymbol i ω β ν x₀ α μ ξ * (yHat : ℝ → ℂ) ξ := by
  have hcond : 0 < ω ∧ 0 < β ∧ 0 < ν ∧ 0 < x₀ ∧ 0 < α ∧ α ≤ 1 ∧ 0 < μ :=
    ⟨hω, hβ, hν, hx₀, hα₀, hα₁, hμ⟩
  set hmem := memLp_top_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ
  rw [regFreqCLM, dite_eq_left_of_eq_true (eq_true hcond),
    ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2)
      (hmem.toLp (regSymbol i ω β ν x₀ α μ)) yHat, hmem.coeFn_toLp] with ξ h1 h2
  rw [h1, h2, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- Pointwise $L^2(\mathbb{R})$ norm bound
$\|R_\mu^i \widehat{y}\|_{L^2} \le \bigl(\sup_{\xi \in \mathbb{R}} |R_\mu^i(\xi)|\bigr)
\|\widehat{y}\|_{L^2}$ for $\omega, \beta, \nu, x_0, \mu > 0$ and $0 < \alpha \le 1$. -/
theorem norm_regFreqCLM_apply_le_sSup (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ)
    (yHat : Lp (α := ℝ) ℂ 2 volume) :
    ‖regFreqCLM i ω β ν x₀ α μ yHat‖ ≤
      sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) * ‖yHat‖ := by
  set S : ℝ := sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖)
  have hS_ge : ∀ ξ : ℝ, ‖regSymbol i ω β ν x₀ α μ ξ‖ ≤ S := fun ξ ↦
    le_csSup (bddAbove_range_norm_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ) ⟨ξ, rfl⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg ((norm_nonneg _).trans (hS_ge 0)) (norm_nonneg yHat))
  rw [norm_sq_Lp_two_eq_integral, mul_pow, norm_sq_Lp_two_eq_integral, ← integral_const_mul]
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (regFreqCLM i ω β ν x₀ α μ yHat))).mp
      (Lp.memLp (regFreqCLM i ω β ν x₀ α μ yHat)))
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable yHat)).mp
      (Lp.memLp yHat)).const_mul (S ^ 2)) ?_
  filter_upwards [coeFn_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁ hμ yHat] with ξ hξ
  rw [hξ, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS_ge ξ) 2) (sq_nonneg _)

/-- Operator norm bound $\|R_\mu^i\| \le \sup_{\xi \in \mathbb{R}} |R_\mu^i(\xi)|$ on
$L^2(\mathbb{R}; \mathbb{C})$ for $\omega, \beta, \nu, x_0, \mu > 0$ and $0 < \alpha \le 1$. -/
theorem norm_regFreqCLM_le_sSup (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ) :
    ‖regFreqCLM i ω β ν x₀ α μ‖ ≤ sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) :=
  ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg (regSymbol i ω β ν x₀ α μ 0)).trans
      (le_csSup (bddAbove_range_norm_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ) ⟨0, rfl⟩))
    (norm_regFreqCLM_apply_le_sSup i hω hβ hν hx₀ hα₀ hα₁ hμ)

/-- Strict operator norm bound $\|R_\mu^i\| < M_i / \mu^2$ on $L^2(\mathbb{R}; \mathbb{C})$ for
$\omega, \beta, \nu, x_0 > 0$, $0 < \alpha \le 1$, and $0 < \mu < 1$. -/
theorem norm_regFreqCLM_lt (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ‖regFreqCLM i ω β ν x₀ α μ‖ < regBoundM i ω β ν x₀ α / μ ^ 2 :=
  (norm_regFreqCLM_le_sSup i hω hβ hν hx₀ hα₀ hα₁ hμ₀).trans_lt
    (sSup_norm_regSymbol_lt i hω hβ hν hx₀ hα₀ hα₁ hμ₀ hμ₁)

/-- Bounded time-domain regularization operator
$y \mapsto \mathcal{F}^{-1}(R_\mu^i \mathcal{F} y)$ on $L^2(\mathbb{R}; \mathbb{C})$. -/
def regSourceCLM (i : Fin 3) (ω β ν x₀ α μ : ℝ) :
    Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  fourierInvL2.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    regFreqCLM i ω β ν x₀ α μ ∘L fourierL2.toContinuousLinearEquiv.toContinuousLinearMap

theorem regSourceCLM_apply (i : Fin 3) (ω β ν x₀ α μ : ℝ) (y : Lp (α := ℝ) ℂ 2 volume) :
    regSourceCLM i ω β ν x₀ α μ y = fourierInvL2 (regFreqCLM i ω β ν x₀ α μ (fourierL2 y)) := by
  unfold regSourceCLM; rfl

/-- Frequency representation $\mathcal{F}(R_\mu^i y) = R_\mu^i (\mathcal{F} y)$ on
$L^2(\mathbb{R}; \mathbb{C})$. -/
@[simp, grind =]
theorem fourierL2_regSourceCLM (i : Fin 3) (ω β ν x₀ α μ : ℝ) (y : Lp (α := ℝ) ℂ 2 volume) :
    fourierL2 (regSourceCLM i ω β ν x₀ α μ y) = regFreqCLM i ω β ν x₀ α μ (fourierL2 y) := by
  rw [regSourceCLM_apply, fourierL2_fourierInvL2]

/-- Unitary Plancherel conjugation preserves the operator norm:
`‖regSourceCLM i ω β ν x₀ α μ‖ = ‖regFreqCLM i ω β ν x₀ α μ‖`. -/
theorem norm_regSourceCLM_eq_norm_regFreqCLM (i : Fin 3) (ω β ν x₀ α μ : ℝ) :
    ‖regSourceCLM i ω β ν x₀ α μ‖ = ‖regFreqCLM i ω β ν x₀ α μ‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun yHat ↦ ?_)
  · rw [regSourceCLM_apply, norm_fourierInvL2, ← norm_fourierL2 y]
    exact (regFreqCLM i ω β ν x₀ α μ).le_opNorm (fourierL2 y)
  · have h := (regSourceCLM i ω β ν x₀ α μ).le_opNorm (fourierInvL2 yHat)
    rwa [regSourceCLM_apply, fourierL2_fourierInvL2, norm_fourierInvL2, norm_fourierInvL2] at h

/-- Strict operator norm bound $\|R_\mu^i\| < M_i / \mu^2$ for the time-domain regularization
operator on $L^2(\mathbb{R}; \mathbb{C})$ when $0 < \mu < 1$. -/
theorem norm_regSourceCLM_lt (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ‖regSourceCLM i ω β ν x₀ α μ‖ < regBoundM i ω β ν x₀ α / μ ^ 2 := by
  rw [norm_regSourceCLM_eq_norm_regFreqCLM]
  exact norm_regFreqCLM_lt i hω hβ hν hx₀ hα₀ hα₁ hμ₀ hμ₁

/-- Regularized source approximation $\widehat{f}_{\delta, \mu}^i = R_\mu^i \widehat{y}_\delta$
in the frequency domain $L^2(\mathbb{R}; \mathbb{C})$. -/
def regularizedSourceFreq (i : Fin 3) (ω β ν x₀ α μ : ℝ)
    (yδHat : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume :=
  regFreqCLM i ω β ν x₀ α μ yδHat

theorem regularizedSourceFreq_def (i : Fin 3) (ω β ν x₀ α μ : ℝ)
    (yδHat : Lp (α := ℝ) ℂ 2 volume) :
    regularizedSourceFreq i ω β ν x₀ α μ yδHat = regFreqCLM i ω β ν x₀ α μ yδHat := by
  unfold regularizedSourceFreq; rfl

/-- Almost-everywhere pointwise representation
$\widehat{f}_{\delta, \mu}^i(\xi) = R_\mu^i(\xi) \widehat{y}_\delta(\xi)$ on $\mathbb{R}$. -/
theorem coeFn_regularizedSourceFreq (i : Fin 3) {ω β ν x₀ α μ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ)
    (yδHat : Lp (α := ℝ) ℂ 2 volume) :
    (regularizedSourceFreq i ω β ν x₀ α μ yδHat : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ regSymbol i ω β ν x₀ α μ ξ * (yδHat : ℝ → ℂ) ξ :=
  regularizedSourceFreq_def i ω β ν x₀ α μ yδHat ▸
    coeFn_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁ hμ yδHat

/-- Regularized source approximation
$f_{\delta, \mu}^i = \mathcal{F}^{-1}(R_\mu^i \mathcal{F} y_\delta)$ in the time domain
$L^2(\mathbb{R}; \mathbb{C})$. -/
def regularizedSource (i : Fin 3) (ω β ν x₀ α μ : ℝ)
    (yδ : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume :=
  regSourceCLM i ω β ν x₀ α μ yδ

theorem regularizedSource_def (i : Fin 3) (ω β ν x₀ α μ : ℝ) (yδ : Lp (α := ℝ) ℂ 2 volume) :
    regularizedSource i ω β ν x₀ α μ yδ = regSourceCLM i ω β ν x₀ α μ yδ := by
  unfold regularizedSource; rfl

/-- Plancherel transform identity
$\mathcal{F}(f_{\delta, \mu}^i) = \widehat{f}_{\delta, \mu}^i(\mathcal{F} y_\delta)$ in
$L^2(\mathbb{R}; \mathbb{C})$. -/
@[simp, grind =]
theorem fourierL2_regularizedSource (i : Fin 3) (ω β ν x₀ α μ : ℝ)
    (yδ : Lp (α := ℝ) ℂ 2 volume) :
    fourierL2 (regularizedSource i ω β ν x₀ α μ yδ) =
      regularizedSourceFreq i ω β ν x₀ α μ (fourierL2 yδ) := by
  rw [regularizedSource_def, regularizedSourceFreq_def, fourierL2_regSourceCLM]

/-- Plancherel isometry reduction of $\|f - f_{\delta, \mu}^i\|_{L^2}$ to
$\|\widehat{f} - R_\mu^i \widehat{y}_\delta\|_{L^2}$. -/
theorem norm_sub_regularizedSource_eq (i : Fin 3) (ω β ν x₀ α μ : ℝ)
    (f yδ : Lp (α := ℝ) ℂ 2 volume) :
    ‖f - regularizedSource i ω β ν x₀ α μ yδ‖ =
      ‖fourierL2 f - regFreqCLM i ω β ν x₀ α μ (fourierL2 yδ)‖ := by
  rw [← norm_fourierL2, map_sub, fourierL2_regularizedSource, regularizedSourceFreq_def]

/-! ### Regularization Strategy Consistency and Convergent Regularization Methods -/

private lemma continuous_regFilterDenom_right (i : Fin 3) (μ : ℝ) :
    Continuous (fun ξ : ℝ ↦ regFilterDenom i μ ξ) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, regFilterDenom_zero,
    regFilterDenom_one, regFilterDenom_two] <;> fun_prop

private lemma continuous_regFilterDenom_left (i : Fin 3) (ξ : ℝ) :
    Continuous (fun μ : ℝ ↦ regFilterDenom i μ ξ) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, regFilterDenom_zero,
    regFilterDenom_one, regFilterDenom_two] <;> fun_prop

/-- Each frequency-domain multiplier family `regFreqCLM i ω β ν x₀ α` ($i \in \{0, 1, 2\}$) is a
regularization strategy for the unbounded inverse source operator `invSourceFreqPMap ω β ν x₀ α`
on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem isRegularizationStrategy_regFreqCLM (i : Fin 3) {ω β ν x₀ α : ℝ} (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsRegularizationStrategy (invSourceFreqPMap ω β ν x₀ α) (regFreqCLM i ω β ν x₀ α) := by
  rw [isRegularizationStrategy_iff]; intro yHat
  set g : Lp (α := ℝ) ℂ 2 volume := invSourceFreqPMap ω β ν x₀ α yHat
  let hTarget : ℝ → ℂ := fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat.1 : ℝ → ℂ) ξ
  have hmem : MemLp hTarget 2 volume := mem_domain_invSourceFreqPMap_iff.mp yHat.2
  have hsq_tend : Tendsto
      (fun μ : ℝ ↦ ‖regFreqCLM i ω β ν x₀ α μ yHat.1 - g‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcongr : (fun μ : ℝ ↦ ‖regFreqCLM i ω β ν x₀ α μ yHat.1 - g‖ ^ 2) =ᶠ[𝓝[>] 0]
        fun μ : ℝ ↦ ∫ ξ : ℝ, (1 - 1 / regFilterDenom i μ ξ) ^ 2 * ‖hTarget ξ‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      rw [norm_sq_Lp_two_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (regFreqCLM i ω β ν x₀ α μ yHat.1) g,
        coeFn_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁ (mem_Ioi.mp hμ) yHat.1,
        coeFn_invSourceFreqPMap ω β ν x₀ α yHat] with ξ hsub hreg hinv
      rw [hsub, Pi.sub_apply, hreg, hinv]
      have hden_pos := regFilterDenom_pos i μ ξ
      have hfactor : regSymbol i ω β ν x₀ α μ ξ * (yHat.1 : ℝ → ℂ) ξ - hTarget ξ =
          (((1 / regFilterDenom i μ ξ - 1 : ℝ) : ℂ)) * hTarget ξ := by
        dsimp [hTarget]; rw [regSymbol_def]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hden_pos.ne']
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (div_le_one_of_le₀ (one_le_regFilterDenom i μ ξ) hden_pos.le)), mul_pow]
    refine Tendsto.congr' hcongr.symm ?_
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun μ ξ ↦ (1 - 1 / regFilterDenom i μ ξ) ^ 2 * ‖hTarget ξ‖ ^ 2)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun ξ ↦ ‖hTarget ξ‖ ^ 2)
      (.of_forall fun μ ↦
        (((continuous_const.sub (continuous_const.div (continuous_regFilterDenom_right i μ)
          fun ξ ↦ (regFilterDenom_pos i μ ξ).ne')).pow 2).aestronglyMeasurable).mul
          (hmem.aestronglyMeasurable.norm.pow 2))
      (.of_forall fun μ ↦ .of_forall fun ξ ↦ by
        have hpos := regFilterDenom_pos i μ ξ
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
          (sub_nonneg.mpr (div_le_one_of_le₀ (one_le_regFilterDenom i μ ξ) hpos.le))
          (by linarith [one_div_pos.mpr hpos])))
      ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)
      (.of_forall fun ξ ↦ by
        have hden0 : regFilterDenom i 0 ξ = 1 := by fin_cases i <;> simp
        have hc : Continuous (fun μ : ℝ ↦ (1 - 1 / regFilterDenom i μ ξ) ^ 2) :=
          (continuous_const.sub (continuous_const.div (continuous_regFilterDenom_left i ξ)
            fun μ ↦ (regFilterDenom_pos i μ ξ).ne')).pow 2
        have ht : Tendsto (fun μ : ℝ ↦ (1 - 1 / regFilterDenom i μ ξ) ^ 2) (𝓝[>] 0)
            (𝓝 ((1 - 1 / regFilterDenom i 0 ξ) ^ 2)) :=
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        rw [hden0, div_one, sub_self, zero_pow two_ne_zero] at ht
        simpa only [zero_mul] using ht.mul_const (‖hTarget ξ‖ ^ 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun μ ↦ Real.sqrt_sq (norm_nonneg _)

/-- Each time-domain operator family `regSourceCLM i ω β ν x₀ α` ($i \in \{0, 1, 2\}$) is a
regularization strategy for the unbounded time-domain inverse source operator
`invSourcePMap ω β ν x₀ α` on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem isRegularizationStrategy_regSourceCLM (i : Fin 3) {ω β ν x₀ α : ℝ} (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsRegularizationStrategy (invSourcePMap ω β ν x₀ α) (regSourceCLM i ω β ν x₀ α) := by
  rw [isRegularizationStrategy_iff]; intro y
  have hfreq := isRegularizationStrategy_iff _ _
    |>.mp (isRegularizationStrategy_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁)
    ⟨fourierL2 y.1, mem_domain_invSourcePMap_iff.mp y.2⟩
  rw [invSourcePMap_apply]
  exact (fourierInvL2.continuous.tendsto _ |>.comp hfreq).congr fun μ ↦
    (regSourceCLM_apply i ω β ν x₀ α μ y.1).symm

/-- Plancherel equivalence between convergent regularization in the time domain and in the
frequency domain for any parameter choice rule `μRule`. -/
theorem isConvergentRegularizationMethod_regSourceCLM_iff (i : Fin 3)
    (ω β ν x₀ α : ℝ) (μRule : ℝ → ℝ) :
    IsConvergentRegularizationMethod (invSourcePMap ω β ν x₀ α)
        (regSourceCLM i ω β ν x₀ α) μRule ↔
      IsConvergentRegularizationMethod (invSourceFreqPMap ω β ν x₀ α)
        (regFreqCLM i ω β ν x₀ α) μRule := by
  rw [isConvergentRegularizationMethod_iff, isConvergentRegularizationMethod_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hTime yHat ε hε ↦ ?_,
    fun hFreq y ε hε ↦ ?_⟩
  · have hy_mem : fourierInvL2 yHat.1 ∈ (invSourcePMap ω β ν x₀ α).domain := by
      rw [mem_domain_invSourcePMap_iff, fourierL2_fourierInvL2]; exact yHat.2
    obtain ⟨δ₀, hδ₀, hball⟩ := hTime ⟨fourierInvL2 yHat.1, hy_mem⟩ ε hε
    refine ⟨δ₀, hδ₀, fun δ hδ yδHat hyδ ↦ ?_⟩
    have hlt := hball δ hδ (fourierInvL2 yδHat) (by rwa [← map_sub, norm_fourierInvL2])
    rw [← norm_fourierL2, map_sub, fourierL2_invSourcePMap, fourierL2_regSourceCLM] at hlt
    have hsub_eq : (⟨fourierL2 (fourierInvL2 yHat.1),
        mem_domain_invSourcePMap_iff.mp hy_mem⟩ : (invSourceFreqPMap ω β ν x₀ α).domain) =
        yHat := by ext1; exact fourierL2_fourierInvL2 yHat.1
    rwa [hsub_eq, fourierL2_fourierInvL2] at hlt
  · obtain ⟨δ₀, hδ₀, hball⟩ :=
      hFreq ⟨fourierL2 y.1, mem_domain_invSourcePMap_iff.mp y.2⟩ ε hε
    refine ⟨δ₀, hδ₀, fun δ hδ yδ hyδ ↦ ?_⟩
    have hlt := hball δ hδ (fourierL2 yδ) (by rwa [← map_sub, norm_fourierL2])
    rwa [← norm_fourierL2, map_sub, fourierL2_invSourcePMap, fourierL2_regSourceCLM]

/-- Specialization of any convergent regularization method for `invSourcePMap` and `regSourceCLM`
to classical $L^2(\mathbb{R})$ solutions of the time-fractional parabolic problem. -/
theorem IsConvergentRegularizationMethod.parabolicSolution_tendsto
    {i : Fin 3} {α ω β ν x₀ : ℝ} {μRule : ℝ → ℝ}
    (hconv : IsConvergentRegularizationMethod (invSourcePMap ω β ν x₀ α)
      (regSourceCLM i ω β ν x₀ α) μRule)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ} (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ yδ : Lp (α := ℝ) ℂ 2 volume,
      ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ →
        ‖realToComplexL2 (hsol.f_memLp.toLp f) -
          regularizedSource i ω β ν x₀ α (μRule δ) yδ‖ < ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hball⟩ := (isConvergentRegularizationMethod_iff _ _ _ |>.mp hconv).2.2
    ⟨realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y),
      parabolicSolution_mem_domain_invSourcePMap hα₀ hα₁ hω hβ hν hx₀ hsol⟩ ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ yδ hyδ ↦ ?_⟩
  have hlt := hball δ hδ yδ hyδ
  rwa [invSourcePMap_parabolicSolution_eq hα₀ hα₁ hω hβ hν hx₀ hsol,
    ← regularizedSource_def] at hlt

/-- Explicit closed-form a priori parameter choice rule $\mu(\delta) = \min(\delta^{1/4}, 1/2)$
making $(R_\mu^i, \mu)$ a convergent regularization method in both the frequency and time domains
for every $i \in \{0, 1, 2\}$. -/
theorem isConvergentRegularizationMethod_min_rpow_quarter (i : Fin 3) {ω β ν x₀ α : ℝ}
    (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsConvergentRegularizationMethod (invSourceFreqPMap ω β ν x₀ α)
        (regFreqCLM i ω β ν x₀ α) (fun δ : ℝ ↦ min (δ ^ (1 / 4 : ℝ)) (1 / 2)) ∧
      IsConvergentRegularizationMethod (invSourcePMap ω β ν x₀ α)
        (regSourceCLM i ω β ν x₀ α) (fun δ : ℝ ↦ min (δ ^ (1 / 4 : ℝ)) (1 / 2)) := by
  set μRule : ℝ → ℝ := fun δ ↦ min (δ ^ (1 / 4 : ℝ)) (1 / 2)
  have hμ_pos : ∀ δ > 0, 0 < μRule δ := fun δ hδ ↦
    lt_min (Real.rpow_pos_of_pos hδ _) (by positivity)
  have hrpow_lim : Tendsto (fun δ : ℝ ↦ δ ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ δ ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      ((Real.continuous_rpow_const (by positivity)).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [Real.zero_rpow (by positivity)] at h0
  have hev_lt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ (1 / 4 : ℝ) < 1 / 2 :=
    hrpow_lim.eventually (gt_mem_nhds (by positivity))
  have hμ_lim : Tendsto μRule (𝓝[>] 0) (𝓝 0) :=
    hrpow_lim.congr' (hev_lt.mono fun δ hlt ↦ (min_eq_left hlt.le).symm)
  have hstab : Tendsto (fun δ : ℝ ↦ δ * ‖regFreqCLM i ω β ν x₀ α (μRule δ)‖) (𝓝[>] 0) (𝓝 0) := by
    have hhalf_lim :
        Tendsto (fun δ : ℝ ↦ regBoundM i ω β ν x₀ α * δ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ ↦ regBoundM i ω β ν x₀ α * δ ^ (1 / 2 : ℝ)) (𝓝[>] 0)
          (𝓝 (regBoundM i ω β ν x₀ α * (0 : ℝ) ^ (1 / 2 : ℝ))) :=
        ((continuous_const.mul (Real.continuous_rpow_const (by positivity))).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rwa [Real.zero_rpow (by positivity), mul_zero] at h0
    refine squeeze_zero' ?_ ?_ hhalf_lim
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_nonneg (mem_Ioi.mp hδ).le (norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin, hev_lt] with δ hδ hlt
      have hδ_pos : 0 < δ := mem_Ioi.mp hδ
      have hμ_lt_one : μRule δ < 1 := by linarith [min_le_right (δ ^ (1 / 4 : ℝ)) (1 / 2)]
      have hnorm := (norm_regFreqCLM_lt i hω hβ hν hx₀ hα₀ hα₁ (hμ_pos δ hδ_pos) hμ_lt_one).le
      have hsq : (μRule δ) ^ 2 = δ ^ (1 / 2 : ℝ) := by
        dsimp only [μRule]
        rw [min_eq_left hlt.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le]; congr 1; norm_num
      have h1 : δ * ‖regFreqCLM i ω β ν x₀ α (μRule δ)‖ ≤
          regBoundM i ω β ν x₀ α * (δ ^ (1 : ℝ) * (δ ^ (1 / 2 : ℝ))⁻¹) := by
        refine (mul_le_mul_of_nonneg_left hnorm hδ_pos.le).trans_eq ?_
        rw [hsq, Real.rpow_one]; ring
      rwa [← Real.rpow_neg hδ_pos.le, ← Real.rpow_add hδ_pos,
        show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
  have hFreq := isConvergentRegularizationMethod_of_tendsto_mul_norm
    (isRegularizationStrategy_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁) hμ_pos hμ_lim hstab
  exact ⟨hFreq, (isConvergentRegularizationMethod_regSourceCLM_iff i ω β ν x₀ α μRule).mpr hFreq⟩

/-- Existence of an a priori parameter choice rule $\mu(\delta) > 0$ with
$\lim_{\delta \to 0^+} \mu(\delta) = 0$ such that $(R_\mu^i, \mu)$ for all $i \in \{0, 1, 2\}$
constitute convergent regularization methods in both the frequency and time domains and recover
the exact source $f$ in $L^2(\mathbb{R})$ as $\delta \to 0^+$ for every classical solution
$(u, f, y)$ of the time-fractional parabolic problem with interior observation
$y(t) = u(x_0, t)$. -/
theorem convergent_regularization_operators {α ω β ν x₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) :
    ∃ μRule : ℝ → ℝ, (∀ δ > 0, 0 < μRule δ) ∧ Tendsto μRule (𝓝[>] 0) (𝓝 0) ∧
      (∀ i : Fin 3, IsConvergentRegularizationMethod (invSourceFreqPMap ω β ν x₀ α)
        (regFreqCLM i ω β ν x₀ α) μRule) ∧
      (∀ i : Fin 3, IsConvergentRegularizationMethod (invSourcePMap ω β ν x₀ α)
        (regSourceCLM i ω β ν x₀ α) μRule) ∧
      (∀ (u : ℝ → ℝ → ℝ) (f y : ℝ → ℝ)
        (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) (i : Fin 3),
        ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ yδ : Lp (α := ℝ) ℂ 2 volume,
          ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ →
            ‖realToComplexL2 (hsol.f_memLp.toLp f) -
              regularizedSource i ω β ν x₀ α (μRule δ) yδ‖ < ε) := by
  obtain ⟨μRule, hμ_pos, hμ_lim, hFreq⟩ :=
    exists_simultaneous_apriori_convergentRegularizationMethod (ι := Fin 3)
      (invSourceFreqPMap ω β ν x₀ α) (fun i ↦ regFreqCLM i ω β ν x₀ α)
      (fun i ↦ isRegularizationStrategy_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁)
  have hTime : ∀ i : Fin 3, IsConvergentRegularizationMethod (invSourcePMap ω β ν x₀ α)
      (regSourceCLM i ω β ν x₀ α) μRule := fun i ↦
    (isConvergentRegularizationMethod_regSourceCLM_iff i ω β ν x₀ α μRule).mpr (hFreq i)
  exact ⟨μRule, hμ_pos, hμ_lim, hFreq, hTime,
    fun _ _ _ hsol i ↦ (hTime i).parabolicSolution_tendsto hα₀ hα₁ hω hβ hν hx₀ hsol⟩

end Papers.arxiv_2604_03055
