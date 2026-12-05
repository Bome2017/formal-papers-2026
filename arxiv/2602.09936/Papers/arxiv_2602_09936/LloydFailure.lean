module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09936.Defs
public import Papers.arxiv_2602_09936.Algorithms
public import Papers.arxiv_2602_09936.ChiBoundsAndDistances
public import Papers.arxiv_2602_09936.StandardResults

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of Lloyd's Algorithm in High Dimensions

Formalizes Section 3.2 and Appendix C (`\label{sec:AnalysisLloyd}`) of `arXiv:2602.09936v1`,
establishing high-dimensional reassignment upper bounds and persistence of approximately balanced
partitions as fixed points of Lloyd's batch $k$-means algorithm.

## Main declarations

- `lloydSigmaThreshold`, `lloydRho`, `lloydRho_eq_chiBoundRho`, `lloydRho_nonneg`,
  `lloydRho_lt_one`, `lloyd_single_sample_prob_le`: single-sample reassignment upper bound
  (`\label{thm:maindiff}`).
- `lloydTypicalSigma`, `lloydTypicalRho`, `lloydTypicalRho_eq_chiBoundRho`,
  `lloydSigmaThreshold_lt_lloydTypicalSigma`, `lloydRho_le_lloydTypicalRho`,
  `lloyd_approxBalanced_single_sample_prob_le`: uniform reassignment bound for $q$-approximately
  balanced partitions (`\label{thm:maindiff:typical}`).
- `lloydTypicalSigma_sq_isBigO`, `lloydTypicalRho_isBigO`: large-$n$ asymptotics
  (`\label{rem:maindiff:typical:asymptotics}`).
- `isApproxBalanced_of_abs_sub_half_lt`, `card_small_cluster_partitions_le`,
  `tendsto_prob_isApproxBalanced_of_growing`: concentration of growing-$q$ balanced partitions
  (`\label{rmk:qChanging}`).
- `lloyd_exists_not_fixed_approxBalanced_prob_le`,
  `lloyd_exists_not_fixed_approxBalanced_prob_le_random`: union bound over all approximately
  balanced partitions and random ground-truth labels (`\label{cor:maindiff:typical:all0}`).

## Source correspondence (`main.tex`)

- `\label{thm:maindiff}`, `\label{eq:maindiff:req0}`, `\label{eq:maindiff:single_sample_bound}`,
  `\label{eq:maindiff:rho}`: `lloydSigmaThreshold`, `lloydRho`, `lloyd_single_sample_prob_le`.
- `\label{thm:maindiff:typical}`, `\label{eq:maindiff:typical:sigma}`,
  `\label{eq:maindiff:typical:pr}`, `\label{eq:maindiff:typical:rho}`: `lloydTypicalSigma`,
  `lloydTypicalRho`, `lloyd_approxBalanced_single_sample_prob_le`.
- `\label{rem:maindiff:typical:asymptotics}`: `lloydTypicalSigma_sq_isBigO`,
  `lloydTypicalRho_isBigO`.
- `\label{rmk:qChanging}`: `isApproxBalanced_of_abs_sub_half_lt`,
  `card_small_cluster_partitions_le`, `tendsto_prob_isApproxBalanced_of_growing`.
- `\label{cor:maindiff:typical:all0}`: `lloyd_exists_not_fixed_approxBalanced_prob_le`,
  `lloyd_exists_not_fixed_approxBalanced_prob_le_random`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Asymptotics Topology

namespace Papers.arxiv_2602_09936

/-! ### Single-Sample Reassignment Bound -/

/-- Noise threshold $\sigma_{\mathrm{thr}}(\tau, c, \overline{c}) =
\frac{\sqrt{2\overline{c}}\,\tau\,(c - 1)}{\sqrt{c(c + \overline{c})}}$
for the single-sample Lloyd reassignment bound (`\label{eq:maindiff:req0}`). -/
def lloydSigmaThreshold (τ : ℝ) (c cBar : ℕ) : ℝ :=
  Real.sqrt (2 * (cBar : ℝ)) * τ * ((c : ℝ) - 1) /
    Real.sqrt ((c : ℝ) * ((c : ℝ) + (cBar : ℝ)))

lemma lloydSigmaThreshold_def (τ : ℝ) (c cBar : ℕ) :
    lloydSigmaThreshold τ c cBar =
      Real.sqrt (2 * (cBar : ℝ)) * τ * ((c : ℝ) - 1) /
        Real.sqrt ((c : ℝ) * ((c : ℝ) + (cBar : ℝ))) := by rfl

lemma lloydSigmaThreshold_nonneg {τ : ℝ} (hτ : 0 ≤ τ) {c : ℕ} (hc : 1 ≤ c) (cBar : ℕ) :
    0 ≤ lloydSigmaThreshold τ c cBar := by
  have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hc)
  rw [lloydSigmaThreshold_def]
  positivity

lemma lloydSigmaThreshold_sq (τ : ℝ) {c cBar : ℕ} (hc : 1 ≤ c) (hcBar : 1 ≤ cBar) :
    (lloydSigmaThreshold τ c cBar) ^ 2 =
      2 * τ ^ 2 * (1 - 1 / (c : ℝ)) ^ 2 / (1 / (c : ℝ) + 1 / (cBar : ℝ)) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcBar_pos : (0 : ℝ) < cBar := Nat.cast_pos.mpr hcBar
  rw [lloydSigmaThreshold_def, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

private lemma omegaCur_lt_omegaAlt_of_threshold_lt {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ)
    {c cBar : ℕ} (hc : 1 ≤ c) (hcBar : 1 ≤ cBar)
    (hlt : lloydSigmaThreshold τ c cBar < σ) :
    omegaCur τ σ c < omegaAlt σ cBar := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcBar_pos : (0 : ℝ) < cBar := Nat.cast_pos.mpr hcBar
  have hthr_nn := lloydSigmaThreshold_nonneg hτ hc cBar
  have hsq : (lloydSigmaThreshold τ c cBar) ^ 2 < σ ^ 2 :=
    sq_lt_sq₀ hthr_nn hσ.le |>.mpr hlt
  rw [lloydSigmaThreshold_sq τ hc hcBar, div_lt_iff₀ (by positivity)] at hsq
  have heq : 2 * τ ^ 2 * (1 - 1 / (c : ℝ)) ^ 2 =
      2 * τ ^ 2 * ((c : ℝ) - 1) ^ 2 / (c : ℝ) ^ 2 := by field_simp
  rw [omegaCur_def, omegaAlt_def]
  linarith

/-- Exponential decay base $\rho(\sigma, \tau, c, \overline{c})$ in the single-sample Lloyd
reassignment bound (`\label{eq:maindiff:rho}`). -/
def lloydRho (σ τ : ℝ) (c cBar : ℕ) : ℝ :=
  (4 * σ ^ 2 * ((c : ℝ) - 1) * (c : ℝ) ^ 2 * (cBar : ℝ) * ((cBar : ℝ) + 1) *
      ((c : ℝ) * (σ ^ 2 + 2 * τ ^ 2) - 2 * τ ^ 2)) /
    (-((c : ℝ) * (σ ^ 2 + 4 * τ ^ 2) * (cBar : ℝ)) +
      (c : ℝ) ^ 2 * (σ ^ 2 + 2 * (σ ^ 2 + τ ^ 2) * (cBar : ℝ)) +
      2 * τ ^ 2 * (cBar : ℝ)) ^ 2

lemma lloydRho_def (σ τ : ℝ) (c cBar : ℕ) :
    lloydRho σ τ c cBar =
      (4 * σ ^ 2 * ((c : ℝ) - 1) * (c : ℝ) ^ 2 * (cBar : ℝ) * ((cBar : ℝ) + 1) *
          ((c : ℝ) * (σ ^ 2 + 2 * τ ^ 2) - 2 * τ ^ 2)) /
        (-((c : ℝ) * (σ ^ 2 + 4 * τ ^ 2) * (cBar : ℝ)) +
          (c : ℝ) ^ 2 * (σ ^ 2 + 2 * (σ ^ 2 + τ ^ 2) * (cBar : ℝ)) +
          2 * τ ^ 2 * (cBar : ℝ)) ^ 2 := by rfl

@[simp]
lemma lloydRho_one (σ τ : ℝ) (cBar : ℕ) : lloydRho σ τ 1 cBar = 0 := by
  simp [lloydRho_def]

lemma lloydRho_eq_chiBoundRho {σ τ : ℝ} {c cBar : ℕ}
    (hc : 1 ≤ c) (hcBar : 1 ≤ cBar) (hσ : 0 < σ) :
    lloydRho σ τ c cBar = chiBoundRho (omegaAlt σ cBar) (omegaCur τ σ c) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcBar_pos : (0 : ℝ) < cBar := Nat.cast_pos.mpr hcBar
  have h1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hb1 : 0 < omegaAlt σ cBar := omegaAlt_pos hcBar_pos.le hσ
  have hb2 : 0 ≤ omegaCur τ σ c := omegaCur_nonneg h1
  have hsum_ne : omegaAlt σ cBar + omegaCur τ σ c ≠ 0 := by linarith
  set D : ℝ := -((c : ℝ) * (σ ^ 2 + 4 * τ ^ 2) * (cBar : ℝ)) +
    (c : ℝ) ^ 2 * (σ ^ 2 + 2 * (σ ^ 2 + τ ^ 2) * (cBar : ℝ)) + 2 * τ ^ 2 * (cBar : ℝ)
  have hsum_eq : omegaAlt σ cBar + omegaCur τ σ c = D / ((c : ℝ) ^ 2 * (cBar : ℝ)) := by
    rw [omegaAlt_def, omegaCur_def]; dsimp [D]; field_simp; ring
  have hD_ne : D ≠ 0 := by
    intro h0; rw [h0, zero_div] at hsum_eq; exact hsum_ne hsum_eq
  have hprod_eq : 4 * omegaAlt σ cBar * omegaCur τ σ c =
      (4 * σ ^ 2 * ((c : ℝ) - 1) * ((cBar : ℝ) + 1) *
          ((c : ℝ) * (σ ^ 2 + 2 * τ ^ 2) - 2 * τ ^ 2)) /
        ((c : ℝ) ^ 2 * (cBar : ℝ)) := by
    rw [omegaAlt_def, omegaCur_def]; field_simp; ring
  have hD_def : -((c : ℝ) * (σ ^ 2 + 4 * τ ^ 2) * (cBar : ℝ)) +
      (c : ℝ) ^ 2 * (σ ^ 2 + 2 * (σ ^ 2 + τ ^ 2) * (cBar : ℝ)) +
      2 * τ ^ 2 * (cBar : ℝ) = D := rfl
  rw [chiBoundRho_eq_four_mul_div hsum_ne, hprod_eq, hsum_eq, lloydRho_def, hD_def]
  field_simp

lemma lloydRho_nonneg (σ τ : ℝ) {c : ℕ} (hc : 1 ≤ c) (cBar : ℕ) :
    0 ≤ lloydRho σ τ c cBar := by
  have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hc)
  have hfac : 0 ≤ (c : ℝ) * (σ ^ 2 + 2 * τ ^ 2) - 2 * τ ^ 2 := by
    have : (c : ℝ) * (σ ^ 2 + 2 * τ ^ 2) - 2 * τ ^ 2 =
        (c : ℝ) * σ ^ 2 + 2 * ((c : ℝ) - 1) * τ ^ 2 := by ring
    rw [this]
    positivity
  rw [lloydRho_def]
  positivity

lemma lloydRho_lt_one {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) {c cBar : ℕ}
    (hc : 1 ≤ c) (hcBar : 1 ≤ cBar) (hlt : lloydSigmaThreshold τ c cBar < σ) :
    lloydRho σ τ c cBar < 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp
  · have hc_gt1 : (1 : ℝ) < c := by exact_mod_cast hc2
    rw [lloydRho_eq_chiBoundRho hc hcBar hσ]
    exact chiBoundRho_lt_one (omegaCur_pos_of_one_lt hc_gt1 hτ)
      (omegaCur_lt_omegaAlt_of_threshold_lt hτ.le hσ hc hcBar hlt)

/-- Single-sample reassignment probability bound (`\label{thm:maindiff}`,
`\label{eq:maindiff:single_sample_bound}`): when $\sigma > \sigma_{\mathrm{thr}}(\tau, c,
\overline{c})$, the probability that sample $i$ moves from $C_{z_i}$ to $C_{\overline{z_i}}$ in
one Lloyd update is at most $\rho(\sigma, \tau, c, \overline{c})^{d / 4}$. -/
theorem lloyd_single_sample_prob_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hσ : 0 < σ)
    (hσ_gt : lloydSigmaThreshold τ (cluster z (z i)).card
      (cluster z (otherLabel (z i))).card < σ) :
    P.real {ω | ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2 <
      ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2} ≤
      (lloydRho σ τ (cluster z (z i)).card (cluster z (otherLabel (z i))).card) ^
        ((d : ℝ) / 4) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  set c : ℕ := (cluster z (z i)).card
  set cBar : ℕ := (cluster z (otherLabel (z i))).card
  have hc : 1 ≤ c := hz.card_pos (z i)
  have hcBar : 1 ≤ cBar := hz.card_pos (otherLabel (z i))
  rcases eq_or_lt_of_le hc with hc1 | hc2
  · have hcent : ∀ ω : Ω,
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i) =
          gmmSample μStar ξ zStar i ω := by
      intro ω
      have hi_mem : i ∈ cluster z (z i) := (mem_cluster_iff z (z i) i).mpr rfl
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1.symm
      have hai : i = a := Finset.mem_singleton.mp (ha ▸ hi_mem)
      have hsing : cluster z (z i) = {i} := hai ▸ ha
      rw [clusterCentroid_eq_inv_smul_sum (hz.nonempty (z i)), hsing, Finset.card_singleton]
      simp
    have hempty : {ω | ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2 <
      ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hcent ω,
        sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    rw [hempty, measureReal_empty]
    exact Real.rpow_nonneg (lloydRho_nonneg σ τ hc cBar) _
  · have hc_gt1 : (1 : ℝ) < c := by exact_mod_cast hc2
    set Y₁ : Ω → ℝ := fun ω ↦ ‖gmmSample μStar ξ zStar i ω -
      clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2
    set Y₂ : Ω → ℝ := fun ω ↦ ‖gmmSample μStar ξ zStar i ω -
      clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2
    have hY₁ := hasLaw_norm_sq_sub_clusterCentroid_alt h hz i
    have hY₂ := hasLaw_norm_sq_sub_clusterCentroid_cur h hz i
    set b₁ := alphaAlt τ σ cBar (clusterPurity z zStar (otherLabel (z i)) (zStar i))
    set b₂ := alphaCur τ σ c (clusterPurity z zStar (z i) (zStar i))
    have hb₂_pos : 0 < b₂ := alphaCur_pos_of_one_lt hc_gt1 hσ
    have hb₂_le : b₂ ≤ omegaCur τ σ c := alphaCur_le_omegaCur z zStar i τ σ
    have hb_lt : omegaCur τ σ c < omegaAlt σ cBar :=
      omegaCur_lt_omegaAlt_of_threshold_lt h.tau_pos.le hσ hc hcBar hσ_gt
    have hb₁_ge : omegaAlt σ cBar ≤ b₁ := omegaAlt_le_alphaAlt z zStar i τ σ
    have hb₁_gt : b₂ < b₁ := lt_of_le_of_lt hb₂_le (lt_of_lt_of_le hb_lt hb₁_ge)
    have hsub : {ω | Y₁ ω < Y₂ ω} ⊆ {ω | Y₁ ω - Y₂ ω ≤ 0} :=
      fun ω hω ↦ sub_nonpos.mpr (le_of_lt hω)
    have hmeas_le : P.real {ω | Y₁ ω < Y₂ ω} ≤ P.real {ω | Y₁ ω - Y₂ ω ≤ 0} :=
      measureReal_mono hsub (measure_ne_top P _)
    have htail := chiSquared_diff_tail_bound hb₂_pos hb₁_gt 0 hY₁ hY₂
    simp only [zero_mul, zero_div, Real.exp_zero, one_mul] at htail
    have hmono : chiBoundRho b₁ b₂ ≤ chiBoundRho (omegaAlt σ cBar) (omegaCur τ σ c) :=
      chiBoundRho_mono hb₂_pos hb₂_le hb_lt hb₁_ge
    rw [← lloydRho_eq_chiBoundRho hc hcBar hσ] at hmono
    have hrpow : (chiBoundRho b₁ b₂) ^ ((d : ℝ) / 4) ≤ (lloydRho σ τ c cBar) ^ ((d : ℝ) / 4) :=
      Real.rpow_le_rpow (chiBoundRho_nonneg (hb₂_pos.trans hb₁_gt).le hb₂_pos.le)
        hmono (by positivity)
    exact hmeas_le.trans (htail.trans hrpow)

/-! ### Uniform Bound for Approximately Balanced Partitions -/

/-- Uniform noise level $\sigma(n, q, \beta) =
\beta \frac{\sqrt{n} q + n - 2}{\sqrt{2} \sqrt{\sqrt{n} q + n}}$
for $q$-approximately balanced partitions (`\label{eq:maindiff:typical:sigma}`). -/
def lloydTypicalSigma (n : ℕ) (q β : ℝ) : ℝ :=
  β * (Real.sqrt n * q + n - 2) / (Real.sqrt 2 * Real.sqrt (Real.sqrt n * q + n))

lemma lloydTypicalSigma_def (n : ℕ) (q β : ℝ) :
    lloydTypicalSigma n q β =
      β * (Real.sqrt n * q + n - 2) / (Real.sqrt 2 * Real.sqrt (Real.sqrt n * q + n)) := by rfl

/-- Uniform decay base $\rho_q(n, \sigma)$ for $q$-approximately balanced partitions
(`\label{eq:maindiff:typical:rho}`). -/
def lloydTypicalRho (n : ℕ) (q σ : ℝ) : ℝ :=
  (σ ^ 2 * (Real.sqrt n * q + n - 2) * (Real.sqrt n * q + n) *
      (Real.sqrt n * q + n + 2) *
      (Real.sqrt n * (σ ^ 2 + 2) * (Real.sqrt n + q) - 4)) /
    (n * σ ^ 2 * (Real.sqrt n + q) ^ 2 + (Real.sqrt n * q + n - 2) ^ 2) ^ 2

lemma lloydTypicalRho_def (n : ℕ) (q σ : ℝ) :
    lloydTypicalRho n q σ =
      (σ ^ 2 * (Real.sqrt n * q + n - 2) * (Real.sqrt n * q + n) *
          (Real.sqrt n * q + n + 2) *
          (Real.sqrt n * (σ ^ 2 + 2) * (Real.sqrt n + q) - 4)) /
        (n * σ ^ 2 * (Real.sqrt n + q) ^ 2 + (Real.sqrt n * q + n - 2) ^ 2) ^ 2 := by rfl

private lemma sqrt_n_mul_add_eq (n : ℕ) (q : ℝ) :
    Real.sqrt n * (Real.sqrt n + q) = Real.sqrt n * q + n := by
  rw [mul_add, Real.mul_self_sqrt (Nat.cast_nonneg n)]; ring

lemma lloydTypicalSigma_pos {n : ℕ} (hn : 1 ≤ n) {q β : ℝ} (hq : 1 < q) (hβ : 0 < β) :
    0 < lloydTypicalSigma n q β := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : 0 < Real.sqrt n * q + n - 2 := by nlinarith
  have hs : 0 < Real.sqrt n * q + n := by linarith
  rw [lloydTypicalSigma_def]
  positivity

private lemma lloydTypicalSigma_sq_of_nonneg {n : ℕ} {q : ℝ}
    (hs : 0 ≤ Real.sqrt n * q + n) (β : ℝ) :
    (lloydTypicalSigma n q β) ^ 2 =
      β ^ 2 * (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n)) := by
  rw [lloydTypicalSigma_def, div_pow, mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two, Real.sq_sqrt hs]

lemma lloydTypicalSigma_sq {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 0 ≤ q) (β : ℝ) :
    (lloydTypicalSigma n q β) ^ 2 =
      β ^ 2 * (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n)) :=
  lloydTypicalSigma_sq_of_nonneg (by positivity) β

lemma lloydTypicalRho_eq_chiBoundRho {n : ℕ} (hn : 1 ≤ n) {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    lloydTypicalRho n q σ =
      chiBoundRho (omegaAlt σ (((n : ℝ) + q * Real.sqrt n) / 2))
        (omegaCur 1 σ (((n : ℝ) + q * Real.sqrt n) / 2)) := by
  set s : ℝ := Real.sqrt n * q + n
  have hs_def : Real.sqrt n * q + n = s := rfl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hm_eq : ((n : ℝ) + q * Real.sqrt n) / 2 = s / 2 := by dsimp [s]; ring
  have hsum_eq : omegaAlt σ (s / 2) + omegaCur 1 σ (s / 2) =
      2 * (s ^ 2 * σ ^ 2 + (s - 2) ^ 2) / s ^ 2 := by
    rw [omegaAlt_def, omegaCur_def]; field_simp; ring
  have hsum_ne : omegaAlt σ (s / 2) + omegaCur 1 σ (s / 2) ≠ 0 := by
    rw [hsum_eq]; positivity
  have hnum_eq : 4 * omegaAlt σ (s / 2) * omegaCur 1 σ (s / 2) =
      4 * σ ^ 2 * (s - 2) * (s + 2) * (s * (σ ^ 2 + 2) - 4) / s ^ 3 := by
    rw [omegaAlt_def, omegaCur_def]; field_simp; ring
  have hsqrt_sq : (n : ℝ) * σ ^ 2 * (Real.sqrt n + q) ^ 2 = s ^ 2 * σ ^ 2 := by
    calc (n : ℝ) * σ ^ 2 * (Real.sqrt n + q) ^ 2
        = (Real.sqrt n * (Real.sqrt n + q)) ^ 2 * σ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      _ = s ^ 2 * σ ^ 2 := by rw [sqrt_n_mul_add_eq]
  have hmul_eq : Real.sqrt n * (σ ^ 2 + 2) * (Real.sqrt n + q) - 4 =
      s * (σ ^ 2 + 2) - 4 := by
    have : Real.sqrt n * (σ ^ 2 + 2) * (Real.sqrt n + q) =
        (σ ^ 2 + 2) * (Real.sqrt n * (Real.sqrt n + q)) := by ring
    rw [this, sqrt_n_mul_add_eq]; ring
  have hden1 : s ^ 2 * σ ^ 2 + (s - 2) ^ 2 ≠ 0 := by positivity
  rw [hm_eq, chiBoundRho_eq_four_mul_div hsum_ne, lloydTypicalRho_def, hs_def,
    hsqrt_sq, hmul_eq, hnum_eq, hsum_eq]
  field_simp
  ring

lemma lloydTypicalRho_nonneg {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 ≤ q) (σ : ℝ) :
    0 ≤ lloydTypicalRho n q σ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : 2 ≤ Real.sqrt n * q + n := by nlinarith
  have hfac : 0 ≤ Real.sqrt n * (σ ^ 2 + 2) * (Real.sqrt n + q) - 4 := by
    have : Real.sqrt n * (σ ^ 2 + 2) * (Real.sqrt n + q) - 4 =
        (Real.sqrt n * q + n) * σ ^ 2 + 2 * (Real.sqrt n * q + n - 2) := by
      have h2 := sqrt_n_mul_add_eq n q
      nlinarith
    rw [this]
    have : 0 ≤ Real.sqrt n * q + n := by linarith
    have : 0 ≤ Real.sqrt n * q + n - 2 := by linarith
    positivity
  have hsub : 0 ≤ Real.sqrt n * q + n - 2 := by linarith
  have hs : 0 ≤ Real.sqrt n * q + n := by linarith
  rw [lloydTypicalRho_def]
  positivity

lemma lloydTypicalRho_lt_one_of_lt {n : ℕ} (hn : 1 ≤ n) {q σ : ℝ} (hq : 1 < q)
    (hσ : lloydTypicalSigma n q 1 < σ) : lloydTypicalRho n q σ < 1 := by
  have hσ_pos : 0 < σ := (lloydTypicalSigma_pos hn hq zero_lt_one).trans hσ
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : 2 < Real.sqrt n * q + n := by nlinarith
  set m : ℝ := ((n : ℝ) + q * Real.sqrt n) / 2
  have hm1 : 1 < m := by dsimp [m]; linarith
  rw [lloydTypicalRho_eq_chiBoundRho hn (zero_lt_one.trans hq) hσ_pos]
  have hcur_pos : 0 < omegaCur 1 σ m := omegaCur_pos_of_one_lt hm1 zero_lt_one
  have hcur_lt : omegaCur 1 σ m < omegaAlt σ m := by
    have hsq : (lloydTypicalSigma n q 1) ^ 2 < σ ^ 2 :=
      sq_lt_sq₀ (lloydTypicalSigma_pos hn hq zero_lt_one).le hσ_pos.le |>.mpr hσ
    rw [lloydTypicalSigma_sq hn (zero_lt_one.trans hq).le 1, one_pow, one_mul] at hsq
    have hdiff : omegaAlt σ m - omegaCur 1 σ m =
        (4 / (Real.sqrt n * q + n)) *
          (σ ^ 2 - (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n))) := by
      rw [omegaAlt_def, omegaCur_def]
      dsimp [m]
      have hs0 : Real.sqrt n * q + n ≠ 0 := by linarith
      have hm0 : ((n : ℝ) + q * Real.sqrt n) / 2 ≠ 0 := by linarith
      field_simp
      ring
    have hs0 : 0 < Real.sqrt n * q + n := by linarith
    have hpos : 0 < omegaAlt σ m - omegaCur 1 σ m := by
      rw [hdiff]
      exact mul_pos (div_pos (by norm_num) hs0) (sub_pos.mpr hsq)
    linarith
  exact chiBoundRho_lt_one hcur_pos hcur_lt

lemma lloydTypicalRho_lt_one {n : ℕ} (hn : 1 ≤ n) {q β : ℝ} (hq : 1 < q) (hβ : 1 < β) :
    lloydTypicalRho n q (lloydTypicalSigma n q β) < 1 := by
  apply lloydTypicalRho_lt_one_of_lt hn hq
  have h1 : 0 < lloydTypicalSigma n q 1 := lloydTypicalSigma_pos hn hq zero_lt_one
  have heq : lloydTypicalSigma n q β = β * lloydTypicalSigma n q 1 := by
    rw [lloydTypicalSigma_def, lloydTypicalSigma_def, one_mul]; ring
  rw [heq]
  exact lt_mul_of_one_lt_left h1 hβ

private lemma thr_sq_mono_left {x₁ x₂ y : ℝ} (hx₁ : 1 ≤ x₁) (hx : x₁ ≤ x₂) (hy : 0 < y) :
    2 * (1 - 1 / x₁) ^ 2 / (1 / x₁ + 1 / y) ≤
      2 * (1 - 1 / x₂) ^ 2 / (1 / x₂ + 1 / y) := by
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one hx₁
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx
  set u₁ : ℝ := 1 / x₁
  set u₂ : ℝ := 1 / x₂
  set v : ℝ := 1 / y
  have hu₁_le : u₁ ≤ 1 := div_le_one hx₁_pos |>.mpr hx₁
  have hu₂_le : u₂ ≤ u₁ := one_div_le_one_div_of_le hx₁_pos hx
  have hu₂_pos : 0 < u₂ := one_div_pos.mpr hx₂_pos
  have hv_pos : 0 < v := one_div_pos.mpr hy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : 2 * (1 - u₂) ^ 2 * (u₁ + v) - 2 * (1 - u₁) ^ 2 * (u₂ + v) =
      2 * (u₁ - u₂) * (v * (2 - u₁ - u₂) + (1 - u₁ * u₂)) := by ring
  have hdiff : 0 ≤ 2 * (u₁ - u₂) * (v * (2 - u₁ - u₂) + (1 - u₁ * u₂)) := by
    have h1 : 0 ≤ u₁ - u₂ := sub_nonneg.mpr hu₂_le
    have h2 : 0 ≤ 2 - u₁ - u₂ := by linarith
    have h3 : 0 ≤ 1 - u₁ * u₂ := by
      have : u₁ * u₂ ≤ 1 * 1 := mul_le_mul hu₁_le (hu₂_le.trans hu₁_le) hu₂_pos.le zero_le_one
      linarith
    positivity
  linarith

private lemma thr_sq_lt_right {x y₁ y₂ : ℝ} (hx : 1 < x) (hy₁ : 0 < y₁) (hy : y₁ < y₂) :
    2 * (1 - 1 / x) ^ 2 / (1 / x + 1 / y₁) <
      2 * (1 - 1 / x) ^ 2 / (1 / x + 1 / y₂) := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hy₂_pos : 0 < y₂ := hy₁.trans hy
  have h1x : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hx)
  have hinv : 1 / y₂ < 1 / y₁ := one_div_lt_one_div_of_lt hy₁ hy
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

lemma lloydSigmaThreshold_lt_lloydTypicalSigma {n c cBar : ℕ} (hn : 1 ≤ n) {q β : ℝ}
    (hq : 0 ≤ q) (hβ : 1 ≤ β) (hc : 1 ≤ c) (hcBar : 1 ≤ cBar)
    (hcm : (c : ℝ) < ((n : ℝ) + q * Real.sqrt n) / 2)
    (hcBarm : (cBar : ℝ) < ((n : ℝ) + q * Real.sqrt n) / 2) :
    lloydSigmaThreshold 1 c cBar < lloydTypicalSigma n q β := by
  set m : ℝ := ((n : ℝ) + q * Real.sqrt n) / 2
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcBar_pos : (0 : ℝ) < cBar := Nat.cast_pos.mpr hcBar
  have hm1 : 1 < m := lt_of_le_of_lt (by exact_mod_cast hc) hcm
  have hs2 : 2 < Real.sqrt n * q + n := by dsimp [m] at hm1; linarith
  have hs0 : 0 < Real.sqrt n * q + n := by linarith
  have htyp1_pos : 0 < lloydTypicalSigma n q 1 := by
    rw [lloydTypicalSigma_def]; positivity
  have hthr_nn : 0 ≤ lloydSigmaThreshold 1 c cBar :=
    lloydSigmaThreshold_nonneg zero_le_one hc cBar
  have hsq_lt : (lloydSigmaThreshold 1 c cBar) ^ 2 < (lloydTypicalSigma n q 1) ^ 2 := by
    rw [lloydSigmaThreshold_sq 1 hc hcBar, lloydTypicalSigma_sq hn hq 1, one_pow, one_mul]
    have hm_eq : (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n)) =
        2 * (1 - 1 / m) ^ 2 / (1 / m + 1 / m) := by
      dsimp [m]
      have hm_ne : ((n : ℝ) + q * Real.sqrt n) / 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [hm_eq]
    have hstep1 := thr_sq_mono_left (by exact_mod_cast hc : (1 : ℝ) ≤ c) hcm.le hcBar_pos
    have hstep2 := thr_sq_lt_right hm1 hcBar_pos hcBarm
    linarith
  have hlt1 : lloydSigmaThreshold 1 c cBar < lloydTypicalSigma n q 1 :=
    (sq_lt_sq₀ hthr_nn htyp1_pos.le).mp hsq_lt
  have htyp_le : lloydTypicalSigma n q 1 ≤ lloydTypicalSigma n q β := by
    have heq : lloydTypicalSigma n q β = β * lloydTypicalSigma n q 1 := by
      rw [lloydTypicalSigma_def, lloydTypicalSigma_def, one_mul]; ring
    rw [heq]
    exact le_mul_of_one_le_left htyp1_pos.le hβ
  exact hlt1.trans_le htyp_le

private lemma omegaCur_mono_c {τ σ c₁ c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c₂) :
    omegaCur τ σ c₁ ≤ omegaCur τ σ c₂ := by
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc
  have h1 : 1 - 1 / c₁ ≤ 1 - 1 / c₂ := by
    have := one_div_le_one_div_of_le hc₁_pos hc
    linarith
  have h0 : 0 ≤ 1 - 1 / c₁ := sub_nonneg.mpr ((div_le_one hc₁_pos).mpr hc₁)
  have hsq : (1 - 1 / c₁) ^ 2 ≤ (1 - 1 / c₂) ^ 2 :=
    sq_le_sq' (by linarith) h1
  have heq1 : (c₁ - 1) ^ 2 / c₁ ^ 2 = (1 - 1 / c₁) ^ 2 := by field_simp
  have heq2 : (c₂ - 1) ^ 2 / c₂ ^ 2 = (1 - 1 / c₂) ^ 2 := by field_simp
  rw [omegaCur_def, omegaCur_def, mul_div_assoc, heq1, mul_div_assoc, heq2]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg σ))
    (mul_le_mul_of_nonneg_left hsq (by positivity))

private lemma omegaAlt_anti_cBar {σ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    omegaAlt σ c₂ ≤ omegaAlt σ c₁ := by
  have h1 : 1 + 1 / c₂ ≤ 1 + 1 / c₁ := by linarith [one_div_le_one_div_of_le hc₁ hc]
  rw [omegaAlt_def, omegaAlt_def]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)

lemma lloydRho_le_lloydTypicalRho {n c cBar : ℕ} (hn : 1 ≤ n) {q σ : ℝ} (hq : 1 < q)
    (hσ : lloydTypicalSigma n q 1 < σ) (hc : 1 ≤ c) (hcBar : 1 ≤ cBar)
    (hcm : (c : ℝ) < ((n : ℝ) + q * Real.sqrt n) / 2)
    (hcBarm : (cBar : ℝ) < ((n : ℝ) + q * Real.sqrt n) / 2) :
    lloydRho σ 1 c cBar ≤ lloydTypicalRho n q σ := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp [lloydTypicalRho_nonneg hn hq.le σ]
  · have hσ_pos : 0 < σ := (lloydTypicalSigma_pos hn hq zero_lt_one).trans hσ
    set m : ℝ := ((n : ℝ) + q * Real.sqrt n) / 2
    have hm1 : 1 < m := lt_of_le_of_lt (by exact_mod_cast hc) hcm
    have hcur_pos : 0 < omegaCur 1 σ c :=
      omegaCur_pos_of_one_lt (by exact_mod_cast hc2) zero_lt_one
    have hcur_le : omegaCur 1 σ c ≤ omegaCur 1 σ m :=
      omegaCur_mono_c (by exact_mod_cast hc) hcm.le
    have hcur_lt_alt : omegaCur 1 σ m < omegaAlt σ m := by
      have hsq : (lloydTypicalSigma n q 1) ^ 2 < σ ^ 2 :=
        sq_lt_sq₀ (lloydTypicalSigma_pos hn hq zero_lt_one).le hσ_pos.le |>.mpr hσ
      rw [lloydTypicalSigma_sq hn hq0 1, one_pow, one_mul] at hsq
      have hdiff : omegaAlt σ m - omegaCur 1 σ m =
          (4 / (Real.sqrt n * q + n)) *
            (σ ^ 2 - (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n))) := by
        rw [omegaAlt_def, omegaCur_def]
        dsimp [m]
        have hs0 : Real.sqrt n * q + n ≠ 0 := by
          have : 2 < Real.sqrt n * q + n := by dsimp [m] at hm1; linarith
          linarith
        have hm0 : ((n : ℝ) + q * Real.sqrt n) / 2 ≠ 0 := by change m ≠ 0; linarith
        field_simp; ring
      have hs0 : 0 < Real.sqrt n * q + n := by dsimp [m] at hm1; linarith
      have : 0 < omegaAlt σ m - omegaCur 1 σ m := by
        rw [hdiff]; exact mul_pos (div_pos (by norm_num) hs0) (sub_pos.mpr hsq)
      linarith
    have halt_le : omegaAlt σ m ≤ omegaAlt σ cBar :=
      omegaAlt_anti_cBar (Nat.cast_pos.mpr hcBar) hcBarm.le
    rw [lloydRho_eq_chiBoundRho hc hcBar hσ_pos,
      lloydTypicalRho_eq_chiBoundRho hn (zero_lt_one.trans hq) hσ_pos]
    exact chiBoundRho_mono hcur_pos hcur_le hcur_lt_alt halt_le

/-- Uniform single-sample reassignment probability bound over $q$-approximately balanced
partitions (`\label{thm:maindiff:typical}`, `\label{eq:maindiff:typical:pr}`). -/
theorem lloyd_approxBalanced_single_sample_prob_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {q β σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ)
    {z : Fin n → Fin 2} (hz : IsApproxBalanced n q z) (hq : 1 < q) (hβ : 1 < β)
    (hσ_eq : σ = lloydTypicalSigma n q β) (i : Fin n) :
    P.real {ω | ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2 <
      ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2} ≤
      (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
  have hz_ne : IsNonemptyBipartition z := hz.isNonemptyBipartition
  have hn : 1 ≤ n := le_trans (by decide) hz_ne.n_ge_two
  have hc : 1 ≤ (cluster z (z i)).card := hz_ne.card_pos (z i)
  have hcBar : 1 ≤ (cluster z (otherLabel (z i))).card := hz_ne.card_pos (otherLabel (z i))
  have hcm := hz.card_lt_upper (z i)
  have hcBarm := hz.card_lt_upper (otherLabel (z i))
  have hσ_pos : 0 < σ := hσ_eq ▸ lloydTypicalSigma_pos hn hq (zero_lt_one.trans hβ)
  have hσ_gt : lloydSigmaThreshold 1 (cluster z (z i)).card
      (cluster z (otherLabel (z i))).card < σ :=
    hσ_eq ▸ lloydSigmaThreshold_lt_lloydTypicalSigma hn (zero_lt_one.trans hq).le hβ.le
      hc hcBar hcm hcBarm
  have hsig_gt1 : lloydTypicalSigma n q 1 < σ := by
    have h1 : 0 < lloydTypicalSigma n q 1 := lloydTypicalSigma_pos hn hq zero_lt_one
    have heq : lloydTypicalSigma n q β = β * lloydTypicalSigma n q 1 := by
      rw [lloydTypicalSigma_def, lloydTypicalSigma_def, one_mul]; ring
    rw [hσ_eq, heq]
    exact lt_mul_of_one_lt_left h1 hβ
  have h1 := lloyd_single_sample_prob_le h hz_ne i hσ_pos hσ_gt
  have hrho_le := lloydRho_le_lloydTypicalRho hn hq hsig_gt1 hc hcBar hcm hcBarm
  have hrpow := Real.rpow_le_rpow (lloydRho_nonneg σ 1 hc _) hrho_le
    (by positivity : 0 ≤ (d : ℝ) / 4)
  exact h1.trans hrpow

/-! ### Large-n Asymptotics -/

private lemma tendsto_inv_sqrt_nat :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
  (Filter.Tendsto.comp tendsto_inv_atTop_zero
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

private lemma tendsto_inv_nat :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Large-$n$ asymptotic expansion of $\sigma(n, q, \beta)^2$
(`\label{rem:maindiff:typical:asymptotics}`). -/
theorem lloydTypicalSigma_sq_isBigO (q β : ℝ) :
    (fun n : ℕ ↦ (lloydTypicalSigma n q β) ^ 2 -
      (β ^ 2 * (n : ℝ) / 2 + β ^ 2 * q * Real.sqrt n / 2 - 2 * β ^ 2 +
        2 * β ^ 2 / (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have ht : Tendsto (fun n : ℕ ↦ 1 + q / Real.sqrt n) atTop (𝓝 1) := by
    simp only [div_eq_mul_inv]
    simpa [add_zero, mul_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_sqrt_nat)
  have hev_lb : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 + q / Real.sqrt n :=
    ht.eventually (eventually_ge_nhds (by norm_num))
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * β ^ 2 * |q|, ?_⟩
  filter_upwards [hev_lb, hev_n] with n hlb hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hs_eq : Real.sqrt n * q + n = n * (1 + q / Real.sqrt n) := by
    calc Real.sqrt n * q + n = Real.sqrt n * q + Real.sqrt n ^ 2 := by rw [hsq_sq]
      _ = n * (1 + q / Real.sqrt n) := by
        field_simp
        rw [hsq_sq]
        ring
  have hs_pos : 0 < Real.sqrt n * q + n := by rw [hs_eq]; positivity
  rw [lloydTypicalSigma_sq_of_nonneg hs_pos.le β]
  have hrpow : Real.sqrt n / (n : ℝ) ^ 2 = (n : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
    norm_num
  have hdiff : β ^ 2 * (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n)) -
        (β ^ 2 * (n : ℝ) / 2 + β ^ 2 * q * Real.sqrt n / 2 - 2 * β ^ 2 +
          2 * β ^ 2 / (n : ℝ)) =
      (-2 * β ^ 2 * q / (1 + q / Real.sqrt n)) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [← hrpow]
    have hden1 : 1 + q / Real.sqrt n ≠ 0 := by linarith
    have hden2 : Real.sqrt n * q + n ≠ 0 := hs_pos.ne'
    calc β ^ 2 * (Real.sqrt n * q + n - 2) ^ 2 / (2 * (Real.sqrt n * q + n)) -
          (β ^ 2 * (n : ℝ) / 2 + β ^ 2 * q * Real.sqrt n / 2 - 2 * β ^ 2 +
            2 * β ^ 2 / (n : ℝ))
        = -2 * β ^ 2 * q * Real.sqrt n / ((n : ℝ) * (Real.sqrt n * q + n)) := by
          field_simp; ring
      _ = (-2 * β ^ 2 * q / (1 + q / Real.sqrt n)) * (Real.sqrt n / (n : ℝ) ^ 2) := by
          rw [hs_eq]; field_simp
  rw [hdiff, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
  have hnum_eq : |-2 * β ^ 2 * q / (1 + q / Real.sqrt n)| =
      (2 * β ^ 2 * |q|) / |1 + q / Real.sqrt n| := by
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg β)]
  rw [hnum_eq, div_le_iff₀ (by positivity)]
  have habs_lb : 1 / 2 ≤ |1 + q / Real.sqrt n| := le_trans hlb (le_abs_self _)
  calc 2 * β ^ 2 * |q|
      = (4 * β ^ 2 * |q|) * (1 / 2) := by ring
    _ ≤ (4 * β ^ 2 * |q|) * |1 + q / Real.sqrt n| :=
        mul_le_mul_of_nonneg_left habs_lb (by positivity)

/-- Exact rational cancellation for `1 - lloydTypicalRho n q (lloydTypicalSigma n q β)`
(`\label{rem:maindiff:typical:asymptotics}`). -/
lemma one_sub_lloydTypicalRho_sigma {n : ℕ} {q β : ℝ}
    (hs_pos : 0 < Real.sqrt n * q + n) (hs_ne : Real.sqrt n * q + n ≠ 2)
    (hden : β ^ 2 * (((n : ℝ) + q * Real.sqrt n) / 2) + 1 ≠ 0) :
    1 - lloydTypicalRho n q (lloydTypicalSigma n q β) =
      ((β ^ 2 - 1) / (β ^ 2 * (((n : ℝ) + q * Real.sqrt n) / 2) + 1)) ^ 2 := by
  set s : ℝ := Real.sqrt n * q + n
  have hs_def : Real.sqrt n * q + n = s := rfl
  have hs_eq : (n : ℝ) + q * Real.sqrt n = s := by dsimp [s]; ring
  have hsqrt_sq : (n : ℝ) * (Real.sqrt n + q) ^ 2 = s ^ 2 := by
    have : (n : ℝ) * (Real.sqrt n + q) ^ 2 = (Real.sqrt n * (Real.sqrt n + q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [this, sqrt_n_mul_add_eq]
  have hmul_eq : ∀ u : ℝ, Real.sqrt n * u * (Real.sqrt n + q) = u * s := fun u ↦ by
    calc Real.sqrt n * u * (Real.sqrt n + q) = u * (Real.sqrt n * (Real.sqrt n + q)) := by ring
      _ = u * s := by rw [sqrt_n_mul_add_eq]
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hs2 : s - 2 ≠ 0 := sub_ne_zero.mpr hs_ne
  rw [lloydTypicalRho_def, hs_eq, hmul_eq,
    show (n : ℝ) * (lloydTypicalSigma n q β) ^ 2 * (Real.sqrt n + q) ^ 2 =
      (lloydTypicalSigma n q β) ^ 2 * ((n : ℝ) * (Real.sqrt n + q) ^ 2) by ring,
    hsqrt_sq, lloydTypicalSigma_sq_of_nonneg hs_pos.le β, hs_def]
  change 1 - _ = ((β ^ 2 - 1) / (β ^ 2 * (s / 2) + 1)) ^ 2
  have hden' : s ^ 2 * (β ^ 2 * (s - 2) ^ 2 / (2 * s)) + (s - 2) ^ 2 ≠ 0 := by
    have : s ^ 2 * (β ^ 2 * (s - 2) ^ 2 / (2 * s)) + (s - 2) ^ 2 =
        (s - 2) ^ 2 * (β ^ 2 * (s / 2) + 1) := by field_simp
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 hs2) (by rw [← hs_eq]; exact hden)
  have hden'' : β ^ 2 * (s / 2) + 1 ≠ 0 := by rw [← hs_eq]; exact hden
  field_simp
  ring

/-- Large-$n$ asymptotic expansion of $\rho_q(n, \sigma(n, q, \beta))$
(`\label{rem:maindiff:typical:asymptotics}`). -/
theorem lloydTypicalRho_isBigO (q : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (fun n : ℕ ↦ lloydTypicalRho n q (lloydTypicalSigma n q β) -
      (1 - 4 * (β ^ 2 - 1) ^ 2 / β ^ 4 * (n : ℝ) ^ (-2 : ℝ) +
        8 * (β ^ 2 - 1) ^ 2 * q / β ^ 4 * (n : ℝ) ^ (-5 / 2 : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ) := by
  have ht1 : Tendsto (fun n : ℕ ↦ 1 + q / Real.sqrt n) atTop (𝓝 1) := by
    simp only [div_eq_mul_inv]
    simpa [add_zero, mul_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_sqrt_nat)
  have ht_u : Tendsto (fun n : ℕ ↦ q / Real.sqrt n + 2 / (β ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ q * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul tendsto_inv_sqrt_nat
    have h2 : Tendsto (fun n : ℕ ↦ (2 / β ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul tendsto_inv_nat
    convert h1.add h2 using 1
    · ext n; ring
    · simp
  have hev_lb1 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 + q / Real.sqrt n :=
    ht1.eventually (eventually_ge_nhds (by norm_num))
  have hev_u : ∀ᶠ n : ℕ in atTop,
      |q / Real.sqrt n + 2 / (β ^ 2 * (n : ℝ))| ≤ (1 / 2 : ℝ) := by
    filter_upwards [ht_u.eventually (Metric.closedBall_mem_nhds (0 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    simpa [Real.dist_eq] using hx
  have hev_n : ∀ᶠ n : ℕ in atTop, 5 ≤ n := eventually_ge_atTop 5
  let c4 : ℝ := 4 * (β ^ 2 - 1) ^ 2 / β ^ 4
  let M : ℝ := 3 * q ^ 2 + 2 * |q| ^ 3 +
    (1 + 2 * |q|) * (2 * (1 + |q|) + 2 / β ^ 2) * (2 / β ^ 2)
  have hc4_nn : 0 ≤ c4 := by dsimp [c4]; positivity
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * c4 * M, ?_⟩
  filter_upwards [hev_lb1, hev_u, hev_n] with n hlb1 hu hn5
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsq1 : (1 : ℝ) ≤ Real.sqrt n := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hn1R
  have hsq_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hs_eq : Real.sqrt n * q + n = n * (1 + q / Real.sqrt n) := by
    calc Real.sqrt n * q + n = Real.sqrt n * q + Real.sqrt n ^ 2 := by rw [hsq_sq]
      _ = n * (1 + q / Real.sqrt n) := by
        field_simp; rw [hsq_sq]; ring
  have hs_gt2 : 2 < Real.sqrt n * q + n := by
    have hn5R : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    rw [hs_eq]; nlinarith
  have hs_pos : 0 < Real.sqrt n * q + n := by linarith
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hden_pos : 0 < β ^ 2 * (((n : ℝ) + q * Real.sqrt n) / 2) + 1 := by
    have : (n : ℝ) + q * Real.sqrt n = Real.sqrt n * q + n := by ring
    rw [this]; positivity
  set r : ℝ := q / Real.sqrt n
  set v : ℝ := 2 / (β ^ 2 * (n : ℝ))
  set u : ℝ := r + v
  have hu_lb : 1 / 2 ≤ 1 + u := by
    have := (abs_le.mp hu).1
    dsimp [u, r, v] at this ⊢; linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have hu_sq : (1 / 4 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith
  have hlin_u : β ^ 2 * (((n : ℝ) + q * Real.sqrt n) / 2) + 1 =
      (β ^ 2 / 2) * (n : ℝ) * (1 + u) := by
    dsimp [u, r, v]; field_simp; ring_nf; rw [hsq_sq]; ring
  have hone_sub : 1 - lloydTypicalRho n q (lloydTypicalSigma n q β) =
      c4 * (n : ℝ) ^ (-2 : ℝ) / (1 + u) ^ 2 := by
    rw [one_sub_lloydTypicalRho_sigma hs_pos hs_gt2.ne' hden_pos.ne', hlin_u]
    have hrpow2 : ((n : ℝ) ^ (2 : ℕ))⁻¹ = (n : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, Real.rpow_neg hn_pos.le]; norm_num
    dsimp [c4]
    rw [← hrpow2]
    field_simp; ring
  have hrpow52 : (n : ℝ) ^ (-5 / 2 : ℝ) = (n : ℝ) ^ (-2 : ℝ) / Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    congr 1; norm_num
  have hrpow3 : (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-2 : ℝ) / (n : ℝ) := by
    calc (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ ((-2 : ℝ) - 1) := by congr 1; norm_num
      _ = (n : ℝ) ^ (-2 : ℝ) / (n : ℝ) ^ (1 : ℝ) := Real.rpow_sub hn_pos _ _
      _ = (n : ℝ) ^ (-2 : ℝ) / (n : ℝ) := by rw [Real.rpow_one]
  set N : ℝ := -3 * q ^ 2 - 2 * q ^ 3 / Real.sqrt n +
    (1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)
  have hr2 : r ^ 2 = q ^ 2 / (n : ℝ) := by
    dsimp [r]; rw [div_pow, hsq_sq]
  have hnum_id : (1 - 2 * r) * (1 + u) ^ 2 - 1 = (1 / (n : ℝ)) * N := by
    calc (1 - 2 * r) * (1 + (r + v)) ^ 2 - 1
        = ((1 - 2 * r) * (1 + r) ^ 2 - 1) + (1 - 2 * r) * (2 * (1 + r) + v) * v := by ring
      _ = (-3 * r ^ 2 - 2 * r ^ 2 * r) + (1 - 2 * r) * (2 * (1 + r) + v) * v := by ring
      _ = (1 / (n : ℝ)) * (-3 * q ^ 2 - 2 * q ^ 3 / Real.sqrt n) +
            (1 / (n : ℝ)) * ((1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)) := by
          rw [hr2]; dsimp [r, v]; field_simp
      _ = (1 / (n : ℝ)) * N := by dsimp [N]; ring
  have hdiff : lloydTypicalRho n q (lloydTypicalSigma n q β) -
        (1 - 4 * (β ^ 2 - 1) ^ 2 / β ^ 4 * (n : ℝ) ^ (-2 : ℝ) +
          8 * (β ^ 2 - 1) ^ 2 * q / β ^ 4 * (n : ℝ) ^ (-5 / 2 : ℝ)) =
      c4 * (N / (1 + u) ^ 2) * (n : ℝ) ^ (-3 : ℝ) := by
    have htarget : 1 - (1 - 4 * (β ^ 2 - 1) ^ 2 / β ^ 4 * (n : ℝ) ^ (-2 : ℝ) +
          8 * (β ^ 2 - 1) ^ 2 * q / β ^ 4 * (n : ℝ) ^ (-5 / 2 : ℝ)) =
        c4 * (n : ℝ) ^ (-2 : ℝ) * (1 - 2 * r) := by
      rw [hrpow52]; dsimp [c4, r]; ring
    have hsub : lloydTypicalRho n q (lloydTypicalSigma n q β) -
          (1 - 4 * (β ^ 2 - 1) ^ 2 / β ^ 4 * (n : ℝ) ^ (-2 : ℝ) +
            8 * (β ^ 2 - 1) ^ 2 * q / β ^ 4 * (n : ℝ) ^ (-5 / 2 : ℝ)) =
        (1 - (1 - 4 * (β ^ 2 - 1) ^ 2 / β ^ 4 * (n : ℝ) ^ (-2 : ℝ) +
          8 * (β ^ 2 - 1) ^ 2 * q / β ^ 4 * (n : ℝ) ^ (-5 / 2 : ℝ))) -
          (1 - lloydTypicalRho n q (lloydTypicalSigma n q β)) := by ring
    rw [hsub, htarget, hone_sub, hrpow3]
    calc c4 * (n : ℝ) ^ (-2 : ℝ) * (1 - 2 * r) - c4 * (n : ℝ) ^ (-2 : ℝ) / (1 + u) ^ 2
        = c4 * (n : ℝ) ^ (-2 : ℝ) * (((1 - 2 * r) * (1 + u) ^ 2 - 1) / (1 + u) ^ 2) := by
          field_simp
      _ = c4 * (n : ℝ) ^ (-2 : ℝ) * (((1 / (n : ℝ)) * N) / (1 + u) ^ 2) := by rw [hnum_id]
      _ = c4 * (N / (1 + u) ^ 2) * ((n : ℝ) ^ (-2 : ℝ) / (n : ℝ)) := by ring
  have hr_abs : |r| ≤ |q| := by
    dsimp [r]; rw [abs_div, abs_of_pos hsq_pos]
    exact div_le_self (abs_nonneg q) hsq1
  have hv_abs : |v| ≤ 2 / β ^ 2 := by
    dsimp [v]; rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_two hβ2 (le_mul_of_one_le_right hβ2.le hn1R)
  have hN_abs : |N| ≤ M := by
    have hq3 : |2 * q ^ 3 / Real.sqrt n| ≤ 2 * |q| ^ 3 := by
      rw [abs_div, abs_mul, abs_two, abs_pow, abs_of_pos hsq_pos]
      exact div_le_self (by positivity) hsq1
    have h12r : |1 - 2 * r| ≤ 1 + 2 * |q| :=
      (abs_sub (1 : ℝ) (2 * r)).trans (by rw [abs_one, abs_mul, abs_two]; linarith)
    have h21rv : |2 * (1 + r) + v| ≤ 2 * (1 + |q|) + 2 / β ^ 2 := by
      calc |2 * (1 + r) + v| ≤ |2 * (1 + r)| + |v| := abs_add_le _ _
        _ = 2 * |1 + r| + |v| := by rw [abs_mul, abs_two]
        _ ≤ 2 * (1 + |r|) + |v| := by
            linarith [(abs_add_le (1 : ℝ) r).trans (by rw [abs_one])]
        _ ≤ 2 * (1 + |q|) + 2 / β ^ 2 := by linarith
    have hterm : |(1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)| ≤
        (1 + 2 * |q|) * (2 * (1 + |q|) + 2 / β ^ 2) * (2 / β ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_two hβ2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h12r h21rv (abs_nonneg _) (by positivity)) (by positivity)
    calc |N|
        = |(-3 * q ^ 2) + (-(2 * q ^ 3 / Real.sqrt n)) +
            (1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)| := by dsimp [N]; ring_nf
      _ ≤ |-3 * q ^ 2 + -(2 * q ^ 3 / Real.sqrt n)| +
            |(1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)| := abs_add_le _ _
      _ ≤ |-3 * q ^ 2| + |-(2 * q ^ 3 / Real.sqrt n)| +
            |(1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = 3 * q ^ 2 + |2 * q ^ 3 / Real.sqrt n| +
            |(1 - 2 * r) * (2 * (1 + r) + v) * (2 / β ^ 2)| := by
          simp only [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_nonneg (sq_nonneg q)]
      _ ≤ M := by dsimp [M]; linarith
  rw [hdiff, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos _), abs_of_nonneg hc4_nn]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + u) ^ 2)]
  have hdiv_le : |N| / (1 + u) ^ 2 ≤ 4 * M := by
    rw [div_le_iff₀ (by positivity)]
    calc |N| ≤ M := hN_abs
      _ = (4 * M) * (1 / 4) := by ring
      _ ≤ (4 * M) * (1 + u) ^ 2 := mul_le_mul_of_nonneg_left hu_sq (by positivity)
  calc c4 * (|N| / (1 + u) ^ 2) ≤ c4 * (4 * M) :=
        mul_le_mul_of_nonneg_left hdiv_le hc4_nn
    _ = 4 * c4 * M := by ring

/-! ### Growing-q Balanced Partition Concentration -/

/-- For $n \ge 11$ and $q \le 0.6 \sqrt{n}$, any bipartition with
$||C_0| - n / 2| < q \sqrt{n} / 2$ (note `hbal` implies $0 < q$) is $q$-approximately balanced
(`\label{rmk:qChanging}`). -/
theorem isApproxBalanced_of_abs_sub_half_lt {n : ℕ} (hn : 11 ≤ n) {q : ℝ}
    (hq_ub : q ≤ 0.6 * Real.sqrt n) {z : Fin n → Fin 2}
    (hbal : |((cluster z 0).card : ℝ) - (n : ℝ) / 2| < q * Real.sqrt n / 2) :
    IsApproxBalanced n q z := by
  have hsqrt_eq : Real.sqrt ((n : ℝ) / 4) = Real.sqrt n / 2 := by
    rw [Real.sqrt_div (Nat.cast_nonneg n), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hc_sum : ((cluster z 0).card : ℝ) + ((cluster z 1).card : ℝ) = (n : ℝ) := by
    have hadd := card_cluster_add_other z 0
    simp only [otherLabel_zero] at hadd
    exact_mod_cast hadd
  have hq_bound : q * Real.sqrt n / 2 ≤ 0.3 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hq_ub (Real.sqrt_nonneg n)
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at this
    linarith
  have hn11 : (11 : ℝ) ≤ n := by exact_mod_cast hn
  rw [isApproxBalanced_iff]
  intro k
  have hk_abs : |((cluster z k).card : ℝ) - (n : ℝ) / 2| < q * Real.sqrt n / 2 := by
    rcases fin2_eq_or_eq_otherLabel 0 k with rfl | rfl
    · exact hbal
    · simp only [otherLabel_zero]
      have : ((cluster z 1).card : ℝ) - (n : ℝ) / 2 =
          -(((cluster z 0).card : ℝ) - (n : ℝ) / 2) := by linarith
      rw [this, abs_neg]
      exact hbal
  obtain ⟨hlo, hhi⟩ := abs_sub_lt_iff.mp hk_abs
  have hcard_gt2 : 2 < (cluster z k).card := by
    have : (2 : ℝ) < (cluster z k).card := by linarith
    exact_mod_cast this
  refine ⟨hcard_gt2, ?_, ?_⟩ <;> rw [hsqrt_eq] <;> linarith

/-- The number of bipartitions `z : Fin n → Fin 2` having a cluster of size at most `2` is at
most $2 (1 + n + n(n - 1)/2)$ (`\label{rmk:qChanging}`). -/
theorem card_small_cluster_partitions_le (n : ℕ) :
    (Finset.univ.filter fun z : Fin n → Fin 2 ↦
        (cluster z 0).card ≤ 2 ∨ (cluster z 1).card ≤ 2).card ≤
      2 * (1 + n + n * (n - 1) / 2) := by
  let S₀ : Finset (Fin n → Fin 2) := Finset.univ.filter fun z ↦ (cluster z 0).card ≤ 2
  let S₁ : Finset (Fin n → Fin 2) := Finset.univ.filter fun z ↦ (cluster z 1).card ≤ 2
  have hun : (Finset.univ.filter fun z : Fin n → Fin 2 ↦
      (cluster z 0).card ≤ 2 ∨ (cluster z 1).card ≤ 2) = S₀ ∪ S₁ := by
    ext z; simp only [S₀, S₁, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hS₀_part : S₀ = (Finset.range 3).biUnion fun s ↦
      Finset.univ.filter fun z : Fin n → Fin 2 ↦ (cluster z 0).card = s := by
    ext z
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun h ↦ ⟨_, by omega, rfl⟩, fun ⟨s, hs, hcs⟩ ↦ by omega⟩
  have hS₀_card : S₀.card = 1 + n + n * (n - 1) / 2 := by
    rw [hS₀_part, Finset.card_biUnion]
    · simp_rw [card_bipartitions_with_size]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro z hza hzb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hza hzb
      exact hab (hza.symm.trans hzb)
  have hS₁_card : S₁.card = S₀.card := by
    refine Finset.card_bij (fun z _ i ↦ otherLabel (z i)) ?_ ?_ ?_
    · intro z hz
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      have hcl : cluster (fun i ↦ otherLabel (z i)) 0 = cluster z 1 := by
        ext i; simp only [mem_cluster_iff]
        rcases fin2_eq_or_eq_otherLabel 0 (z i) with hzi | hzi <;> simp [hzi]
      rwa [hcl]
    · intro z₁ _ z₂ _ heq
      funext i
      have hi := congr_fun heq i
      have := congrArg otherLabel hi
      simpa using this
    · intro z hz
      refine ⟨fun i ↦ otherLabel (z i), ?_, ?_⟩
      · simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        have hcl : cluster (fun i ↦ otherLabel (z i)) 1 = cluster z 0 := by
          ext i; simp only [mem_cluster_iff]
          rcases fin2_eq_or_eq_otherLabel 0 (z i) with hzi | hzi <;> simp [hzi]
        rwa [hcl]
      · ext i; simp
  rw [hun]
  have hle := Finset.card_union_le S₀ S₁
  omega

/-- If $q(n) \to \infty$ with $q(n) \le 0.6 \sqrt{n}$ eventually, then the uniform probability
that a bipartition is $q(n)$-approximately balanced converges to $1$ (`\label{rmk:qChanging}`). -/
theorem tendsto_prob_isApproxBalanced_of_growing {q : ℕ → ℝ}
    (hq_top : Tendsto q atTop atTop)
    (hq_ub : ∀ᶠ n in atTop, q n ≤ 0.6 * Real.sqrt n) :
    Tendsto (fun n ↦ (uniformPartitionMeasure n).real {z | IsApproxBalanced n (q n) z})
      atTop (𝓝 1) := by
  have hev_n : ∀ᶠ n in atTop, 11 ≤ n := eventually_ge_atTop 11
  have hev_q : ∀ᶠ n in atTop, 0 < q n := hq_top.eventually (eventually_gt_atTop 0)
  have h_lower : ∀ᶠ n in atTop,
      1 - 2 * Real.exp (-(q n) ^ 2 / 2) ≤
        (uniformPartitionMeasure n).real {z | IsApproxBalanced n (q n) z} := by
    filter_upwards [hev_n, hev_q, hq_ub] with n hn hq hqub
    have hsub : {z : Fin n → Fin 2 | ¬ IsApproxBalanced n (q n) z} ⊆
        {z : Fin n → Fin 2 |
          q n * Real.sqrt n / 2 ≤ |((cluster z 0).card : ℝ) - (n : ℝ) / 2|} := by
      intro z hz
      by_contra hlt
      simp only [Set.mem_ofPred_eq, not_le] at hlt
      exact hz (isApproxBalanced_of_abs_sub_half_lt hn hqub hlt)
    have hmeas : MeasurableSet {z : Fin n → Fin 2 | IsApproxBalanced n (q n) z} :=
      (Set.toFinite _).measurableSet
    have hcompl : 1 - (uniformPartitionMeasure n).real {z | IsApproxBalanced n (q n) z} =
        (uniformPartitionMeasure n).real {z | ¬ IsApproxBalanced n (q n) z} := by
      rw [← probReal_compl_eq_one_sub hmeas]; rfl
    have htail := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (prob_cluster_card_abs_sub_ge (by omega : 0 < n) hq.le)
    linarith
  have h_upper : ∀ᶠ n in atTop,
      (uniformPartitionMeasure n).real {z | IsApproxBalanced n (q n) z} ≤ 1 :=
    Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        (by rw [Measure.real, measure_univ, ENNReal.toReal_one])
  have h_exp : Tendsto (fun n ↦ 1 - 2 * Real.exp (-(q n) ^ 2 / 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n ↦ (q n) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hq_top
    have hneg : Tendsto (fun n ↦ -(q n) ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsq
    have hdiv : Tendsto (fun n ↦ -(q n) ^ 2 / 2) atTop atBot :=
      hneg.atBot_div_const (by norm_num : (0 : ℝ) < 2)
    have hexp0 : Tendsto (fun n ↦ Real.exp (-(q n) ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hdiv
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_exp tendsto_const_nhds h_lower h_upper

/-! ### Union Bound Over All Approximately Balanced Partitions -/

/-- Union bound over all $q$-approximately balanced partitions and all samples
(`\label{cor:maindiff:typical:all0}`): for fixed ground-truth labels `zStar`, the probability that
there exists a $q$-approximately balanced partition that is not a Lloyd fixed point is at most
$2^n n \rho_q^{d/4}$. -/
theorem lloyd_exists_not_fixed_approxBalanced_prob_le {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {q β σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar 1 σ) (hq : 1 < q) (hβ : 1 < β)
    (hσ_eq : σ = lloydTypicalSigma n q β) :
    P.real {ω | ∃ z : Fin n → Fin 2,
        IsApproxBalanced n q z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ≤
      (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | ∃ z : Fin 0 → Fin 2,
        IsApproxBalanced 0 q z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z hz
      exact absurd (hz.isNonemptyBipartition.n_ge_two) (by decide)
    rw [hempty, measureReal_empty]
    simp
  · classical
    let A : {z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n → Set Ω :=
      fun p ↦ {ω | ‖gmmSample μStar ξ zStar p.2 ω -
          clusterCentroid p.1.1 (fun k ↦ gmmSample μStar ξ zStar k ω)
            (otherLabel (p.1.1 p.2))‖ ^ 2 <
        ‖gmmSample μStar ξ zStar p.2 ω -
          clusterCentroid p.1.1 (fun k ↦ gmmSample μStar ξ zStar k ω) (p.1.1 p.2)‖ ^ 2}
    have hsub : {ω | ∃ z : Fin n → Fin 2, IsApproxBalanced n q z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)} ⊆ ⋃ p, A p := by
      rintro ω ⟨z, hz, hnf⟩
      rw [isLloydFixedPoint_iff] at hnf
      push Not at hnf
      obtain ⟨i, hi⟩ := hnf
      exact Set.mem_iUnion.mpr ⟨(⟨z, hz⟩, i), hi⟩
    have hmono := measureReal_mono hsub (measure_ne_top P _)
    have hunion := union_bound_prob (P := P) A
    have hterm : ∀ p : {z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n,
        P.real (A p) ≤ (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := fun p ↦
      lloyd_approxBalanced_single_sample_prob_le h p.1.2 hq hβ hσ_eq p.2
    have hsum : ∑ p : {z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n, P.real (A p) ≤
        (Fintype.card ({z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n) : ℝ) *
          (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
      calc ∑ p, P.real (A p)
          ≤ ∑ _p : {z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n,
              (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) :=
            Finset.sum_le_sum fun p _ ↦ hterm p
        _ = (Fintype.card ({z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n) : ℝ) *
              (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card ({z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n) : ℝ) ≤
        (2 ^ n : ℝ) * (n : ℝ) := by
      have h1 : Fintype.card {z : Fin n → Fin 2 // IsApproxBalanced n q z} ≤
          Fintype.card (Fin n → Fin 2) := Fintype.card_subtype_le _
      rw [card_bipartitions] at h1
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg n)
    have hrho_nn : 0 ≤ (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) :=
      Real.rpow_nonneg (lloydTypicalRho_nonneg hn hq.le σ) _
    calc P.real {ω | ∃ z : Fin n → Fin 2, IsApproxBalanced n q z ∧
            ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ zStar k ω)}
        ≤ ∑ p, P.real (A p) := hmono.trans hunion
      _ ≤ (Fintype.card ({z : Fin n → Fin 2 // IsApproxBalanced n q z} × Fin n) : ℝ) *
            (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := hsum
      _ ≤ (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hcard hrho_nn

/-- Random-assignment form of `lloyd_exists_not_fixed_approxBalanced_prob_le`
(`\label{cor:maindiff:typical:all0}`): when ground-truth labels `zStar` are random, independent of
`(μStar, ξ)`, and almost surely form a nonempty bipartition, the same $2^n n \rho_q^{d/4}$ bound
holds unconditionally. -/
theorem lloyd_exists_not_fixed_approxBalanced_prob_le_random {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Ω → (Fin n → Fin 2)} {q β σ : ℝ}
    (h : IsRandomClassTwoClusterGMM P μStar ξ zStar 1 σ) (hzMeas : AEMeasurable zStar P)
    (hq : 1 < q) (hβ : 1 < β) (hσ_eq : σ = lloydTypicalSigma n q β) :
    P.real {ω | ∃ z : Fin n → Fin 2,
        IsApproxBalanced n q z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)} ≤
      (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
  have hdef := h
  rw [isRandomClassTwoClusterGMM_def] at hdef
  obtain ⟨_, _, hiInd, hInd, _, _, hae_ne⟩ := hdef
  have _ : IsProbabilityMeasure P := hiInd.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | ∃ z : Fin 0 → Fin 2,
        IsApproxBalanced 0 q z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z hz
      exact absurd (hz.isNonemptyBipartition.n_ge_two) (by decide)
    rw [hempty, measureReal_empty]
    simp
  · classical
    let B : Finset (Fin n → Fin 2) := Finset.univ.filter IsNonemptyBipartition
    let Y : Ω → (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun ω ↦ (fun k ↦ μStar k ω, fun i ↦ ξ i ω)
    let U : (Fin n → Fin 2) →
        Set ((Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
      fun z₀ ↦ {p | ∃ z : Fin n → Fin 2,
        IsApproxBalanced n q z ∧ ¬ IsLloydFixedPoint z (fun k ↦ p.1 (z₀ k) + p.2 k)}
    let E : Set Ω := {ω | ∃ z : Fin n → Fin 2,
      IsApproxBalanced n q z ∧ ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ (zStar ω) k ω)}
    have hU_meas : ∀ z₀, MeasurableSet (U z₀) := by
      intro z₀
      have hU_eq : U z₀ = ⋃ z : {z : Fin n → Fin 2 // IsApproxBalanced n q z}, ⋃ i : Fin n,
          {p : (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) |
            ‖(p.1 (z₀ i) + p.2 i) -
                clusterCentroid z.1 (fun k ↦ p.1 (z₀ k) + p.2 k) (otherLabel (z.1 i))‖ ^ 2 <
              ‖(p.1 (z₀ i) + p.2 i) -
                clusterCentroid z.1 (fun k ↦ p.1 (z₀ k) + p.2 k) (z.1 i)‖ ^ 2} := by
        ext p
        simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, isLloydFixedPoint_iff]
        constructor
        · rintro ⟨z, hz, hnf⟩
          push Not at hnf
          obtain ⟨i, hi⟩ := hnf
          exact ⟨z, hz, i, hi⟩
        · rintro ⟨z, hz, i, hi⟩
          refine ⟨z, hz, ?_⟩
          push Not
          exact ⟨i, hi⟩
      rw [hU_eq]
      refine MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun i ↦ ?_
      have hne1 : (cluster z.1 (otherLabel (z.1 i))).Nonempty :=
        z.2.isNonemptyBipartition.nonempty _
      have hne2 : (cluster z.1 (z.1 i)).Nonempty := z.2.isNonemptyBipartition.nonempty _
      have hf1 : Measurable fun
          p : (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          ‖(p.1 (z₀ i) + p.2 i) -
            clusterCentroid z.1 (fun k ↦ p.1 (z₀ k) + p.2 k) (otherLabel (z.1 i))‖ ^ 2 := by
        simp_rw [clusterCentroid_eq_inv_smul_sum hne1]
        fun_prop
      have hf2 : Measurable fun
          p : (Fin 2 → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          ‖(p.1 (z₀ i) + p.2 i) -
            clusterCentroid z.1 (fun k ↦ p.1 (z₀ k) + p.2 k) (z.1 i)‖ ^ 2 := by
        simp_rw [clusterCentroid_eq_inv_smul_sum hne2]
        fun_prop
      exact measurableSet_lt hf1 hf2
    have hE_ae : E ≤ᵐ[P] ⋃ z₀ ∈ B, (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) := by
      filter_upwards [hae_ne] with ω hz₀ hωE
      rw [Set.mem_iUnion₂]
      refine ⟨zStar ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩, ?_⟩
      refine ⟨rfl, ?_⟩
      dsimp only [E, U, Y] at hωE ⊢
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, gmmSample_apply] using hωE
    have hmono : P.real E ≤ P.real (⋃ z₀ ∈ B, (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀)) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hE_ae)
    have hunion : P.real (⋃ z₀ ∈ B, (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀)) ≤
        ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) :=
      measureReal_biUnion_finset_le B fun z₀ ↦ zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀
    have hfactor : ∀ z₀ ∈ B,
        P.real (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) =
          P.real (zStar ⁻¹' {z₀}) * P.real (Y ⁻¹' U z₀) := by
      intro z₀ _
      have hind := hInd.measure_inter_preimage_eq_mul {z₀} (U z₀)
        (measurableSet_singleton z₀) (hU_meas z₀)
      rw [Measure.real, Measure.real, Measure.real, hind, ENNReal.toReal_mul]
    have hbound : ∀ z₀ ∈ B,
        P.real (Y ⁻¹' U z₀) ≤
          (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
      intro z₀ hz₀
      have hz₀_ne : IsNonemptyBipartition z₀ := (Finset.mem_filter.mp hz₀).2
      have hpre : Y ⁻¹' U z₀ = {ω | ∃ z : Fin n → Fin 2, IsApproxBalanced n q z ∧
          ¬ IsLloydFixedPoint z (fun k ↦ gmmSample μStar ξ z₀ k ω)} := by
        ext ω; simp [U, Y, gmmSample_apply]
      rw [hpre]
      exact lloyd_exists_not_fixed_approxBalanced_prob_le (h.to_fixed hz₀_ne) hq hβ hσ_eq
    have hzStar_sum : ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀}) ≤ 1 := by
      let zStar' := hzMeas.mk zStar
      have hae : ∀ z₀, P.real (zStar ⁻¹' {z₀}) = P.real (zStar' ⁻¹' {z₀}) := by
        intro z₀
        refine measureReal_congr ?_
        filter_upwards [hzMeas.ae_eq_mk] with ω hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hω, zStar']
      simp_rw [hae]
      have hmeas_pre : ∀ z₀ ∈ B, MeasurableSet (zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) :=
        fun z₀ _ ↦ (measurableSet_singleton z₀).preimage hzMeas.measurable_mk
      have hdisj : (B : Set (Fin n → Fin 2)).PairwiseDisjoint
          fun z₀ ↦ zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2)) := by
        intro a _ b _ hab
        rw [Function.onFun, Set.disjoint_iff]
        intro ω ⟨ha, hb⟩
        exact hab (ha.symm.trans hb)
      have hbi : P (⋃ z₀ ∈ B, zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) =
          ∑ z₀ ∈ B, P (zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) :=
        measure_biUnion_finset hdisj hmeas_pre
      have hreal_eq : ∑ z₀ ∈ B, P.real (zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) =
          P.real (⋃ z₀ ∈ B, zStar' ⁻¹' ({z₀} : Set (Fin n → Fin 2))) := by
        simp only [Measure.real]
        rw [hbi, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      rw [hreal_eq]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
        (by rw [Measure.real, measure_univ, ENNReal.toReal_one])
    calc P.real E
        ≤ ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀} ∩ Y ⁻¹' U z₀) := hmono.trans hunion
      _ = ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀}) * P.real (Y ⁻¹' U z₀) :=
          Finset.sum_congr rfl hfactor
      _ ≤ ∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀}) *
            ((2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun z₀ hz₀ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hbound z₀ hz₀) measureReal_nonneg
      _ = (∑ z₀ ∈ B, P.real (zStar ⁻¹' {z₀})) *
            ((2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4)) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * ((2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4)) := by
          have hrhs_nn : 0 ≤ (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := by
            have := Real.rpow_nonneg (lloydTypicalRho_nonneg hn hq.le σ) ((d : ℝ) / 4)
            positivity
          exact mul_le_mul_of_nonneg_right hzStar_sum hrhs_nn
      _ = (2 ^ n : ℝ) * (n : ℝ) * (lloydTypicalRho n q σ) ^ ((d : ℝ) / 4) := one_mul _

end Papers.arxiv_2602_09936

end
