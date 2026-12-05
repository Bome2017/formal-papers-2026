module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bumsu Park, Chanho Park, Youngmok Park,
   Namyoon Lee, "PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture
   Sources", arXiv:2605.15507 (v1), https://arxiv.org/abs/2605.15507v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2605_15507.Defs
public import Papers.arxiv_2605_15507.MAPError
public import Papers.arxiv_2605_15507.Waterfilling
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dominance of PrismQuant over WUTC and Single-Covariance Transform Coding

This module formalizes Appendix F of
`arXiv:2605.15507v1`, together with exact characterizations of equality and strict dominance,
single-covariance mixture-mismatch KL divergence bounds, and counterexamples/disproofs of secondary
overstatements in Appendices A, E, and F:

1. **Appendix F.2(A)–(C) dominance over WUTC**:
   - Dual optimality `globalWaterfillingDistortion_le_jointModeDistortion` and
     `prismQuantMinDistortion_eq_globalWaterfillingDistortion`.
   - Feasible-set inclusion `wutcFeasibleDistortions_subset_prismQuantFeasibleDistortions`,
     dominance `prismQuantMinDistortion_le_wutcMinDistortion`, and equality-vs-inequality rate
     budget equivalence `wutcMinDistortion_eq_sInf_eq_rate` (`= R` vs `≤ R`).
   - Uniform strict dominance when per-class waterfilling rates differ from the global rate
     `prismQuantMinDistortion_lt_wutcMinDistortion_of_componentWaterfillingRate_ne`, exact
     necessary-and-sufficient equality characterization
     `prismQuantMinDistortion_eq_wutcMinDistortion_iff_componentWaterfillingRate_eq`, symmetric
     equality `prismQuantMinDistortion_eq_wutcMinDistortion_of_same_spectrum`, per-mode water-level
     strict dominance `prismQuantMinDistortion_lt_of_ne_waterLevel`, and the 2-component,
     2-dimensional witness `twoComponent_prismQuantMinDistortion_lt_wutcMinDistortion`.
2. **Appendix F.2(D) single-covariance KL gap**:
   - Mixture-mismatch differential entropy identity
     `multivariateDiffEntropy_mixture_eq_singleCov_gaussian_sub_klDiv` and KL nonnegativity
     `klDiv_mixture_singleCov_nonneg`.
3. **Disproofs of secondary appendix claims (`0`-`sorry`, standard Lean axioms)**:
   - Appendix F.2(C): `exists_distinct_spectra_prismQuantMinDistortion_eq_wutcMinDistortion_pos`
     (distinct spectra `![ ![4, 1], ![2, 2] ]` attaining equal distortion `1 / 2` at `R = 1`),
     `twoComponent_prismQuantMinDistortion_eq_wutcMinDistortion_zero` (equality at `R = 0`), and
     `wutcFeasibleDistortions_eq_prismQuantFeasibleDistortions_of_unique` (`K = 1` equality).
   - Appendix A eqs. (14)–(15): `appA_deriv_ratio_missing_factor_two_disproof` and
     `appA_pruned_positive_distortion_deriv_zero`.
   - Appendix E eq. (25): `naiveComplexBhattacharyyaFormula` and
     `exists_properComplex_bhattacharyyaOverlap_ne_naive`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15507

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Appendix F.2(A)–(C): Dominance of PrismQuant over WUTC -/

section AppendixFDominance

variable {κ ι : Type*}

private lemma sum_weights_real [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    ∑ c : κ, (p.weights c : ℝ) = 1 := by exact_mod_cast p.total_of_fintype

private lemma modeRate_nonneg (lam d : ℝ) : 0 ≤ modeRate lam d := by
  rw [modeRate_def]
  positivity

private lemma jointModeDistortion_nonneg [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {d : κ → ι → ℝ} (hd : ∀ c i, 0 < d c i) :
    0 ≤ jointModeDistortion p d := by
  rw [jointModeDistortion_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ (hd c i).le))

private lemma self_mem_wutcFeasibleDistortions [Fintype ι]
    {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) {R : ℝ} (hR : 0 ≤ R) :
    lam ∈ wutcFeasibleDistortions lam R := by
  refine mem_wutcFeasibleDistortions_iff.mpr ⟨hlam, fun c ↦ ?_⟩
  have h0 : componentModeRateSum (lam c) (lam c) = 0 := by
    rw [componentModeRateSum_def, mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [modeRate_def, div_self (hlam c i).ne', Real.logb_one, max_self, mul_zero]
  exact h0.trans_le hR

/-- Every per-mode distortion table
$d \in \mathrm{prismQuantFeasibleDistortions}\,p\,\lambda\,(R_{\mathrm{cond}}(\mu))$ has joint
distortion at least `globalWaterfillingDistortion p lam μ` (`\label{eq:joint_rd_program}`,
Appendix F.2(A)). -/
theorem globalWaterfillingDistortion_le_jointModeDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam d : κ → ι → ℝ} {μ : ℝ} (hlam : ∀ c i, 0 < lam c i)
    (hμ : 0 < μ)
    (hd : d ∈ prismQuantFeasibleDistortions p lam (globalWaterfillingRate p lam μ)) :
    globalWaterfillingDistortion p lam μ ≤ jointModeDistortion p d := by
  obtain ⟨hd_pos, hd_rate⟩ := mem_prismQuantFeasibleDistortions_iff.mp hd
  have hkkt := globalWaterfillingRate_add_sub_div_le_jointModeRate p hlam hμ hd_pos
  have hnonpos : (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
      (2 * Real.log 2 * μ) ≤ 0 := by linarith
  have hdenom : 0 < 2 * Real.log 2 * μ := by positivity
  linarith [(div_le_iff₀ hdenom).mp hnonpos]

/-- Dual distortion-minimization optimality of the single global water level
(`\label{eq:joint_rd_program}`, Appendix F.2(A)):
$D_{\mathrm{PQ}}(R_{\mathrm{cond}}(\mu)) = D(\mu)$. -/
theorem prismQuantMinDistortion_eq_globalWaterfillingDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} {μ : ℝ} (hlam : ∀ c i, 0 < lam c i)
    (hμ : 0 < μ) :
    prismQuantMinDistortion p lam (globalWaterfillingRate p lam μ) =
      globalWaterfillingDistortion p lam μ := by
  rw [prismQuantMinDistortion_def]
  set d₀ : κ → ι → ℝ := fun c i ↦ modeDistortion (lam c i) μ
  have hd₀_rate : jointModeRate p lam d₀ = globalWaterfillingRate p lam μ := by
    simp only [jointModeRate_def, globalWaterfillingRate_def, d₀,
      modeRate_modeDistortion_eq (hlam _ _) hμ]
  have hd₀_mem : d₀ ∈ prismQuantFeasibleDistortions p lam (globalWaterfillingRate p lam μ) :=
    mem_prismQuantFeasibleDistortions_iff.mpr
      ⟨fun c i ↦ modeDistortion_pos (hlam c i) hμ, hd₀_rate.le⟩
  have hd₀_dist : jointModeDistortion p d₀ = globalWaterfillingDistortion p lam μ := by
    rw [jointModeDistortion_def, globalWaterfillingDistortion_def]
  have hlb := Set.forall_mem_image.2 fun d hd ↦
    globalWaterfillingDistortion_le_jointModeDistortion p hlam hμ hd
  exact le_antisymm (hd₀_dist ▸ csInf_le ⟨_, hlb⟩ ⟨d₀, hd₀_mem, rfl⟩)
    (le_csInf ⟨_, ⟨d₀, hd₀_mem, rfl⟩⟩ hlb)

/-- Feasible-set inclusion (Appendix F.2(B)–(C)): every WUTC per-class rate-constrained allocation
is feasible for PrismQuant's single global rate-budget constraint. -/
theorem wutcFeasibleDistortions_subset_prismQuantFeasibleDistortions [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) :
    wutcFeasibleDistortions lam R ⊆ prismQuantFeasibleDistortions p lam R := by
  rintro d hd
  obtain ⟨hd_pos, hd_rate⟩ := mem_wutcFeasibleDistortions_iff.mp hd
  refine mem_prismQuantFeasibleDistortions_iff.mpr ⟨hd_pos, ?_⟩
  rw [jointModeRate_eq_sum_componentModeRateSum]
  calc ∑ c : κ, (p.weights c : ℝ) * componentModeRateSum (lam c) (d c)
      ≤ ∑ c : κ, (p.weights c : ℝ) * R :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (hd_rate c) (NNReal.coe_nonneg _)
    _ = R := by rw [← Finset.sum_mul, sum_weights_real p, one_mul]

/-- Information-theoretic dominance of PrismQuant over WUTC (Appendix F.2(C)): for every residual
rate budget $R \ge 0$, $D_{\mathrm{PQ}}(R) \le D_{\mathrm{WUTC}}(R)$. -/
theorem prismQuantMinDistortion_le_wutcMinDistortion [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) {R : ℝ}
    (hR : 0 ≤ R) :
    prismQuantMinDistortion p lam R ≤ wutcMinDistortion p lam R := by
  rw [prismQuantMinDistortion_def, wutcMinDistortion_def]
  exact csInf_le_csInf
    ⟨0, Set.forall_mem_image.2 fun d hd ↦
      jointModeDistortion_nonneg p (mem_prismQuantFeasibleDistortions_iff.mp hd).1⟩
    ⟨_, ⟨lam, self_mem_wutcFeasibleDistortions hlam hR, rfl⟩⟩
    (Set.image_mono (wutcFeasibleDistortions_subset_prismQuantFeasibleDistortions p lam R))

/-- Symmetric-spectrum equality case (Appendix F.2(C)): when all components share the same
eigenvalue spectrum $\lambda_{c_1} = \lambda_{c_2}$, $D_{\mathrm{PQ}}(R) = D_{\mathrm{WUTC}}(R)$ at
every waterfilling operating rate $R = R_{c_0}(\mu)$ ($\mu > 0$). -/
theorem prismQuantMinDistortion_eq_wutcMinDistortion_of_same_spectrum [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    (hsym : ∀ c₁ c₂, lam c₁ = lam c₂) (c₀ : κ) {μ : ℝ} (hμ : 0 < μ) :
    prismQuantMinDistortion p lam (componentWaterfillingRate (lam c₀) μ) =
      wutcMinDistortion p lam (componentWaterfillingRate (lam c₀) μ) := by
  have hR_eq : componentWaterfillingRate (lam c₀) μ = globalWaterfillingRate p lam μ := by
    rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate]
    have hcongr : ∀ c : κ, componentWaterfillingRate (lam c) μ =
        componentWaterfillingRate (lam c₀) μ := fun c ↦ by rw [hsym c c₀]
    simp_rw [hcongr, ← Finset.sum_mul, sum_weights_real p, one_mul]
  have hR_nn : 0 ≤ componentWaterfillingRate (lam c₀) μ := by
    rw [componentWaterfillingRate_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _)
  refine le_antisymm (prismQuantMinDistortion_le_wutcMinDistortion p hlam hR_nn) ?_
  rw [hR_eq, prismQuantMinDistortion_eq_globalWaterfillingDistortion p hlam hμ,
    wutcMinDistortion_def]
  set d₀ : κ → ι → ℝ := fun c i ↦ modeDistortion (lam c i) μ
  have hd₀_wutc : d₀ ∈ wutcFeasibleDistortions lam (globalWaterfillingRate p lam μ) := by
    refine mem_wutcFeasibleDistortions_iff.mpr
      ⟨fun c i ↦ modeDistortion_pos (hlam c i) hμ, fun c ↦ ?_⟩
    rw [← hR_eq, ← hsym c c₀]
    simp only [componentModeRateSum_def, componentWaterfillingRate_def, d₀,
      modeRate_modeDistortion_eq (hlam _ _) hμ, le_refl]
  have hd₀_dist : jointModeDistortion p d₀ = globalWaterfillingDistortion p lam μ := by
    rw [jointModeDistortion_def, globalWaterfillingDistortion_def]
  exact hd₀_dist ▸ csInf_le
    ⟨0, Set.forall_mem_image.2 fun d hd ↦
      jointModeDistortion_nonneg p (mem_wutcFeasibleDistortions_iff.mp hd).1⟩
    ⟨d₀, hd₀_wutc, rfl⟩

/-- Strict dominance of PrismQuant over any per-class waterfilling allocation whose water level
$\mu_c$ differs from the global water level $\mu$ on an active eigenmode of a positive-weight
component (Appendix F.2(C)). -/
theorem prismQuantMinDistortion_lt_of_ne_waterLevel [Fintype κ] [Fintype ι] [Nonempty ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {μ : ℝ} (hμ : 0 < μ) {μ_c : κ → ℝ}
    (hwutc : (fun c i ↦ modeDistortion (lam c i) (μ_c c)) ∈
      wutcFeasibleDistortions lam (globalWaterfillingRate p lam μ))
    {c₀ : κ} {i₀ : ι} (hc₀ : 0 < p.weights c₀) (hactive : μ < lam c₀ i₀)
    (hne : μ_c c₀ ≠ μ) :
    prismQuantMinDistortion p lam (globalWaterfillingRate p lam μ) <
      jointModeDistortion p (fun c i ↦ modeDistortion (lam c i) (μ_c c)) := by
  rw [prismQuantMinDistortion_eq_globalWaterfillingDistortion p hlam hμ]
  set d : κ → ι → ℝ := fun c i ↦ modeDistortion (lam c i) (μ_c c)
  obtain ⟨hd_pos, hd_rate⟩ := mem_prismQuantFeasibleDistortions_iff.mp
    (wutcFeasibleDistortions_subset_prismQuantFeasibleDistortions p lam
      (globalWaterfillingRate p lam μ) hwutc)
  have hd_ne : d c₀ i₀ ≠ modeDistortion (lam c₀ i₀) μ := by
    dsimp only [d]
    rw [modeDistortion_def, modeDistortion_def, min_eq_right hactive.le]
    rcases le_or_gt (lam c₀ i₀) (μ_c c₀) with hle | hlt
    · rw [min_eq_left hle]; exact hactive.ne'
    · rw [min_eq_right hlt.le]; exact hne
  have hstrict_mode :=
    modeRate_add_sub_div_lt_modeRate_of_ne (hlam c₀ i₀) hμ (hd_pos c₀ i₀) hd_ne
  have hstrict_comp :
      componentWaterfillingRate (lam c₀) μ +
          (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum (d c₀)) /
            (2 * Real.log 2 * μ) <
        componentModeRateSum (lam c₀) (d c₀) := by
    have hsum_lt :
        (∑ i : ι, modeRate (lam c₀ i) μ) +
            ((∑ i : ι, modeDistortion (lam c₀ i) μ) - ∑ i : ι, d c₀ i) / (2 * Real.log 2 * μ) <
          ∑ i : ι, modeRate (lam c₀ i) (d c₀ i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum
        (fun i _ ↦ modeRate_add_sub_div_le_modeRate (hlam c₀ i) hμ (hd_pos c₀ i))
        ⟨i₀, Finset.mem_univ i₀, hstrict_mode⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))
    have hmul := mul_lt_mul_of_pos_left hsum_lt hcard_pos
    rw [componentWaterfillingRate_def, componentWaterfillingDistortion_def,
      componentModeDistortionSum_def, componentModeRateSum_def]
    linarith [show (Fintype.card ι : ℝ)⁻¹ * ((∑ i : ι, modeRate (lam c₀ i) μ) +
        ((∑ i : ι, modeDistortion (lam c₀ i) μ) - ∑ i : ι, d c₀ i) / (2 * Real.log 2 * μ)) =
      (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, modeRate (lam c₀ i) μ) +
        ((Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, modeDistortion (lam c₀ i) μ) -
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d c₀ i) / (2 * Real.log 2 * μ) by ring]
  have hstrict_joint :
      globalWaterfillingRate p lam μ +
          (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
            (2 * Real.log 2 * μ) <
        jointModeRate p lam d := by
    rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate,
      globalWaterfillingDistortion_eq_sum_componentWaterfillingDistortion,
      jointModeDistortion_eq_sum_componentModeDistortionSum,
      jointModeRate_eq_sum_componentModeRateSum, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun c _ ↦ ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
    · have hc := componentWaterfillingRate_add_sub_div_le_componentModeRateSum
        (hlam c) hμ (hd_pos c)
      have hmul := mul_le_mul_of_nonneg_left hc (NNReal.coe_nonneg (p.weights c))
      linarith [show (p.weights c : ℝ) * (componentWaterfillingRate (lam c) μ +
          (componentWaterfillingDistortion (lam c) μ - componentModeDistortionSum (d c)) /
            (2 * Real.log 2 * μ)) =
        (p.weights c : ℝ) * componentWaterfillingRate (lam c) μ +
          ((p.weights c : ℝ) * componentWaterfillingDistortion (lam c) μ -
            (p.weights c : ℝ) * componentModeDistortionSum (d c)) / (2 * Real.log 2 * μ) by ring]
    · have hmul := mul_lt_mul_of_pos_left hstrict_comp (NNReal.coe_pos.mpr hc₀)
      linarith [show (p.weights c₀ : ℝ) * (componentWaterfillingRate (lam c₀) μ +
          (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum (d c₀)) /
            (2 * Real.log 2 * μ)) =
        (p.weights c₀ : ℝ) * componentWaterfillingRate (lam c₀) μ +
          ((p.weights c₀ : ℝ) * componentWaterfillingDistortion (lam c₀) μ -
            (p.weights c₀ : ℝ) * componentModeDistortionSum (d c₀)) / (2 * Real.log 2 * μ) by ring]
  have hneg : (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
      (2 * Real.log 2 * μ) < 0 := by linarith
  have hdenom : 0 < 2 * Real.log 2 * μ := by positivity
  linarith [(div_lt_iff₀ hdenom).mp hneg]

private lemma exists_wutc_eq_rate_le [Fintype ι] [Nonempty ι]
    {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) {R : ℝ}
    {d : κ → ι → ℝ} (hd : d ∈ wutcFeasibleDistortions lam R) :
    ∃ d' : κ → ι → ℝ,
      (∀ c i, 0 < d' c i) ∧
      (∀ c, componentModeRateSum (lam c) (d' c) = R) ∧
      (∀ c i, d' c i ≤ d c i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨hd_pos, hd_rate⟩ := mem_wutcFeasibleDistortions_iff.mp hd
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let r_rest : κ → ℝ := fun c ↦ ∑ i ∈ Finset.univ.erase i₀, modeRate (lam c i) (d c i)
  let delta : κ → ℝ := fun c ↦ n * R - r_rest c
  let y : κ → ℝ := fun c ↦ lam c i₀ / (2 : ℝ) ^ (2 * delta c)
  let d' : κ → ι → ℝ := fun c i ↦ if i = i₀ then min (d c i₀) (y c) else d c i
  refine ⟨d', ?_, ?_, ?_⟩
  · intro c i
    dsimp only [d']
    split_ifs
    · exact lt_min (hd_pos c i₀)
        (div_pos (hlam c i₀) (Real.rpow_pos_of_pos zero_lt_two (2 * delta c)))
    · exact hd_pos c i
  · intro c
    have hsum_le : modeRate (lam c i₀) (d c i₀) + r_rest c ≤ n * R := by
      have h1 := mul_le_mul_of_nonneg_left (hd_rate c) hn_pos.le
      rw [componentModeRateSum_def, mul_inv_cancel_left₀ hn_pos.ne',
        ← Finset.add_sum_erase Finset.univ (fun i ↦ modeRate (lam c i) (d c i))
          (Finset.mem_univ i₀)] at h1
      exact h1
    have hrate_le_delta : modeRate (lam c i₀) (d c i₀) ≤ delta c := by
      dsimp only [delta]; linarith
    have hdelta_nn : 0 ≤ delta c := (modeRate_nonneg (lam c i₀) (d c i₀)).trans hrate_le_delta
    have hy_pos : 0 < y c :=
      div_pos (hlam c i₀) (Real.rpow_pos_of_pos zero_lt_two (2 * delta c))
    have hrate_y : modeRate (lam c i₀) (y c) = delta c := by
      have hdiv : lam c i₀ / y c = (2 : ℝ) ^ (2 * delta c) := by
        dsimp only [y]
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (hlam c i₀).ne']
      rw [modeRate_def, hdiv, Real.logb_rpow zero_lt_two one_lt_two.ne',
        max_eq_right (by linarith)]
      ring
    have hrate_i₀ : modeRate (lam c i₀) (d' c i₀) = delta c := by
      dsimp only [d']
      split_ifs with h
      · rcases le_total (y c) (d c i₀) with hy_le | hd_le
        · rw [min_eq_right hy_le, hrate_y]
        · rw [min_eq_left hd_le]
          refine le_antisymm hrate_le_delta ?_
          rw [← hrate_y, modeRate_def, modeRate_def]
          refine mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) (by positivity)
          exact Real.logb_le_logb_of_le one_lt_two (div_pos (hlam c i₀) hy_pos)
            (div_le_div_of_nonneg_left (hlam c i₀).le (hd_pos c i₀) hd_le)
      · exact absurd rfl h
    rw [componentModeRateSum_def,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ modeRate (lam c i) (d' c i))
        (Finset.mem_univ i₀),
      hrate_i₀]
    have hrest_eq : ∑ i ∈ Finset.univ.erase i₀, modeRate (lam c i) (d' c i) = r_rest c := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp only [d']
      split_ifs with h
      · exact absurd h (Finset.ne_of_mem_erase hi)
      · rfl
    rw [hrest_eq, show delta c + r_rest c = n * R by dsimp only [delta]; ring,
      inv_mul_cancel_left₀ hn_pos.ne']
  · intro c i
    dsimp only [d']
    split_ifs with h
    · subst h
      exact min_le_left _ _
    · exact le_rfl

/-- Equivalence of WUTC's equality-constrained and inequality-constrained rate-budget formulations
(`\label{eq:joint_rd_program}`, Appendix F.2(B), eq. (27)): for every $R \ge 0$ and positive
eigenvalue spectrum, requiring $\frac{1}{n}\sum_i \frac{1}{2}[\log_2(\lambda_{c,i}/d_{c,i})]_+ = R$
for each class yields the exact same minimum distortion $D_{\mathrm{WUTC}}(R)$ as `≤ R`. -/
theorem wutcMinDistortion_eq_sInf_eq_rate [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i)
    {R : ℝ} (hR : 0 ≤ R) :
    sInf (jointModeDistortion p ''
      {d | (∀ c i, 0 < d c i) ∧ ∀ c, componentModeRateSum (lam c) (d c) = R}) =
      wutcMinDistortion p lam R := by
  set S_eq : Set (κ → ι → ℝ) :=
    {d | (∀ c i, 0 < d c i) ∧ ∀ c, componentModeRateSum (lam c) (d c) = R}
  by_cases hne_ι : Nonempty ι
  · have hsub : S_eq ⊆ wutcFeasibleDistortions lam R := by
      rintro d ⟨hd_pos, hd_eq⟩
      exact mem_wutcFeasibleDistortions_iff.mpr ⟨hd_pos, fun c ↦ (hd_eq c).le⟩
    have hlam_mem := self_mem_wutcFeasibleDistortions hlam hR
    obtain ⟨d₀, hd₀_pos, hd₀_eq, _⟩ := exists_wutc_eq_rate_le hlam hlam_mem
    have hne_eq : (jointModeDistortion p '' S_eq).Nonempty := ⟨_, ⟨d₀, ⟨hd₀_pos, hd₀_eq⟩, rfl⟩⟩
    have hbdd_eq : BddBelow (jointModeDistortion p '' S_eq) :=
      ⟨0, Set.forall_mem_image.2 fun d hd ↦ jointModeDistortion_nonneg p hd.1⟩
    have hbdd_wutc : BddBelow (jointModeDistortion p '' wutcFeasibleDistortions lam R) :=
      ⟨0, Set.forall_mem_image.2 fun d hd ↦
        jointModeDistortion_nonneg p (mem_wutcFeasibleDistortions_iff.mp hd).1⟩
    rw [wutcMinDistortion_def]
    refine le_antisymm ?_ (csInf_le_csInf hbdd_wutc hne_eq (Set.image_mono hsub))
    refine le_csInf ⟨_, ⟨lam, hlam_mem, rfl⟩⟩ (Set.forall_mem_image.2 fun d hd ↦ ?_)
    obtain ⟨d', hd'_pos, hd'_eq, hd'_le⟩ := exists_wutc_eq_rate_le hlam hd
    have hdist_le : jointModeDistortion p d' ≤ jointModeDistortion p d := by
      rw [jointModeDistortion_def, jointModeDistortion_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hd'_le c i) (NNReal.coe_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (csInf_le hbdd_eq ⟨d', ⟨hd'_pos, hd'_eq⟩, rfl⟩).trans hdist_le
  · have hι : IsEmpty ι := not_nonempty_iff.mp hne_ι
    have hzero : ∀ d : κ → ι → ℝ, jointModeDistortion p d = 0 := fun d ↦ by
      rw [jointModeDistortion_def, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, zero_mul]
    have hS : ∀ T : Set (κ → ι → ℝ), sInf (jointModeDistortion p '' T) = 0 := fun T ↦ by
      by_cases hT : (jointModeDistortion p '' T).Nonempty
      · refine le_antisymm ?_ (le_csInf hT (Set.forall_mem_image.2 fun d _ ↦ (hzero d).ge))
        obtain ⟨_, ⟨d, hd, rfl⟩⟩ := hT
        exact (hzero d) ▸ csInf_le ⟨0, Set.forall_mem_image.2 fun d' _ ↦ (hzero d').ge⟩
          ⟨d, hd, rfl⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hT, Real.sInf_empty]
    rw [wutcMinDistortion_def, hS S_eq, hS (wutcFeasibleDistortions lam R)]

/-- **Uniform strict dominance of PrismQuant over WUTC** (Appendix F.2(C)): whenever every
component has positive prior weight $\pi_c > 0$, $R = R_{\mathrm{cond}}(\mu) > 0$ ($\mu > 0$), and
at least one component $c_1$ has per-class waterfilling rate $R_{c_1}(\mu) \ne R$, PrismQuant
achieves strictly lower minimum distortion than WUTC: $D_{\mathrm{PQ}}(R) < D_{\mathrm{WUTC}}(R)$.
-/
theorem prismQuantMinDistortion_lt_wutcMinDistortion_of_componentWaterfillingRate_ne
    [Fintype κ] [Fintype ι] (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ}
    (hlam : ∀ c i, 0 < lam c i) {μ R : ℝ} (hμ : 0 < μ) (hR_pos : 0 < R)
    (hR_eq : R = globalWaterfillingRate p lam μ) (hp : ∀ c, 0 < p.weights c)
    (hne : ∃ c₁, componentWaterfillingRate (lam c₁) μ ≠ R) :
    prismQuantMinDistortion p lam R < wutcMinDistortion p lam R := by
  classical
  have hne_ι : Nonempty ι := by
    by_contra h
    have hι : IsEmpty ι := not_nonempty_iff.mp h
    have h0 : globalWaterfillingRate p lam μ = 0 := by
      rw [globalWaterfillingRate_def, Fintype.card_eq_zero, Nat.cast_zero, inv_zero, zero_mul]
    linarith
  have hc₀_ex : ∃ c₀ : κ, R < componentWaterfillingRate (lam c₀) μ := by
    by_contra hle
    push Not at hle
    obtain ⟨c₁, hc₁⟩ := hne
    have hc₁_lt : componentWaterfillingRate (lam c₁) μ < R := lt_of_le_of_ne (hle c₁) hc₁
    have hsum_lt :
        (∑ c : κ, (p.weights c : ℝ) * componentWaterfillingRate (lam c) μ) <
          ∑ c : κ, (p.weights c : ℝ) * R :=
      Finset.sum_lt_sum
        (fun c _ ↦ mul_le_mul_of_nonneg_left (hle c) (NNReal.coe_nonneg _))
        ⟨c₁, Finset.mem_univ c₁, mul_lt_mul_of_pos_left hc₁_lt (NNReal.coe_pos.mpr (hp c₁))⟩
    rw [← globalWaterfillingRate_eq_sum_componentWaterfillingRate, ← hR_eq,
      ← Finset.sum_mul, sum_weights_real p, one_mul] at hsum_lt
    exact lt_irrefl R hsum_lt
  obtain ⟨c₀, hR_lt⟩ := hc₀_ex
  set μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (lam c₀)
  have hμ_max_gt : μ < μ_max := by
    by_contra hle
    push Not at hle
    have hrate0 : componentWaterfillingRate (lam c₀) μ = 0 := by
      rw [componentWaterfillingRate_def, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_le : lam c₀ i ≤ μ := (Finset.le_sup' (lam c₀) (Finset.mem_univ i)).trans hle
      rw [modeRate_def, max_eq_left (Real.logb_nonpos one_lt_two
        (div_nonneg (hlam c₀ i).le hμ.le) ((div_le_one hμ).mpr hi_le)), mul_zero]
    linarith
  have hμ_max_pos : 0 < μ_max := hμ.trans hμ_max_gt
  have hrate_max0 : componentWaterfillingRate (lam c₀) μ_max = 0 := by
    rw [componentWaterfillingRate_def, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_le : lam c₀ i ≤ μ_max := Finset.le_sup' (lam c₀) (Finset.mem_univ i)
    rw [modeRate_def, max_eq_left (Real.logb_nonpos one_lt_two
      (div_nonneg (hlam c₀ i).le hμ_max_pos.le) ((div_le_one hμ_max_pos).mpr hi_le)), mul_zero]
  have hcont : ContinuousOn (componentWaterfillingRate (lam c₀)) (Set.Icc μ μ_max) := by
    rw [continuousOn_iff_continuous_domRestrict]
    simp only [Set.domRestrict_def, componentWaterfillingRate_def, modeRate_def, Real.logb]
    have hx_ne : ∀ x : Set.Icc μ μ_max, (x : ℝ) ≠ 0 := fun x ↦ (hμ.trans_le x.2.1).ne'
    have hdiv_ne : ∀ (i : ι) (x : Set.Icc μ μ_max), lam c₀ i / (x : ℝ) ≠ 0 :=
      fun i x ↦ (div_pos (hlam c₀ i) (hμ.trans_le x.2.1)).ne'
    refine Continuous.mul continuous_const ?_
    refine Finset.induction_on (Finset.univ : Finset ι)
      (by simp only [Finset.sum_empty]; exact continuous_const) fun i s hi hs ↦ ?_
    simp only [Finset.sum_insert hi]
    exact (Continuous.mul continuous_const
      (Continuous.max continuous_const
        (Continuous.div_const
          (Continuous.log
            (Continuous.div continuous_const continuous_subtype_val hx_ne)
            (hdiv_ne i))
          _))).add hs
  obtain ⟨μ₀, hμ₀_mem, hμ₀_rate⟩ := intermediate_value_Icc' hμ_max_gt.le hcont
    ⟨hrate_max0 ▸ hR_pos.le, hR_lt.le⟩
  have hμ₀_ne : μ₀ ≠ μ := by rintro rfl; linarith
  have hμ_lt : μ < μ₀ := lt_of_le_of_ne hμ₀_mem.1 hμ₀_ne.symm
  have hμ₀_pos : 0 < μ₀ := hμ.trans hμ_lt
  have hi₀_ex : ∃ i₀ : ι, μ₀ < lam c₀ i₀ := by
    by_contra hle
    push Not at hle
    have hrate0 : componentWaterfillingRate (lam c₀) μ₀ = 0 := by
      rw [componentWaterfillingRate_def, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [modeRate_def, max_eq_left (Real.logb_nonpos one_lt_two
        (div_nonneg (hlam c₀ i).le hμ₀_pos.le) ((div_le_one hμ₀_pos).mpr (hle i))), mul_zero]
    linarith
  obtain ⟨i₀, hi₀_active⟩ := hi₀_ex
  set d_star : ι → ℝ := fun i ↦ modeDistortion (lam c₀ i) μ₀
  have hd_star_pos : ∀ i, 0 < d_star i := fun i ↦ modeDistortion_pos (hlam c₀ i) hμ₀_pos
  have hd_star_ne : d_star i₀ ≠ modeDistortion (lam c₀ i₀) μ := by
    dsimp only [d_star]
    rw [modeDistortion_def, modeDistortion_def, min_eq_right hi₀_active.le,
      min_eq_right (hμ_lt.trans hi₀_active).le]
    exact hμ_lt.ne'
  have hstrict_comp :
      componentWaterfillingRate (lam c₀) μ +
          (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum d_star) /
            (2 * Real.log 2 * μ) <
        R := by
    have hsum_lt :
        (∑ i : ι, modeRate (lam c₀ i) μ) +
            ((∑ i : ι, modeDistortion (lam c₀ i) μ) - ∑ i : ι, d_star i) /
              (2 * Real.log 2 * μ) <
          ∑ i : ι, modeRate (lam c₀ i) (d_star i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum
        (fun i _ ↦ modeRate_add_sub_div_le_modeRate (hlam c₀ i) hμ (hd_star_pos i))
        ⟨i₀, Finset.mem_univ i₀,
          modeRate_add_sub_div_lt_modeRate_of_ne (hlam c₀ i₀) hμ (hd_star_pos i₀) hd_star_ne⟩
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))
    have hmul := mul_lt_mul_of_pos_left hsum_lt hcard_pos
    have hrate_dstar : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, modeRate (lam c₀ i) (d_star i) = R := by
      rw [← hμ₀_rate, componentWaterfillingRate_def]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
        modeRate_modeDistortion_eq (hlam c₀ i) hμ₀_pos)
    rw [componentWaterfillingRate_def, componentWaterfillingDistortion_def,
      componentModeDistortionSum_def]
    linarith [show (Fintype.card ι : ℝ)⁻¹ * ((∑ i : ι, modeRate (lam c₀ i) μ) +
        ((∑ i : ι, modeDistortion (lam c₀ i) μ) - ∑ i : ι, d_star i) /
          (2 * Real.log 2 * μ)) =
      (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, modeRate (lam c₀ i) μ) +
        ((Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, modeDistortion (lam c₀ i) μ) -
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, d_star i) / (2 * Real.log 2 * μ) by ring]
  set eps0 : ℝ := R - (componentWaterfillingRate (lam c₀) μ +
    (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum d_star) /
      (2 * Real.log 2 * μ))
  have heps0 : 0 < eps0 := sub_pos.mpr hstrict_comp
  have hdenom : 0 < 2 * Real.log 2 * μ := by positivity
  set delta : ℝ := (p.weights c₀ : ℝ) * eps0 * (2 * Real.log 2 * μ)
  have hdelta : 0 < delta := mul_pos (mul_pos (NNReal.coe_pos.mpr (hp c₀)) heps0) hdenom
  have hd_star_eq :
      componentModeDistortionSum d_star = componentWaterfillingDistortion (lam c₀) μ₀ := by
    rw [componentModeDistortionSum_def, componentWaterfillingDistortion_def]
  have hwutc_lb : ∀ d ∈ wutcFeasibleDistortions lam R,
      globalWaterfillingDistortion p lam μ + delta ≤ jointModeDistortion p d := by
    rintro d hd
    obtain ⟨hd_pos, hd_rate⟩ := mem_wutcFeasibleDistortions_iff.mp hd
    have hd_star_le : componentModeDistortionSum d_star ≤ componentModeDistortionSum (d c₀) := by
      have hkkt₀ := componentWaterfillingRate_add_sub_div_le_componentModeRateSum
        (hlam c₀) hμ₀_pos (hd_pos c₀)
      have hle0 : (componentWaterfillingDistortion (lam c₀) μ₀ -
          componentModeDistortionSum (d c₀)) / (2 * Real.log 2 * μ₀) ≤ 0 := by
        linarith [hd_rate c₀]
      have hden0 : 0 < 2 * Real.log 2 * μ₀ := by positivity
      have hdist0 : componentWaterfillingDistortion (lam c₀) μ₀ ≤
          componentModeDistortionSum (d c₀) := by linarith [(div_le_iff₀ hden0).mp hle0]
      exact hd_star_eq.symm ▸ hdist0
    have hc₀_slack :
        componentWaterfillingRate (lam c₀) μ +
            (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum (d c₀)) /
              (2 * Real.log 2 * μ) + eps0 ≤
          R := by
      have hdiv_le :
          (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum (d c₀)) /
              (2 * Real.log 2 * μ) ≤
            (componentWaterfillingDistortion (lam c₀) μ - componentModeDistortionSum d_star) /
              (2 * Real.log 2 * μ) :=
        div_le_div_of_nonneg_right (by linarith) hdenom.le
      linarith
    have hcomp_bound : ∀ c : κ,
        (p.weights c : ℝ) * (componentWaterfillingRate (lam c) μ +
            (componentWaterfillingDistortion (lam c) μ - componentModeDistortionSum (d c)) /
              (2 * Real.log 2 * μ)) +
          (if c = c₀ then (p.weights c₀ : ℝ) * eps0 else 0) ≤
        (p.weights c : ℝ) * R := fun c ↦ by
      by_cases hc : c = c₀
      · subst hc
        simp only [↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_left hc₀_slack (NNReal.coe_nonneg (p.weights c))
        linarith
      · simp only [hc, ↓reduceIte, add_zero]
        have hkkt_c := componentWaterfillingRate_add_sub_div_le_componentModeRateSum
          (hlam c) hμ (hd_pos c)
        exact mul_le_mul_of_nonneg_left (hkkt_c.trans (hd_rate c)) (NNReal.coe_nonneg _)
    have hsum_bound := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hcomp_bound c
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c₀ _] at hsum_bound
    split_ifs at hsum_bound with hmem
    swap
    · exact absurd (Finset.mem_univ c₀) hmem
    rw [← Finset.sum_mul, sum_weights_real p, one_mul] at hsum_bound
    have hjoint_eq :
        (∑ c : κ, (p.weights c : ℝ) * (componentWaterfillingRate (lam c) μ +
            (componentWaterfillingDistortion (lam c) μ - componentModeDistortionSum (d c)) /
              (2 * Real.log 2 * μ))) =
          globalWaterfillingRate p lam μ +
            (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
              (2 * Real.log 2 * μ) := by
      rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate,
        globalWaterfillingDistortion_eq_sum_componentWaterfillingDistortion,
        jointModeDistortion_eq_sum_componentModeDistortionSum,
        ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hjoint_eq, ← hR_eq] at hsum_bound
    have hdiv_le : (globalWaterfillingDistortion p lam μ - jointModeDistortion p d) /
        (2 * Real.log 2 * μ) ≤ -((p.weights c₀ : ℝ) * eps0) := by linarith
    have hmul_le := (div_le_iff₀ hdenom).mp hdiv_le
    linarith [show delta = (p.weights c₀ : ℝ) * eps0 * (2 * Real.log 2 * μ) from rfl]
  have hwutc_ge : globalWaterfillingDistortion p lam μ + delta ≤ wutcMinDistortion p lam R := by
    rw [wutcMinDistortion_def]
    exact le_csInf ⟨_, ⟨lam, self_mem_wutcFeasibleDistortions hlam hR_pos.le, rfl⟩⟩
      (Set.forall_mem_image.2 hwutc_lb)
  conv_lhs => rw [hR_eq, prismQuantMinDistortion_eq_globalWaterfillingDistortion p hlam hμ]
  linarith

/-- **Exact equality characterization between PrismQuant and WUTC** (Appendix F.2(C)): for a
strictly positive prior $\pi_c > 0$, positive eigenvalues $\lambda_{c,i} > 0$, and positive
operating rate $R = R_{\mathrm{cond}}(\mu) > 0$ ($\mu > 0$), $D_{\mathrm{PQ}}(R) =
D_{\mathrm{WUTC}}(R)$ if and only if every component's individual waterfilling rate at $\mu$ already
equals $R$. -/
theorem prismQuantMinDistortion_eq_wutcMinDistortion_iff_componentWaterfillingRate_eq
    [Fintype κ] [Fintype ι] (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ}
    (hlam : ∀ c i, 0 < lam c i) {μ R : ℝ} (hμ : 0 < μ) (hR_pos : 0 < R)
    (hR_eq : R = globalWaterfillingRate p lam μ) (hp : ∀ c, 0 < p.weights c) :
    prismQuantMinDistortion p lam R = wutcMinDistortion p lam R ↔
      ∀ c, componentWaterfillingRate (lam c) μ = R := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    exact (prismQuantMinDistortion_lt_wutcMinDistortion_of_componentWaterfillingRate_ne
      p hlam hμ hR_pos hR_eq hp hne).ne heq
  · intro hcomp
    refine le_antisymm (prismQuantMinDistortion_le_wutcMinDistortion p hlam hR_pos.le) ?_
    conv_rhs => rw [hR_eq, prismQuantMinDistortion_eq_globalWaterfillingDistortion p hlam hμ]
    rw [wutcMinDistortion_def]
    set d₀ : κ → ι → ℝ := fun c i ↦ modeDistortion (lam c i) μ
    have hd₀_wutc : d₀ ∈ wutcFeasibleDistortions lam R := by
      refine mem_wutcFeasibleDistortions_iff.mpr
        ⟨fun c i ↦ modeDistortion_pos (hlam c i) hμ, fun c ↦ ?_⟩
      rw [← hcomp c, componentModeRateSum_def, componentWaterfillingRate_def]
      exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦
        modeRate_modeDistortion_eq (hlam c i) hμ))
    have hd₀_dist : jointModeDistortion p d₀ = globalWaterfillingDistortion p lam μ := by
      rw [jointModeDistortion_def, globalWaterfillingDistortion_def]
    have hlb : BddBelow (jointModeDistortion p '' wutcFeasibleDistortions lam R) :=
      ⟨0, Set.forall_mem_image.2 fun d hd ↦
        jointModeDistortion_nonneg p (mem_wutcFeasibleDistortions_iff.mp hd).1⟩
    exact hd₀_dist ▸ csInf_le hlb ⟨d₀, hd₀_wutc, rfl⟩

/-- Uniform 2-component prior $(1/2, 1/2) \in \mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,
(\mathrm{Fin}\,2)$. -/
def uniformTwoComponentPrior : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    ext; simp; norm_num

/-- Each component weight of `uniformTwoComponentPrior` is `1 / 2`. -/
@[simp, grind =]
theorem uniformTwoComponentPrior_weights (c : Fin 2) :
    uniformTwoComponentPrior.weights c = 1 / 2 := by rfl

/-- Explicit 2-component, 2-dimensional heterogeneous eigenvalue table: wide-spectrum component $0$
has eigenvalues $(16, 16)$ and narrow-spectrum component $1$ has eigenvalues $(1, 1)$. -/
def twoComponentSpectrum (c : Fin 2) (_ : Fin 2) : ℝ :=
  if c = 0 then 16 else 1

/-- Evaluation of `twoComponentSpectrum`. -/
@[simp, grind =]
theorem twoComponentSpectrum_apply (c i : Fin 2) :
    twoComponentSpectrum c i = if c = 0 then 16 else 1 := by rfl

/-- Explicit intended-domain strict dominance witness (Appendix F.2(C)): on the 2-component,
2-dimensional Gaussian mixture with uniform prior $(1/2, 1/2)$ and eigenvalue spectra $(16, 16)$ and
$(1, 1)$, at residual rate budget $R = 1/2$ bit/dim (global water level $\mu = 4$),
$D_{\mathrm{PQ}}(1/2) = 5/2 < 17/4 = D_{\mathrm{WUTC}}(1/2)$. -/
theorem twoComponent_prismQuantMinDistortion_lt_wutcMinDistortion :
    prismQuantMinDistortion uniformTwoComponentPrior twoComponentSpectrum (1 / 2) = 5 / 2 ∧
      wutcMinDistortion uniformTwoComponentPrior twoComponentSpectrum (1 / 2) = 17 / 4 ∧
      prismQuantMinDistortion uniformTwoComponentPrior twoComponentSpectrum (1 / 2) <
        wutcMinDistortion uniformTwoComponentPrior twoComponentSpectrum (1 / 2) := by
  have hlam : ∀ c i, 0 < twoComponentSpectrum c i := fun c _ ↦ by
    fin_cases c <;> simp
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos one_lt_two).ne']
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hm16_4 : modeRate 16 4 = 1 := by
    rw [modeRate_def, show (16 : ℝ) / 4 = 4 by norm_num, hlog4]; norm_num
  have hm1_4 : modeRate 1 4 = 0 := by
    have hnp : Real.logb 2 (1 / 4) ≤ 0 := by
      rw [Real.logb]
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num))
        (Real.log_pos one_lt_two).le
    rw [modeRate_def, max_eq_left hnp, mul_zero]
  have hm16_8 : modeRate 16 8 = 1 / 2 := by
    rw [modeRate_def, show (16 : ℝ) / 8 = 2 by norm_num, hlog2]; norm_num
  have hm1_half : modeRate 1 (1 / 2) = 1 / 2 := by
    rw [modeRate_def, show (1 : ℝ) / (1 / 2) = 2 by norm_num, hlog2]; norm_num
  have h0 : ∀ i, twoComponentSpectrum 0 i = 16 := fun _ ↦ rfl
  have h1 : ∀ i, twoComponentSpectrum 1 i = 1 := fun _ ↦ rfl
  have hrate : globalWaterfillingRate uniformTwoComponentPrior twoComponentSpectrum 4 = 1 / 2 := by
    rw [globalWaterfillingRate_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, uniformTwoComponentPrior_weights, h0, h1,
      hm16_4, hm1_4]
    push_cast; norm_num
  have hdist :
      globalWaterfillingDistortion uniformTwoComponentPrior twoComponentSpectrum 4 = 5 / 2 := by
    rw [globalWaterfillingDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, uniformTwoComponentPrior_weights, h0, h1,
      modeDistortion_def]
    push_cast; norm_num
  have hpq :
      prismQuantMinDistortion uniformTwoComponentPrior twoComponentSpectrum (1 / 2) = 5 / 2 := by
    rw [← hrate, prismQuantMinDistortion_eq_globalWaterfillingDistortion
      uniformTwoComponentPrior hlam (by norm_num), hdist]
  have hr0 : componentWaterfillingRate (twoComponentSpectrum 0) 8 = 1 / 2 := by
    rw [componentWaterfillingRate_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, h0, hm16_8]; norm_num
  have hr1 : componentWaterfillingRate (twoComponentSpectrum 1) (1 / 2) = 1 / 2 := by
    rw [componentWaterfillingRate_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, h1, hm1_half]; norm_num
  have hd0 : componentWaterfillingDistortion (twoComponentSpectrum 0) 8 = 8 := by
    rw [componentWaterfillingDistortion_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, h0, modeDistortion_def]; norm_num
  have hd1 : componentWaterfillingDistortion (twoComponentSpectrum 1) (1 / 2) = 1 / 2 := by
    rw [componentWaterfillingDistortion_def, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, h1, modeDistortion_def]; norm_num
  have hwutc_lb : ∀ d ∈ wutcFeasibleDistortions twoComponentSpectrum (1 / 2),
      (17 / 4 : ℝ) ≤ jointModeDistortion uniformTwoComponentPrior d := by
    rintro d hd
    obtain ⟨hd_pos, hd_rate⟩ := mem_wutcFeasibleDistortions_iff.mp hd
    have hk0 := componentWaterfillingRate_add_sub_div_le_componentModeRateSum
      (hlam 0) (by norm_num : (0 : ℝ) < 8) (hd_pos 0)
    have hk1 := componentWaterfillingRate_add_sub_div_le_componentModeRateSum
      (hlam 1) (by norm_num : (0 : ℝ) < 1 / 2) (hd_pos 1)
    rw [hr0, hd0] at hk0; rw [hr1, hd1] at hk1
    have hle0 : (8 - componentModeDistortionSum (d 0)) / (2 * Real.log 2 * 8) ≤ 0 := by
      linarith [hd_rate 0]
    have hle1 : (1 / 2 - componentModeDistortionSum (d 1)) / (2 * Real.log 2 * (1 / 2)) ≤ 0 := by
      linarith [hd_rate 1]
    have hpos0 : 0 < 2 * Real.log 2 * 8 := by positivity
    have hpos1 : 0 < 2 * Real.log 2 * (1 / 2) := by positivity
    have hsum0 : 8 ≤ componentModeDistortionSum (d 0) := by
      linarith [(div_le_iff₀ hpos0).mp hle0]
    have hsum1 : 1 / 2 ≤ componentModeDistortionSum (d 1) := by
      linarith [(div_le_iff₀ hpos1).mp hle1]
    rw [jointModeDistortion_eq_sum_componentModeDistortionSum, Fin.sum_univ_two]
    simp only [uniformTwoComponentPrior_weights]
    push_cast; linarith
  set d_wutc : Fin 2 → Fin 2 → ℝ := fun c i ↦
    modeDistortion (twoComponentSpectrum c i) (if c = 0 then 8 else 1 / 2)
  have hd_wutc_mem : d_wutc ∈ wutcFeasibleDistortions twoComponentSpectrum (1 / 2) := by
    refine mem_wutcFeasibleDistortions_iff.mpr
      ⟨fun c i ↦ modeDistortion_pos (hlam c i) (by fin_cases c <;> norm_num), fun c ↦ ?_⟩
    fin_cases c
    · change componentModeRateSum (twoComponentSpectrum 0) (d_wutc 0) ≤ 1 / 2
      rw [← hr0, componentModeRateSum_def, componentWaterfillingRate_def]
      exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦
        modeRate_modeDistortion_eq (hlam 0 i) (by norm_num : (0 : ℝ) < 8)))
    · change componentModeRateSum (twoComponentSpectrum 1) (d_wutc 1) ≤ 1 / 2
      rw [← hr1, componentModeRateSum_def, componentWaterfillingRate_def]
      exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦
        modeRate_modeDistortion_eq (hlam 1 i) (by norm_num : (0 : ℝ) < 1 / 2)))
  have hd_wutc_0 : ∀ i, d_wutc 0 i = modeDistortion (twoComponentSpectrum 0 i) 8 := fun _ ↦ rfl
  have hd_wutc_1 : ∀ i, d_wutc 1 i = modeDistortion (twoComponentSpectrum 1 i) (1 / 2) :=
    fun _ ↦ rfl
  have hd_wutc_val : jointModeDistortion uniformTwoComponentPrior d_wutc = 17 / 4 := by
    rw [jointModeDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fintype.card_fin, Nat.cast_ofNat, uniformTwoComponentPrior_weights, hd_wutc_0,
      hd_wutc_1, h0, h1, modeDistortion_def]
    push_cast; norm_num
  have hwutc :
      wutcMinDistortion uniformTwoComponentPrior twoComponentSpectrum (1 / 2) = 17 / 4 := by
    rw [wutcMinDistortion_def]
    have hlb := Set.forall_mem_image.2 hwutc_lb
    exact le_antisymm (hd_wutc_val ▸ csInf_le ⟨17 / 4, hlb⟩ ⟨d_wutc, hd_wutc_mem, rfl⟩)
      (le_csInf ⟨_, ⟨d_wutc, hd_wutc_mem, rfl⟩⟩ hlb)
  exact ⟨hpq, hwutc, by rw [hpq, hwutc]; norm_num⟩

end AppendixFDominance

/-! ### 2. Appendix F.2(D): Single-covariance mixture-mismatch KL divergence -/

section AppendixFSingleCovKL

variable {κ ι : Type*}

/-- Single-covariance transform coding mixture-mismatch KL divergence identity (Appendix F.2(D),
lines 874–878): the differential entropy of a Gaussian mixture equals the differential entropy of
the moment-matched single Gaussian minus the KL divergence from the mixture to that single
Gaussian. -/
theorem multivariateDiffEntropy_mixture_eq_singleCov_gaussian_sub_klDiv
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (hcov : (TauCeti.covMatrix (multivariateGaussianMixtureMeasure p μ R)).PosDef) :
    multivariateDiffEntropy (multivariateGaussianMixtureMeasure p μ R) =
      multivariateDiffEntropy
          (multivariateGaussian
            (∫ x, x ∂multivariateGaussianMixtureMeasure p μ R)
            (TauCeti.covMatrix (multivariateGaussianMixtureMeasure p μ R))) -
        (klDiv (multivariateGaussianMixtureMeasure p μ R)
          (multivariateGaussian
            (∫ x, x ∂multivariateGaussianMixtureMeasure p μ R)
            (TauCeti.covMatrix (multivariateGaussianMixtureMeasure p μ R))) : EReal) :=
  multivariateDiffEntropy_eq_gaussian_sub_klDiv
    (memLp_id_multivariateGaussianMixtureMeasure p μ R ENNReal.ofNat_ne_top) hcov

/-- Nonnegativity of the single-covariance mixture-mismatch KL divergence in `ℝ≥0∞` (Appendix
F.2(D), lines 874–878). -/
theorem klDiv_mixture_singleCov_nonneg [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (m_hat : EuclideanSpace ℝ ι) (S_hat : Matrix ι ι ℝ) :
    0 ≤ klDiv (multivariateGaussianMixtureMeasure p μ R) (multivariateGaussian m_hat S_hat) :=
  bot_le

/-- Nonnegativity of the real-valued single-covariance mixture-mismatch KL divergence `.toReal`
(Appendix F.2(D), lines 874–878). -/
theorem toReal_klDiv_mixture_singleCov_nonneg [Fintype κ] [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ ι) (R : κ → Matrix ι ι ℝ)
    (m_hat : EuclideanSpace ℝ ι) (S_hat : Matrix ι ι ℝ) :
    0 ≤ (klDiv (multivariateGaussianMixtureMeasure p μ R)
      (multivariateGaussian m_hat S_hat)).toReal :=
  ENNReal.toReal_nonneg

end AppendixFSingleCovKL

/-! ### 3. Disproofs of Secondary Appendix Claims (`0`-`sorry`, Standard Lean Axioms) -/

section AppendixDisproofs

variable {κ ι : Type*}

private lemma prismQuantMinDistortion_zero [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (hp : ∀ c, 0 < p.weights c)
    {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) :
    prismQuantMinDistortion p lam 0 = jointModeDistortion p lam := by
  rw [prismQuantMinDistortion_def]
  have hlam_rate : jointModeRate p lam lam = 0 := by
    rw [jointModeRate_def, mul_eq_zero]
    right
    exact Finset.sum_eq_zero fun c _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
      rw [modeRate_def, div_self (hlam c i).ne', Real.logb_one, max_self, mul_zero])
  have hlam_mem : lam ∈ prismQuantFeasibleDistortions p lam 0 :=
    mem_prismQuantFeasibleDistortions_iff.mpr ⟨hlam, hlam_rate.le⟩
  have hlb : ∀ d ∈ prismQuantFeasibleDistortions p lam 0,
      jointModeDistortion p lam ≤ jointModeDistortion p d := by
    rintro d hd
    obtain ⟨hd_pos, hd_rate⟩ := mem_prismQuantFeasibleDistortions_iff.mp hd
    by_cases hne_ι : Nonempty ι
    · have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_le : ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) (d c i) ≤ 0 := by
        rw [jointModeRate_def] at hd_rate
        nlinarith [inv_pos.mpr hn_pos]
      have hsum_eq : ∑ c : κ, (p.weights c : ℝ) * ∑ i : ι, modeRate (lam c i) (d c i) = 0 :=
        le_antisymm hsum_le (Finset.sum_nonneg fun c _ ↦ mul_nonneg (NNReal.coe_nonneg _)
          (Finset.sum_nonneg fun i _ ↦ modeRate_nonneg _ _))
      have hle_mode : ∀ c i, lam c i ≤ d c i := fun c i ↦ by
        have hc_zero : (p.weights c : ℝ) * ∑ j : ι, modeRate (lam c j) (d c j) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ mul_nonneg (NNReal.coe_nonneg _)
            (Finset.sum_nonneg fun j _ ↦ modeRate_nonneg _ _)).mp hsum_eq c (Finset.mem_univ c)
        have hsum_c : ∑ j : ι, modeRate (lam c j) (d c j) = 0 :=
          (mul_eq_zero.mp hc_zero).resolve_left (NNReal.coe_pos.mpr (hp c)).ne'
        have hmode0 : modeRate (lam c i) (d c i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ modeRate_nonneg _ _).mp
            hsum_c i (Finset.mem_univ i)
        have hlog_np : Real.logb 2 (lam c i / d c i) ≤ 0 := by
          rw [modeRate_def] at hmode0
          have hmax0 : max 0 (Real.logb 2 (lam c i / d c i)) = 0 := by linarith
          exact hmax0 ▸ le_max_right 0 _
        have hdiv_le : lam c i / d c i ≤ 1 := by
          by_contra hgt
          push Not at hgt
          linarith [Real.logb_pos one_lt_two hgt]
        exact (div_le_one (hd_pos c i)).mp hdiv_le
      rw [jointModeDistortion_def, jointModeDistortion_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hle_mode c i) (NNReal.coe_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · have hι : IsEmpty ι := not_nonempty_iff.mp hne_ι
      rw [jointModeDistortion_def, jointModeDistortion_def, Fintype.card_eq_zero, Nat.cast_zero,
        inv_zero, zero_mul, zero_mul]
  exact le_antisymm (csInf_le ⟨jointModeDistortion p lam, Set.forall_mem_image.2 hlb⟩
      ⟨lam, hlam_mem, rfl⟩)
    (le_csInf ⟨_, ⟨lam, hlam_mem, rfl⟩⟩ (Set.forall_mem_image.2 hlb))

private lemma wutcMinDistortion_zero [Fintype κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) {lam : κ → ι → ℝ} (hlam : ∀ c i, 0 < lam c i) :
    wutcMinDistortion p lam 0 = jointModeDistortion p lam := by
  rw [wutcMinDistortion_def]
  have hlam_mem := self_mem_wutcFeasibleDistortions hlam le_rfl
  have hlb : ∀ d ∈ wutcFeasibleDistortions lam 0,
      jointModeDistortion p lam ≤ jointModeDistortion p d := by
    rintro d hd
    obtain ⟨hd_pos, hd_rate⟩ := mem_wutcFeasibleDistortions_iff.mp hd
    by_cases hne_ι : Nonempty ι
    · have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
      have hle_mode : ∀ c i, lam c i ≤ d c i := fun c i ↦ by
        have hsum_le : ∑ j : ι, modeRate (lam c j) (d c j) ≤ 0 := by
          have := hd_rate c
          rw [componentModeRateSum_def] at this
          nlinarith [inv_pos.mpr hn_pos]
        have hsum_eq : ∑ j : ι, modeRate (lam c j) (d c j) = 0 :=
          le_antisymm hsum_le (Finset.sum_nonneg fun j _ ↦ modeRate_nonneg _ _)
        have hmode0 : modeRate (lam c i) (d c i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ modeRate_nonneg _ _).mp
            hsum_eq i (Finset.mem_univ i)
        have hlog_np : Real.logb 2 (lam c i / d c i) ≤ 0 := by
          rw [modeRate_def] at hmode0
          have hmax0 : max 0 (Real.logb 2 (lam c i / d c i)) = 0 := by linarith
          exact hmax0 ▸ le_max_right 0 _
        have hdiv_le : lam c i / d c i ≤ 1 := by
          by_contra hgt
          push Not at hgt
          linarith [Real.logb_pos one_lt_two hgt]
        exact (div_le_one (hd_pos c i)).mp hdiv_le
      rw [jointModeDistortion_def, jointModeDistortion_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ hle_mode c i) (NNReal.coe_nonneg _))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · have hι : IsEmpty ι := not_nonempty_iff.mp hne_ι
      rw [jointModeDistortion_def, jointModeDistortion_def, Fintype.card_eq_zero, Nat.cast_zero,
        inv_zero, zero_mul, zero_mul]
  exact le_antisymm (csInf_le ⟨jointModeDistortion p lam, Set.forall_mem_image.2 hlb⟩
      ⟨lam, hlam_mem, rfl⟩)
    (le_csInf ⟨_, ⟨lam, hlam_mem, rfl⟩⟩ (Set.forall_mem_image.2 hlb))

/-- **Disproof of Appendix F.2(C) (`main.tex:857-862`) spectral-uniqueness claim at positive
rate**: even when every component has positive prior weight $\pi_c > 0$, $R = 1 > 0$, and the two
components have genuinely distinct eigenvalue multisets $\{4, 1\} \ne \{2, 2\}$, PrismQuant and
WUTC achieve the exact same minimum distortion $D_{\mathrm{PQ}}(1) = D_{\mathrm{WUTC}}(1) = 1/2$
because both components have individual waterfilling rate $R_c(1/2) = 1$ at water level $\mu = 1/2$.
-/
theorem exists_distinct_spectra_prismQuantMinDistortion_eq_wutcMinDistortion_pos :
    ∃ (p : StdSimplex ℝ≥0 (Fin 2)) (lam : Fin 2 → Fin 2 → ℝ) (R : ℝ),
      0 < R ∧ (∀ c, 0 < p.weights c) ∧ (∀ c i, 0 < lam c i) ∧
      Multiset.ofList [lam 0 0, lam 0 1] ≠ Multiset.ofList [lam 1 0, lam 1 1] ∧
      prismQuantMinDistortion p lam R = 1 / 2 ∧
      wutcMinDistortion p lam R = 1 / 2 ∧
      prismQuantMinDistortion p lam R = wutcMinDistortion p lam R := by
  let lam : Fin 2 → Fin 2 → ℝ := ![ ![4, 1], ![2, 2] ]
  have hlam : ∀ c i, 0 < lam c i := fun c i ↦ by
    fin_cases c <;> fin_cases i <;> simp [lam]
  have hp : ∀ c, 0 < uniformTwoComponentPrior.weights c := fun c ↦ by
    rw [uniformTwoComponentPrior_weights]; norm_num
  have hspec : Multiset.ofList [lam 0 0, lam 0 1] ≠ Multiset.ofList [lam 1 0, lam 1 1] := by
    intro h
    have h4 : (4 : ℝ) ∈ Multiset.ofList [lam 0 0, lam 0 1] := by simp [lam]
    rw [h] at h4
    simp [lam] at h4
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos one_lt_two).ne']
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [Real.logb, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hlog8 : Real.logb 2 8 = 3 := by
    rw [Real.logb, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have hr0 : componentWaterfillingRate (lam 0) (1 / 2) = 1 := by
    rw [componentWaterfillingRate_def, Fin.sum_univ_two]
    have h00 : lam 0 0 = 4 := rfl
    have h01 : lam 0 1 = 1 := rfl
    simp only [Fintype.card_fin, Nat.cast_ofNat, h00, h01, modeRate_def]
    rw [show (4 : ℝ) / (1 / 2) = 8 by norm_num, show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      hlog8, hlog2]
    norm_num
  have hr1 : componentWaterfillingRate (lam 1) (1 / 2) = 1 := by
    rw [componentWaterfillingRate_def, Fin.sum_univ_two]
    have h10 : lam 1 0 = 2 := rfl
    have h11 : lam 1 1 = 2 := rfl
    simp only [Fintype.card_fin, Nat.cast_ofNat, h10, h11, modeRate_def]
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, hlog4]
    norm_num
  have hglobal_rate : globalWaterfillingRate uniformTwoComponentPrior lam (1 / 2) = 1 := by
    rw [globalWaterfillingRate_eq_sum_componentWaterfillingRate, Fin.sum_univ_two]
    simp only [uniformTwoComponentPrior_weights, hr0, hr1]
    push_cast; norm_num
  have hglobal_dist : globalWaterfillingDistortion uniformTwoComponentPrior lam (1 / 2) =
    1 / 2 := by
    rw [globalWaterfillingDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : lam 0 0 = 4 := rfl
    have h01 : lam 0 1 = 1 := rfl
    have h10 : lam 1 0 = 2 := rfl
    have h11 : lam 1 1 = 2 := rfl
    simp only [Fintype.card_fin, Nat.cast_ofNat, uniformTwoComponentPrior_weights,
      h00, h01, h10, h11, modeDistortion_def]
    push_cast; norm_num
  have hpq : prismQuantMinDistortion uniformTwoComponentPrior lam 1 = 1 / 2 := by
    conv_lhs => rw [← hglobal_rate]
    rw [prismQuantMinDistortion_eq_globalWaterfillingDistortion
      uniformTwoComponentPrior hlam (by norm_num), hglobal_dist]
  have heq : prismQuantMinDistortion uniformTwoComponentPrior lam 1 =
      wutcMinDistortion uniformTwoComponentPrior lam 1 :=
    (prismQuantMinDistortion_eq_wutcMinDistortion_iff_componentWaterfillingRate_eq
      uniformTwoComponentPrior hlam (by norm_num) zero_lt_one hglobal_rate.symm hp).mpr
      fun c ↦ by
        fin_cases c
        · exact hr0
        · exact hr1
  exact ⟨uniformTwoComponentPrior, lam, 1, zero_lt_one, hp, hlam, hspec,
    hpq, heq.symm.trans hpq, heq⟩

/-- **Disproof of Appendix F.2(C) (`main.tex:857-862`) strict dominance at $R = 0$**: even on the
strictly heterogeneous mixture `twoComponentSpectrum` with spectra $(16, 16) \ne (1, 1)$ and uniform
weights $(1/2, 1/2)$, at zero rate budget $R = 0$ both PrismQuant and WUTC achieve the exact same
distortion $D_{\mathrm{PQ}}(0) = D_{\mathrm{WUTC}}(0) = 17/2$. -/
theorem twoComponent_prismQuantMinDistortion_eq_wutcMinDistortion_zero :
    prismQuantMinDistortion uniformTwoComponentPrior twoComponentSpectrum 0 = 17 / 2 ∧
      wutcMinDistortion uniformTwoComponentPrior twoComponentSpectrum 0 = 17 / 2 := by
  have hlam : ∀ c i, 0 < twoComponentSpectrum c i := fun c _ ↦ by
    fin_cases c <;> simp
  have hp : ∀ c, 0 < uniformTwoComponentPrior.weights c := fun c ↦ by
    rw [uniformTwoComponentPrior_weights]; norm_num
  have hjoint : jointModeDistortion uniformTwoComponentPrior twoComponentSpectrum = 17 / 2 := by
    rw [jointModeDistortion_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : ∀ i, twoComponentSpectrum 0 i = 16 := fun _ ↦ rfl
    have h1 : ∀ i, twoComponentSpectrum 1 i = 1 := fun _ ↦ rfl
    simp only [Fintype.card_fin, Nat.cast_ofNat, uniformTwoComponentPrior_weights, h0, h1]
    push_cast; norm_num
  exact ⟨(prismQuantMinDistortion_zero uniformTwoComponentPrior hp hlam).trans hjoint,
    (wutcMinDistortion_zero uniformTwoComponentPrior hlam).trans hjoint⟩

/-- **Single-component degeneracy of WUTC vs. PrismQuant (`K = 1`)**: when the mixture has a
single component (`[Unique κ]`), the WUTC feasible set coincides identically with the PrismQuant
feasible set for every rate budget $R \in \mathbb{R}$. -/
theorem wutcFeasibleDistortions_eq_prismQuantFeasibleDistortions_of_unique
    [Fintype κ] [Unique κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) :
    wutcFeasibleDistortions lam R = prismQuantFeasibleDistortions p lam R := by
  have huniv : (Finset.univ : Finset κ) = {default} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ default, fun c _ ↦ Unique.eq_default c⟩
  have hp_one : (p.weights default : ℝ) = 1 := by
    have h := sum_weights_real p
    rw [huniv, Finset.sum_singleton] at h
    exact h
  ext d
  simp only [mem_wutcFeasibleDistortions_iff, mem_prismQuantFeasibleDistortions_iff,
    jointModeRate_eq_sum_componentModeRateSum, huniv, Finset.sum_singleton, hp_one, one_mul,
    Unique.forall_iff]

/-- Single-component (`K = 1`) equality of minimum distortion $D_{\mathrm{WUTC}}(R) =
D_{\mathrm{PQ}}(R)$ for every $R \in \mathbb{R}$. -/
theorem wutcMinDistortion_eq_prismQuantMinDistortion_of_unique
    [Fintype κ] [Unique κ] [Fintype ι]
    (p : StdSimplex ℝ≥0 κ) (lam : κ → ι → ℝ) (R : ℝ) :
    wutcMinDistortion p lam R = prismQuantMinDistortion p lam R := by
  rw [wutcMinDistortion_def, prismQuantMinDistortion_def,
    wutcFeasibleDistortions_eq_prismQuantFeasibleDistortions_of_unique]

/-- **Disproof of Appendix A eqs. (14)–(15) (`main.tex:584-593`) factor-of-2 omission**: because
$R_c(\mu_c) = \frac{1}{n}\sum_{i \in A_c(\mu_c)} \frac{1}{2}\log_2(\lambda_{c,i}/\mu_c)$ carries a
$\frac{1}{2}$ factor per real dimension, the true derivative ratio $(dR_c/d\mu_c)/(dD_c/d\mu_c)$ on
active components ($L_c(\mu_c) > 0$) is $-1/(2\mu_c \ln 2)$, which strictly differs from the paper's
printed $-1/(\mu_c \ln 2)$, and the KKT stationarity water level $1/(2\nu \ln 2)$ strictly differs
from the paper's printed $1/(\nu \ln 2)$. -/
theorem appA_deriv_ratio_missing_factor_two_disproof [Fintype ι] [Nonempty ι]
    {lam_c : ι → ℝ} {μ_c ν : ℝ} (hactive : 0 < activeEigenmodeCount lam_c μ_c)
    (hμ : 0 < μ_c) (hν : 0 < ν) :
    (-(activeEigenmodeCount lam_c μ_c : ℝ) / ((Fintype.card ι : ℝ) * (2 * μ_c * Real.log 2))) /
        ((activeEigenmodeCount lam_c μ_c : ℝ) / (Fintype.card ι : ℝ)) =
      -1 / (2 * μ_c * Real.log 2) ∧
    (-(activeEigenmodeCount lam_c μ_c : ℝ) / ((Fintype.card ι : ℝ) * (2 * μ_c * Real.log 2))) /
        ((activeEigenmodeCount lam_c μ_c : ℝ) / (Fintype.card ι : ℝ)) ≠
      -1 / (μ_c * Real.log 2) ∧
    (1 / (2 * ν * Real.log 2) ≠ 1 / (ν * Real.log 2)) := by
  have hratio := componentWaterfilling_deriv_ratio (ι := ι) hactive
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio]
    intro heq
    have h1 : (2 * μ_c * Real.log 2)⁻¹ = (μ_c * Real.log 2)⁻¹ := by
      have : -1 / (2 * μ_c * Real.log 2) = -(2 * μ_c * Real.log 2)⁻¹ := by ring
      have : -1 / (μ_c * Real.log 2) = -(μ_c * Real.log 2)⁻¹ := by ring
      linarith
    have h2 : 2 * μ_c * Real.log 2 = μ_c * Real.log 2 := inv_injective h1
    nlinarith
  · intro heq
    have h1 : (2 * ν * Real.log 2)⁻¹ = (ν * Real.log 2)⁻¹ := by simpa [one_div] using heq
    have h2 : 2 * ν * Real.log 2 = ν * Real.log 2 := inv_injective h1
    nlinarith

/-- **Disproof of Appendix A eqs. (14)–(15) (`main.tex:584-588`) active-distortion claim**:
having strictly positive distortion $D_c > 0$ does not imply nonzero active eigenmodes or nonzero
slope: for $\lambda_c = (1) \in \mathbb{R}^1$ and $\mu_c = 2 > 0$, we have
$D_c(2) = 1 > 0$, yet all eigenmodes are pruned ($A_c(2) = \emptyset$), so
`HasDerivAt (componentWaterfillingRate lam_c) 0 2`,
`HasDerivAt (componentWaterfillingDistortion lam_c) 0 2` (so the true derivative $0$ differs from
both $-1/(2\mu_c\ln 2)$ and $-1/(\mu_c\ln 2)$), and
`HasDerivAt (componentRDFunction lam_c) 0 2`. -/
theorem appA_pruned_positive_distortion_deriv_zero :
    let lam_c : Fin 1 → ℝ := ![1]
    let μ_c : ℝ := 2
    0 < μ_c ∧
      componentWaterfillingDistortion lam_c μ_c = 1 ∧
      0 < componentWaterfillingDistortion lam_c μ_c ∧
      HasDerivAt (componentWaterfillingRate lam_c) 0 μ_c ∧
      HasDerivAt (componentWaterfillingDistortion lam_c) 0 μ_c ∧
      (0 : ℝ) ≠ -1 / (2 * μ_c * Real.log 2) ∧
      (0 : ℝ) ≠ -1 / (μ_c * Real.log 2) ∧
      HasDerivAt (componentRDFunction lam_c) 0 2 := by
  intro lam_c μ_c
  have hlam : ∀ i, 0 < lam_c i := fun i ↦ by fin_cases i; simp [lam_c]
  have hμ : 0 < μ_c := by norm_num [μ_c]
  have hne : ∀ i, μ_c ≠ lam_c i := fun i ↦ by fin_cases i; norm_num [lam_c, μ_c]
  have hactive0 : activeEigenmodeCount lam_c μ_c = 0 := by
    rw [activeEigenmodeCount_def, activeEigenmodes_def]
    have hemp : (Finset.univ.filter fun i : Fin 1 ↦ μ_c < lam_c i) = ∅ := by
      ext i; fin_cases i; simp [lam_c, μ_c]
    rw [hemp, Finset.card_empty]
  have hdist_val : componentWaterfillingDistortion lam_c μ_c = 1 := by
    rw [componentWaterfillingDistortion_def]
    simp [lam_c, μ_c, modeDistortion_def]
  have hr_deriv : HasDerivAt (componentWaterfillingRate lam_c) 0 μ_c := by
    have h := hasDerivAt_componentWaterfillingRate hlam hμ hne
    rw [hactive0, Nat.cast_zero, neg_zero, zero_div] at h
    exact h
  have hd_deriv : HasDerivAt (componentWaterfillingDistortion lam_c) 0 μ_c := by
    have h := hasDerivAt_componentWaterfillingDistortion hμ hne
    rw [hactive0, Nat.cast_zero, zero_div] at h
    exact h
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hne1 : (0 : ℝ) ≠ -1 / (2 * μ_c * Real.log 2) :=
    ne_of_gt (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hne2 : (0 : ℝ) ≠ -1 / (μ_c * Real.log 2) :=
    ne_of_gt (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hrd_deriv : HasDerivAt (componentRDFunction lam_c) 0 2 := by
    refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with D hD
    have hsum1 : componentModeDistortionSum lam_c = 1 := by
      rw [componentModeDistortionSum_def]; simp [lam_c]
    exact componentRDFunction_eq_zero_of_ge hlam (hsum1.symm ▸ hD.le)
  exact ⟨hμ, hdist_val, hdist_val ▸ zero_lt_one, hr_deriv, hd_deriv,
    hne1, hne2, hrd_deriv⟩

/-- Naive proper-complex Bhattacharyya formula printed in Appendix E (`\label{app:map}`, eq. (25))
with the real-Gaussian coefficients $(1/8, 1/2)$ instead of the proper-complex coefficients
$(1/4, 1)$. -/
def naiveComplexBhattacharyyaFormula [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) : ℝ :=
  (1 / 8 : ℝ) * (star (μ₁ - μ₂) ⬝ᵥ ((2⁻¹ : ℂ) • (C₁ + C₂))⁻¹ *ᵥ (μ₁ - μ₂)).re +
    (1 / 2 : ℝ) * Real.log (((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re))

/-- Definitional unfolding of `naiveComplexBhattacharyyaFormula`. -/
@[simp, grind =]
theorem naiveComplexBhattacharyyaFormula_def [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : ι → ℂ) (C₁ C₂ : Matrix ι ι ℂ) :
    naiveComplexBhattacharyyaFormula μ₁ μ₂ C₁ C₂ =
      (1 / 8 : ℝ) * (star (μ₁ - μ₂) ⬝ᵥ ((2⁻¹ : ℂ) • (C₁ + C₂))⁻¹ *ᵥ (μ₁ - μ₂)).re +
        (1 / 2 : ℝ) *
          Real.log (((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re)) := by
  rfl

/-- **Disproof of Appendix E eq. (25) (`main.tex:707-720`) proper-complex Bhattacharyya
formula**: on $\mathbb{C}^1$ with $\mu_1 = 0$, $\mu_2 = 2$, and $C_1 = C_2 = I_1$, both $C_1$ and
$C_2$ are positive definite, yet the true Bhattacharyya overlap integral
$\int_{\mathbb{C}} \sqrt{f_1(z)f_2(z)}\,dz = e^{-1}$ differs strictly from
$\exp(-B_{1,2}^{\mathrm{naive}}) = e^{-1/2}$. -/
theorem exists_properComplex_bhattacharyyaOverlap_ne_naive :
    ∃ (μ₁ μ₂ : Fin 1 → ℂ) (C₁ C₂ : Matrix (Fin 1) (Fin 1) ℂ),
      C₁.PosDef ∧ C₂.PosDef ∧
        complexGaussianBhattacharyyaOverlap μ₁ μ₂ C₁ C₂ ≠
          Real.exp (-naiveComplexBhattacharyyaFormula μ₁ μ₂ C₁ C₂) := by
  let μ₁ : Fin 1 → ℂ := 0
  let μ₂ : Fin 1 → ℂ := fun _ ↦ 2
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let C₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hC₁ : C₁.PosDef := Matrix.PosDef.one
  have hC₂ : C₂.PosDef := Matrix.PosDef.one
  have hcmix : (2⁻¹ : ℂ) • (C₁ + C₂) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [C₁, C₂]; norm_num
  have hquad : (star (μ₁ - μ₂) ⬝ᵥ ((2⁻¹ : ℂ) • (C₁ + C₂))⁻¹ *ᵥ (μ₁ - μ₂)).re = 4 := by
    rw [hcmix, inv_one, Matrix.one_mulVec]
    simp only [μ₁, μ₂, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.star_apply]
    norm_num
  have hdet : (((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re)) = 1 := by
    rw [hcmix]
    simp [C₁, C₂]
  have htrue : complexGaussianBhattacharyyaDist μ₁ μ₂ C₁ C₂ = 1 := by
    rw [complexGaussianBhattacharyyaDist_def, hquad, hdet, Real.log_one]
    norm_num
  have hnaive : naiveComplexBhattacharyyaFormula μ₁ μ₂ C₁ C₂ = 1 / 2 := by
    rw [naiveComplexBhattacharyyaFormula_def, hquad, hdet, Real.log_one]
    norm_num
  refine ⟨μ₁, μ₂, C₁, C₂, hC₁, hC₂, ?_⟩
  rw [complexGaussianBhattacharyyaOverlap_eq_exp_neg μ₁ μ₂ hC₁ hC₂, htrue, hnaive]
  intro heq
  have hinj : (-1 : ℝ) = -(1 / 2 : ℝ) := Real.exp_strictMono.injective heq
  norm_num at hinj

/-- **Disproof of Appendix E eq. (25) (`main.tex:719-720`) zero-mean CSI Bhattacharyya formula**:
even when $\mu_1 = \mu_2 = 0$, on $\mathbb{C}^1$ with $C_1 = I_1$ and $C_2 = 4 I_1$, the true
Bhattacharyya overlap integral $(5/4)^{-1} = 4/5$ differs strictly from
$\exp(-B_{1,2}^{\mathrm{naive}}) = (5/4)^{-1/2}$. -/
theorem exists_zeroMean_properComplex_bhattacharyyaOverlap_ne_naive :
    ∃ (C₁ C₂ : Matrix (Fin 1) (Fin 1) ℂ),
      C₁.PosDef ∧ C₂.PosDef ∧
        complexGaussianBhattacharyyaOverlap (0 : Fin 1 → ℂ) (0 : Fin 1 → ℂ) C₁ C₂ ≠
          Real.exp (-naiveComplexBhattacharyyaFormula (0 : Fin 1 → ℂ) (0 : Fin 1 → ℂ) C₁ C₂) := by
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let C₂ : Matrix (Fin 1) (Fin 1) ℂ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hC₁ : C₁.PosDef := Matrix.PosDef.one
  have hC₂ : C₂.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hcmix : (2⁻¹ : ℂ) • (C₁ + C₂) = (5 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [C₁, C₂, Complex.real_smul]; norm_num
  have hdet_mix : ((2⁻¹ : ℂ) • (C₁ + C₂)).det.re = 5 / 2 := by
    rw [hcmix, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one]
    norm_num
  have hdet₁ : C₁.det.re = 1 := by simp [C₁]
  have hdet₂ : C₂.det.re = 4 := by
    simp [C₂, Complex.real_smul]
  have hdet_ratio :
      ((2⁻¹ : ℂ) • (C₁ + C₂)).det.re / Real.sqrt (C₁.det.re * C₂.det.re) = 5 / 4 := by
    rw [hdet_mix, hdet₁, hdet₂, one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have htrue : complexGaussianBhattacharyyaDist (0 : Fin 1 → ℂ) (0 : Fin 1 → ℂ) C₁ C₂ =
      Real.log (5 / 4) := by
    rw [complexGaussianBhattacharyyaDist_zero_mean, hdet_ratio]
  have hnaive : naiveComplexBhattacharyyaFormula (0 : Fin 1 → ℂ) (0 : Fin 1 → ℂ) C₁ C₂ =
      (1 / 2 : ℝ) * Real.log (5 / 4) := by
    rw [naiveComplexBhattacharyyaFormula_def, sub_self, star_zero, zero_dotProduct, Complex.zero_re,
      mul_zero, zero_add, hdet_ratio]
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  rw [complexGaussianBhattacharyyaOverlap_eq_exp_neg _ _ hC₁ hC₂, htrue, hnaive]
  intro heq
  have hinj : -Real.log (5 / 4) = -((1 / 2 : ℝ) * Real.log (5 / 4)) :=
    Real.exp_strictMono.injective heq
  have hlog_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  linarith

end AppendixDisproofs

end Papers.arxiv_2605_15507

end
