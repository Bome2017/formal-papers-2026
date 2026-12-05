module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_05621.PopulationAndBias

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.UStatistic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.CondExp

/-!
# Asymptotic Properties of the NSII Ratio Estimator under Gamma Mixture Models

Asymptotic consistency, asymptotic normality via Hoeffding's $U$-statistic Hájek projection and
the multivariate delta method, conditional-expectation variance/covariance identifications, and
asymptotic unbiasedness of the NSII estimator $\widehat{I(g)}$ (`arXiv:2610.05621`, Sections
2.4--2.5).

## Main declarations

- `nsiiEstimator_tendsto_ae`: strong consistency $\widehat{I(g)} \xrightarrow{\mathrm{a.s.}} I(g)$
  as $n \to \infty$ (`thm:strong-consistency`), proved via fourth-moment $U$-statistic tail
  bounds, Borel--Cantelli, and the strong law of large numbers.
- `condMeanProj`, `condExp_nsiiGenerator_ae_eq`, `variance_condExp_nsiiGenerator_eq`,
  `covariance_condExp_nsiiGenerator_eq`: first-order conditional expectation projection
  $\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1]$ and identification of $\sigma_g^2$ and $\tau_g$.
- `nsiiAsymptoticVar_nonneg`, `nsiiEstimator_tendstoInDistribution_gaussianReal`,
  `nsiiEstimator_tendstoInDistribution_gaussianReal_condExp`: asymptotic normality
  $\sqrt{n}(\widehat{I(g)} - I(g)) \xrightarrow{\mathscr{D}} \mathcal{N}(0, \sigma_I^2)$
  (`thm:asymptotic-normality`).
- `nsiiEstimatorBias_tendsto_zero`: asymptotic unbiasedness
  $\lim_{n \to \infty} \mathrm{Bias}(\widehat{I(g)}, I(g)) = 0$ (`cor:asymptotic-unbiasedness`).

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`).

- Theorem `\label{thm:strong-consistency}` (lines 1481--1524): `nsiiEstimator_tendsto_ae`.
- Theorem `\label{thm:asymptotic-normality}` (lines 1529--1665): `condMeanProj`,
  `condExp_nsiiGenerator_ae_eq`, `variance_condExp_nsiiGenerator_eq`,
  `covariance_condExp_nsiiGenerator_eq`, `nsiiAsymptoticVar_nonneg`,
  `nsiiEstimator_tendstoInDistribution_gaussianReal`,
  `nsiiEstimator_tendstoInDistribution_gaussianReal_condExp`.
- Corollary `\label{cor:asymptotic-unbiasedness}` (lines 1673--1755):
  `nsiiEstimatorBias_tendsto_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Moment Regularity and Almost Sure Positivity Helpers -/

private lemma memLp_posSymKernel_pi {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (posSymKernel g) p (Measure.pi fun _ : Fin m ↦ gammaMixtureMeasure π α lam) := by
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  have hmem_id : MemLp id p μX := memLp_id_gammaMixtureMeasure hθ hp
  have hsum : MemLp (fun x : Fin m → ℝ ↦ nsiiConst g * ∑ i : Fin m, |x i|) p
      (Measure.pi fun _ : Fin m ↦ μX) := by
    refine MemLp.const_mul ?_ (nsiiConst g)
    exact memLp_finsetSum Finset.univ fun i _ ↦
      (hmem_id.norm).comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ μX) i)
  refine hsum.mono hg.measurable_posSymKernel.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hnonneg : 0 ≤ nsiiConst g * ∑ i : Fin m, |x i| :=
    mul_nonneg hg.nsiiConst_pos.le (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))
  rw [Real.norm_of_nonneg (hg.posSymKernel_nonneg x), Real.norm_of_nonneg hnonneg]
  exact hg.posSymKernel_le x

private lemma posSymKernel_ae_eq_g_pi {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ}
    (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (lam : ℝ) (hθ : IsGammaMixtureParams π α lam) :
    posSymKernel g =ᵐ[Measure.pi fun _ : Fin m ↦ gammaMixtureMeasure π α lam] g := by
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin m ↦ μX), x ∈ posOrthant m := by
    simp_rw [mem_posOrthant_iff, ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin m ↦ μX) i).quasiMeasurePreserving.ae
      (ae_pos_gammaMixtureMeasure π α lam)
  filter_upwards [hae] with x hx
  exact posSymKernel_of_mem g hx

private lemma ae_forall_pos_sample {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 0 < X i ω := by
  rw [ae_all_iff]
  intro i
  have hpos := ae_pos_gammaMixtureMeasure π α lam
  rw [← (hX.hasLaw_X i).map_eq] at hpos
  exact (ae_map_iff (hX.measurable_X i).aemeasurable measurableSet_Ioi).mp hpos

private lemma uStat_eq_uStat_posSymKernel_of_pos {m n : ℕ} {g : (Fin m → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 < x i) :
    uStat g x = uStat (posSymKernel g) x := by
  rw [uStat_eq_sum_orderEmbedding, uStat_eq_sum_orderEmbedding]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact (posSymKernel_of_mem g (mem_posOrthant_iff.mpr fun k ↦ hx (e k))).symm

/-! ### 2. Strong Consistency (`thm:strong-consistency`) -/

/-- **Theorem (`thm:strong-consistency`)**: Under the finite Gamma mixture model and NSII
generator conditions, the estimator $\widehat{I(g)}$ converges almost surely to $I(g)$ as
$n \to \infty$. -/
theorem nsiiEstimator_tendsto_ae {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ nsiiEstimator g (fun i : Fin n ↦ X i.1 ω)) atTop
      (𝓝 (nsii g (gammaMixtureMeasure π α lam))) := by
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  let g₀ : (Fin m → ℝ) → ℝ := posSymKernel g
  let θ_g : ℝ := ∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ μX)
  have hmem4_pi : MemLp g₀ 4 (Measure.pi fun _ : Fin m ↦ μX) :=
    memLp_posSymKernel_pi hg hθ (ENNReal.natCast_ne_top 4)
  have hmean_g₀_pi : ∫ x : Fin m → ℝ, g₀ x ∂(Measure.pi fun _ : Fin m ↦ μX) = θ_g :=
    integral_congr_ae (posSymKernel_ae_eq_g_pi π α lam hθ)
  let M₄ : ℝ := ∫ x : Fin m → ℝ, (g₀ x - θ_g) ^ 4 ∂(Measure.pi fun _ : Fin m ↦ μX)
  have h_ustat_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ uStat g₀ (fun i : Fin n ↦ X i.1 ω))
      atTop (𝓝 θ_g) := by
    have h_eps : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        |uStat g₀ (fun i : Fin n ↦ X i.1 ω) - θ_g| < 1 / ((k : ℝ) + 1) := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let s : ℕ → Set Ω := fun n ↦
        if m ≤ n then {ω | ε ≤ |uStat g₀ (fun i : Fin n ↦ X i.1 ω) - θ_g|} else ∅
      have hs_bound : ∀ n : ℕ,
          P (s n) ≤ ENNReal.ofReal ((7 * (m : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4)) := by
        intro n
        by_cases hmn : m ≤ n
        · simp only [s, ite_eq_left hmn]
          have hlaw_e (e : Fin m ↪o Fin n) :
              HasLaw (fun ω (j : Fin m) ↦ X (e j).1 ω) (Measure.pi fun _ : Fin m ↦ μX) P :=
            (hX.restrict ⟨fun j ↦ (e j).1, fun _ _ hab ↦ e.injective (Fin.ext hab)⟩).hasLaw_pi hθ
          have hmem_e (e : Fin m ↪o Fin n) :
              MemLp (fun ω ↦ g₀ (fun j : Fin m ↦ X (e j).1 ω)) 4 P := by
            have h1 : MemLp g₀ 4 (P.map (fun ω (j : Fin m) ↦ X (e j).1 ω)) := by
              rwa [(hlaw_e e).map_eq]
            exact (memLp_map_measure_iff hg.measurable_posSymKernel.aestronglyMeasurable
              (hlaw_e e).aemeasurable).mp h1
          have hmean_e (e : Fin m ↪o Fin n) :
              ∫ ω, g₀ (fun j : Fin m ↦ X (e j).1 ω) ∂P = θ_g := by
            rw [← hmean_g₀_pi, ← (hlaw_e e).map_eq]
            exact (integral_map (hlaw_e e).aemeasurable
              hg.measurable_posSymKernel.aestronglyMeasurable).symm
          have hM4_e (e : Fin m ↪o Fin n) :
              ∫ ω, (g₀ (fun j : Fin m ↦ X (e j).1 ω) - θ_g) ^ 4 ∂P ≤ M₄ := by
            dsimp only [M₄]
            rw [← (hlaw_e e).map_eq]
            exact (integral_map (hlaw_e e).aemeasurable
              ((hg.measurable_posSymKernel.sub measurable_const).pow_const
                4).aestronglyMeasurable).symm.le
          have hX_n := hX.restrict (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ)
          have htail := ProbabilityTheory.measureReal_abs_empiricalUStat_sub_ge_le_seven
            hg.m_pos hmn hX_n.measurable_X hX_n.indep_X hg.measurable_posSymKernel
            hmem_e hmean_e hε hM4_e
          rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
          simp only [uStat_def]
          exact ENNReal.ofReal_le_ofReal htail
        · simp [s, ite_eq_right hmn]
      have hsum : (∑' n : ℕ, P (s n)) ≠ ∞ := by
        let C : ℝ := (7 * (m : ℝ) ^ 6 * M₄) / ε ^ 4
        have hM4_nonneg : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
        have hC_nonneg : 0 ≤ C := by positivity
        have hsum_real : Summable (fun n : ℕ ↦ C / (n : ℝ) ^ 2) := by
          simpa only [div_eq_mul_inv] using
            (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
        have hsum_enn : (∑' n : ℕ, ENNReal.ofReal (C / (n : ℝ) ^ 2)) ≠ ∞ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg hC_nonneg (sq_nonneg _))
            hsum_real]
          exact ENNReal.ofReal_ne_top
        refine ne_top_of_le_ne_top hsum_enn (tsum_le_tsum fun n ↦ ?_)
        simpa [C, div_div, mul_comm (ε ^ 4)] using hs_bound n
      filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with ω hω
      filter_upwards [hω, eventually_ge_atTop m] with n hn_not hmn
      simpa only [s, ite_eq_left hmn, Set.mem_ofPred_eq, not_le] using hn_not
    filter_upwards [ae_all_iff.mpr h_eps] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact (hN n hn).trans hk⟩
  have h_slln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sampleMean (fun i : Fin n ↦ X i.1 ω))
      atTop (𝓝 (∫ t, t ∂μX)) := by
    have hint0 : Integrable (X 0) P := by
      have h1 : Integrable id (P.map (X 0)) := by
        rw [(hX.hasLaw_X 0).map_eq]; exact integrable_id_gammaMixtureMeasure hθ
      exact (integrable_map_measure aestronglyMeasurable_id
        (hX.measurable_X 0).aemeasurable).mp h1
    have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦
      ⟨(hX.measurable_X i).aemeasurable, (hX.measurable_X 0).aemeasurable,
        (hX.hasLaw_X i).map_eq.trans (hX.hasLaw_X 0).map_eq.symm⟩
    have hlaw := ProbabilityTheory.strong_law_ae_real X hint0
      (fun _ _ hij ↦ hX.indep_X.indepFun hij) hident
    have hmean0 : ∫ ω, X 0 ω ∂P = ∫ t, t ∂μX := by
      change ∫ ω, X 0 ω ∂P = ∫ t, t ∂gammaMixtureMeasure π α lam
      rw [← (hX.hasLaw_X 0).map_eq]
      exact (integral_map (hX.measurable_X 0).aemeasurable aestronglyMeasurable_id).symm
    rw [hmean0] at hlaw
    filter_upwards [hlaw] with ω hω
    exact hω.congr fun n ↦ by rw [sampleMean_def, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
  filter_upwards [h_ustat_ae, h_slln, ae_forall_pos_sample hX] with ω hω_u hω_m hω_pos
  have hden_pos : 0 < (m : ℝ) * nsiiConst g * ∫ t, t ∂μX :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hg.m_pos) hg.nsiiConst_pos)
      (integral_id_gammaMixtureMeasure_pos hθ)
  rw [nsii_def]
  refine ((hω_u.congr fun n ↦ (uStat_eq_uStat_posSymKernel_of_pos fun i ↦ hω_pos i.1).symm).div
    (hω_m.const_mul ((m : ℝ) * nsiiConst g)) hden_pos.ne').congr fun n ↦ ?_
  simp only [nsiiEstimator_def, Pi.div_apply]

/-! ### 3. Conditional Expectation and Asymptotic Normality (`thm:asymptotic-normality`) -/

/-- First-order conditional projection $\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1 = x]$ evaluated on
the canonical nonnegative symmetric extension `posSymKernel g` (and $0$ when $m = 0$). -/
noncomputable def condMeanProj {m : ℕ} (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (x : ℝ) : ℝ :=
  if hm : 0 < m then
    ∫ y : Fin m → ℝ, posSymKernel g (Function.update y ⟨0, hm⟩ x)
      ∂(Measure.pi fun _ : Fin m ↦ μX)
  else
    0

/-- Defining formula for `condMeanProj`. -/
theorem condMeanProj_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (x : ℝ) :
    condMeanProj g μX x =
      if hm : 0 < m then
        ∫ y : Fin m → ℝ, posSymKernel g (Function.update y ⟨0, hm⟩ x)
          ∂(Measure.pi fun _ : Fin m ↦ μX)
      else 0 := by rfl

@[simp]
theorem condMeanProj_apply {m : ℕ} (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (x : ℝ) :
    condMeanProj g μX x =
      if hm : 0 < m then
        ∫ y : Fin m → ℝ, posSymKernel g (Function.update y ⟨0, hm⟩ x)
          ∂(Measure.pi fun _ : Fin m ↦ μX)
      else 0 := by rfl

theorem condMeanProj_eq_uStatProj1_add {r : ℕ} (g : (Fin (r + 1) → ℝ) → ℝ) (μX : Measure ℝ)
    (x : ℝ) :
    condMeanProj g μX x =
      uStatProj1 μX (posSymKernel g) x + uStatMean μX (posSymKernel g) := by
  rw [condMeanProj_def, dite_eq_left (Nat.succ_pos r), uStatProj1_def]
  change (∫ y : Fin (r + 1) → ℝ, posSymKernel g (Function.update y 0 x)
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ μX)) = _
  ring

/-- Conditional expectation identification: for any i.i.d. sample $(X_i)_{i \in \mathbb{N}}$ from
`gammaMixtureMeasure π α lam`,
$\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1] = \mathrm{condMeanProj}(g)(X_1)$ almost surely. -/
theorem condExp_nsiiGenerator_ae_eq {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P]
      fun ω ↦ condMeanProj g (gammaMixtureMeasure π α lam) (X 0 ω) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg.m_pos
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  have hm₀ : MeasurableSpace.comap (X 0) inferInstance ≤ mΩ := (hX.measurable_X 0).comap_le
  have hX₀ : Measurable[MeasurableSpace.comap (X 0) inferInstance] (X 0) :=
    comap_measurable (X 0)
  let Y : Ω → (Fin r → ℝ) := fun ω i ↦ X (i.1 + 1) ω
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun i ↦ hX.measurable_X (i.1 + 1)
  have hindep : Indep (MeasurableSpace.pi.comap Y)
      (MeasurableSpace.comap (X 0) inferInstance) P := by
    let S : Finset ℕ := (Finset.range r).image Nat.succ
    let T : Finset ℕ := {0}
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_singleton_right]
      simp [S]
    have h_fin := hX.indep_X.indepFun_finset S T hdisj hX.measurable_X
    let φ : (S → ℝ) → (Fin r → ℝ) := fun u i ↦
      u ⟨i.1 + 1, Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.isLt)⟩
    let ψ : (T → ℝ) → ℝ := fun u ↦ u ⟨0, Finset.mem_singleton_self 0⟩
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_apply _
    exact h_fin.comp hφ hψ
  let f : ℝ × (Fin r → ℝ) → ℝ := fun p ↦ posSymKernel g (Fin.cons p.1 p.2)
  have hf_meas : Measurable f :=
    hg.measurable_posSymKernel.comp (measurable_pi_iff.mpr fun i ↦
      Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
  have h_eq_prod : (fun ω ↦ f (X 0 ω, Y ω)) =
      fun ω ↦ posSymKernel g (fun i : Fin (r + 1) ↦ X i.1 ω) := by
    funext ω
    dsimp only [f]
    congr 1
    funext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  have h_ae_g : (fun ω ↦ g (fun i : Fin (r + 1) ↦ X i.1 ω)) =ᵐ[P]
      fun ω ↦ f (X 0 ω, Y ω) := by
    rw [h_eq_prod]
    filter_upwards [ae_forall_pos_sample hX] with ω hω
    exact (posSymKernel_of_mem g (mem_posOrthant_iff.mpr fun i ↦ hω i.1)).symm
  have h_law_Y : P.map Y = Measure.pi fun _ : Fin r ↦ μX := by
    let e : Fin r ↪ ℕ := ⟨fun i ↦ i.1 + 1, fun a b hab ↦ Fin.ext (Nat.succ.inj hab)⟩
    exact ((hX.restrict e).hasLaw_pi hθ).map_eq
  have hint_g : Integrable (fun ω ↦ f (X 0 ω, Y ω)) P := by
    rw [h_eq_prod]
    have hlaw : HasLaw (fun ω (i : Fin (r + 1)) ↦ X i.1 ω) (Measure.pi fun _ ↦ μX) P :=
      (hX.restrict ⟨Fin.val, Fin.val_injective⟩).hasLaw_pi hθ
    have hint_pi : Integrable (posSymKernel g) (P.map (fun ω i ↦ X i.1 ω)) := by
      rw [hlaw.map_eq]
      exact (memLp_posSymKernel_pi hg hθ (ENNReal.natCast_ne_top 4)).integrable (by norm_num)
    exact (integrable_map_measure hg.measurable_posSymKernel.aestronglyMeasurable
      hlaw.aemeasurable).mp hint_pi
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm₀ hX₀ hY_meas hindep hf_meas.stronglyMeasurable hint_g
  refine (condExp_congr_ae h_ae_g).trans (hce.trans ?_)
  filter_upwards with ω
  rw [h_law_Y, condMeanProj_eq_uStatProj1_add, uStatProj1_eq_integral_finCons]
  ring

private lemma memLp_condMeanProj {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    MemLp (condMeanProj g (gammaMixtureMeasure π α lam)) 2 (gammaMixtureMeasure π α lam) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg.m_pos
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  have h2 := memLp_posSymKernel_pi hg hθ (ENNReal.natCast_ne_top 2)
  have heq : condMeanProj g μX =
      fun x ↦ uStatProj1 μX (posSymKernel g) x + uStatMean μX (posSymKernel g) :=
    funext (condMeanProj_eq_uStatProj1_add g μX)
  rw [heq]
  exact (memLp_two_uStatProj1 μX h2).add (memLp_const _)

/-- Variance of $\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1]$ equals `Var[condMeanProj g μX; μX]`. -/
theorem variance_condExp_nsiiGenerator_eq {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    Var[P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) | MeasurableSpace.comap (X 0) inferInstance]; P] =
      Var[condMeanProj g (gammaMixtureMeasure π α lam); gammaMixtureMeasure π α lam] := by
  have hmem := memLp_condMeanProj hg hθ
  have hmp := (hX.hasLaw_X 0).measurePreserving (hX.measurable_X 0)
  rw [variance_congr (condExp_nsiiGenerator_ae_eq hg hθ hX),
    hmp.variance_fun_comp hmem.aemeasurable]

/-- Covariance of $\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1]$ with $X_1$ equals
`cov[condMeanProj g μX, id; μX]`. -/
theorem covariance_condExp_nsiiGenerator_eq {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    cov[P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) | MeasurableSpace.comap (X 0) inferInstance],
        X 0; P] =
      cov[condMeanProj g (gammaMixtureMeasure π α lam), id; gammaMixtureMeasure π α lam] := by
  have hmem := memLp_condMeanProj hg hθ
  rw [TauCeti.covariance_congr_ae (condExp_nsiiGenerator_ae_eq hg hθ hX) EventuallyEq.rfl]
  exact (hX.hasLaw_X 0).covariance_fun_comp hmem.aemeasurable aemeasurable_id

/-- Sample coordinate variance equals the population mixture variance `Var[id; μX]`. -/
theorem variance_sample_zero_eq {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (_hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    Var[X 0; P] = Var[id; gammaMixtureMeasure π α lam] :=
  ((hX.hasLaw_X 0).measurePreserving (hX.measurable_X 0)).variance_fun_comp aemeasurable_id

private lemma integral_sub_mean_gammaMixture {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    ∫ a : ℝ, (a - ∫ t, t ∂gammaMixtureMeasure π α lam) ∂gammaMixtureMeasure π α lam = 0 := by
  have _ : IsProbabilityMeasure (gammaMixtureMeasure π α lam) :=
    isProbabilityMeasure_gammaMixtureMeasure hθ
  change ∫ a : ℝ, (id a - ∫ t, t ∂gammaMixtureMeasure π α lam) ∂gammaMixtureMeasure π α lam = 0
  rw [integral_sub (integrable_id_gammaMixtureMeasure hθ) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  simp only [id_eq, sub_self]

private lemma dotProduct_uStatScoreCovMatrix_eq {r ℓ : ℕ} {g : (Fin (r + 1) → ℝ) → ℝ}
    (hg : IsNSIIGenerator (r + 1) g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    let μX := gammaMixtureMeasure π α lam
    let μ := ∫ t, t ∂μX
    let σX_sq := Var[id; μX]
    let θ_g := ∫ x : Fin (r + 1) → ℝ, g x ∂(Measure.pi fun _ : Fin (r + 1) ↦ μX)
    let σ_g_sq := Var[condMeanProj g μX; μX]
    let τ_g := cov[condMeanProj g μX, id; μX]
    let s : ℝ → ℝ := fun x ↦ x - μ
    let grad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![1 / (((r + 1 : ℕ) : ℝ) * nsiiConst g * μ),
        -θ_g / (((r + 1 : ℕ) : ℝ) * nsiiConst g * μ ^ 2)]
    grad.ofLp ⬝ᵥ (uStatScoreCovMatrix μX (posSymKernel g) s).mulVec grad.ofLp =
      σ_g_sq / (nsiiConst g ^ 2 * μ ^ 2) +
        θ_g ^ 2 * σX_sq / (((r + 1 : ℕ) : ℝ) ^ 2 * nsiiConst g ^ 2 * μ ^ 4) -
        2 * θ_g * τ_g / (((r + 1 : ℕ) : ℝ) * nsiiConst g ^ 2 * μ ^ 3) := by
  intro μX μ σX_sq θ_g σ_g_sq τ_g s grad
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  have h2_ker : MemLp (posSymKernel g) 2 (Measure.pi fun _ : Fin (r + 1) ↦ μX) :=
    memLp_posSymKernel_pi hg hθ (ENNReal.natCast_ne_top 2)
  have h2_id : MemLp id 2 μX := memLp_id_gammaMixtureMeasure hθ (ENNReal.natCast_ne_top 2)
  have h2_s : MemLp s 2 μX := h2_id.sub (memLp_const μ)
  have h2_proj : MemLp (uStatProj1 μX (posSymKernel g)) 2 μX := memLp_two_uStatProj1 μX h2_ker
  have hmean_proj : ∫ a, uStatProj1 μX (posSymKernel g) a ∂μX = 0 :=
    integral_uStatProj1 μX (h2_ker.integrable one_le_two)
  have hmean_s : ∫ a, s a ∂μX = 0 := integral_sub_mean_gammaMixture hθ
  have h00 : ∫ a, (uStatProj1 μX (posSymKernel g) a) ^ 2 ∂μX = σ_g_sq := by
    have hv_eq : σ_g_sq = Var[uStatProj1 μX (posSymKernel g); μX] := by
      simp only [σ_g_sq]
      rw [show condMeanProj g μX =
          fun x ↦ uStatProj1 μX (posSymKernel g) x + uStatMean μX (posSymKernel g) from
          funext (condMeanProj_eq_uStatProj1_add g μX)]
      exact variance_add_const h2_proj.aestronglyMeasurable _
    rw [hv_eq, variance_uStatProj1_eq_integral_sq μX h2_ker]
  have h01 : ∫ a, uStatProj1 μX (posSymKernel g) a * s a ∂μX = τ_g := by
    have hc1 : τ_g = cov[uStatProj1 μX (posSymKernel g), id; μX] := by
      simp only [τ_g]
      rw [show condMeanProj g μX =
          fun x ↦ uStatProj1 μX (posSymKernel g) x + uStatMean μX (posSymKernel g) from
          funext (condMeanProj_eq_uStatProj1_add g μX)]
      exact covariance_add_const_left (h2_proj.integrable one_le_two) _
    have hc2 : cov[uStatProj1 μX (posSymKernel g), id; μX] =
        cov[uStatProj1 μX (posSymKernel g), s; μX] :=
      (covariance_sub_const_right (h2_id.integrable one_le_two) μ).symm
    have hcov_eq : cov[uStatProj1 μX (posSymKernel g), s; μX] =
        ∫ a, uStatProj1 μX (posSymKernel g) a * s a ∂μX := by
      rw [covariance_eq_sub h2_proj h2_s, hmean_proj, hmean_s, zero_mul, sub_zero]
      rfl
    rw [hc1, hc2, hcov_eq]
  have h11 : ∫ a, (s a) ^ 2 ∂μX = σX_sq := by
    simpa only [σX_sq, s, μ, id_eq] using (variance_eq_integral h2_id.aemeasurable).symm
  have hm_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
  have hC_pos : 0 < nsiiConst g := hg.nsiiConst_pos
  have hμ_pos : 0 < μ := integral_id_gammaMixtureMeasure_pos hθ
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, uStatScoreCovMatrix_zero_zero,
    uStatScoreCovMatrix_zero_one, uStatScoreCovMatrix_one_zero, uStatScoreCovMatrix_one_one,
    grad, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h11]
  push_cast
  field_simp [hm_pos.ne', hC_pos.ne', hμ_pos.ne']
  ring

/-- Nonnegativity of the asymptotic variance $\sigma_I^2$ in `thm:asymptotic-normality`, proved
via positive semidefiniteness of `uStatScoreCovMatrix`. -/
theorem nsiiAsymptoticVar_nonneg {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    let μX := gammaMixtureMeasure π α lam
    let μ := ∫ t, t ∂μX
    let σX_sq := Var[id; μX]
    let θ_g := ∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ μX)
    let σ_g_sq := Var[condMeanProj g μX; μX]
    let τ_g := cov[condMeanProj g μX, id; μX]
    0 ≤ σ_g_sq / (nsiiConst g ^ 2 * μ ^ 2) +
        θ_g ^ 2 * σX_sq / ((m : ℝ) ^ 2 * nsiiConst g ^ 2 * μ ^ 4) -
        2 * θ_g * τ_g / ((m : ℝ) * nsiiConst g ^ 2 * μ ^ 3) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg.m_pos
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  let μ := ∫ t, t ∂μX
  let θ_g := ∫ x : Fin (r + 1) → ℝ, g x ∂(Measure.pi fun _ : Fin (r + 1) ↦ μX)
  let s : ℝ → ℝ := fun x ↦ x - μ
  have h2_ker : MemLp (posSymKernel g) 2 (Measure.pi fun _ : Fin (r + 1) ↦ μX) :=
    memLp_posSymKernel_pi hg hθ (ENNReal.natCast_ne_top 2)
  have h2_id : MemLp id 2 μX := memLp_id_gammaMixtureMeasure hθ (ENNReal.natCast_ne_top 2)
  have h2_s : MemLp s 2 μX := h2_id.sub (memLp_const μ)
  have hS := posSemidef_uStatScoreCovMatrix μX h2_ker h2_s (integral_sub_mean_gammaMixture hθ)
  let grad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
    ![1 / (((r + 1 : ℕ) : ℝ) * nsiiConst g * μ),
      -θ_g / (((r + 1 : ℕ) : ℝ) * nsiiConst g * μ ^ 2)]
  dsimp only
  rw [← dotProduct_uStatScoreCovMatrix_eq hg hθ]
  exact hS.dotProduct_mulVec_nonneg grad.ofLp

/-- **Theorem (`thm:asymptotic-normality`)**: Under the assumptions of `thm:Expectation`,
$\sqrt{n}\{\widehat{I(g)} - I(g)\} \xrightarrow{\mathscr{D}} \mathcal{N}(0, \sigma_I^2)$ where
$\sigma_I^2 = \frac{\sigma_g^2}{C_g^2 \mu^2} + \frac{\theta_g^2 \sigma_X^2}{m^2 C_g^2 \mu^4}
- \frac{2 \theta_g \tau_g}{m C_g^2 \mu^3}$. -/
theorem nsiiEstimator_tendstoInDistribution_gaussianReal {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    let μX := gammaMixtureMeasure π α lam
    let μ := ∫ t, t ∂μX
    let σX_sq := Var[id; μX]
    let θ_g := ∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ μX)
    let σ_g_sq := Var[condMeanProj g μX; μX]
    let τ_g := cov[condMeanProj g μX, id; μX]
    let σ_I_sq :=
      σ_g_sq / (nsiiConst g ^ 2 * μ ^ 2) +
        θ_g ^ 2 * σX_sq / ((m : ℝ) ^ 2 * nsiiConst g ^ 2 * μ ^ 4) -
        2 * θ_g * τ_g / ((m : ℝ) * nsiiConst g ^ 2 * μ ^ 3)
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        √(n : ℝ) * (nsiiEstimator g (fun i : Fin n ↦ X i.1 ω) - nsii g μX))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk σ_I_sq (nsiiAsymptoticVar_nonneg hg hθ))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg.m_pos
  let μX := gammaMixtureMeasure π α lam
  have _ : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMixtureMeasure hθ
  let μ := ∫ t, t ∂μX
  let σX_sq := Var[id; μX]
  let θ_g := ∫ x : Fin (r + 1) → ℝ, g x ∂(Measure.pi fun _ : Fin (r + 1) ↦ μX)
  let σ_g_sq := Var[condMeanProj g μX; μX]
  let τ_g := cov[condMeanProj g μX, id; μX]
  let σ_I_sq :=
    σ_g_sq / (nsiiConst g ^ 2 * μ ^ 2) +
      θ_g ^ 2 * σX_sq / (((r + 1 : ℕ) : ℝ) ^ 2 * nsiiConst g ^ 2 * μ ^ 4) -
      2 * θ_g * τ_g / (((r + 1 : ℕ) : ℝ) * nsiiConst g ^ 2 * μ ^ 3)
  let g₀ : (Fin (r + 1) → ℝ) → ℝ := posSymKernel g
  let s : ℝ → ℝ := fun x ↦ x - μ
  have h2_ker : MemLp g₀ 2 (Measure.pi fun _ : Fin (r + 1) ↦ μX) :=
    memLp_posSymKernel_pi hg hθ (ENNReal.natCast_ne_top 2)
  have h2_id : MemLp id 2 μX := memLp_id_gammaMixtureMeasure hθ (ENNReal.natCast_ne_top 2)
  have h2_s : MemLp s 2 μX := h2_id.sub (memLp_const μ)
  have hmean_s : ∫ a, s a ∂μX = 0 := integral_sub_mean_gammaMixture hθ
  have hS := posSemidef_uStatScoreCovMatrix μX h2_ker h2_s hmean_s
  have hclt_pi := tendstoInDistribution_orderedUStatistic_score_pair μX
    hg.isSymmetricKernel_posSymKernel h2_ker h2_s hmean_s
  have hθ_g_eq : uStatMean μX g₀ = θ_g := by
    rw [uStatMean_def]
    exact integral_congr_ae (posSymKernel_ae_eq_g_pi π α lam hθ)
  let Y : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 ![uStat g₀ (fun i : Fin n ↦ X i.1 ω), sampleMean (fun i : Fin n ↦ X i.1 ω)]
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ_g, μ]
  have hY_meas (n : ℕ) : Measurable (Y n) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    have hX_fin : Measurable (fun ω (i : Fin n) ↦ X i.1 ω) :=
      measurable_pi_iff.mpr fun i ↦ hX.measurable_X i.1
    fin_cases j
    · exact (measurable_uStat hg.measurable_posSymKernel).comp hX_fin
    · exact measurable_sampleMean.comp hX_fin
  have h_vec_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (Y n ω - θ₀)) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (multivariateGaussian 0 (uStatScoreCovMatrix μX g₀ s)) := by
    have h_law_eq (n : ℕ) :
        P.map (fun ω ↦ √(n : ℝ) • (Y n ω - θ₀)) =
          (Measure.pi fun _ : Fin n ↦ μX).map (fun x : Fin n → ℝ ↦
            WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic g₀ x - uStatMean μX g₀),
              (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)]) := by
      let φ : Ω → Fin n → ℝ := fun ω i ↦ X i.1 ω
      have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦ hX.measurable_X i.1
      have hφ_law : HasLaw φ (Measure.pi fun _ : Fin n ↦ μX) P :=
        (hX.restrict ⟨Fin.val, Fin.val_injective⟩).hasLaw_pi hθ
      let ψ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) := fun x ↦
        WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic g₀ x - uStatMean μX g₀),
          (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)]
      have hψ_meas : Measurable ψ := by
        refine (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
        fin_cases j
        · have heq : (fun x : Fin n → ℝ ↦ orderedUStatistic g₀ x) = uStat g₀ :=
            funext fun x ↦ by
              rw [uStat_def,
                empiricalUStat_eq_orderedUStatistic hg.isSymmetricKernel_posSymKernel]
          exact ((heq ▸ measurable_uStat hg.measurable_posSymKernel).sub
            measurable_const).const_mul _
        · exact (Finset.measurable_sum Finset.univ fun i _ ↦
            (measurable_pi_apply i).sub measurable_const).const_mul _
      have hcomp : (fun ω ↦ √(n : ℝ) • (Y n ω - θ₀)) = ψ ∘ φ := by
        funext ω
        ext j
        rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        fin_cases j
        · dsimp only [Y, θ₀, ψ, φ]
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Function.comp_apply]
          rw [uStat_def, empiricalUStat_eq_orderedUStatistic hg.isSymmetricKernel_posSymKernel,
            hθ_g_eq]
        · dsimp only [Y, θ₀, ψ, φ, s]
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
            Function.comp_apply]
          rw [sampleMean_def]
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
            rw [Real.sq_sqrt hn_pos.le]
      rw [hcomp, ← Measure.map_map hψ_meas hφ_meas, hφ_law.map_eq]
    refine ⟨fun n ↦ ((measurable_const_smul (√(n : ℝ))).comp
        ((hY_meas n).sub_const θ₀)).aemeasurable, hclt_pi.aemeasurable_limit, ?_⟩
    have hpm (n : ℕ) :
        (⟨P.map (fun ω ↦ √(n : ℝ) • (Y n ω - θ₀)), inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
          ⟨(Measure.pi fun _ : Fin n ↦ μX).map (fun x : Fin n → ℝ ↦
            WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic g₀ x - uStatMean μX g₀),
              (√(n : ℝ))⁻¹ * ∑ i : Fin n, s (x i)]), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (h_law_eq n)
    simpa only [hpm] using hclt_pi.tendsto
  let mC : ℝ := ((r + 1 : ℕ) : ℝ) * nsiiConst g
  have hmC_pos : 0 < mC := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos r)) hg.nsiiConst_pos
  have hμ_pos : 0 < μ := integral_id_gammaMixtureMeasure_pos hθ
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 / (mC * v 1)
  let grad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / (mC * μ), -θ_g / (mC * μ ^ 2)]
  have hh_meas : Measurable h :=
    (((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).measurable).div
      (measurable_const.mul
        ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).measurable)
  have hh_fderiv : HasFDerivAt h (innerSL ℝ grad) θ₀ := by
    let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hinv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (mC * L₁ v)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((mC * L₁ θ₀) ^ 2)⁻¹)).comp (mC • L₁)) θ₀ :=
      (hasFDerivAt_inv (mul_ne_zero hmC_pos.ne' hμ_pos.ne')).comp θ₀ (mC • L₁).hasFDerivAt
    have hmul : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ L₀ v * (mC * L₁ v)⁻¹)
        (L₀ θ₀ • ((ContinuousLinearMap.toSpanSingleton ℝ (-((mC * L₁ θ₀) ^ 2)⁻¹)).comp
            (mC • L₁)) +
          (mC * L₁ θ₀)⁻¹ • L₀) θ₀ :=
      L₀.hasFDerivAt.mul hinv
    have hder_eq :
        L₀ θ₀ • ((ContinuousLinearMap.toSpanSingleton ℝ (-((mC * L₁ θ₀) ^ 2)⁻¹)).comp
            (mC • L₁)) +
          (mC * L₁ θ₀)⁻¹ • L₀ = innerSL ℝ grad := by
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, L₀, L₁, PiLp.proj_apply,
        θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, innerSL_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, grad]
      field_simp [hmC_pos.ne', hμ_pos.ne']
      ring
    have hfun_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ L₀ v * (mC * L₁ v)⁻¹) = h := by
      ext v; simp only [h, L₀, L₁, PiLp.proj_apply, div_eq_mul_inv]
    rwa [hder_eq, hfun_eq] at hmul
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let v_cov : ℝ≥0 :=
    NNReal.mk (grad.ofLp ⬝ᵥ (uStatScoreCovMatrix μX g₀ s).mulVec grad.ofLp)
      (hS.dotProduct_mulVec_nonneg grad.ofLp)
  have _ : IsProbabilityMeasure (gaussianReal 0 v_cov) := inferInstance
  have hσI_eq : v_cov = NNReal.mk σ_I_sq (nsiiAsymptoticVar_nonneg hg hθ) :=
    NNReal.coe_injective (dotProduct_uStatScoreCovMatrix_eq hg hθ)
  have hdelta := ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    hS hr_top h_vec_clt HasLaw.id (fun n ↦ (hh_meas.comp (hY_meas n)).aemeasurable) hh_fderiv
    (HasLaw.id (μ := gaussianReal 0 v_cov))
  have hae_eq (n : ℕ) :
      (fun ω ↦ √(n : ℝ) * (h (Y n ω) - h θ₀)) =ᵐ[P]
        fun ω ↦ √(n : ℝ) * (nsiiEstimator g (fun i : Fin n ↦ X i.1 ω) - nsii g μX) := by
    have hθ_eq : h θ₀ = nsii g μX := by
      simp only [h, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, nsii_def, mC, θ_g, μ]
    filter_upwards [ae_forall_pos_sample hX] with ω hω
    have hu_eq : uStat g₀ (fun i : Fin n ↦ X i.1 ω) = uStat g (fun i : Fin n ↦ X i.1 ω) :=
      (uStat_eq_uStat_posSymKernel_of_pos fun i ↦ hω i.1).symm
    simp only [h, Y, Matrix.cons_val_zero, Matrix.cons_val_one, hθ_eq, hu_eq,
      nsiiEstimator_def, mC]
  refine ⟨fun n ↦ (((measurable_nsiiEstimator hg.measurable).comp
      (measurable_pi_iff.mpr fun i ↦ hX.measurable_X i.1)).sub
      measurable_const).const_mul _ |>.aemeasurable, aemeasurable_id, ?_⟩
  have hpm_eq (n : ℕ) :
      (⟨P.map (fun ω ↦ √(n : ℝ) * (nsiiEstimator g (fun i : Fin n ↦ X i.1 ω) - nsii g μX)),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P.map (fun ω ↦ √(n : ℝ) * (h (Y n ω) - h θ₀)), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_congr (hae_eq n).symm)
  have ht := hdelta.tendsto
  simp_rw [← hpm_eq] at ht
  simpa only [hσI_eq, μX, μ, σX_sq, θ_g, σ_g_sq, τ_g, σ_I_sq] using ht

/-- Conditional-expectation form of `thm:asymptotic-normality` written directly in terms of
$\sigma_g^2 = \mathrm{Var}(\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1])$,
$\tau_g = \mathrm{Cov}(\mathbb{E}[g(X_1, \ldots, X_m) \mid X_1], X_1)$, and
$\sigma_X^2 = \mathrm{Var}(X_1)$. -/
theorem nsiiEstimator_tendstoInDistribution_gaussianReal_condExp {m ℓ : ℕ}
    {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g) {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    let μX := gammaMixtureMeasure π α lam
    let μ := ∫ t, t ∂μX
    let gCond :=
      P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) | MeasurableSpace.comap (X 0) inferInstance]
    let σX_sq := Var[X 0; P]
    let θ_g := ∫ x : Fin m → ℝ, g x ∂(Measure.pi fun _ : Fin m ↦ μX)
    let σ_g_sq := Var[gCond; P]
    let τ_g := cov[gCond, X 0; P]
    let σ_I_sq :=
      σ_g_sq / (nsiiConst g ^ 2 * μ ^ 2) +
        θ_g ^ 2 * σX_sq / ((m : ℝ) ^ 2 * nsiiConst g ^ 2 * μ ^ 4) -
        2 * θ_g * τ_g / ((m : ℝ) * nsiiConst g ^ 2 * μ ^ 3)
    ∃ hσI : 0 ≤ σ_I_sq,
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) ↦
          √(n : ℝ) * (nsiiEstimator g (fun i : Fin n ↦ X i.1 ω) - nsii g μX))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk σ_I_sq hσI)) := by
  have h1 := nsiiEstimator_tendstoInDistribution_gaussianReal hg hθ hX
  have hvar_g : Var[P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) |
      MeasurableSpace.comap (X 0) inferInstance]; P] =
      Var[condMeanProj g (gammaMixtureMeasure π α lam); gammaMixtureMeasure π α lam] :=
    variance_condExp_nsiiGenerator_eq hg hθ hX
  have hcov_g : cov[P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) |
      MeasurableSpace.comap (X 0) inferInstance], X 0; P] =
      cov[condMeanProj g (gammaMixtureMeasure π α lam), id; gammaMixtureMeasure π α lam] :=
    covariance_condExp_nsiiGenerator_eq hg hθ hX
  have hvar_X : Var[X 0; P] = Var[id; gammaMixtureMeasure π α lam] :=
    variance_sample_zero_eq hθ hX
  have hnonneg : 0 ≤ Var[P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) |
      MeasurableSpace.comap (X 0) inferInstance]; P] /
        (nsiiConst g ^ 2 * (∫ t, t ∂gammaMixtureMeasure π α lam) ^ 2) +
      (∫ x : Fin m → ℝ, g x ∂Measure.pi fun _ : Fin m ↦ gammaMixtureMeasure π α lam) ^ 2 *
          Var[X 0; P] /
        ((m : ℝ) ^ 2 * nsiiConst g ^ 2 * (∫ t, t ∂gammaMixtureMeasure π α lam) ^ 4) -
      2 * (∫ x : Fin m → ℝ, g x ∂Measure.pi fun _ : Fin m ↦ gammaMixtureMeasure π α lam) *
          cov[P[fun ω ↦ g (fun i : Fin m ↦ X i.1 ω) |
            MeasurableSpace.comap (X 0) inferInstance], X 0; P] /
        ((m : ℝ) * nsiiConst g ^ 2 * (∫ t, t ∂gammaMixtureMeasure π α lam) ^ 3) := by
    rw [hvar_g, hcov_g, hvar_X]
    exact nsiiAsymptoticVar_nonneg hg hθ
  refine ⟨hnonneg, ?_⟩
  simpa only [hvar_g, hcov_g, hvar_X] using h1

/-! ### 4. Asymptotic Unbiasedness (`cor:asymptotic-unbiasedness`) -/

/-- **Corollary (`cor:asymptotic-unbiasedness`)**: Under the assumptions of `cor:Bias`, the
finite-sample bias of $\widehat{I(g)}$ vanishes asymptotically:
$\lim_{n \to \infty} \mathrm{Bias}(\widehat{I(g)}, I(g)) = 0$. -/
theorem nsiiEstimatorBias_tendsto_zero {m ℓ : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) :
    Tendsto
      (fun n : ℕ ↦ nsiiEstimatorBias P g (gammaMixtureMeasure π α lam) (fun i : Fin n ↦ X i.1))
      atTop (𝓝 0) := by
  let μ_α : ℝ := ∑ r : Fin ℓ, (π.weights r : ℝ) * α r
  have hμ_α_pos : 0 < μ_α := hθ.weighted_alpha_pos
  obtain ⟨α_min, hα_min_pos, hα_min_le⟩ := hθ.alpha_min_pos
  let Pinf := canonicalInfiniteLatentMeasure π α lam
  have _ : IsProbabilityMeasure Pinf := isProbabilityMeasure_canonicalInfiniteLatentMeasure hθ
  have hYX := isLatentGammaMixtureSample_canonicalInfinite hθ
  let Y : ℕ → (ℕ → Fin ℓ × ℝ) → Fin ℓ := fun i ω ↦ (ω i).1
  have hY_meas : ∀ i : ℕ, Measurable (Y i) := hYX.measurable_Y
  have hY_ind : iIndepFun Y Pinf := hYX.indep_Y
  have hY_law : ∀ i : ℕ, HasLaw (Y i) (categoricalMeasure π) Pinf := hYX.hasLaw_Y hθ
  have hinner_tendsto : ∀ j₁ : Fin m → Fin ℓ,
      Tendsto (fun n : ℕ ↦ ∑ j₂ : Fin (n - m) → Fin ℓ,
        (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
          ((n : ℝ) / ((∑ i : Fin m, α (j₁ i)) + ∑ i : Fin (n - m), α (j₂ i)) - 1 / μ_α))
        atTop (𝓝 0) := by
    intro j₁
    rw [← tendsto_add_atTop_iff_nat m]
    let A₁ : ℝ := ∑ i : Fin m, α (j₁ i)
    have hA₁_ge : (m : ℝ) * α_min ≤ A₁ := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hα_min_le (j₁ i)
    let F : ℕ → (ℕ → Fin ℓ × ℝ) → ℝ := fun k ω ↦
      ((k + m : ℕ) : ℝ) / (A₁ + ∑ i : Fin (k + m - m), α (Y (m + i.1) ω)) - 1 / μ_α
    have hF_int : ∀ k : ℕ,
        ∫ ω, F k ω ∂Pinf = ∑ j₂ : Fin (k + m - m) → Fin ℓ,
          (∏ i : Fin (k + m - m), (π.weights (j₂ i) : ℝ)) *
            (((k + m : ℕ) : ℝ) / (A₁ + ∑ i : Fin (k + m - m), α (j₂ i)) - 1 / μ_α) := by
      intro k
      let e : Fin (k + m - m) ↪ ℕ :=
        ⟨fun i ↦ m + i.1, fun _ _ hab ↦ Fin.ext (Nat.add_left_cancel hab)⟩
      exact integral_iid_categorical (fun i ↦ hY_meas (e i)) (hY_ind.precomp e.injective)
        (fun i ↦ hY_law (e i))
        (fun j₂ ↦ ((k + m : ℕ) : ℝ) / (A₁ + ∑ i : Fin (k + m - m), α (j₂ i)) - 1 / μ_α)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) Pinf := fun k ↦
      ((measurable_const.div (measurable_const.add
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_of_finite α).comp (hY_meas (m + i.1))))).sub
        measurable_const).aestronglyMeasurable
    have h_bound : ∀ (k : ℕ) (ω : ℕ → Fin ℓ × ℝ), ‖F k ω‖ ≤ 1 / α_min + 1 / μ_α := by
      intro k ω
      have hkm : k + m - m = k := Nat.add_sub_cancel k m
      have hsum_k : ((k + m - m : ℕ) : ℝ) * α_min ≤
          ∑ i : Fin (k + m - m), α (Y (m + i.1) ω) :=
        calc
          ((k + m - m : ℕ) : ℝ) * α_min = ∑ _ : Fin (k + m - m), α_min := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin (k + m - m), α (Y (m + i.1) ω) :=
              Finset.sum_le_sum fun i _ ↦ hα_min_le (Y (m + i.1) ω)
      have hkm_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.add_pos_right k hg.m_pos)
      have hden_ge : ((k + m : ℕ) : ℝ) * α_min ≤
          A₁ + ∑ i : Fin (k + m - m), α (Y (m + i.1) ω) :=
        calc
          ((k + m : ℕ) : ℝ) * α_min = (m : ℝ) * α_min + ((k + m - m : ℕ) : ℝ) * α_min := by
              rw [hkm]; push_cast; ring
          _ ≤ A₁ + ∑ i : Fin (k + m - m), α (Y (m + i.1) ω) := add_le_add hA₁_ge hsum_k
      have hden_pos : 0 < A₁ + ∑ i : Fin (k + m - m), α (Y (m + i.1) ω) :=
        (mul_pos hkm_pos hα_min_pos).trans_le hden_ge
      have hratio_le :
          ((k + m : ℕ) : ℝ) / (A₁ + ∑ i : Fin (k + m - m), α (Y (m + i.1) ω)) ≤ 1 / α_min := by
        rw [div_le_div_iff₀ hden_pos hα_min_pos, one_mul]; exact hden_ge
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [div_nonneg hkm_pos.le hden_pos.le],
        by linarith [hratio_le, div_nonneg zero_le_one hμ_α_pos.le]⟩
    have hZ_slln : ∀ᵐ ω ∂Pinf,
        Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range k, α (Y (m + i) ω)) / (k : ℝ))
          atTop (𝓝 μ_α) := by
      let Z : ℕ → (ℕ → Fin ℓ × ℝ) → ℝ := fun k ω ↦ α (Y (m + k) ω)
      have hZ_meas : ∀ k : ℕ, Measurable (Z k) := fun k ↦
        (measurable_of_finite α).comp (hY_meas (m + k))
      have hZ_int : Integrable (Z 0) Pinf := by
        let _ : Nonempty (Fin ℓ) := hθ.nonempty_fin
        refine (integrable_const ((Finset.univ.image (fun r : Fin ℓ ↦ ‖α r‖)).max'
          (Finset.image_nonempty.mpr Finset.univ_nonempty))).mono'
          (hZ_meas 0).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦
            Finset.le_max' _ ‖α (Y (m + 0) ω)‖
              (Finset.mem_image_of_mem (fun r : Fin ℓ ↦ ‖α r‖) (Finset.mem_univ (Y (m + 0) ω))))
      have hZ_ind : Pairwise (fun i j ↦ Z i ⟂ᵢ[Pinf] Z j) := fun _ _ hij ↦
        ((hY_ind.comp (fun _ ↦ α) (fun _ ↦ measurable_of_finite α)).indepFun
          (show m + _ ≠ m + _ by omega))
      have hZ_ident : ∀ k : ℕ, IdentDistrib (Z k) (Z 0) Pinf Pinf := fun k ↦
        ⟨(hZ_meas k).aemeasurable, (hZ_meas 0).aemeasurable, by
          change Pinf.map (α ∘ Y (m + k)) = Pinf.map (α ∘ Y (m + 0))
          rw [← Measure.map_map (measurable_of_finite α) (hY_meas (m + k)),
            ← Measure.map_map (measurable_of_finite α) (hY_meas (m + 0)),
            (hY_law (m + k)).map_eq, (hY_law (m + 0)).map_eq]⟩
      have hlaw := ProbabilityTheory.strong_law_ae_real Z hZ_int hZ_ind hZ_ident
      have hmean_Z : ∫ ω, Z 0 ω ∂Pinf = μ_α := by
        let e : Fin 1 ↪ ℕ := ⟨fun _ ↦ m, fun a b _ ↦ Subsingleton.elim a b⟩
        have hcat := integral_iid_categorical (fun i ↦ hY_meas (e i)) (hY_ind.precomp e.injective)
          (fun i ↦ hY_law (e i)) (fun j ↦ α (j 0))
        have he0 : e 0 = m := rfl
        simp only [he0] at hcat
        have hsum1 : ∑ j : Fin 1 → Fin ℓ, (∏ i : Fin 1, (π.weights (j i) : ℝ)) * α (j 0) =
            μ_α := by
          let Φ : (Fin 1 → Fin ℓ) ≃ Fin ℓ := ⟨fun j ↦ j 0, fun r _ ↦ r,
            fun j ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
          rw [Fintype.sum_equiv Φ _ (fun r ↦ (π.weights r : ℝ) * α r) fun j ↦ by simp [Φ]]
        simpa only [Z, add_zero] using hcat.trans hsum1
      rwa [hmean_Z] at hlaw
    have hF_ae : ∀ᵐ ω ∂Pinf, Tendsto (fun k : ℕ ↦ F k ω) atTop (𝓝 0) := by
      filter_upwards [hZ_slln] with ω hω
      have h1 : Tendsto (fun k : ℕ ↦ A₁ / ((k + m : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m))
      have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k + m : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hdiv : (fun k : ℕ ↦ (k : ℝ) / ((k + m : ℕ) : ℝ)) =ᶠ[atTop]
            fun k : ℕ ↦ 1 / (1 + (m : ℝ) / (k : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hk0]
        rw [tendsto_congr' hdiv]
        have hm0 : Tendsto (fun k : ℕ ↦ (m : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa only [add_zero, inv_one, one_div] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add hm0).inv₀ (by norm_num)
      have hden : Tendsto (fun k : ℕ ↦
          A₁ / ((k + m : ℕ) : ℝ) + ((k : ℝ) / ((k + m : ℕ) : ℝ)) *
            ((∑ i ∈ Finset.range k, α (Y (m + i) ω)) / (k : ℝ))) atTop (𝓝 μ_α) := by
        simpa only [zero_add, one_mul] using h1.add (h2.mul hω)
      have hratio : Tendsto (fun k : ℕ ↦
          1 / (A₁ / ((k + m : ℕ) : ℝ) + ((k : ℝ) / ((k + m : ℕ) : ℝ)) *
            ((∑ i ∈ Finset.range k, α (Y (m + i) ω)) / (k : ℝ)))) atTop (𝓝 (1 / μ_α)) :=
        tendsto_const_nhds.div hden hμ_α_pos.ne'
      have hcongr : (fun k : ℕ ↦ F k ω) =ᶠ[atTop] fun k : ℕ ↦
          1 / (A₁ / ((k + m : ℕ) : ℝ) + ((k : ℝ) / ((k + m : ℕ) : ℝ)) *
            ((∑ i ∈ Finset.range k, α (Y (m + i) ω)) / (k : ℝ))) - 1 / μ_α := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkm_ne : ((k + m : ℕ) : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.add_pos_right k hg.m_pos)).ne'
        have hsum_eq : ∑ i : Fin (k + m - m), α (Y (m + i.1) ω) =
            ∑ i ∈ Finset.range k, α (Y (m + i) ω) :=
          (Fintype.sum_equiv (finCongr (Nat.add_sub_cancel k m)) _ _ fun _ ↦ rfl).trans
            (Fin.sum_univ_eq_sum_range (fun i ↦ α (Y (m + i) ω)) k)
        simp only [F, hsum_eq]
        congr 1; field_simp [hk_ne, hkm_ne]
      rw [tendsto_congr' hcongr]
      simpa only [sub_self] using hratio.sub (tendsto_const_nhds (x := 1 / μ_α))
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ 1 / α_min + 1 / μ_α)
      hF_meas (integrable_const _) (fun k ↦ Filter.Eventually.of_forall (h_bound k)) hF_ae
    simpa only [integral_zero] using hdom.congr hF_int
  have hbias_ev :
      (fun n : ℕ ↦ nsiiEstimatorBias P g (gammaMixtureMeasure π α lam) (fun i : Fin n ↦ X i.1))
        =ᶠ[atTop]
      fun n : ℕ ↦ (1 / ((m : ℝ) * nsiiConst g)) *
        ∑ j₁ : Fin m → Fin ℓ, (∏ i : Fin m, (π.weights (j₁ i) : ℝ)) *
          (∑ i : Fin m, α (j₁ i)) * dirichletExpectation (α ∘ j₁) g *
            ∑ j₂ : Fin (n - m) → Fin ℓ, (∏ i : Fin (n - m), (π.weights (j₂ i) : ℝ)) *
              ((n : ℝ) / ((∑ i : Fin m, α (j₁ i)) + ∑ i : Fin (n - m), α (j₂ i)) - 1 / μ_α) := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    exact nsiiEstimatorBias_eq hmn hg hθ (hX.restrict ⟨Fin.val, Fin.val_injective⟩)
  rw [tendsto_congr' hbias_ev]
  simpa only [mul_zero, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun j₁ _ ↦
      (hinner_tendsto j₁).const_mul _).const_mul (1 / ((m : ℝ) * nsiiConst g))

end Papers.arxiv_2610_05621
