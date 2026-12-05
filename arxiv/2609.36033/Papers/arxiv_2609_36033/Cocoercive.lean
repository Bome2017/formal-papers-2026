module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_36033.OuterTheorem
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.SampleMean

/-!
# Stochastic Fixed-Point, Cocoercive Root-Finding, and Experiment 1

This module formalizes Section 3 (mini-batch fixed-point acceleration and stochastic cocoercive
root-finding) and Experiment 1 of Section 5 (the cyclic affine cocoercive test problem with
Gaussian noise) from Yoon and Loizou, *Dual-Anchor Acceleration Is Near-Optimal for Stochastic
Monotone Root-Finding* (`arXiv:2609.36033`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_36033.lipschitzWith_one_of_isStochasticFixedPointOracle`: nonexpansiveness
  of the mean fixed-point map from square-nonexpansiveness in expectation.
- `Papers.arxiv_2609_36033.miniBatch_satisfies_cond`: verification of `IsRandomOperatorCond`
  for independent mini-batch fixed-point operators (`eq:fixed-point-batch`).
- `Papers.arxiv_2609_36033.sum_cocoerciveBatchSchedule_le`,
  `Papers.arxiv_2609_36033.sum_aCoeff_div_cocoerciveBatchSchedule_le`: total oracle-call and
  weighted-variance bounds for `cocoerciveBatchSchedule` (`eq:optimal-cocoercive`).
- `Papers.arxiv_2609_36033.cor_fixed_point`, `Papers.arxiv_2609_36033.cor_fixed_point_norm`,
  `Papers.arxiv_2609_36033.cor_fixed_point_complexity_isBigO`,
  `Papers.arxiv_2609_36033.cor_fixed_point_complexity_isBigO_add_one`: near-optimal oracle
  complexity for stochastic fixed-point problems (`cor:fixed-point`).
- `Papers.arxiv_2609_36033.IsCocoerciveInExpectation`,
  `Papers.arxiv_2609_36033.isStochasticFixedPointOracle_of_cocoerciveInExpectation`,
  `Papers.arxiv_2609_36033.cocoercive_root_finding_bound`,
  `Papers.arxiv_2609_36033.cocoercive_root_finding_complexity`,
  `Papers.arxiv_2609_36033.cocoercive_root_finding_complexity_isBigO`,
  `Papers.arxiv_2609_36033.cocoercive_root_finding_complexity_isBigO_log`: specialization to
  stochastic cocoercive root-finding (`eq:cocoercivity-in-expectation`).
- `Papers.arxiv_2609_36033.exp1H`, `Papers.arxiv_2609_36033.exp1F`,
  `Papers.arxiv_2609_36033.exp1F_isCocoercive`, `Papers.arxiv_2609_36033.exp1F_zero_iff`,
  `Papers.arxiv_2609_36033.exp1OracleMeasure`, `Papers.arxiv_2609_36033.exp1OracleRV`,
  `Papers.arxiv_2609_36033.exp1_root_finding_complexity`: Experiment 1 affine cocoercive
  problem and Gaussian oracle instantiation (`d = 1001`, `\sigma = 2`, `x_0 = 0`).

## Source correspondence

- `eq:fixed-point-batch` (`sections/cocoercive.tex`): `miniBatch_satisfies_cond`.
- `eq:optimal-cocoercive` (`sections/cocoercive.tex`): `sum_cocoerciveBatchSchedule_le`,
  `sum_aCoeff_div_cocoerciveBatchSchedule_le`.
- `cor:fixed-point` / `eq:fixed-point-complexity` (`sections/cocoercive.tex`):
  `cor_fixed_point`, `cor_fixed_point_norm`, `cor_fixed_point_complexity_isBigO`,
  `cor_fixed_point_complexity_isBigO_add_one`.
- `eq:cocoercivity-in-expectation` and Section 3.2 (`sections/cocoercive.tex`):
  `IsCocoerciveInExpectation`, `isStochasticFixedPointOracle_of_cocoerciveInExpectation`,
  `cocoercive_root_finding_bound`, `cocoercive_root_finding_complexity`.
- Section 5, Experiment 1 (`sections/experiments.tex`): `exp1H`, `exp1F`, `exp1F_isCocoercive`,
  `exp1F_zero_iff`, `exp1OracleMeasure`, `exp1_root_finding_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_36033

/-! ### Private Helpers -/

section Helpers

private lemma iIndep_blockSigma_of_pairwise_disjoint {Ω ι κ Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {Z : ι → Ω → Ξ} (hZ : ProbabilityTheory.iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S : κ → Set ι} (hS : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    ProbabilityTheory.iIndep (fun k : κ ↦ TauCeti.Probability.blockSigma Z (S k)) P := by
  classical
  let m_i : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (Z i) inferInstance
  let π_i : ι → Set (Set Ω) := fun i ↦ {s | MeasurableSet[m_i i] s}
  let π : κ → Set (Set Ω) := fun k ↦ piiUnionInter π_i (S k)
  refine ProbabilityTheory.iIndepSets.iIndep
    (m := fun k ↦ TauCeti.Probability.blockSigma Z (S k))
    (fun k ↦ TauCeti.Probability.blockSigma_le (S k) fun i _ ↦ hZ_meas i) π
    (fun k ↦ isPiSystem_piiUnionInter π_i
      (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m_i i)) (S k))
    (fun k ↦ by
      rw [TauCeti.Probability.blockSigma_def]
      exact (generateFrom_piiUnionInter_measurableSet m_i (S k)).symm) ?_
  rw [ProbabilityTheory.iIndepSets_iff]
  intro s f hf
  have hrep : ∀ k : κ, k ∈ s →
      ∃ (t : Finset ι) (_ : ↑t ⊆ S k) (g : ι → Set Ω)
        (_ : ∀ i ∈ t, MeasurableSet[m_i i] (g i)), f k = ⋂ i ∈ t, g i := fun k hk ↦ hf k hk
  choose t ht_sub g hg_meas hf_eq using fun k (hk : k ∈ s) ↦ hrep k hk
  let t' : κ → Finset ι := fun k ↦ if hk : k ∈ s then t k hk else ∅
  let g' : κ → ι → Set Ω := fun k i ↦ if hk : k ∈ s then g k hk i else Set.univ
  have ht'_eq : ∀ k (hk : k ∈ s), t' k = t k hk := fun k hk ↦ by dsimp only [t']; split_ifs; rfl
  have hg'_eq : ∀ k (hk : k ∈ s) i, g' k i = g k hk i := fun k hk i ↦ by
    dsimp only [g']; split_ifs; rfl
  have ht'_sub : ∀ k, (t' k : Set ι) ⊆ S k := fun k ↦ by
    dsimp only [t']; split_ifs with hk
    · exact ht_sub k hk
    · simp only [Finset.coe_empty, Set.empty_subset]
  have hg'_meas : ∀ k ∈ s, ∀ i ∈ t' k, MeasurableSet[m_i i] (g' k i) := fun k hk i hi ↦ by
    rw [ht'_eq k hk] at hi; rw [hg'_eq k hk]; exact hg_meas k hk i hi
  have hf_eq' : ∀ k ∈ s, f k = ⋂ i ∈ t' k, g' k i := fun k hk ↦ by
    rw [ht'_eq k hk, hf_eq k hk]
    exact Set.iInter₂_congr fun i _ ↦ (hg'_eq k hk i).symm
  let G : ι → Set Ω := fun i ↦ if h : ∃ k ∈ s, i ∈ t' k then g' h.choose i else Set.univ
  have hdisj_t' : (s : Set κ).PairwiseDisjoint t' := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      Set.disjoint_left.mp (hS hne) (ht'_sub k₁ hi₁) (ht'_sub k₂ hi₂)
  have hG_eq : ∀ k ∈ s, ∀ i ∈ t' k, G i = g' k i := fun k hk i hi ↦ by
    have hex : ∃ k' ∈ s, i ∈ t' k' := ⟨k, hk, hi⟩
    have hk_eq : ∀ h : ∃ k' ∈ s, i ∈ t' k', h.choose = k := fun h ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_t' h.choose_spec.1 hk hne) h.choose_spec.2 hi
    change (if h : ∃ k ∈ s, i ∈ t' k then g' h.choose i else Set.univ) = g' k i
    simp only [hex, ↓reduceDIte, hk_eq]
  let all_i : Finset ι := s.biUnion t'
  have hall_eq : (⋂ k ∈ s, f k) = ⋂ i ∈ all_i, G i := by
    ext ω; simp only [Set.mem_iInter, all_i, Finset.mem_biUnion]
    refine ⟨fun hω i ⟨k, hk_s, hi_t⟩ ↦ ?_, fun hω k hk_s ↦ ?_⟩
    · rw [hG_eq k hk_s i hi_t]
      have hfω := hω k hk_s; rw [hf_eq' k hk_s] at hfω; exact Set.mem_iInter₂.mp hfω i hi_t
    · rw [hf_eq' k hk_s]
      exact Set.mem_iInter₂.mpr fun i hi_t ↦ (hG_eq k hk_s i hi_t) ▸ hω i ⟨k, hk_s, hi_t⟩
  have hG_meas : ∀ i ∈ all_i, MeasurableSet[m_i i] (G i) := fun i hi ↦ by
    simp only [all_i, Finset.mem_biUnion] at hi
    obtain ⟨k, hk_s, hi_t⟩ := hi; rw [hG_eq k hk_s i hi_t]; exact hg'_meas k hk_s i hi_t
  rw [hall_eq, hZ.iIndep.meas_biInter hG_meas, Finset.prod_biUnion hdisj_t']
  refine Finset.prod_congr rfl fun k hk_s ↦ ?_
  have hprod_eq : ∏ i ∈ t' k, P (G i) = ∏ i ∈ t' k, P (g' k i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hG_eq k hk_s i hi]
  rw [hprod_eq, ← hZ.iIndep.meas_biInter (hg'_meas k hk_s), ← hf_eq' k hk_s]

private lemma sq_integral_norm_le_integral_norm_sq {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) :
    (∫ ω, ‖f ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  let c : ℝ := ∫ ω, ‖f ω‖ ∂P
  have hf_norm_int : Integrable (fun ω ↦ ‖f ω‖) P := (hf.integrable one_le_two).norm
  have hf_sq_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hsub_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) P := by
    convert hf_sq_int.sub (hf_norm_int.const_mul (2 * c))
  have hnonneg : 0 ≤ ∫ ω, (‖f ω‖ - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun ω ↦ (‖f ω‖ - c) ^ 2) = fun ω ↦ (‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) + c ^ 2 := by
    ext ω; ring
  rw [heq, integral_add (f := fun ω ↦ ‖f ω‖ ^ 2 - 2 * c * ‖f ω‖) (g := fun _ ↦ c ^ 2)
      hsub_int (integrable_const (c ^ 2)),
    integral_sub (f := fun ω ↦ ‖f ω‖ ^ 2) (g := fun ω ↦ 2 * c * ‖f ω‖)
      hf_sq_int (hf_norm_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, ‖f ω‖ ^ 2 ∂P) - 2 * c * c + c ^ 2 at hnonneg
  linarith

private lemma integral_norm_le_of_integral_norm_sq_le {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → H} {ε : ℝ}
    (hε : 0 ≤ ε) (hf : MemLp f 2 P) (hsq : ∫ ω, ‖f ω‖ ^ 2 ∂P ≤ ε ^ 2) :
    ∫ ω, ‖f ω‖ ∂P ≤ ε := by
  have h1 := (sq_integral_norm_le_integral_norm_sq hf).trans hsq
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith

private lemma memLp_sDualOHM_residual {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {M N : ℕ}
    {T : ℕ → Ω → H → H} {T_det : H → H} {x₀ xstar : H} {σSq : ℕ → ℝ}
    (hN : 2 ≤ N) (hLip : LipschitzWith 1 T_det) (hfix : T_det xstar = xstar)
    (hcond : IsRandomOperatorCond P m M T T_det σSq) (hMN : N - 1 ≤ M) :
    MemLp (fun ω ↦ sDualOHM N T x₀ (N - 1) ω - T_det (sDualOHM N T x₀ (N - 1) ω)) 2 P := by
  have hgen := hcond.toIsGenRandomOperatorCond xstar
  have hx_meas : Measurable (sDualOHM N T x₀ (N - 1)) :=
    (measurable_sDualOHM fun i hi ↦
      hgen.jointly_meas i (lt_of_lt_of_le hi hMN)).mono
      (iSup₂_le fun i hi ↦ hgen.hm_le i (lt_of_lt_of_le hi hMN)) le_rfl
  have hx_lp : MemLp (sDualOHM N T x₀ (N - 1)) 2 P :=
    memLp_sDualOHM hN hfix hgen (by omega) hMN
  have hTx_sub_lp : MemLp (fun ω ↦ T_det (sDualOHM N T x₀ (N - 1) ω) - xstar) 2 P := by
    refine (hx_lp.sub (memLp_const xstar)).norm.mono'
      ((hLip.continuous.measurable.comp hx_meas).sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.sub_apply]
    conv_lhs => rw [← hfix]
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa using hLip.dist_le_mul (sDualOHM N T x₀ (N - 1) ω) xstar
  have hTx_lp : MemLp (fun ω ↦ T_det (sDualOHM N T x₀ (N - 1) ω)) 2 P := by
    have heq : (fun ω ↦ T_det (sDualOHM N T x₀ (N - 1) ω)) =
        fun ω ↦ (T_det (sDualOHM N T x₀ (N - 1) ω) - xstar) + xstar := by
      ext ω; abel
    rw [heq]
    exact hTx_sub_lp.add (memLp_const xstar)
  exact hx_lp.sub hTx_lp

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' hexp1.le hexp1 (by positivity) (by positivity)
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ = Real.exp 2 := by norm_num
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp2 |>.le

private lemma uniform_cocoercive_cost_le {τ D ε : ℝ} (hε : 0 < ε) (hD : 0 ≤ D) :
    2 + (Nat.ceil (4 * D / ε) : ℝ) +
        (8 * τ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2 ≤
      72 * (1 + D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2) := by
  have hx_nn : 0 ≤ D / ε := div_nonneg hD hε.le
  have hceil_lt : (Nat.ceil (4 * D / ε) : ℝ) < 4 * D / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_lin : 2 + (Nat.ceil (4 * D / ε) : ℝ) ≤ 4 * (1 + D / ε) := by
    linarith [hceil_lt, show 4 * D / ε = 4 * (D / ε) by ring]
  have h_log_arg_pos : 0 < 2 + (Nat.ceil (4 * D / ε) : ℝ) := by positivity
  have h_log_le : Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ)) ≤ 2 + Real.log (1 + D / ε) := by
    calc
      Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ)) ≤ Real.log (4 * (1 + D / ε)) :=
        Real.log_le_log h_log_arg_pos h_lin
      _ = Real.log 4 + Real.log (1 + D / ε) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 + Real.log (1 + D / ε) := by linarith [log_four_le_two]
  have h_log1_nn : 0 ≤ Real.log (1 + D / ε) := Real.log_nonneg (by linarith)
  have h_one_add_log_nn : 0 ≤ 1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ)) := by
    have : (1 : ℝ) ≤ 2 + (Nat.ceil (4 * D / ε) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (4 * D / ε))]
    linarith [Real.log_nonneg this]
  have h_sq_log : (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2 ≤
      9 * (1 + Real.log (1 + D / ε)) ^ 2 := by
    have hsq := pow_le_pow_left₀ h_one_add_log_nn (by linarith : 1 +
      Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ)) ≤ 3 * (1 + Real.log (1 + D / ε))) 2
    linarith [hsq]
  have h_var : (8 * τ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2 ≤
      72 * ((τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2) := by
    calc
      (8 * τ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2
          ≤ (8 * τ ^ 2 / ε ^ 2) * (9 * (1 + Real.log (1 + D / ε)) ^ 2) :=
        mul_le_mul_of_nonneg_left h_sq_log (by positivity)
      _ = 72 * ((τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2) := by ring
  linarith

end Helpers

/-! ### Section 3.1: Mini-Batch Fixed-Point Oracles and Batch Allocation -/

section FixedPoint

/-- Any unbiased fixed-point oracle that is square-nonexpansive in expectation has a
$1$-Lipschitz mean operator `T_det`. -/
theorem lipschitzWith_one_of_isStochasticFixedPointOracle {Ω Ξ H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Ξ}
    {T_oracle : Ξ → H → H} {T_det : H → H} {τ : ℝ}
    (h : IsStochasticFixedPointOracle P ξ T_oracle T_det τ) :
    LipschitzWith 1 T_det := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let f : Ω → H := fun ω ↦ T_oracle (ξ ω) x - T_oracle (ξ ω) y
  have hf : MemLp f 2 P := (h.memLp_oracle x).sub (h.memLp_oracle y)
  have hsub_int : T_det x - T_det y = ∫ ω, f ω ∂P := by
    rw [← h.unbiased x, ← h.unbiased y,
      ← integral_sub ((h.memLp_oracle x).integrable one_le_two)
        ((h.memLp_oracle y).integrable one_le_two)]
  have hnorm_le : ‖T_det x - T_det y‖ ≤ ∫ ω, ‖f ω‖ ∂P := by
    rw [hsub_int]; exact norm_integral_le_integral_norm _
  have hvar : (∫ ω, ‖f ω‖ ∂P) ^ 2 ≤ ‖x - y‖ ^ 2 :=
    (sq_integral_norm_le_integral_norm_sq hf).trans (h.sq_nonexpansive x y)
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith [norm_nonneg (T_det x - T_det y), norm_nonneg (x - y)]

/-- Verification of `IsRandomOperatorCond` for independent mini-batch fixed-point operators
`miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k)`. -/
theorem miniBatch_satisfies_cond {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → Ξ}
    {T_oracle : Ξ → H → H} {T_det : H → H} {τ : ℝ} {N_outer : ℕ} {B : ℕ → ℕ}
    (hB : ∀ k < N_outer, 1 ≤ B k)
    (hOrac : ∀ k < N_outer, ∀ j < B k, IsStochasticFixedPointOracle P (ξ k j) T_oracle T_det τ)
    (hInd : ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin N_outer) × Fin (B k') ↦ ξ p.1 p.2) P) :
    IsRandomOperatorCond P
      (fun k ↦ TauCeti.Probability.blockSigma
        (fun p : (k' : ℕ) × Fin (B k') ↦ ξ p.1 p.2) {p | p.1 = k})
      N_outer
      (fun k ω u ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u)
      T_det
      (fun k ↦ τ ^ 2 / (B k : ℝ)) := by
  let Z : (k' : ℕ) × Fin (B k') → Ω → Ξ := fun p ↦ ξ p.1 p.2
  let Zfin : (k' : Fin N_outer) × Fin (B k') → Ω → Ξ := fun p ↦ ξ p.1 p.2
  have hZfin_meas : ∀ p, Measurable (Zfin p) := fun p ↦ (hOrac p.1.1 p.1.2 p.2.1 p.2.2).meas_ξ
  have hm_eq : ∀ k : Fin N_outer,
      TauCeti.Probability.blockSigma Z {p | p.1 = k} =
        TauCeti.Probability.blockSigma Zfin {p | p.1 = k} := fun k ↦ by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.Probability.blockSigma_le_iff]
      rintro ⟨k', j⟩ (rfl : k' = (k : ℕ))
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zfin) (i := ⟨k, j⟩) rfl
    · rw [TauCeti.Probability.blockSigma_le_iff]
      rintro ⟨k', j⟩ (rfl : k' = k)
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := ⟨(k' : ℕ), j⟩) rfl
  have hmemLp : ∀ k < N_outer, ∀ u : H,
      MemLp (fun ω ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u) 2 P := by
    intro k hk u
    have hsum : MemLp (fun ω ↦ ∑ j ∈ Finset.range (B k), T_oracle (ξ k j ω) u) 2 P := by
      suffices ∀ s : Finset ℕ, (∀ j ∈ s, j < B k) →
          MemLp (fun ω ↦ ∑ j ∈ s, T_oracle (ξ k j ω) u) 2 P from
        this (Finset.range (B k)) fun j hj ↦ Finset.mem_range.mp hj
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
          intro hs
          have ha_lp := (hOrac k hk a (hs a (Finset.mem_insert_self a s))).memLp_oracle u
          have hs_lp := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
          simp_rw [Finset.sum_insert ha]; convert ha_lp.add hs_lp
    have hsmul : MemLp (fun ω ↦ ((B k : ℝ)⁻¹) • ∑ j ∈ Finset.range (B k),
        T_oracle (ξ k j ω) u) 2 P := hsum.const_smul ((B k : ℝ)⁻¹)
    simpa only [miniBatchOp_def] using hsmul
  refine
    { hm_le := fun k hk ↦ TauCeti.Probability.blockSigma_le_iff.mpr fun ⟨k', j⟩ hp ↦ by
        change k' = (k : ℕ) at hp; subst hp; exact (hOrac k' hk j.1 j.2).meas_ξ
      indep := by
        have hind_fin := iIndep_blockSigma_of_pairwise_disjoint hInd hZfin_meas
          (S := fun k : Fin N_outer ↦ {p : (k' : Fin N_outer) × Fin (B k') | p.1 = k})
          fun a b hab ↦ Set.disjoint_left.mpr fun p ha hb ↦ hab (ha.symm.trans hb)
        convert hind_fin using 2 with k; exact hm_eq k
      jointly_meas := fun k hk ↦
        measurable_miniBatchOp (hOrac k hk 0 (hB k hk)).jointly_meas fun j hj ↦
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := ⟨k, ⟨j, hj⟩⟩) rfl
      memLp_map := hmemLp
      sigmaSq_nonneg := fun _ _ ↦ by positivity
      bias_le := fun k hk u v ↦ ?_
      stab_le := fun k hk u v ↦ ?_ }
  · have hBk_pos : 0 < B k := hB k hk
    let : Nonempty (Fin (B k)) := Fin.pos_iff_nonempty.mp hBk_pos
    have hLip : LipschitzWith 1 T_det :=
      lipschitzWith_one_of_isStochasticFixedPointOracle (hOrac k hk 0 hBk_pos)
    have hTdet_le : ‖T_det u - T_det v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
      have hd : ‖T_det u - T_det v‖ ≤ ‖u - v‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        simpa using hLip.dist_le_mul u v
      exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    let X : Fin (B k) → Ω → H := fun j ω ↦ T_oracle (ξ k j ω) u
    have hX_ind : Pairwise fun i j : Fin (B k) ↦ X i ⟂ᵢ[P] X j := by
      have hInd_k : ProbabilityTheory.iIndepFun (fun j : Fin (B k) ↦ ξ k j) P :=
        hInd.precomp (g := fun j : Fin (B k) ↦ ⟨⟨k, hk⟩, j⟩) fun _ _ h ↦ by simpa using h
      have hT_u_meas : Measurable (fun z : Ξ ↦ T_oracle z u) :=
        (hOrac k hk 0 hBk_pos).jointly_meas.comp (measurable_id.prodMk measurable_const)
      intro i j hij
      exact (hInd_k.indepFun hij).comp hT_u_meas hT_u_meas
    have hmean_eq : ∀ ω, miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u =
        TauCeti.finiteMean ℝ (fun j : Fin (B k) ↦ X j ω) := fun ω ↦ by
      rw [miniBatchOp_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun j ↦ T_oracle (ξ k j ω) u) (B k)]
    have hvar_le : ∫ ω, ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u‖ ^ 2 ∂P ≤
        τ ^ 2 / (B k : ℝ) := by
      simpa only [hmean_eq, Fintype.card_fin] using
        TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le
          (fun j : Fin (B k) ↦ (hOrac k hk j.1 j.2).memLp_oracle u)
          (fun j : Fin (B k) ↦ (hOrac k hk j.1 j.2).unbiased u) hX_ind
          (fun j : Fin (B k) ↦ (hOrac k hk j.1 j.2).var_le u)
    have hTk_mean : ∫ ω, (miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u) ∂P = 0 := by
      have hm_int : Integrable (fun ω ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u) P :=
        (hmemLp k hk u).integrable one_le_two
      rw [integral_sub hm_int (integrable_const (T_det u)), integral_const, probReal_univ,
        one_smul]
      have hsum_int : ∫ ω, ((B k : ℝ)⁻¹) • ∑ j ∈ Finset.range (B k), T_oracle (ξ k j ω) u ∂P =
          T_det u := by
        rw [integral_smul, integral_finsetSum (Finset.range (B k)) fun j hj ↦
          ((hOrac k hk j (Finset.mem_range.mp hj)).memLp_oracle u).integrable one_le_two]
        have hsum_eq : ∑ j ∈ Finset.range (B k), ∫ ω, T_oracle (ξ k j ω) u ∂P =
            (B k : ℝ) • T_det u := by
          rw [Finset.sum_congr rfl fun j hj ↦
            (hOrac k hk j (Finset.mem_range.mp hj)).unbiased u, Finset.sum_const,
            Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hsum_eq, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hBk_pos.ne'), one_smul]
      change (∫ ω, ((B k : ℝ)⁻¹) • ∑ j ∈ Finset.range (B k), T_oracle (ξ k j ω) u ∂P) -
        T_det u = 0
      rw [hsum_int, sub_self]
    have hcen_lp : MemLp (fun ω ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u) 2 P :=
      (hmemLp k hk u).sub (memLp_const (T_det u))
    have hcen_sq_int : Integrable
        (fun ω ↦ ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hcen_lp.aestronglyMeasurable).mp hcen_lp
    have hortho : ∫ ω, ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u,
        T_det u - T_det v⟫_ℝ ∂P = 0 := by
      have heq := (innerSL ℝ (T_det u - T_det v)).integral_comp_comm (hcen_lp.integrable one_le_two)
      have hcomm : (fun ω ↦ ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u,
          T_det u - T_det v⟫_ℝ) =
          fun ω ↦ (innerSL ℝ (T_det u - T_det v))
            (miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u) := by
        ext ω; simp only [innerSL_apply_apply, real_inner_comm]
      rw [hcomm, heq, hTk_mean, map_zero]
    have hpt : (fun ω ↦ ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det v‖ ^ 2) =
        fun ω ↦ (‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u‖ ^ 2 +
          2 * ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u, T_det u - T_det v⟫_ℝ) +
          ‖T_det u - T_det v‖ ^ 2 := by
      ext ω
      have hdiff : miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det v =
          (miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u) + (T_det u - T_det v) := by
        abel
      rw [hdiff, norm_add_sq_real]
    have hinner_int : Integrable (fun ω ↦ ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
        T_det u, T_det u - T_det v⟫_ℝ) P := by
      simpa only [real_inner_comm, innerSL_apply_apply] using
        (innerSL ℝ (T_det u - T_det v)).integrable_comp (hcen_lp.integrable one_le_two)
    have hsum1 : Integrable (fun ω ↦
        ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u‖ ^ 2 +
          2 * ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u,
            T_det u - T_det v⟫_ℝ) P := by
      convert hcen_sq_int.add (hinner_int.const_mul 2)
    have hexpand :
        ∫ ω, ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det v‖ ^ 2 ∂P =
          (∫ ω, ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u‖ ^ 2 ∂P) +
            ‖T_det u - T_det v‖ ^ 2 := by
      rw [hpt, integral_add (f := fun ω ↦ ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
            T_det u‖ ^ 2 + 2 * ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u,
            T_det u - T_det v⟫_ℝ) (g := fun _ ↦ ‖T_det u - T_det v‖ ^ 2) hsum1 (integrable_const _),
        integral_add (f := fun ω ↦ ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u‖ ^ 2)
          (g := fun ω ↦ 2 * ⟪miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u - T_det u,
            T_det u - T_det v⟫_ℝ) hcen_sq_int (hinner_int.const_mul 2),
        integral_const_mul, hortho, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith
  · have hBk_pos : 0 < B k := hB k hk
    have hBk_ne : (B k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBk_pos.ne'
    have hdiff_lp : MemLp (fun ω ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
        miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) v) 2 P :=
      (hmemLp k hk u).sub (hmemLp k hk v)
    have hdiff_sq_int : Integrable (fun ω ↦ ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
        miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) v‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).mp hdiff_lp
    have hj_sq_int : ∀ j ∈ Finset.range (B k),
        Integrable (fun ω ↦ ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2) P := fun j hj ↦
      let hlp := ((hOrac k hk j (Finset.mem_range.mp hj)).memLp_oracle u).sub
        ((hOrac k hk j (Finset.mem_range.mp hj)).memLp_oracle v)
      (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
    have hpt : ∀ ω,
        ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
            miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) v‖ ^ 2 ≤
          ((B k : ℝ)⁻¹) *
            ∑ j ∈ Finset.range (B k), ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2 := by
      intro ω
      have heq : miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
            miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) v =
          ((B k : ℝ)⁻¹) • ∑ j ∈ Finset.range (B k),
            (T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v) := by
        simp only [miniBatchOp_def, ← smul_sub, ← Finset.sum_sub_distrib]
      have hnorm : ‖((B k : ℝ)⁻¹) • ∑ j ∈ Finset.range (B k),
            (T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v)‖ ≤
          ((B k : ℝ)⁻¹) *
            ∑ j ∈ Finset.range (B k), ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      have hsq : ‖((B k : ℝ)⁻¹) • ∑ j ∈ Finset.range (B k),
            (T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v)‖ ^ 2 ≤
          ((B k : ℝ)⁻¹) ^ 2 *
            (∑ j ∈ Finset.range (B k), ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖) ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (B k))
        (f := fun j ↦ ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖)
      rw [Finset.card_range] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ ((B k : ℝ)⁻¹) ^ 2)
      have halg : ((B k : ℝ)⁻¹) ^ 2 * ((B k : ℝ) *
            ∑ j ∈ Finset.range (B k), ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2) =
          ((B k : ℝ)⁻¹) *
            ∑ j ∈ Finset.range (B k), ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2 := by
        field_simp [hBk_ne]
      rw [heq]; exact hsq.trans (hmul.trans_eq halg)
    have hsum_int : Integrable (fun ω ↦ ((B k : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (B k), ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2) P :=
      (integrable_finsetSum (Finset.range (B k)) hj_sq_int).const_mul ((B k : ℝ)⁻¹)
    have hint_mono := integral_mono hdiff_sq_int hsum_int hpt
    rw [integral_const_mul, integral_finsetSum (Finset.range (B k)) hj_sq_int] at hint_mono
    have hterm_le : ∑ j ∈ Finset.range (B k),
        ∫ ω, ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2 ∂P ≤
        ∑ _j ∈ Finset.range (B k), ‖u - v‖ ^ 2 :=
      Finset.sum_le_sum fun j hj ↦
        (hOrac k hk j (Finset.mem_range.mp hj)).sq_nonexpansive u v
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hterm_le
    calc
      ∫ ω, ‖miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u -
          miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) v‖ ^ 2 ∂P
          ≤ ((B k : ℝ)⁻¹) * ∑ j ∈ Finset.range (B k),
              ∫ ω, ‖T_oracle (ξ k j ω) u - T_oracle (ξ k j ω) v‖ ^ 2 ∂P := hint_mono
      _ ≤ ((B k : ℝ)⁻¹) * ((B k : ℝ) * ‖u - v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hterm_le (by positivity)
      _ = ‖u - v‖ ^ 2 := by field_simp [hBk_ne]

/-- Total oracle-call bound for `cocoerciveBatchSchedule`:
$\sum_{k=0}^{N-2} B_k \le Q + N - 1$. -/
theorem sum_cocoerciveBatchSchedule_le {N : ℕ} {Q : ℝ} (hN : 2 ≤ N) (hQ : 0 < Q) :
    ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ) ≤ Q + ((N : ℝ) - 1) := by
  have hS : 0 < sNormSum N := sNormSum_pos hN
  have hterm : ∀ k ∈ Finset.range (N - 1),
      (cocoerciveBatchSchedule N Q k : ℝ) ≤
        Q * Real.sqrt (aCoeff N k) / sNormSum N + 1 := fun k _ ↦ by
    rw [cocoerciveBatchSchedule_def]; exact (Nat.ceil_lt_add_one (by positivity)).le
  calc
    ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ)
        ≤ ∑ k ∈ Finset.range (N - 1), (Q * Real.sqrt (aCoeff N k) / sNormSum N + 1) :=
      Finset.sum_le_sum hterm
    _ = (Q / sNormSum N) * (∑ k ∈ Finset.range (N - 1), Real.sqrt (aCoeff N k)) +
          ((N - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = Q + ((N : ℝ) - 1) := by
      rw [← sNormSum_def, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      field_simp [hS.ne']

/-- Weighted inverse-batch variance bound for `cocoerciveBatchSchedule`:
$\sum_{k=0}^{N-2} \frac{a_{N,k}}{B_k} \le \frac{S_N^2}{Q}$. -/
theorem sum_aCoeff_div_cocoerciveBatchSchedule_le {N : ℕ} {Q : ℝ} (hN : 2 ≤ N) (hQ : 0 < Q) :
    ∑ k ∈ Finset.range (N - 1), aCoeff N k / (cocoerciveBatchSchedule N Q k : ℝ) ≤
      (sNormSum N) ^ 2 / Q := by
  have hS : 0 < sNormSum N := sNormSum_pos hN
  have hterm : ∀ k ∈ Finset.range (N - 1),
      aCoeff N k / (cocoerciveBatchSchedule N Q k : ℝ) ≤
        (sNormSum N / Q) * Real.sqrt (aCoeff N k) := by
    intro k hk
    have hk_lt : k + 1 < N := by rw [Finset.mem_range] at hk; omega
    have ha_pos : 0 < aCoeff N k := aCoeff_pos hk_lt
    have hsqrt_pos : 0 < Real.sqrt (aCoeff N k) := Real.sqrt_pos.mpr ha_pos
    have hden_pos : 0 < Q * Real.sqrt (aCoeff N k) / sNormSum N := by positivity
    have hceil : Q * Real.sqrt (aCoeff N k) / sNormSum N ≤ (cocoerciveBatchSchedule N Q k : ℝ) := by
      rw [cocoerciveBatchSchedule_def]; exact Nat.le_ceil _
    calc
      aCoeff N k / (cocoerciveBatchSchedule N Q k : ℝ)
          ≤ aCoeff N k / (Q * Real.sqrt (aCoeff N k) / sNormSum N) :=
        div_le_div_of_nonneg_left ha_pos.le hden_pos hceil
      _ = (sNormSum N / Q) * Real.sqrt (aCoeff N k) := by
        conv_lhs => arg 1; rw [← Real.mul_self_sqrt ha_pos.le]
        field_simp [hQ.ne', hS.ne', hsqrt_pos.ne']
  calc
    ∑ k ∈ Finset.range (N - 1), aCoeff N k / (cocoerciveBatchSchedule N Q k : ℝ)
        ≤ ∑ k ∈ Finset.range (N - 1), (sNormSum N / Q) * Real.sqrt (aCoeff N k) :=
      Finset.sum_le_sum hterm
    _ = (sNormSum N / Q) * sNormSum N := by rw [← Finset.mul_sum, ← sNormSum_def]
    _ = (sNormSum N) ^ 2 / Q := by ring

private lemma sum_cocoerciveBatchSchedule_explicit_le {τ D ε : ℝ} (hε : 0 < ε) :
    let N := max 2 (Nat.ceil (4 * D / ε))
    let Q := max 1 (8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
    ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ) ≤
      2 + (Nat.ceil (4 * D / ε) : ℝ) +
        (8 * τ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2 := by
  intro N Q
  have hN : 2 ≤ N := le_max_left 2 _
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have h_sum_B := sum_cocoerciveBatchSchedule_le hN hQ_pos
  have hN_le : (N : ℝ) ≤ 2 + (Nat.ceil (4 * D / ε) : ℝ) := by
    exact_mod_cast max_le (by omega) (by omega)
  have hQ_le : Q ≤ 1 + 8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2 :=
    max_le (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hS_sq_le : (sNormSum N) ^ 2 ≤ (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2 := by
    have h1 := sNormSum_le_one_add_log hN
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le
    exact pow_le_pow_left₀ (sNormSum_pos hN).le (by linarith) 2
  have hmul := mul_le_mul_of_nonneg_left hS_sq_le (by positivity : 0 ≤ 8 * τ ^ 2 / ε ^ 2)
  have heq : 8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2 =
      (8 * τ ^ 2 / ε ^ 2) * (sNormSum N) ^ 2 := by ring
  linarith

/-- Near-optimal convergence and oracle-call complexity for `sDualOHM` with
`cocoerciveBatchSchedule` on stochastic fixed-point problems. -/
theorem cor_fixed_point {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → Ξ}
    {T_oracle : Ξ → H → H} {T_det : H → H} {x₀ xstar : H} {τ D ε : ℝ}
    (hε : 0 < ε) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D) :
    let N := max 2 (Nat.ceil (4 * D / ε))
    let Q := max 1 (8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
    let B := cocoerciveBatchSchedule N Q
    let T := fun k ω u ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u
    (∀ k < N - 1, ∀ j < B k, IsStochasticFixedPointOracle P (ξ k j) T_oracle T_det τ) →
    ProbabilityTheory.iIndepFun (fun p : (k' : Fin (N - 1)) × Fin (B k') ↦ ξ p.1 p.2) P →
    ∫ ω, ‖sDualOHM N T x₀ (N - 1) ω - T_det (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤ ε ^ 2 ∧
      (∑ k ∈ Finset.range (N - 1), (B k : ℝ)) ≤
        2 + (Nat.ceil (4 * D / ε) : ℝ) +
          (8 * τ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * D / ε) : ℝ))) ^ 2 ∧
      (∑ k ∈ Finset.range (N - 1), (B k : ℝ)) ≤
        72 * (1 + D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2) := by
  intro N Q B T hOrac hInd
  have hN : 2 ≤ N := le_max_left 2 _
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hB : ∀ k < N - 1, 1 ≤ B k := fun k hk ↦ cocoerciveBatchSchedule_pos hN (by omega) hQ_pos
  have hLip : LipschitzWith 1 T_det :=
    lipschitzWith_one_of_isStochasticFixedPointOracle (hOrac 0 (by omega) 0 (hB 0 (by omega)))
  have hthm := thm_fixed_point hN hLip hfix hD (miniBatch_satisfies_cond hB hOrac hInd) le_rfl
  have hD_nn : 0 ≤ D := (norm_nonneg (x₀ - xstar)).trans hD
  have h_term1 : 4 * D ^ 2 / (N : ℝ) ^ 2 ≤ ε ^ 2 / 4 := by
    have hN_ge : 4 * D / ε ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h4D_le : 4 * D ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN_ge
    have hsq : (4 * D) ^ 2 ≤ ((N : ℝ) * ε) ^ 2 := pow_le_pow_left₀ (by positivity) h4D_le 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_term2 : 6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * (τ ^ 2 / (B k : ℝ)) ≤
      3 * ε ^ 2 / 4 := by
    have hsum_eq : ∑ k ∈ Finset.range (N - 1), aCoeff N k * (τ ^ 2 / (B k : ℝ)) =
        τ ^ 2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k / (B k : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hQ_mul : 8 * τ ^ 2 * (sNormSum N) ^ 2 ≤ Q * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp (le_max_right 1 _)
    have h6_le : 6 * (τ ^ 2 * ((sNormSum N) ^ 2 / Q)) ≤ 3 * ε ^ 2 / 4 := by
      rw [show 6 * (τ ^ 2 * ((sNormSum N) ^ 2 / Q)) =
          (3 / 4 : ℝ) * (8 * τ ^ 2 * (sNormSum N) ^ 2) / Q by ring, div_le_iff₀ hQ_pos]
      nlinarith
    calc
      6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * (τ ^ 2 / (B k : ℝ))
          = 6 * (τ ^ 2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k / (B k : ℝ)) := by rw [hsum_eq]
      _ ≤ 6 * (τ ^ 2 * ((sNormSum N) ^ 2 / Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sum_aCoeff_div_cocoerciveBatchSchedule_le hN hQ_pos) (sq_nonneg τ)) (by norm_num)
      _ ≤ 3 * ε ^ 2 / 4 := h6_le
  have h_explicit := sum_cocoerciveBatchSchedule_explicit_le (τ := τ) (D := D) hε
  exact ⟨by linarith, h_explicit, h_explicit.trans (uniform_cocoercive_cost_le hε hD_nn)⟩

/-- First-moment (`L¹`) residual norm bound corresponding to `cor_fixed_point`. -/
theorem cor_fixed_point_norm {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → Ξ}
    {T_oracle : Ξ → H → H} {T_det : H → H} {x₀ xstar : H} {τ D ε : ℝ}
    (hε : 0 < ε) (hfix : T_det xstar = xstar) (hD : ‖x₀ - xstar‖ ≤ D) :
    let N := max 2 (Nat.ceil (4 * D / ε))
    let Q := max 1 (8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
    let B := cocoerciveBatchSchedule N Q
    let T := fun k ω u ↦ miniBatchOp T_oracle (fun j ↦ ξ k j ω) (B k) u
    (∀ k < N - 1, ∀ j < B k, IsStochasticFixedPointOracle P (ξ k j) T_oracle T_det τ) →
    ProbabilityTheory.iIndepFun (fun p : (k' : Fin (N - 1)) × Fin (B k') ↦ ξ p.1 p.2) P →
    ∫ ω, ‖sDualOHM N T x₀ (N - 1) ω - T_det (sDualOHM N T x₀ (N - 1) ω)‖ ∂P ≤ ε := by
  intro N Q B T hOrac hInd
  have hN : 2 ≤ N := le_max_left 2 _
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hB : ∀ k < N - 1, 1 ≤ B k := fun k hk ↦ cocoerciveBatchSchedule_pos hN (by omega) hQ_pos
  have hLip : LipschitzWith 1 T_det :=
    lipschitzWith_one_of_isStochasticFixedPointOracle (hOrac 0 (by omega) 0 (hB 0 (by omega)))
  have hres_lp := memLp_sDualOHM_residual hN hLip hfix (miniBatch_satisfies_cond hB hOrac hInd)
    le_rfl (x₀ := x₀)
  exact integral_norm_le_of_integral_norm_sq_le hε.le hres_lp
    (cor_fixed_point hε hfix hD hOrac hInd).1

/-- General asymptotic oracle complexity bound (`O(1 + D/ε + (τ²/ε²)(1 + log(1 + D/ε))²)`) for
`cocoerciveBatchSchedule` as `ε → 0⁺`. -/
theorem cor_fixed_point_complexity_isBigO_add_one {τ D : ℝ} (hD : 0 ≤ D) :
    (fun ε : ℝ ↦
        let N := max 2 (Nat.ceil (4 * D / ε))
        let Q := max 1 (8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
        ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ 1 + D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by
  refine Asymptotics.IsBigO.of_bound 72 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  dsimp only
  have huni := (sum_cocoerciveBatchSchedule_explicit_le (τ := τ) (D := D) hε).trans
    (uniform_cocoercive_cost_le hε hD)
  have hlog_nn : 0 ≤ Real.log (1 + D / ε) := Real.log_nonneg (by linarith [div_nonneg hD hε.le])
  have hrhs_nn : 0 ≤ 1 + D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg hrhs_nn]
  exact huni

/-- Asymptotic oracle complexity bound for `cocoerciveBatchSchedule` as `ε → 0⁺` when
`0 < D ∨ 0 < τ`. -/
theorem cor_fixed_point_complexity_isBigO {τ D : ℝ} (hD : 0 ≤ D)
    (hpos : 0 < D ∨ 0 < τ) :
    (fun ε : ℝ ↦
        let N := max 2 (Nat.ceil (4 * D / ε))
        let Q := max 1 (8 * τ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
        ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by
  refine (cor_fixed_point_complexity_isBigO_add_one (τ := τ) hD).trans
    (Asymptotics.IsBigO.of_bound 2 ?_)
  let δ : ℝ := if 0 < D then D else τ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with h
    · exact h
    · exact hpos.resolve_left h
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < δ := hε.2
  have hlog_nn : 0 ≤ Real.log (1 + D / ε) := Real.log_nonneg (by linarith [div_nonneg hD hε_pos.le])
  have h_one_le : 1 ≤ D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by
    by_cases hDp : 0 < D
    · have hδ_eq : δ = D := by simp [δ, hDp]
      have h1 : 1 ≤ D / ε := (one_le_div hε_pos).mpr (by linarith)
      have h2 : 0 ≤ (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by positivity
      linarith
    · have hδ_eq : δ = τ := by simp [δ, hDp]
      have hτ_ge : ε ≤ τ := by linarith
      have h1 : 1 ≤ τ / ε := (one_le_div hε_pos).mpr hτ_ge
      have h2 : 1 ≤ τ ^ 2 / ε ^ 2 := by
        simpa only [div_pow] using (by nlinarith : (1 : ℝ) ≤ (τ / ε) ^ 2)
      have h3 : 1 ≤ (1 + Real.log (1 + D / ε)) ^ 2 := by nlinarith
      have h4 : 1 ≤ (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by nlinarith
      have h5 : 0 ≤ D / ε := div_nonneg hD hε_pos.le
      linarith
  have hlhs_nn : 0 ≤ 1 + D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by positivity
  have hrhs_nn : 0 ≤ D / ε + (τ ^ 2 / ε ^ 2) * (1 + Real.log (1 + D / ε)) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  linarith

end FixedPoint

/-! ### Section 3.2: Stochastic Cocoercive Root-Finding -/

section CocoerciveRootFinding

/-- A stochastic oracle `F_oracle (ξ ω)` is `L`-cocoercive in expectation if `0 < L` and
$\mathbb{E}[\|F(u; \xi) - F(v; \xi)\|^2] \le L \langle F(u) - F(v), u - v \rangle$
for all `u, v : H`. -/
def IsCocoerciveInExpectation {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (ξ : Ω → Ξ) (F_oracle : Ξ → H → H) (F : H → H) (L : ℝ) : Prop :=
  0 < L ∧ ∀ u v : H,
    ∫ ω, ‖F_oracle (ξ ω) u - F_oracle (ξ ω) v‖ ^ 2 ∂P ≤ L * ⟪F u - F v, u - v⟫_ℝ

/-- Definitional equality for `IsCocoerciveInExpectation`. -/
theorem isCocoerciveInExpectation_def {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Measure Ω) (ξ : Ω → Ξ) (F_oracle : Ξ → H → H) (F : H → H) (L : ℝ) :
    IsCocoerciveInExpectation P ξ F_oracle F L =
      (0 < L ∧ ∀ u v : H,
        ∫ ω, ‖F_oracle (ξ ω) u - F_oracle (ξ ω) v‖ ^ 2 ∂P ≤ L * ⟪F u - F v, u - v⟫_ℝ) :=
  rfl

/-- Logical characterization of `IsCocoerciveInExpectation`. -/
@[simp, grind =]
theorem isCocoerciveInExpectation_iff {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {L : ℝ} :
    IsCocoerciveInExpectation P ξ F_oracle F L ↔
      0 < L ∧ ∀ u v : H,
        ∫ ω, ‖F_oracle (ξ ω) u - F_oracle (ξ ω) v‖ ^ 2 ∂P ≤ L * ⟪F u - F v, u - v⟫_ℝ :=
  Iff.rfl

/-- Under `IsCocoerciveInExpectation P ξ F_oracle F L`, the damped step oracle
`T_oracle z x = x - α • F_oracle z x` satisfies `IsStochasticFixedPointOracle` with mean
`T x = x - α • F x` and parameter `τ = α * σ` whenever `0 < α ≤ 2 / L`. -/
theorem isStochasticFixedPointOracle_of_cocoerciveInExpectation {Ω Ξ H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Ξ}
    {F_oracle : Ξ → H → H} {F : H → H} {σ L α : ℝ}
    (hOrac : IsStochasticOracle P ξ F_oracle F σ)
    (hCoco : IsCocoerciveInExpectation P ξ F_oracle F L)
    (hα0 : 0 < α) (hαL : α ≤ 2 / L) :
    IsStochasticFixedPointOracle P ξ (fun z x ↦ x - α • F_oracle z x)
      (fun x ↦ x - α • F x) (α * σ) := by
  have hL : 0 < L := hCoco.1
  refine
    { tau_nonneg := mul_nonneg hα0.le hOrac.sigma_nonneg
      meas_ξ := hOrac.meas_ξ
      jointly_meas := measurable_snd.sub (hOrac.jointly_meas.const_smul α)
      memLp_oracle := fun x ↦ (memLp_const x).sub ((hOrac.memLp_oracle x).const_smul α)
      unbiased := fun x ↦ ?_
      var_le := fun x ↦ ?_
      sq_nonexpansive := fun x y ↦ ?_ }
  · have hint : Integrable (fun ω ↦ α • F_oracle (ξ ω) x) P := by
      convert ((hOrac.memLp_oracle x).const_smul α).integrable one_le_two
    rw [integral_sub (integrable_const x) hint, integral_const, probReal_univ, one_smul,
      integral_smul, hOrac.unbiased x]
  · have hpt : (fun ω ↦ ‖(x - α • F_oracle (ξ ω) x) - (x - α • F x)‖ ^ 2) =
        fun ω ↦ α ^ 2 * ‖F_oracle (ξ ω) x - F x‖ ^ 2 := by
      ext ω
      have hdiff : (x - α • F_oracle (ξ ω) x) - (x - α • F x) =
          -(α • (F_oracle (ξ ω) x - F x)) := by rw [smul_sub]; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
    rw [hpt, integral_const_mul]
    calc
      α ^ 2 * ∫ ω, ‖F_oracle (ξ ω) x - F x‖ ^ 2 ∂P ≤ α ^ 2 * σ ^ 2 :=
        mul_le_mul_of_nonneg_left (hOrac.var_le x) (sq_nonneg α)
      _ = (α * σ) ^ 2 := by ring
  · have hdiff_lp : MemLp (fun ω ↦ F_oracle (ξ ω) x - F_oracle (ξ ω) y) 2 P :=
      (hOrac.memLp_oracle x).sub (hOrac.memLp_oracle y)
    have hdiff_int : Integrable (fun ω ↦ F_oracle (ξ ω) x - F_oracle (ξ ω) y) P :=
      hdiff_lp.integrable one_le_two
    have hdiff_sq_int : Integrable (fun ω ↦ ‖F_oracle (ξ ω) x - F_oracle (ξ ω) y‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).mp hdiff_lp
    have hinner_int : Integrable (fun ω ↦ ⟪x - y, F_oracle (ξ ω) x - F_oracle (ξ ω) y⟫_ℝ) P := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ (x - y)).integrable_comp hdiff_int
    have hpt : (fun ω ↦ ‖(x - α • F_oracle (ξ ω) x) - (y - α • F_oracle (ξ ω) y)‖ ^ 2) =
        fun ω ↦ (‖x - y‖ ^ 2 - 2 * α * ⟪x - y, F_oracle (ξ ω) x - F_oracle (ξ ω) y⟫_ℝ) +
          α ^ 2 * ‖F_oracle (ξ ω) x - F_oracle (ξ ω) y‖ ^ 2 := by
      ext ω
      have hsub : (x - α • F_oracle (ξ ω) x) - (y - α • F_oracle (ξ ω) y) =
          (x - y) - α • (F_oracle (ξ ω) x - F_oracle (ξ ω) y) := by rw [smul_sub]; abel
      rw [hsub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα0.le,
        mul_pow]
      ring
    have hinner_eq : ∫ ω, ⟪x - y, F_oracle (ξ ω) x - F_oracle (ξ ω) y⟫_ℝ ∂P =
        ⟪F x - F y, x - y⟫_ℝ := by
      have hswap := (innerSL ℝ (x - y)).integral_comp_comm hdiff_int
      change ∫ ω, (innerSL ℝ (x - y)) (F_oracle (ξ ω) x - F_oracle (ξ ω) y) ∂P = _
      rw [hswap, integral_sub ((hOrac.memLp_oracle x).integrable one_le_two)
        ((hOrac.memLp_oracle y).integrable one_le_two), hOrac.unbiased x, hOrac.unbiased y,
        innerSL_apply_apply, real_inner_comm]
    have hsub1 : Integrable (fun ω ↦ ‖x - y‖ ^ 2 -
        2 * α * ⟪x - y, F_oracle (ξ ω) x - F_oracle (ξ ω) y⟫_ℝ) P := by
      convert (integrable_const (‖x - y‖ ^ 2)).sub (hinner_int.const_mul (2 * α))
    rw [hpt, integral_add (f := fun ω ↦ ‖x - y‖ ^ 2 - 2 * α * ⟪x - y, F_oracle (ξ ω) x -
          F_oracle (ξ ω) y⟫_ℝ) (g := fun ω ↦ α ^ 2 * ‖F_oracle (ξ ω) x - F_oracle (ξ ω) y‖ ^ 2)
        hsub1 (hdiff_sq_int.const_mul (α ^ 2)),
      integral_sub (f := fun _ ↦ ‖x - y‖ ^ 2)
        (g := fun ω ↦ 2 * α * ⟪x - y, F_oracle (ξ ω) x - F_oracle (ξ ω) y⟫_ℝ)
        (integrable_const _) (hinner_int.const_mul (2 * α)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hinner_eq, integral_const_mul]
    have hcoc := mul_le_mul_of_nonneg_left (hCoco.2 x y) (sq_nonneg α)
    have hinner_nn : 0 ≤ ⟪F x - F y, x - y⟫_ℝ := by
      have h0 : 0 ≤ ∫ ω, ‖F_oracle (ξ ω) x - F_oracle (ξ ω) y‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith [hCoco.2 x y]
    have hαL1 : α ^ 2 * L ≤ 2 * α := by nlinarith [(le_div_iff₀ hL).mp hαL]
    nlinarith [hcoc, hαL1]

private lemma miniBatchOp_id_sub_smul {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]
    (F_oracle : Ξ → H → H) (ξ : ℕ → Ξ) {B : ℕ} (hB : 1 ≤ B) (α : ℝ) (x : H) :
    miniBatchOp (fun z u ↦ u - α • F_oracle z u) ξ B x =
      x - α • miniBatchOp F_oracle ξ B x := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [miniBatchOp_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    smul_sub, ← Finset.smul_sum, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
  congr 1; rw [mul_comm]

/-- General convergence bound for `sDualOHM` applied to stochastic cocoercive root-finding with
arbitrary positive mini-batch sizes `B k ≥ 1` and stepsize `0 < α ≤ 2 / L`. -/
theorem cocoercive_root_finding_bound {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → Ξ}
    {F_oracle : Ξ → H → H} {F : H → H} {x₀ xstar : H} {σ L α D : ℝ}
    {N : ℕ} {B : ℕ → ℕ}
    (hN : 2 ≤ N) (hB : ∀ k < N - 1, 1 ≤ B k) (hα0 : 0 < α) (hαL : α ≤ 2 / L)
    (hFstar : F xstar = 0) (hD : ‖x₀ - xstar‖ ≤ D)
    (hOrac : ∀ k < N - 1, ∀ j < B k, IsStochasticOracle P (ξ k j) F_oracle F σ)
    (hCoco : ∀ k < N - 1, ∀ j < B k, IsCocoerciveInExpectation P (ξ k j) F_oracle F L)
    (hInd : ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin (N - 1)) × Fin (B k') ↦ ξ p.1 p.2) P) :
    let T := fun k ω u ↦ u - α • miniBatchOp F_oracle (fun j ↦ ξ k j ω) (B k) u
    ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤
      4 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
        6 * σ ^ 2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k / (B k : ℝ) := by
  intro T
  let T_orac : Ξ → H → H := fun z x ↦ x - α • F_oracle z x
  let T_det : H → H := fun x ↦ x - α • F x
  let T' : ℕ → Ω → H → H := fun k ω u ↦ miniBatchOp T_orac (fun j ↦ ξ k j ω) (B k) u
  have hOrac' : ∀ k < N - 1, ∀ j < B k,
      IsStochasticFixedPointOracle P (ξ k j) T_orac T_det (α * σ) := fun k hk j hj ↦
    isStochasticFixedPointOracle_of_cocoerciveInExpectation
      (hOrac k hk j hj) (hCoco k hk j hj) hα0 hαL
  have hLip : LipschitzWith 1 T_det :=
    lipschitzWith_one_of_isStochasticFixedPointOracle (hOrac' 0 (by omega) 0 (hB 0 (by omega)))
  have hfix : T_det xstar = xstar := by simp [T_det, hFstar]
  have hthm := thm_fixed_point hN hLip hfix hD (miniBatch_satisfies_cond hB hOrac' hInd) le_rfl
    (x₀ := x₀)
  have htraj : ∀ ω, sDualOHM N T x₀ (N - 1) ω = sDualOHM N T' x₀ (N - 1) ω := fun ω ↦
    sDualOHM_congr fun k hk ↦ by
      ext u; exact (miniBatchOp_id_sub_smul F_oracle (fun j ↦ ξ k j ω) (hB k hk) α u).symm
  have hres_eq : (fun ω ↦ ‖sDualOHM N T' x₀ (N - 1) ω -
      T_det (sDualOHM N T' x₀ (N - 1) ω)‖ ^ 2) =
      fun ω ↦ α ^ 2 * ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 := by
    ext ω; rw [← htraj ω]
    simp only [T_det, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
  change (∫ ω, ‖sDualOHM N T' x₀ (N - 1) ω - T_det (sDualOHM N T' x₀ (N - 1) ω)‖ ^ 2 ∂P) ≤ _
    at hthm
  rw [hres_eq, integral_const_mul] at hthm
  have hsum_eq :
      6 * ∑ k ∈ Finset.range (N - 1), aCoeff N k * ((α * σ) ^ 2 / (B k : ℝ)) =
        α ^ 2 * (6 * σ ^ 2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k / (B k : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq] at hthm
  have hα_sq : 0 < α ^ 2 := sq_pos_of_pos hα0
  have hdiv := (le_div_iff₀' hα_sq).mpr hthm
  calc
    ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P
        ≤ (4 * D ^ 2 / (N : ℝ) ^ 2 +
            α ^ 2 * (6 * σ ^ 2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k / (B k : ℝ))) / α ^ 2 :=
      hdiv
    _ = 4 * D ^ 2 / (α ^ 2 * (N : ℝ) ^ 2) +
          6 * σ ^ 2 * ∑ k ∈ Finset.range (N - 1), aCoeff N k / (B k : ℝ) := by
      field_simp [hα_sq.ne']

/-- Convergence and oracle-call complexity for stochastic cocoercive root-finding via `sDualOHM`
with `α = 1 / L` and `cocoerciveBatchSchedule`. -/
theorem cocoercive_root_finding_complexity {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → Ξ}
    {F_oracle : Ξ → H → H} {F : H → H} {x₀ xstar : H} {σ L D ε : ℝ}
    (hε : 0 < ε) (hL : 0 < L) (hFstar : F xstar = 0) (hD : ‖x₀ - xstar‖ ≤ D) :
    let N := max 2 (Nat.ceil (4 * L * D / ε))
    let Q := max 1 (8 * σ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
    let B := cocoerciveBatchSchedule N Q
    let T := fun k ω u ↦ u - (1 / L) • miniBatchOp F_oracle (fun j ↦ ξ k j ω) (B k) u
    (∀ k < N - 1, ∀ j < B k, IsStochasticOracle P (ξ k j) F_oracle F σ) →
    (∀ k < N - 1, ∀ j < B k, IsCocoerciveInExpectation P (ξ k j) F_oracle F L) →
    ProbabilityTheory.iIndepFun (fun p : (k' : Fin (N - 1)) × Fin (B k') ↦ ξ p.1 p.2) P →
    ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤ ε ^ 2 ∧
      ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ∂P ≤ ε ∧
      (∑ k ∈ Finset.range (N - 1), (B k : ℝ)) ≤
        2 + (Nat.ceil (4 * L * D / ε) : ℝ) +
          (8 * σ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * L * D / ε) : ℝ))) ^ 2 ∧
      (∑ k ∈ Finset.range (N - 1), (B k : ℝ)) ≤
        72 * (1 + L * D / ε + (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2) := by
  intro N Q B T hOrac hCoco hInd
  have hα0 : 0 < (1 / L : ℝ) := by positivity
  have hαL : (1 / L : ℝ) ≤ 2 / L := by gcongr; norm_num
  let T_orac : Ξ → H → H := fun z x ↦ x - (1 / L) • F_oracle z x
  let T_det : H → H := fun x ↦ x - (1 / L) • F x
  have hεL : 0 < ε / L := div_pos hε hL
  have hN_arg : 4 * D / (ε / L) = 4 * L * D / ε := by field_simp [hL.ne', hε.ne']
  have hQ_arg : 8 * ((1 / L) * σ) ^ 2 * (sNormSum N) ^ 2 / (ε / L) ^ 2 =
      8 * σ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2 := by field_simp [hL.ne', hε.ne']
  have hN : 2 ≤ N := le_max_left 2 _
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hB : ∀ k < N - 1, 1 ≤ B k := fun k hk ↦ cocoerciveBatchSchedule_pos hN (by omega) hQ_pos
  have hfix : T_det xstar = xstar := by simp [T_det, hFstar]
  have hOrac' : ∀ k < N - 1, ∀ j < B k,
      IsStochasticFixedPointOracle P (ξ k j) T_orac T_det ((1 / L) * σ) := fun k hk j hj ↦
    isStochasticFixedPointOracle_of_cocoerciveInExpectation
      (hOrac k hk j hj) (hCoco k hk j hj) hα0 hαL
  have hfp := cor_fixed_point (P := P) (ξ := ξ) (T_oracle := T_orac) (τ := (1 / L) * σ)
    hεL hfix hD
  dsimp only at hfp
  rw [hN_arg, hQ_arg] at hfp
  obtain ⟨hl2_fp, hexp_fp, huni_fp⟩ := hfp hOrac' hInd
  let T' : ℕ → Ω → H → H := fun k ω u ↦ miniBatchOp T_orac (fun j ↦ ξ k j ω) (B k) u
  have htraj : ∀ ω, sDualOHM N T x₀ (N - 1) ω = sDualOHM N T' x₀ (N - 1) ω := fun ω ↦
    sDualOHM_congr fun k hk ↦ by
      ext u; exact (miniBatchOp_id_sub_smul F_oracle (fun j ↦ ξ k j ω) (hB k hk) (1 / L) u).symm
  have hres_sq : (fun ω ↦ ‖sDualOHM N T' x₀ (N - 1) ω -
      T_det (sDualOHM N T' x₀ (N - 1) ω)‖ ^ 2) =
      fun ω ↦ (1 / L) ^ 2 * ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 := by
    ext ω; rw [← htraj ω]
    simp only [T_det, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
  rw [hres_sq, integral_const_mul] at hl2_fp
  have hl2 : ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤ ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hl2_fp (sq_nonneg L)
    rw [← mul_assoc, show L ^ 2 * (1 / L) ^ 2 = 1 by field_simp [hL.ne'], one_mul,
      show L ^ 2 * (ε / L) ^ 2 = ε ^ 2 by field_simp [hL.ne']] at h1
    exact h1
  have hLip : LipschitzWith 1 T_det :=
    lipschitzWith_one_of_isStochasticFixedPointOracle (hOrac' 0 (by omega) 0 (hB 0 (by omega)))
  have hres_lp := memLp_sDualOHM_residual hN hLip hfix (miniBatch_satisfies_cond hB hOrac' hInd)
    le_rfl (x₀ := x₀)
  have hF_eq : (fun ω ↦ F (sDualOHM N T x₀ (N - 1) ω)) =
      fun ω ↦ L • (sDualOHM N T' x₀ (N - 1) ω - T_det (sDualOHM N T' x₀ (N - 1) ω)) := by
    ext ω; rw [← htraj ω]
    simp only [T_det, sub_sub_cancel, smul_smul, mul_one_div_cancel hL.ne', one_smul]
  have hF_lp : MemLp (fun ω ↦ F (sDualOHM N T x₀ (N - 1) ω)) 2 P := by
    rw [hF_eq]; exact hres_lp.const_smul L
  have hl1 : ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ∂P ≤ ε :=
    integral_norm_le_of_integral_norm_sq_le hε.le hF_lp hl2
  rw [show 8 * ((1 / L) * σ) ^ 2 / (ε / L) ^ 2 = 8 * σ ^ 2 / ε ^ 2 by field_simp [hL.ne', hε.ne']]
    at hexp_fp
  rw [show D / (ε / L) = L * D / ε by field_simp [hL.ne', hε.ne'],
    show ((1 / L) * σ) ^ 2 / (ε / L) ^ 2 = σ ^ 2 / ε ^ 2 by field_simp [hL.ne', hε.ne']]
    at huni_fp
  exact ⟨hl2, hl1, hexp_fp, huni_fp⟩

/-- Asymptotic oracle complexity bound (`O(1 + LD/ε + (σ²/ε²)(1 + log(1 + LD/ε))²)`) for
`cocoercive_root_finding_complexity` as `ε → 0⁺`. -/
theorem cocoercive_root_finding_complexity_isBigO_add_one {σ L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D) :
    (fun ε : ℝ ↦
        let N := max 2 (Nat.ceil (4 * L * D / ε))
        let Q := max 1 (8 * σ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
        ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ 1 + L * D / ε + (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2 := by
  refine (cor_fixed_point_complexity_isBigO_add_one (τ := σ) (mul_nonneg hL.le hD)).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [show 4 * (L * D) / ε = 4 * L * D / ε by ring]

/-- Asymptotic oracle complexity bound (`O(LD/ε + (σ²/ε²)(1 + log(1 + LD/ε))²)`) for
`cocoercive_root_finding_complexity` as `ε → 0⁺` when `0 < D ∨ 0 < σ`. -/
theorem cocoercive_root_finding_complexity_isBigO {σ L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (hpos : 0 < D ∨ 0 < σ) :
    (fun ε : ℝ ↦
        let N := max 2 (Nat.ceil (4 * L * D / ε))
        let Q := max 1 (8 * σ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
        ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ L * D / ε + (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2 := by
  refine (cor_fixed_point_complexity_isBigO (τ := σ) (mul_nonneg hL.le hD)
    (hpos.imp (fun h ↦ mul_pos hL h) id)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [show 4 * (L * D) / ε = 4 * L * D / ε by ring]

/-- Logarithmic asymptotic oracle complexity bound `O(LD/ε + (σ²/ε²) log²(LD/ε))` as `ε → 0⁺`
when `0 < L` and `0 < D`. -/
theorem cocoercive_root_finding_complexity_isBigO_log {σ L D : ℝ} (hL : 0 < L) (hD : 0 < D) :
    (fun ε : ℝ ↦
        let N := max 2 (Nat.ceil (4 * L * D / ε))
        let Q := max 1 (8 * σ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
        ∑ k ∈ Finset.range (N - 1), (cocoerciveBatchSchedule N Q k : ℝ)) =O[𝓝[>] (0 : ℝ)]
      fun ε : ℝ ↦ L * D / ε + (σ ^ 2 / ε ^ 2) * (Real.log (L * D / ε)) ^ 2 := by
  refine (cocoercive_root_finding_complexity_isBigO hL hD.le (Or.inl hD)).trans
    (Asymptotics.IsBigO.of_bound 4 ?_)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < L * D / Real.exp 2)] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hexp_le : Real.exp 2 ≤ L * D / ε := (le_div_iff₀ hε_pos).mpr (by
    calc
      Real.exp 2 * ε ≤ Real.exp 2 * (L * D / Real.exp 2) :=
        mul_le_mul_of_nonneg_left hε.2.le (Real.exp_pos 2).le
      _ = L * D := by field_simp [(Real.exp_pos 2).ne'])
  have hlog_ge : 2 ≤ Real.log (L * D / ε) := by
    have := Real.log_le_log (Real.exp_pos 2) hexp_le
    rwa [Real.log_exp] at this
  have h1_le : 1 ≤ L * D / ε := (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)] :
    (1 : ℝ) ≤ Real.exp 2).trans hexp_le
  have hlog_add_le : 1 + Real.log (1 + L * D / ε) ≤ 2 * Real.log (L * D / ε) := by
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    calc
      1 + Real.log (1 + L * D / ε) ≤ 1 + Real.log (2 * (L * D / ε)) := by
        linarith [Real.log_le_log (by positivity) (by linarith : 1 + L * D / ε ≤ 2 * (L * D / ε))]
      _ = 1 + Real.log 2 + Real.log (L * D / ε) := by
        rw [Real.log_mul zero_lt_two.ne' (by positivity)]; ring
      _ ≤ 2 * Real.log (L * D / ε) := by linarith
  have hlog1_nn : 0 ≤ 1 + Real.log (1 + L * D / ε) := by
    linarith [Real.log_nonneg (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + L * D / ε)]
  have hsq : (1 + Real.log (1 + L * D / ε)) ^ 2 ≤ 4 * (Real.log (L * D / ε)) ^ 2 := by
    have hpow := pow_le_pow_left₀ hlog1_nn hlog_add_le 2
    linarith [hpow]
  have hcomb : L * D / ε + (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2 ≤
      4 * (L * D / ε + (σ ^ 2 / ε ^ 2) * (Real.log (L * D / ε)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ σ ^ 2 / ε ^ 2)
    have hld_nn : 0 ≤ L * D / ε := by positivity
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hcomb

end CocoerciveRootFinding

/-! ### Section 5, Experiment 1: Worst-Case Affine Cocoercive Operator -/

section Experiment1

/-- Base cyclic affine operator `H(x) = (x_{d-1} - 2/√d, -x_0, ..., -x_{d-2})` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def exp1H (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if (i : ℕ) = 0 then
      x ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) one_pos⟩ - 2 / Real.sqrt d
    else
      -x ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩

/-- Definitional unfolding of `exp1H`. -/
theorem exp1H_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    exp1H d x =
      WithLp.toLp 2 fun i : Fin d ↦
        if (i : ℕ) = 0 then
          x ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) one_pos⟩ - 2 / Real.sqrt d
        else
          -x ⟨(i : ℕ) - 1, Nat.sub_lt_of_lt i.isLt⟩ :=
  rfl

/-- Evaluation of `exp1H` at coordinate `0` when `1 ≤ d`. -/
@[simp, grind =]
theorem exp1H_apply_zero {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    exp1H d x ⟨0, hd⟩ = x ⟨d - 1, Nat.sub_lt hd one_pos⟩ - 2 / Real.sqrt d := by
  simp [exp1H_def]

/-- Evaluation of `exp1H` at coordinate `k + 1` when `k + 1 < d`. -/
@[simp, grind =]
theorem exp1H_apply_succ {d k : ℕ} (hk : k + 1 < d) (x : EuclideanSpace ℝ (Fin d)) :
    exp1H d x ⟨k + 1, hk⟩ = -x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [exp1H_def]

/-- Shifted affine cocoercive operator `F(x) = H(x - s) + (x - s)` built from `exp1H`. -/
noncomputable def exp1F (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  exp1H d (x - s) + (x - s)

/-- Definitional unfolding of `exp1F`. -/
theorem exp1F_def (d : ℕ) (s x : EuclideanSpace ℝ (Fin d)) :
    exp1F d s x = exp1H d (x - s) + (x - s) :=
  rfl

/-- Coordinatewise evaluation of `exp1F` at `0` when `1 ≤ d`. -/
@[simp, grind =]
theorem exp1F_apply_zero {d : ℕ} (hd : 1 ≤ d) (s x : EuclideanSpace ℝ (Fin d)) :
    exp1F d s x ⟨0, hd⟩ =
      (x - s) ⟨d - 1, Nat.sub_lt hd one_pos⟩ - 2 / Real.sqrt d + (x - s) ⟨0, hd⟩ := by
  simp [exp1F_def]

/-- Coordinatewise evaluation of `exp1F` at `k + 1` when `k + 1 < d`. -/
@[simp, grind =]
theorem exp1F_apply_succ {d k : ℕ} (hk : k + 1 < d) (s x : EuclideanSpace ℝ (Fin d)) :
    exp1F d s x ⟨k + 1, hk⟩ = -(x - s) ⟨k, Nat.lt_of_succ_lt hk⟩ + (x - s) ⟨k + 1, hk⟩ := by
  simp [exp1F_def]

private lemma exp1H_diff_norm_sq {d : ℕ} (hd : 1 ≤ d) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖exp1H d u - exp1H d v‖ ^ 2 = ‖u - v‖ ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let w : EuclideanSpace ℝ (Fin (n + 1)) := u - v
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : ((exp1H (n + 1) u - exp1H (n + 1) v) 0) ^ 2 = (w (Fin.last n)) ^ 2 := by
    have h0' : (exp1H (n + 1) u - exp1H (n + 1) v) 0 = w (Fin.last n) := by
      change (exp1H (n + 1) u - exp1H (n + 1) v) ⟨0, hd⟩ = w ⟨n, Nat.lt_succ_self n⟩
      rw [PiLp.sub_apply, exp1H_apply_zero hd u, exp1H_apply_zero hd v]
      simp only [w, PiLp.sub_apply, Nat.succ_sub_one]
      ring
    rw [h0']
  have hsucc : ∀ k : Fin n,
      ((exp1H (n + 1) u - exp1H (n + 1) v) k.succ) ^ 2 = (w k.castSucc) ^ 2 := fun k ↦ by
    have hk' : (exp1H (n + 1) u - exp1H (n + 1) v) k.succ = -w k.castSucc := by
      change (exp1H (n + 1) u - exp1H (n + 1) v) ⟨k.1 + 1, by omega⟩ = -w ⟨k.1, by omega⟩
      rw [PiLp.sub_apply, exp1H_apply_succ (by omega) u, exp1H_apply_succ (by omega) v]
      simp only [w, PiLp.sub_apply]
      ring
    rw [hk', neg_sq]
  simp_rw [h0, hsucc]
  ring

/-- The cyclic affine operator `exp1F d s` is `(1 / 2)`-cocoercive whenever `1 ≤ d`. -/
theorem exp1F_isCocoercive {d : ℕ} (hd : 1 ≤ d) (s : EuclideanSpace ℝ (Fin d)) :
    IsCocoercive (1 / 2 : ℝ) (exp1F d s) := by
  rw [isCocoercive_iff]
  intro x y
  have hdiff : exp1F d s x - exp1F d s y = (exp1H d (x - s) - exp1H d (y - s)) + (x - y) := by
    simp only [exp1F_def]; abel
  have hA_sq : ‖exp1H d (x - s) - exp1H d (y - s)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [exp1H_diff_norm_sq hd (x - s) (y - s), show (x - s) - (y - s) = x - y by abel]
  rw [hdiff, norm_add_sq_real, hA_sq, inner_add_left, real_inner_self_eq_norm_sq]
  linarith

/-- Consequently `exp1F d s` is `2`-Lipschitz whenever `1 ≤ d`. -/
theorem exp1F_lipschitzWith {d : ℕ} (hd : 1 ≤ d) (s : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith 2 (exp1F d s) := by
  have hc := (exp1F_isCocoercive hd s).lipschitzWith (by norm_num : (0 : ℝ) < 1 / 2)
  simpa only [one_div, inv_inv, Real.toNNReal_ofNat] using hc

/-- Unique-zero characterization for `exp1F`: when `1 ≤ d`,
`exp1F d s x = 0 ↔ x = s + (1 / √d) • 1`. -/
theorem exp1F_zero_iff {d : ℕ} (hd : 1 ≤ d) (s x : EuclideanSpace ℝ (Fin d)) :
    exp1F d s x = 0 ↔
      x = s + (1 / Real.sqrt (d : ℝ)) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let xstar : EuclideanSpace ℝ (Fin d) := s + (1 / Real.sqrt (d : ℝ)) • ones
  have hxstar_sub : ∀ i : Fin d, (xstar - s) i = 1 / Real.sqrt (d : ℝ) := fun i ↦ by
    simp [xstar, ones]
  have hxstar_zero : exp1F d s xstar = 0 := by
    ext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = ⟨0, hd⟩ := Fin.ext hi0
      rw [hi_eq, exp1F_apply_zero hd, hxstar_sub, hxstar_sub]
      simp only [PiLp.zero_apply]; ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hk_lt : k + 1 < d := by omega
      have hi_eq : i = ⟨k + 1, hk_lt⟩ := Fin.ext hk
      rw [hi_eq, exp1F_apply_succ hk_lt, hxstar_sub, hxstar_sub]
      simp
  constructor
  · intro hx
    let w : EuclideanSpace ℝ (Fin d) := x - xstar
    have hw_step : ∀ k : ℕ, (hk : k + 1 < d) → w ⟨k + 1, hk⟩ = w ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      intro k hk
      have h1 : exp1F d s x ⟨k + 1, hk⟩ = 0 := by rw [hx]; simp
      have h2 : exp1F d s xstar ⟨k + 1, hk⟩ = 0 := by rw [hxstar_zero]; simp
      rw [exp1F_apply_succ hk] at h1 h2
      have hdiff : -(w ⟨k, Nat.lt_of_succ_lt hk⟩) + w ⟨k + 1, hk⟩ = 0 := by
        change -((x - xstar) ⟨k, Nat.lt_of_succ_lt hk⟩) + (x - xstar) ⟨k + 1, hk⟩ = 0
        simp only [PiLp.sub_apply] at h1 h2 ⊢; linarith
      linarith
    have hw_all : ∀ k : ℕ, (hk : k < d) → w ⟨k, hk⟩ = w ⟨0, hd⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ r ih => intro hr; exact (hw_step r hr).trans (ih (Nat.lt_of_succ_lt hr))
    have hw_last : w ⟨d - 1, Nat.sub_lt hd one_pos⟩ = -w ⟨0, hd⟩ := by
      have h1 : exp1F d s x ⟨0, hd⟩ = 0 := by rw [hx]; simp
      have h2 : exp1F d s xstar ⟨0, hd⟩ = 0 := by rw [hxstar_zero]; simp
      rw [exp1F_apply_zero hd] at h1 h2
      change (x - xstar) ⟨d - 1, Nat.sub_lt hd one_pos⟩ = -(x - xstar) ⟨0, hd⟩
      simp only [PiLp.sub_apply] at h1 h2 ⊢; linarith
    have hw0 : w ⟨0, hd⟩ = 0 := by linarith [hw_all (d - 1) (Nat.sub_lt hd one_pos)]
    have hw_zero : w = 0 := by
      ext i
      simpa only [PiLp.zero_apply] using (hw_all i.1 i.2).trans hw0
    exact sub_eq_zero.mp hw_zero
  · rintro rfl; exact hxstar_zero

/-- Scaled multivariate Gaussian noise law $\mathcal{N}(0, (\sigma^2 / d) I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def exp1NoiseMeasure (d : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z ↦ (σ / Real.sqrt (d : ℝ)) • z

/-- Definitional unfolding of `exp1NoiseMeasure`. -/
theorem exp1NoiseMeasure_def (d : ℕ) (σ : ℝ) :
    exp1NoiseMeasure d σ =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z ↦ (σ / Real.sqrt (d : ℝ)) • z :=
  rfl

/-- Probability-measure instance for `exp1NoiseMeasure d σ`. -/
instance instIsProbabilityMeasureExp1NoiseMeasure (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (exp1NoiseMeasure d σ) := by
  rw [exp1NoiseMeasure_def]; infer_instance

/-- Countable product probability space supporting i.i.d. Gaussian noise draws `(k, j) ↦ ξ_{k,j}`
for `exp1F`. -/
noncomputable def exp1OracleMeasure (d : ℕ) (σ : ℝ) :
    Measure ((ℕ × ℕ) → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦ exp1NoiseMeasure d σ

/-- Definitional unfolding of `exp1OracleMeasure`. -/
theorem exp1OracleMeasure_def (d : ℕ) (σ : ℝ) :
    exp1OracleMeasure d σ = Measure.infinitePi fun _ : ℕ × ℕ ↦ exp1NoiseMeasure d σ :=
  rfl

/-- Probability-measure instance for `exp1OracleMeasure d σ`. -/
instance instIsProbabilityMeasureExp1OracleMeasure (d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (exp1OracleMeasure d σ) := by
  rw [exp1OracleMeasure_def]; infer_instance

/-- Coordinate projection random variable `ξ k j ω = ω (k, j)` on `exp1OracleMeasure d σ`. -/
def exp1OracleRV (d k j : ℕ) (ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ω (k, j)

/-- Definitional unfolding of `exp1OracleRV`. -/
theorem exp1OracleRV_def (d k j : ℕ) (ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin d)) :
    exp1OracleRV d k j ω = ω (k, j) :=
  rfl

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = (d : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hbi : ∀ (i : Fin d) (z : EuclideanSpace ℝ (Fin d)), ⟪b i, z⟫_ℝ = z i := fun i z ↦ by
    rw [PiLp.inner_apply]; simp [b]
  have hint_sq : ∀ i : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i ↦ by
    have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪b i, z⟫_ℝ) 2
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      TauCeti.Probability.memLp_inner_stdGaussian (b i) 2 (by simp)
    have h_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2) =
        fun z ↦ ‖⟪b i, z⟫_ℝ‖ ^ 2 := by
      ext z; rw [hbi i z, Real.norm_eq_abs, sq_abs]
    rw [h_eq]
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hnorm_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) =
      fun z ↦ ∑ i : Fin d, (z i) ^ 2 := by ext z; exact EuclideanSpace.real_norm_sq_eq z
  rw [hnorm_eq, integral_finsetSum Finset.univ fun i _ ↦ hint_sq i]
  have hterm : ∀ i : Fin d,
      ∫ z : EuclideanSpace ℝ (Fin d), (z i) ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := fun i ↦ by
    have h_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i) ^ 2) =
        fun z ↦ ⟪b i, z⟫_ℝ ^ 2 := by ext z; rw [hbi i z]
    rw [h_eq, TauCeti.Probability.integral_sq_inner_stdGaussian (b i),
      b.orthonormal.norm_eq_one i, one_pow]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Every coordinate `exp1OracleRV d k j` under `exp1OracleMeasure d σ` defines an unbiased
stochastic oracle for `exp1F d s` with variance `σ^2`. -/
theorem exp1Oracle_isStochasticOracle {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    (s : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    IsStochasticOracle (exp1OracleMeasure d σ) (exp1OracleRV d k j)
      (fun z x ↦ exp1F d s x + z) (exp1F d s) σ := by
  let c : ℝ := σ / Real.sqrt (d : ℝ)
  have hc_meas : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ c • z := by fun_prop
  have hmp : MeasurePreserving (exp1OracleRV d k j)
      (exp1OracleMeasure d σ) (exp1NoiseMeasure d σ) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ exp1NoiseMeasure d σ) (k, j)
  have hξ_lp : MemLp (exp1OracleRV d k j) 2 (exp1OracleMeasure d σ) := by
    have hid_noise : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (exp1NoiseMeasure d σ) := by
      rw [exp1NoiseMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id hc_meas.aemeasurable]
      change MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ c • z) 2
        (stdGaussian (EuclideanSpace ℝ (Fin d)))
      convert (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).const_smul c
      rfl
    exact hid_noise.comp_measurePreserving hmp
  refine
    { sigma_nonneg := hσ
      meas_ξ := measurable_pi_apply (k, j)
      jointly_meas := (((exp1F_lipschitzWith hd s).continuous.measurable.comp measurable_snd).add
        measurable_fst)
      memLp_oracle := fun x ↦ (memLp_const (exp1F d s x)).add hξ_lp
      unbiased := fun x ↦ ?_
      var_le := fun x ↦ ?_ }
  · have hξ_int : Integrable (exp1OracleRV d k j) (exp1OracleMeasure d σ) :=
      hξ_lp.integrable one_le_two
    have hξ_mean : ∫ ω, exp1OracleRV d k j ω ∂(exp1OracleMeasure d σ) = 0 := by
      calc
        ∫ ω, exp1OracleRV d k j ω ∂(exp1OracleMeasure d σ)
            = ∫ y, id y ∂((exp1OracleMeasure d σ).map (exp1OracleRV d k j)) :=
          (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id).symm
        _ = ∫ y, id y ∂(exp1NoiseMeasure d σ) := by rw [hmp.map_eq]
        _ = ∫ z, c • z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          change ∫ y, id y ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z ↦ c • z) = _
          rw [integral_map hc_meas.aemeasurable aestronglyMeasurable_id]
          rfl
        _ = 0 := by rw [integral_smul, integral_id_stdGaussian, smul_zero]
    rw [integral_add (integrable_const (exp1F d s x)) hξ_int, integral_const, probReal_univ,
      one_smul, hξ_mean, add_zero]
  · have hsub : (fun ω ↦ ‖(exp1F d s x + exp1OracleRV d k j ω) - exp1F d s x‖ ^ 2) =
        fun ω ↦ ‖exp1OracleRV d k j ω‖ ^ 2 := by ext ω; rw [add_sub_cancel_left]
    have hpt : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖c • z‖ ^ 2) =
        fun z ↦ c ^ 2 * ‖z‖ ^ 2 := by ext z; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_sq_aesm : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
        AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μ := fun μ ↦
      (continuous_norm.pow 2).measurable.aestronglyMeasurable
    have hvar_eq : ∫ ω, ‖exp1OracleRV d k j ω‖ ^ 2 ∂(exp1OracleMeasure d σ) =
        c ^ 2 * (d : ℝ) := by
      calc
        ∫ ω, ‖exp1OracleRV d k j ω‖ ^ 2 ∂(exp1OracleMeasure d σ)
            = ∫ y, ‖y‖ ^ 2 ∂((exp1OracleMeasure d σ).map (exp1OracleRV d k j)) :=
          (integral_map hmp.measurable.aemeasurable (hnorm_sq_aesm _)).symm
        _ = ∫ y, ‖y‖ ^ 2 ∂(exp1NoiseMeasure d σ) := by rw [hmp.map_eq]
        _ = ∫ z, ‖c • z‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          change ∫ y, ‖y‖ ^ 2 ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z ↦ c • z) = _
          rw [integral_map hc_meas.aemeasurable (hnorm_sq_aesm _)]
        _ = c ^ 2 * (d : ℝ) := by rw [hpt, integral_const_mul, integral_norm_sq_stdGaussian d]
    rw [hsub, hvar_eq]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hcalc : c ^ 2 * (d : ℝ) = σ ^ 2 := by
      dsimp only [c]; rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
    rw [hcalc]

/-- Every coordinate `exp1OracleRV d k j` satisfies `IsCocoerciveInExpectation` with parameter
`L = 2` for `exp1F d s` whenever `1 ≤ d`. -/
theorem exp1Oracle_isCocoerciveInExpectation {d : ℕ} (hd : 1 ≤ d) (σ : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (k j : ℕ) :
    IsCocoerciveInExpectation (exp1OracleMeasure d σ) (exp1OracleRV d k j)
      (fun z x ↦ exp1F d s x + z) (exp1F d s) 2 := by
  refine ⟨by norm_num, fun u v ↦ ?_⟩
  have hsub : (fun ω ↦ ‖(exp1F d s u + exp1OracleRV d k j ω) -
      (exp1F d s v + exp1OracleRV d k j ω)‖ ^ 2) =
      fun _ ↦ ‖exp1F d s u - exp1F d s v‖ ^ 2 := by ext ω; rw [add_sub_add_right_eq_sub]
  rw [hsub, integral_const, probReal_univ, one_smul]
  linarith [exp1F_isCocoercive hd s u v]

/-- Mutual independence of all coordinate draws `exp1OracleRV d p.1 p.2` across `(k', j)` under
`exp1OracleMeasure d σ`. -/
theorem exp1Oracle_iIndepFun (d : ℕ) (σ : ℝ) (N_outer : ℕ) (B : ℕ → ℕ) :
    ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin N_outer) × Fin (B k') ↦ exp1OracleRV d p.1 p.2)
      (exp1OracleMeasure d σ) := by
  have hall : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ ↦ fun ω : (ℕ × ℕ) → EuclideanSpace ℝ (Fin d) ↦ ω p)
      (exp1OracleMeasure d σ) := by
    simpa only [exp1OracleMeasure_def] using
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ × ℕ ↦ exp1NoiseMeasure d σ)
  refine hall.precomp (g := fun p : (k' : Fin N_outer) × Fin (B k') ↦ ((p.1 : ℕ), (p.2 : ℕ))) ?_
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
  simp only [Prod.mk.injEq] at h
  have hk' : k₁ = k₂ := Fin.ext h.1
  subst hk'
  have hj' : j₁ = j₂ := Fin.ext h.2
  subst hj'
  rfl

/-- Concrete instantiation of `cocoercive_root_finding_complexity` for `exp1F` with `d = 1001`,
`σ = 2`, `x₀ = 0`, `L = 2`, and `α = 1 / 2`. -/
theorem exp1_root_finding_complexity (s : EuclideanSpace ℝ (Fin 1001)) {ε : ℝ} (hε : 0 < ε) :
    let d : ℕ := 1001
    let σ : ℝ := 2
    let L : ℝ := 2
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let D : ℝ := ‖s‖ + 1
    let N := max 2 (Nat.ceil (4 * L * D / ε))
    let Q := max 1 (8 * σ ^ 2 * (sNormSum N) ^ 2 / ε ^ 2)
    let B := cocoerciveBatchSchedule N Q
    let F := exp1F d s
    let F_oracle := fun z x ↦ F x + z
    let P := exp1OracleMeasure d σ
    let ξ := exp1OracleRV d
    let T := fun k ω u ↦ u - (1 / L) • miniBatchOp F_oracle (fun j ↦ ξ k j ω) (B k) u
    ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ^ 2 ∂P ≤ ε ^ 2 ∧
      ∫ ω, ‖F (sDualOHM N T x₀ (N - 1) ω)‖ ∂P ≤ ε ∧
      (∑ k ∈ Finset.range (N - 1), (B k : ℝ)) ≤
        2 + (Nat.ceil (4 * L * D / ε) : ℝ) +
          (8 * σ ^ 2 / ε ^ 2) * (1 + Real.log (2 + (Nat.ceil (4 * L * D / ε) : ℝ))) ^ 2 ∧
      (∑ k ∈ Finset.range (N - 1), (B k : ℝ)) ≤
        72 * (1 + L * D / ε + (σ ^ 2 / ε ^ 2) * (1 + Real.log (1 + L * D / ε)) ^ 2) := by
  intro d σ L x₀ D N Q B F F_oracle P ξ T
  have hd : 1 ≤ d := by norm_num [d]
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let xstar : EuclideanSpace ℝ (Fin d) := s + (1 / Real.sqrt (d : ℝ)) • ones
  have hFstar : F xstar = 0 := (exp1F_zero_iff hd s xstar).mpr rfl
  have hones_norm : ‖(1 / Real.sqrt (d : ℝ)) • ones‖ = 1 := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hsq : ‖(1 / Real.sqrt (d : ℝ)) • ones‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ i : Fin d, (((1 / Real.sqrt (d : ℝ)) • ones) i) ^ 2 = 1 / (d : ℝ) := fun i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, ones, mul_one]
        rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']
    nlinarith [norm_nonneg ((1 / Real.sqrt (d : ℝ)) • ones)]
  have hD : ‖x₀ - xstar‖ ≤ D := by
    calc
      ‖x₀ - xstar‖ = ‖-xstar‖ := by simp [x₀]
      _ = ‖xstar‖ := norm_neg xstar
      _ ≤ ‖s‖ + ‖(1 / Real.sqrt (d : ℝ)) • ones‖ := norm_add_le s _
      _ = D := by rw [hones_norm]
  exact cocoercive_root_finding_complexity hε (by norm_num [L]) hFstar hD
    (fun k _ j _ ↦ exp1Oracle_isStochasticOracle hd (by norm_num [σ]) s k j)
    (fun k _ j _ ↦ exp1Oracle_isCocoerciveInExpectation hd σ s k j)
    (exp1Oracle_iIndepFun d σ (N - 1) B)

end Experiment1

end Papers.arxiv_2609_36033
