module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason LaRuez, Brendan Rooney, "Preferential
   Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs", arXiv:2608.09788,
   https://arxiv.org/abs/2608.09788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2608_09788.DegreeDistribution
public import Papers.arxiv_2608_09788.MasterEquation
public import Papers.arxiv_2608_09788.Model
public import Papers.arxiv_2608_09788.Simpliciality

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# End-to-End Integration for Generalized Preferential Attachment in Hypergraphs

This module integrates the dynamical strong law of large numbers and discrete-time mean-field
approximate master equation (AME) from `MasterEquation`, the closed-form stationary hyperdegree
distribution and power-law tail analysis from `DegreeDistribution`, the hypergraph simpliciality
framework from `Simpliciality`, and the timestamped evolution, backward extraction, nonlinear
preferential attachment (NLPA), and null-model transformations from `Model`, establishing the
main mathematical claims of LaRuez and Rooney (`arXiv:2608.09788`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_09788.meanFieldAME_tendsto_stationaryDist`: combines discrete-time
  mean-field AME convergence with the closed-form `stationaryDist`, `stationaryCCDF`,
  `\xi`-parametrization, power-law exponent `\gamma > 2`, tail asymptotics, probability
  normalization, and finite mean hyperdegree `1 / p`.
* `Papers.arxiv_2608_09788.theorem_main_stochastic_ae`,
  `Papers.arxiv_2608_09788.theorem_main_infinitePi_ae`: end-to-end stochastic integration uniting
  almost sure SLLN convergence of `|V_t| / t`, `D_t / t`, and `|V_t| / D_t` with almost sure
  mean-field AME convergence to `stationaryDist (E[X] / E[Y])`.
* `Papers.arxiv_2608_09788.universality_of_mean_ratio`: universality theorem showing that any two
  joint step laws `(Q₁, Q₂)` sharing `E_{Q₁}[X] / E_{Q₁}[Y] = E_{Q₂}[X] / E_{Q₂}[Y] \in (0, 1)`
  yield identical power-law exponents, stationary degree distributions, CCDFs, and a.s. limiting
  mean-field trajectories regardless of distributional shape.
* `Papers.arxiv_2608_09788.meanFieldAME_tendsto_boundary`: dynamical limit in the `p = 1`
  boundary regime showing concentration of `meanFieldAME` at degree `1`.
* `Papers.arxiv_2608_09788.tendsto_nlpaProb_nhdsWithin_zero`,
  `Papers.arxiv_2608_09788.nlpaSubsetPMF_zero_toMeasure`,
  `Papers.arxiv_2608_09788.nlpaSubsetPMF_one_apply`,
  `Papers.arxiv_2608_09788.empiricalDegreeDist_swapNodeBetweenEdges`: small-`\alpha` uniform
  limit of NLPA and null-model identifications.
* `Papers.arxiv_2608_09788.TimestampedHypergraph.backwardExtract_isolated_iff`,
  `Papers.arxiv_2608_09788.TimestampedHypergraph.fittedRatio_eq_empirical_mean_ratio`:
  backward-stepping isolation characterization and sample-mean ratio formula.
* `Papers.arxiv_2608_09788.twoPointStepPMF`, `witness_universality_nonvacuous`,
  `witness_sampleEvolution_stationary`: concrete intended-domain witnesses.

## Source correspondence

* `Simpliciality_Hypergraphs.tex`:
  Theorem 1, Corollary 1, Remark 1, Section 3.3, Section 4,
  Section 5.2, Section 5.3, Section 7, Appendix A, and Appendix B.

## Formalization Notes

See `Papers/arxiv_2608_09788/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Hypergraph

namespace Papers.arxiv_2608_09788

/-! ### End-to-End Theorem 1, Corollary 1, and Universality -/

section MainTheoremIntegration

/-- **End-to-end discrete mean-field theorem and CCDF integration**: given positive limiting step
expectations `0 < Xbar < Ybar`, step inputs `x t → Xbar`, `y t → Ybar`, and cumulative growth
`V t / t → Xbar`, `D t / t → Ybar`, the discrete-time mean-field trajectory `meanFieldAME`
converges pointwise at every hyperdegree `d` to `stationaryDist (Xbar / Ybar) d`, together with
the stationary recursion, power-law exponent `> 2`, power-law tail asymptotics for `P` and `CCDF`,
probability normalization, finite mean hyperdegree `1 / p`, and the `\xi`-parametrization. -/
theorem meanFieldAME_tendsto_stationaryDist (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (Xbar Ybar : ℝ)
    (hXpos : 0 < Xbar) (hXY : Xbar < Ybar)
    (hx : Tendsto x atTop (𝓝 Xbar)) (hy : Tendsto y atTop (𝓝 Ybar))
    (hV : Tendsto (fun t : ℕ ↦ V t / (t : ℝ)) atTop (𝓝 Xbar))
    (hD : Tendsto (fun t : ℕ ↦ D t / (t : ℝ)) atTop (𝓝 Ybar)) :
    let p := Xbar / Ybar
    (∀ d : ℕ, Tendsto (fun t ↦ meanFieldAME x y V D P₀ t d) atTop (𝓝 (stationaryDist p d))) ∧
      SatisfiesStationaryRecursion p (stationaryDist p) ∧
      2 < powerLawExponent p ∧
      Tendsto (fun d : ℕ ↦ stationaryDist p d / (d : ℝ) ^ (-powerLawExponent p)) atTop
        (𝓝 (Real.Gamma (1 / (1 - p) + 1) / (1 - p))) ∧
      HasSum (stationaryDist p) 1 ∧
      HasSum (fun d : ℕ ↦ (d : ℝ) * stationaryDist p d) (1 / p) ∧
      (∀ d : ℕ, stationaryCCDF p d = ∑' k : ℕ, stationaryDist p (d + 1 + k)) ∧
      Tendsto (fun d : ℕ ↦ stationaryCCDF p d / (d : ℝ) ^ (-(1 / (1 - p)))) atTop
        (𝓝 (Real.Gamma (1 / (1 - p) + 1))) ∧
      (∀ d : ℕ, stationaryDist p d = stationaryDistXi (Ybar / (Ybar - Xbar)) d) := by
  intro p
  have hYpos : 0 < Ybar := hXpos.trans hXY
  have hp0 : 0 < p := div_pos hXpos hYpos
  have hp1 : p < 1 := (div_lt_one hYpos).2 hXY
  have hrec := stationaryDist_satisfiesRecursion hp1
  have hrec' := (satisfiesStationaryRecursion_iff p (stationaryDist p)).1 hrec
  refine ⟨meanFieldAME_tendsto x y V D P₀ (stationaryDist p) Xbar Ybar
      hXpos hXY hx hy hV hD hrec'.1 hrec'.2,
    hrec, powerLawExponent_gt_two hp0 hp1, tendsto_stationaryDist_div_rpow hp1,
    hasSum_stationaryDist_one hp1, hasSum_mul_stationaryDist hp0 hp1,
    stationaryCCDF_eq_tsum_tail hp1, tendsto_stationaryCCDF_div_rpow hp1,
    stationaryDist_eq_stationaryDistXi_of_means hXpos hXY⟩

/-- **Stochastic end-to-end integration on any measure space `(Ω, μ)`**:
for pairwise independent identically distributed `(X_t)` and `(Y_t)` with finite expectations
`0 < E[X_0] < E[Y_0]` (forcing `μ` to be a probability measure), almost every sample path
satisfies `|V_t| / t → E[X_0]`, `D_t / t → E[Y_0]`, `|V_t| / D_t → p = E[X_0] / E[Y_0]`, and
convergence of the mean-field trajectory `meanFieldAME` driven by the step expectations
`t ↦ E[X_t], E[Y_t]` and empirical cumulative counts `(V_t(ω), D_t(ω))` to `stationaryDist p`.
-/
theorem theorem_main_stochastic_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℕ) (P₀ : ℕ → ℝ)
    (hXint : Integrable (fun ω ↦ (X 0 ω : ℝ)) μ)
    (hXind : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hYint : Integrable (fun ω ↦ (Y 0 ω : ℝ)) μ)
    (hYind : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hXpos : 0 < ∫ ω', (X 0 ω' : ℝ) ∂μ)
    (hXY : ∫ ω', (X 0 ω' : ℝ) ∂μ < ∫ ω', (Y 0 ω' : ℝ) ∂μ) :
    let Xbar := ∫ ω', (X 0 ω' : ℝ) ∂μ
    let Ybar := ∫ ω', (Y 0 ω' : ℝ) ∂μ
    let p := Xbar / Ybar
    let x := fun t : ℕ ↦ ∫ ω', (X t ω' : ℝ) ∂μ
    let y := fun t : ℕ ↦ ∫ ω', (Y t ω' : ℝ) ∂μ
    (∀ᵐ ω ∂μ,
      Tendsto (fun t : ℕ ↦ (cumVerts X t ω : ℝ) / t) atTop (𝓝 Xbar) ∧
      Tendsto (fun t : ℕ ↦ (cumDegree Y t ω : ℝ) / t) atTop (𝓝 Ybar) ∧
      Tendsto (fun t : ℕ ↦ (cumVerts X t ω : ℝ) / (cumDegree Y t ω : ℝ)) atTop (𝓝 p) ∧
      ∀ d : ℕ, Tendsto (fun t ↦
        meanFieldAME x y (fun s ↦ (cumVerts X s ω : ℝ))
          (fun s ↦ (cumDegree Y s ω : ℝ)) P₀ t d) atTop (𝓝 (stationaryDist p d))) ∧
      2 < powerLawExponent p ∧
      HasSum (stationaryDist p) 1 ∧
      HasSum (fun d : ℕ ↦ (d : ℝ) * stationaryDist p d) (1 / p) := by
  intro Xbar Ybar p x y
  have hYpos : 0 < Ybar := hXpos.trans hXY
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hx_eq : x = fun _ ↦ Xbar := funext fun t ↦ ((hXid t).comp hmeas).integral_eq
  have hy_eq : y = fun _ ↦ Ybar := funext fun t ↦ ((hYid t).comp hmeas).integral_eq
  have hx : Tendsto x atTop (𝓝 Xbar) := by rw [hx_eq]; exact tendsto_const_nhds
  have hy : Tendsto y atTop (𝓝 Ybar) := by rw [hy_eq]; exact tendsto_const_nhds
  have hV_ae := tendsto_cumVerts_div_nat_ae μ X hXint hXind hXid
  have hD_ae := tendsto_cumDegree_div_nat_ae μ Y hYint hYind hYid
  have hVD_ae := tendsto_cumVerts_div_cumDegree_ae μ X Y hXint hXind hXid hYint hYind hYid hYpos
  have hp0 : 0 < p := div_pos hXpos hYpos
  have hp1 : p < 1 := (div_lt_one hYpos).2 hXY
  have hAE : ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℕ ↦ (cumVerts X t ω : ℝ) / t) atTop (𝓝 Xbar) ∧
      Tendsto (fun t : ℕ ↦ (cumDegree Y t ω : ℝ) / t) atTop (𝓝 Ybar) ∧
      Tendsto (fun t : ℕ ↦ (cumVerts X t ω : ℝ) / (cumDegree Y t ω : ℝ)) atTop (𝓝 p) ∧
      ∀ d : ℕ, Tendsto (fun t ↦
        meanFieldAME x y (fun s ↦ (cumVerts X s ω : ℝ))
          (fun s ↦ (cumDegree Y s ω : ℝ)) P₀ t d) atTop (𝓝 (stationaryDist p d)) := by
    filter_upwards [hV_ae, hD_ae, hVD_ae] with ω hωV hωD hωVD
    have hmain := meanFieldAME_tendsto_stationaryDist x y (fun s ↦ (cumVerts X s ω : ℝ))
      (fun s ↦ (cumDegree Y s ω : ℝ)) P₀ Xbar Ybar hXpos hXY hx hy hωV hωD
    exact ⟨hωV, hωD, hωVD, hmain.1⟩
  exact ⟨hAE, powerLawExponent_gt_two hp0 hp1, hasSum_stationaryDist_one hp1,
    hasSum_mul_stationaryDist hp0 hp1⟩

private lemma theorem_main_infinitePi_ae_aux (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q]
    (P₀ : ℕ → ℝ) (Xbar Ybar : ℝ)
    (hXeq : Xbar = ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q)
    (hYeq : Ybar = ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q)
    (hXint : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ)) Q)
    (hYint : Integrable (fun xy : ℕ × ℕ ↦ (xy.2 : ℝ)) Q)
    (hXpos : 0 < Xbar) (hXY : Xbar < Ybar) :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) / t) atTop (𝓝 Xbar) ∧
      Tendsto (fun t : ℕ ↦ (cumDegree (fun i x ↦ (x i).2) t ω : ℝ) / t) atTop (𝓝 Ybar) ∧
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) /
        (cumDegree (fun i x ↦ (x i).2) t ω : ℝ)) atTop (𝓝 (Xbar / Ybar)) ∧
      ∀ d : ℕ, Tendsto (fun t ↦
        meanFieldAME (fun _ ↦ Xbar) (fun _ ↦ Ybar)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀ t d)
        atTop (𝓝 (stationaryDist (Xbar / Ybar) d))) ∧
      SatisfiesStationaryRecursion (Xbar / Ybar) (stationaryDist (Xbar / Ybar)) ∧
      2 < powerLawExponent (Xbar / Ybar) ∧
      Tendsto (fun d : ℕ ↦ stationaryDist (Xbar / Ybar) d /
        (d : ℝ) ^ (-powerLawExponent (Xbar / Ybar))) atTop
        (𝓝 (Real.Gamma (1 / (1 - Xbar / Ybar) + 1) / (1 - Xbar / Ybar))) ∧
      HasSum (stationaryDist (Xbar / Ybar)) 1 ∧
      HasSum (fun d : ℕ ↦ (d : ℝ) * stationaryDist (Xbar / Ybar) d) (1 / (Xbar / Ybar)) ∧
      (∀ d : ℕ, stationaryCCDF (Xbar / Ybar) d =
        ∑' k : ℕ, stationaryDist (Xbar / Ybar) (d + 1 + k)) ∧
      Tendsto (fun d : ℕ ↦ stationaryCCDF (Xbar / Ybar) d /
        (d : ℝ) ^ (-(1 / (1 - Xbar / Ybar)))) atTop
        (𝓝 (Real.Gamma (1 / (1 - Xbar / Ybar) + 1))) ∧
      (∀ d : ℕ, stationaryDist (Xbar / Ybar) d =
        stationaryDistXi (Ybar / (Ybar - Xbar)) d) := by
  have hYpos : 0 < Ybar := hXpos.trans hXY
  have hp0 : 0 < Xbar / Ybar := div_pos hXpos hYpos
  have hp1 : Xbar / Ybar < 1 := (div_lt_one hYpos).2 hXY
  have hrec := stationaryDist_satisfiesRecursion hp1
  have hrec' :=
    (satisfiesStationaryRecursion_iff (Xbar / Ybar) (stationaryDist (Xbar / Ybar))).1 hrec
  have hV_ae := tendsto_cumVerts_div_nat_infinitePi_ae Q hXint
  have hD_ae := tendsto_cumDegree_div_nat_infinitePi_ae Q hYint
  have hVD_ae := tendsto_cumVerts_div_cumDegree_infinitePi_ae Q hXint hYint (hYeq ▸ hYpos)
  rw [← hXeq] at hV_ae
  rw [← hYeq] at hD_ae
  rw [← hXeq, ← hYeq] at hVD_ae
  have hAE : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) / t) atTop (𝓝 Xbar) ∧
      Tendsto (fun t : ℕ ↦ (cumDegree (fun i x ↦ (x i).2) t ω : ℝ) / t) atTop (𝓝 Ybar) ∧
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) /
        (cumDegree (fun i x ↦ (x i).2) t ω : ℝ)) atTop (𝓝 (Xbar / Ybar)) ∧
      ∀ d : ℕ, Tendsto (fun t ↦
        meanFieldAME (fun _ ↦ Xbar) (fun _ ↦ Ybar)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀ t d)
        atTop (𝓝 (stationaryDist (Xbar / Ybar) d)) := by
    filter_upwards [hV_ae, hD_ae, hVD_ae] with ω hωV hωD hωVD
    exact ⟨hωV, hωD, hωVD, meanFieldAME_tendsto (fun _ ↦ Xbar) (fun _ ↦ Ybar)
      (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
      (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ))
      P₀ (stationaryDist (Xbar / Ybar)) Xbar Ybar hXpos hXY
      tendsto_const_nhds tendsto_const_nhds hωV hωD hrec'.1 hrec'.2⟩
  exact ⟨hAE, hrec, powerLawExponent_gt_two hp0 hp1, tendsto_stationaryDist_div_rpow hp1,
    hasSum_stationaryDist_one hp1, hasSum_mul_stationaryDist hp0 hp1,
    stationaryCCDF_eq_tsum_tail hp1, tendsto_stationaryCCDF_div_rpow hp1,
    stationaryDist_eq_stationaryDistXi_of_means hXpos hXY⟩

/-- **Canonical product-measure end-to-end theorem**: for any integrable joint step probability
law `Q` on `ℕ × ℕ` with `0 < E_Q[X] < E_Q[Y]`, on the i.i.d. product space
`Measure.infinitePi (fun _ : ℕ ↦ Q)` almost every sample path satisfies SLLN convergence and
mean-field AME convergence to `stationaryDist (E_Q[X] / E_Q[Y])`. -/
theorem theorem_main_infinitePi_ae (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q] (P₀ : ℕ → ℝ)
    (hXint : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ)) Q)
    (hYint : Integrable (fun xy : ℕ × ℕ ↦ (xy.2 : ℝ)) Q)
    (hXpos : 0 < ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q)
    (hXY : ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q < ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q) :
    let Xbar := ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q
    let Ybar := ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q
    let p := Xbar / Ybar
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) / t) atTop (𝓝 Xbar) ∧
      Tendsto (fun t : ℕ ↦ (cumDegree (fun i x ↦ (x i).2) t ω : ℝ) / t) atTop (𝓝 Ybar) ∧
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) /
        (cumDegree (fun i x ↦ (x i).2) t ω : ℝ)) atTop (𝓝 p) ∧
      ∀ d : ℕ, Tendsto (fun t : ℕ ↦
        meanFieldAME (fun _ ↦ Xbar) (fun _ ↦ Ybar)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀ t d)
        atTop (𝓝 (stationaryDist p d))) ∧
      SatisfiesStationaryRecursion p (stationaryDist p) ∧
      2 < powerLawExponent p ∧
      Tendsto (fun d : ℕ ↦ stationaryDist p d / (d : ℝ) ^ (-powerLawExponent p)) atTop
        (𝓝 (Real.Gamma (1 / (1 - p) + 1) / (1 - p))) ∧
      HasSum (stationaryDist p) 1 ∧
      HasSum (fun d : ℕ ↦ (d : ℝ) * stationaryDist p d) (1 / p) ∧
      (∀ d : ℕ, stationaryCCDF p d = ∑' k : ℕ, stationaryDist p (d + 1 + k)) ∧
      Tendsto (fun d : ℕ ↦ stationaryCCDF p d / (d : ℝ) ^ (-(1 / (1 - p)))) atTop
        (𝓝 (Real.Gamma (1 / (1 - p) + 1))) ∧
      (∀ d : ℕ, stationaryDist p d = stationaryDistXi (Ybar / (Ybar - Xbar)) d) :=
  theorem_main_infinitePi_ae_aux Q P₀ _ _ rfl rfl hXint hYint hXpos hXY

/-- **Universality theorem**: any two joint step probability distributions `Q₁, Q₂` on `ℕ × ℕ`
with `0 < E_{Qᵢ}[X] < E_{Qᵢ}[Y]` sharing the same mean ratio
`p = E_{Q₁}[X] / E_{Q₁}[Y] = E_{Q₂}[X] / E_{Q₂}[Y]` yield identical power-law exponents,
stationary degree distributions, CCDFs, `\xi`-parameterizations, and almost sure limiting
mean-field AME trajectories on their respective canonical product spaces `Measure.infinitePi`. -/
theorem universality_of_mean_ratio (Q₁ Q₂ : Measure (ℕ × ℕ))
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (P₀₁ P₀₂ : ℕ → ℝ)
    (hX1_int : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ)) Q₁)
    (hY1_int : Integrable (fun xy : ℕ × ℕ ↦ (xy.2 : ℝ)) Q₁)
    (hX2_int : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ)) Q₂)
    (hY2_int : Integrable (fun xy : ℕ × ℕ ↦ (xy.2 : ℝ)) Q₂)
    (hX1_pos : 0 < ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁)
    (hXY1 : ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁ < ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₁)
    (hX2_pos : 0 < ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂)
    (hXY2 : ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂ < ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₂)
    (hratio : (∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁) / (∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₁) =
      (∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂) / (∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₂)) :
    let Xbar₁ := ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁
    let Ybar₁ := ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₁
    let Xbar₂ := ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂
    let Ybar₂ := ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₂
    let p := Xbar₁ / Ybar₁
    powerLawExponent (Xbar₁ / Ybar₁) = powerLawExponent (Xbar₂ / Ybar₂) ∧
      stationaryDist (Xbar₁ / Ybar₁) = stationaryDist (Xbar₂ / Ybar₂) ∧
      stationaryCCDF (Xbar₁ / Ybar₁) = stationaryCCDF (Xbar₂ / Ybar₂) ∧
      stationaryDistXi (Ybar₁ / (Ybar₁ - Xbar₁)) =
        stationaryDistXi (Ybar₂ / (Ybar₂ - Xbar₂)) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₁), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
        meanFieldAME (fun _ ↦ Xbar₁) (fun _ ↦ Ybar₁)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀₁ t d)
        atTop (𝓝 (stationaryDist p d))) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₂), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
        meanFieldAME (fun _ ↦ Xbar₂) (fun _ ↦ Ybar₂)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀₂ t d)
        atTop (𝓝 (stationaryDist p d))) := by
  intro Xbar₁ Ybar₁ Xbar₂ Ybar₂ p
  have h1 := theorem_main_infinitePi_ae Q₁ P₀₁ hX1_int hY1_int hX1_pos hXY1
  have h2 := theorem_main_infinitePi_ae Q₂ P₀₂ hX2_int hY2_int hX2_pos hXY2
  have hxi : stationaryDistXi (Ybar₁ / (Ybar₁ - Xbar₁)) =
      stationaryDistXi (Ybar₂ / (Ybar₂ - Xbar₂)) := by
    ext d
    rw [← stationaryDist_eq_stationaryDistXi_of_means hX1_pos hXY1 d,
      ← stationaryDist_eq_stationaryDistXi_of_means hX2_pos hXY2 d, hratio]
  have hAE1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₁), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
      meanFieldAME (fun _ ↦ Xbar₁) (fun _ ↦ Ybar₁)
        (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
        (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀₁ t d)
      atTop (𝓝 (stationaryDist p d)) := by
    filter_upwards [h1.1] with ω hω
    exact hω.2.2.2
  have hAE2 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₂), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
      meanFieldAME (fun _ ↦ Xbar₂) (fun _ ↦ Ybar₂)
        (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
        (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀₂ t d)
      atTop (𝓝 (stationaryDist p d)) := by
    filter_upwards [h2.1] with ω hω
    change ∀ d : ℕ, Tendsto (fun t : ℕ ↦
      meanFieldAME (fun _ ↦ Xbar₂) (fun _ ↦ Ybar₂)
        (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
        (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ)) P₀₂ t d)
      atTop (𝓝 (stationaryDist (Xbar₁ / Ybar₁) d))
    rw [hratio]
    exact hω.2.2.2
  exact ⟨congrArg powerLawExponent hratio, congrArg stationaryDist hratio,
    congrArg stationaryCCDF hratio, hxi, hAE1, hAE2⟩

end MainTheoremIntegration

/-! ### Boundary Limit, Small-Exponent Uniform Attachment, and Fitting Bridges -/

section BoundaryNLPAAndFitting

private lemma tendsto_div_add_one_of_div_nat {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun t : ℕ ↦ f t / (t : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ f t / ((t : ℝ) + 1)) atTop (𝓝 L) := by
  have hmul : Tendsto (fun t : ℕ ↦ (f t / (t : ℝ)) * ((t : ℝ) / ((t : ℝ) + 1))) atTop
      (𝓝 (L * 1)) :=
    hf.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  field_simp [Nat.cast_ne_zero.2 ht]

/-- **Dynamical boundary theorem (`p = 1`)**: when `y t = x t` eventually, `x t → Xbar > 0`, and
`V t / t → Xbar`, the discrete mean-field trajectory `meanFieldAME x y V D P₀ t d` converges to
the degenerate point mass `if d = 1 then 1 else 0`. -/
theorem meanFieldAME_tendsto_boundary (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (Xbar : ℝ)
    (hXpos : 0 < Xbar) (hx : Tendsto x atTop (𝓝 Xbar)) (hy_eq : ∀ᶠ t in atTop, y t = x t)
    (hV : Tendsto (fun t : ℕ ↦ V t / (t : ℝ)) atTop (𝓝 Xbar)) :
    ∀ d : ℕ, Tendsto (fun t ↦ meanFieldAME x y V D P₀ t d) atTop
      (𝓝 (if d = 1 then (1 : ℝ) else 0)) := by
  have hV_ev_pos : ∀ᶠ t in atTop, 0 < V t := by
    have hV_pos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < V t / (t : ℝ) :=
      hV.eventually (lt_mem_nhds hXpos)
    filter_upwards [hV_pos, eventually_ne_atTop 0] with t ht ht0
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht0)
    exact (div_pos_iff_of_pos_right ht_pos).1 ht
  have hxnext : Tendsto (fun t : ℕ ↦ x (t + 1)) atTop (𝓝 Xbar) :=
    (tendsto_add_atTop_iff_nat 1).2 hx
  have hxnext_ev_pos : ∀ᶠ t in atTop, 0 < x (t + 1) :=
    hxnext.eventually (lt_mem_nhds hXpos)
  have hV_add_x : Tendsto (fun t : ℕ ↦ (V t + x (t + 1)) / ((t : ℝ) + 1)) atTop (𝓝 Xbar) := by
    have h1 := tendsto_div_add_one_of_div_nat hV
    have h2 : Tendsto (fun t : ℕ ↦ x (t + 1) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        hxnext.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [add_div, add_zero] using h1.add h2
  intro d
  cases d with
  | zero =>
    simp [meanFieldAME_zero_deg]
  | succ k =>
    let d := k + 1
    have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le k)
    let u : ℕ → ℝ := fun t ↦ meanFieldAME x y V D P₀ t d
    let a : ℕ → ℝ := fun t ↦ x (t + 1) / (V t + x (t + 1))
    let b : ℕ → ℝ := fun _ ↦ if d = 1 then (1 : ℝ) else 0
    have hrec : ∀ᶠ t in atTop, u (t + 1) = (1 - a t) * u t + a t * b t := by
      filter_upwards [hy_eq, hV_ev_pos, hxnext_ev_pos] with t hyt hVt hxt
      have hVxt : V t + x (t + 1) ≠ 0 := by linarith
      change meanFieldAME x y V D P₀ (t + 1) d =
        (1 - x (t + 1) / (V t + x (t + 1))) * meanFieldAME x y V D P₀ t d +
          (x (t + 1) / (V t + x (t + 1))) * (if d = 1 then (1 : ℝ) else 0)
      rw [meanFieldAME_succ_time, ameAvgStep_of_pos _ _ _ _ _ _ hd, hyt]
      simp only [sub_self, mul_zero, zero_mul, zero_div, sub_zero, zero_add, one_mul]
      rw [one_sub_div hVxt, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      split_ifs <;> ring
    have ha_scaled : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * a t) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun t : ℕ ↦ x (t + 1) / ((V t + x (t + 1)) / ((t : ℝ) + 1)))
          atTop (𝓝 (Xbar / Xbar)) :=
        hxnext.div hV_add_x hXpos.ne'
      rw [div_self hXpos.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards with t
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      dsimp [a]
      field_simp [ht1]
    have hc : ∃ c > 0, ∀ᶠ t : ℕ in atTop, c / ((t : ℝ) + 1) ≤ a t := by
      refine ⟨1 / 2, by norm_num, ?_⟩
      filter_upwards [ha_scaled.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with t ht
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      exact (div_le_iff₀' ht1).2 ht.le
    have ha1 : ∀ᶠ t in atTop, a t ≤ 1 := by
      filter_upwards [hV_ev_pos, hxnext_ev_pos] with t hVt hxt
      dsimp [a]
      rw [div_le_one (by linarith)]
      linarith
    exact tendsto_of_affine_contraction_harmonic u a b (if d = 1 then 1 else 0)
      hrec hc ha1 tendsto_const_nhds

/-- **Uniform attachment limit as `α → 0` (and `α → 0⁺`)**: when every vertex of `M.verts` has
positive degree, `nlpaProb α M u → 1 / #M.verts` for every `u ∈ M.verts`. -/
theorem tendsto_nlpaProb_nhds_zero {V E : Type*} [DecidableEq V] (M : MultiHypergraph V E)
    (hdeg : ∀ v ∈ M.verts, 0 < M.degree v) {u : V} (hu : u ∈ M.verts) :
    Tendsto (fun α : ℝ ↦ nlpaProb α M u) (𝓝 (0 : ℝ)) (𝓝 (1 / (#M.verts : ℝ))) := by
  have hnum : Tendsto (fun α : ℝ ↦ (M.degree u : ℝ) ^ α) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hne : (M.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u hu).ne'
    simpa only [Real.rpow_zero] using (Real.continuousAt_const_rpow hne (b := (0 : ℝ))).tendsto
  have hden : Tendsto (fun α : ℝ ↦ nlpaTotalWeight α M) (𝓝 (0 : ℝ)) (𝓝 (#M.verts : ℝ)) := by
    have hterm : ∀ v ∈ M.verts, Tendsto (fun α : ℝ ↦ (M.degree v : ℝ) ^ α) (𝓝 (0 : ℝ)) (𝓝 1) := by
      intro v hv
      have hne : (M.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg v hv).ne'
      simpa only [Real.rpow_zero] using (Real.continuousAt_const_rpow hne (b := (0 : ℝ))).tendsto
    have hsum := tendsto_finsetSum M.verts hterm
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    refine hsum.congr fun α ↦ ?_
    rw [nlpaTotalWeight_def]
  have hpos_verts : (#M.verts : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨u, hu⟩).ne'
  refine (hnum.div hden hpos_verts).congr fun α ↦ ?_
  change (M.degree u : ℝ) ^ α / nlpaTotalWeight α M = nlpaProb α M u
  rw [nlpaProb_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]

/-- **Right-hand uniform attachment limit `α → 0⁺`** for `nlpaProb`. -/
theorem tendsto_nlpaProb_nhdsWithin_zero {V E : Type*} [DecidableEq V]
    (M : MultiHypergraph V E) (hdeg : ∀ v ∈ M.verts, 0 < M.degree v) {u : V}
    (hu : u ∈ M.verts) :
    Tendsto (fun α : ℝ ↦ nlpaProb α M u) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (#M.verts : ℝ))) :=
  (tendsto_nlpaProb_nhds_zero M hdeg hu).mono_left nhdsWithin_le_nhds

/-- **Right-hand uniform attachment limit `α → 0⁺` along `H.prefixMulti t`**: every active vertex
in `H.prefixMulti t` has positive degree automatically, so `nlpaProb α (H.prefixMulti t) u`
converges to `1 / #(H.prefixMulti t).verts` as `α → 0⁺`. -/
theorem TimestampedHypergraph.tendsto_nlpaProb_prefixMulti_nhdsWithin_zero {V : Type*} {T : ℕ}
    [DecidableEq V] (H : TimestampedHypergraph V T) (t : ℕ) {u : V}
    (hu : u ∈ (H.prefixMulti t).verts) :
    Tendsto (fun α : ℝ ↦ nlpaProb α (H.prefixMulti t) u) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (#(H.prefixMulti t).verts : ℝ))) :=
  tendsto_nlpaProb_nhdsWithin_zero (H.prefixMulti t)
    (fun _ hv ↦ TimestampedHypergraph.prefixMulti_degree_pos_of_mem hv) hu

/-- **Null Model 1 identification**: at `α = 0`, the measure induced by `nlpaSubsetPMF 0 M k htot`
coincides with the uniform distribution `Measure.uniformOfFinset (M.verts.powersetCard k)`. -/
theorem nlpaSubsetPMF_zero_toMeasure {V E : Type*} [DecidableEq V]
    [MeasurableSpace (Finset V)] (M : MultiHypergraph V E) (k : ℕ)
    (htot : 0 < totalSubsetWeight 0 M k) :
    (nlpaSubsetPMF 0 M k htot).toMeasure = Measure.uniformOfFinset (M.verts.powersetCard k) := by
  have hw0 : ∀ S : Finset V, subsetAttachmentWeight 0 M S = 1 := fun S ↦ by
    rw [subsetAttachmentWeight_def]
    simp only [Real.rpow_zero, Finset.prod_const_one]
  have htot_eq : totalSubsetWeight 0 M k = (#(M.verts.powersetCard k) : ℝ) := by
    rw [totalSubsetWeight_def]
    simp only [subsetAttachmentWeight_def, Real.rpow_zero, Finset.prod_const_one,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  ext t ht
  rw [(nlpaSubsetPMF 0 M k htot).toMeasure_apply_eq_toOuterMeasure_apply ht,
    PMF.toOuterMeasure_apply, Measure.uniformOfFinset, sum_apply]
  have htsum : (∑' x : Finset V, t.indicator (nlpaSubsetPMF 0 M k htot) x) =
      ∑ x ∈ M.verts.powersetCard k, t.indicator (nlpaSubsetPMF 0 M k htot) x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp [Set.indicator, nlpaSubsetPMF_apply, hx]
  rw [htsum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x ht]
  have hcard_pos : 0 < #(M.verts.powersetCard k) :=
    Finset.card_pos.mpr ⟨x, hx⟩
  by_cases hxt : x ∈ t
  · rw [Set.indicator_of_mem hxt, Set.indicator_of_mem hxt, Pi.one_apply, mul_one,
      nlpaSubsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hx), hw0 x, htot_eq,
      one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hcard_pos), ENNReal.ofReal_natCast]
  · simp only [Set.indicator_of_notMem hxt, mul_zero]

/-- **Without-replacement uniform limit `α → 0⁺`**: when every vertex of `M.verts` has positive
degree and `k ≤ #M.verts`, the probability of each `k`-subset `S ∈ M.verts.powersetCard k`
under `nlpaSubsetPMF α M k` converges to `1 / (#M.verts).choose k` as `α → 0⁺`. -/
theorem tendsto_nlpaSubsetPMF_nhdsWithin_zero {V E : Type*} [DecidableEq V]
    (M : MultiHypergraph V E) (hdeg : ∀ v ∈ M.verts, 0 < M.degree v)
    {k : ℕ} (hk : k ≤ #M.verts) {S : Finset V} (hS : S ∈ M.verts.powersetCard k) :
    Tendsto (fun α : ℝ ↦
      (nlpaSubsetPMF α M k (totalSubsetWeight_pos_of_le_card_verts α M hdeg hk) S).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / ((#M.verts).choose k : ℝ))) := by
  have hsub : ∀ A : Finset V, A ⊆ M.verts →
      Tendsto (fun α : ℝ ↦ subsetAttachmentWeight α M A) (𝓝 (0 : ℝ)) (𝓝 1) := by
    intro A hA
    have hprod : Tendsto (fun α : ℝ ↦ ∏ u ∈ A, (M.degree u : ℝ) ^ α) (𝓝 (0 : ℝ))
        (𝓝 (∏ _u ∈ A, (1 : ℝ))) := by
      refine tendsto_finsetProd A fun u hu ↦ ?_
      have hne : (M.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg u (hA hu)).ne'
      simpa only [Real.rpow_zero] using (Real.continuousAt_const_rpow hne (b := (0 : ℝ))).tendsto
    simp only [Finset.prod_const_one] at hprod
    refine hprod.congr fun α ↦ ?_
    rw [subsetAttachmentWeight_def]
  have hnum : Tendsto (fun α : ℝ ↦ subsetAttachmentWeight α M S) (𝓝 (0 : ℝ)) (𝓝 1) :=
    hsub S (Finset.mem_powersetCard.mp hS).1
  have hden : Tendsto (fun α : ℝ ↦ totalSubsetWeight α M k) (𝓝 (0 : ℝ))
      (𝓝 ((#M.verts).choose k : ℝ)) := by
    have hsum : Tendsto (fun α : ℝ ↦ ∑ A ∈ M.verts.powersetCard k, subsetAttachmentWeight α M A)
        (𝓝 (0 : ℝ)) (𝓝 (∑ _A ∈ M.verts.powersetCard k, (1 : ℝ))) :=
      tendsto_finsetSum _ fun A hA ↦ hsub A (Finset.mem_powersetCard.mp hA).1
    simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one] at hsum
    refine hsum.congr fun α ↦ ?_
    rw [totalSubsetWeight_def]
  have hch_ne : ((#M.verts).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hdiv : Tendsto (fun α : ℝ ↦ subsetAttachmentWeight α M S / totalSubsetWeight α M k)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / ((#M.verts).choose k : ℝ))) :=
    (hnum.div hden hch_ne).mono_left nhdsWithin_le_nhds
  refine hdiv.congr fun α ↦ ?_
  have htot := totalSubsetWeight_pos_of_le_card_verts α M hdeg hk
  change subsetAttachmentWeight α M S / totalSubsetWeight α M k =
    ((nlpaSubsetPMF α M k htot) S).toReal
  rw [nlpaSubsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hS),
    ENNReal.toReal_ofReal (div_nonneg (subsetAttachmentWeight_nonneg α M S) htot.le)]

/-- **Null Model 2 evaluation (`α = 1`)**: `nlpaSubsetPMF 1 M k htot` weights each `k`-element
subset `S` proportionally to the product of its empirical vertex hyperdegrees `∏ u ∈ S, d(u)`. -/
theorem nlpaSubsetPMF_one_apply {V E : Type*} [DecidableEq V] (M : MultiHypergraph V E)
    (k : ℕ) (htot : 0 < totalSubsetWeight 1 M k) {S : Finset V}
    (hS : S ∈ M.verts.powersetCard k) :
    nlpaSubsetPMF 1 M k htot S =
      ENNReal.ofReal ((∏ u ∈ S, (M.degree u : ℝ)) /
        ∑ A ∈ M.verts.powersetCard k, ∏ u ∈ A, (M.degree u : ℝ)) := by
  have hw1 : ∀ A : Finset V, subsetAttachmentWeight 1 M A = ∏ u ∈ A, (M.degree u : ℝ) := by
    intro A
    rw [subsetAttachmentWeight_def]
    exact Finset.prod_congr rfl fun u _ ↦ Real.rpow_one _
  rw [nlpaSubsetPMF_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hS), hw1 S,
    totalSubsetWeight_def]
  congr 2
  exact Finset.sum_congr rfl fun A _ ↦ hw1 A

/-- **Null Model 3 empirical degree-distribution invariance**: swapping one node between two
same-sized hyperedges leaves the entire empirical hyperdegree distribution invariant. -/
theorem empiricalDegreeDist_swapNodeBetweenEdges {V E : Type*} [DecidableEq V]
    (M : MultiHypergraph V E) (e₁ e₂ : E) (u v : V) (d : ℕ) :
    empiricalDegreeDist (swapNodeBetweenEdges M e₁ e₂ u v) d = empiricalDegreeDist M d := by
  simp only [empiricalDegreeDist_def, swapNodeBetweenEdges_verts, swapNodeBetweenEdges_degree]

/-- One-step degree increment in `H.prefixMulti (t.val + 1)` for `v ∈ H.edge t`. -/
theorem TimestampedHypergraph.degree_prefixMulti_succ_of_mem {V : Type*} {T : ℕ}
    (H : TimestampedHypergraph V T) (t : Fin T) {v : V} (hv : v ∈ H.edge t) :
    (H.prefixMulti (t.val + 1)).degree v = (H.prefixMulti t.val).degree v + 1 := by
  classical
  have hinc : (H.prefixMulti (t.val + 1)).incEdges v =
      insert t ((H.prefixMulti t.val).incEdges v) := by
    ext i
    simp only [TimestampedHypergraph.mem_prefixMulti_incEdges_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hvi⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact Or.inr ⟨hlt, hvi⟩
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | ⟨hlt, hvi⟩)
      · exact ⟨Nat.lt_succ_self _, hv⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hvi⟩
  have hnot : t ∉ (H.prefixMulti t.val).incEdges v := fun hm ↦
    Nat.lt_irrefl _ (TimestampedHypergraph.mem_prefixMulti_incEdges_iff.mp hm).1
  rw [MultiHypergraph.degree_def, hinc, Finset.card_insert_of_notMem hnot,
    MultiHypergraph.degree_def]

/-- **Backward-stepping isolation characterization**: removing edge `t` from `H.prefixMulti (t + 1)`
leaves `v ∈ H.edge t` isolated (degree `0` in `H.prefixMulti t`, equivalently absent from
`(H.prefixMulti t).verts`) if and only if `(H.prefixMulti (t + 1)).degree v = 1`. -/
theorem TimestampedHypergraph.backwardExtract_isolated_iff {V : Type*} {T : ℕ}
    (H : TimestampedHypergraph V T) (t : Fin T) {v : V} (hv : v ∈ H.edge t) :
    (H.prefixMulti (t.val + 1)).degree v = 1 ↔
      (H.prefixMulti t.val).degree v = 0 ∧ v ∉ (H.prefixMulti t.val).verts := by
  rw [H.degree_prefixMulti_succ_of_mem t hv, Nat.succ_inj]
  refine ⟨fun h0 ↦ ⟨h0, fun hmem ↦ (TimestampedHypergraph.prefixMulti_degree_pos_of_mem hmem).ne'
      h0⟩, fun h ↦ h.1⟩

/-- `backwardExtract` equivalently counts the vertices of `H.edge t` left isolated in
`H.prefixMulti t.val`. -/
theorem TimestampedHypergraph.backwardExtract_eq_card_isolated {V : Type*} {T : ℕ}
    (H : TimestampedHypergraph V T) (t : Fin T) :
    H.backwardExtract t =
      (#((H.edge t).filter (fun v ↦ (H.prefixMulti t.val).degree v = 0)), #(H.edge t)) := by
  rw [TimestampedHypergraph.backwardExtract_def]
  refine Prod.ext (congrArg Finset.card (Finset.ext fun v ↦ ?_)) rfl
  simp only [Finset.mem_filter]
  exact and_congr_right fun hv ↦
    ⟨fun h1 ↦ ((H.backwardExtract_isolated_iff t hv).1 h1).1,
     fun h0 ↦ by rw [H.degree_prefixMulti_succ_of_mem t hv, h0]⟩

/-- **Sample-mean ratio identity**: for `0 < T`, `H.fittedRatio` equals the ratio of the sample
mean of backward-extracted new-node counts `X_t` to the sample mean of edge sizes `Y_t`. -/
theorem TimestampedHypergraph.fittedRatio_eq_empirical_mean_ratio {V : Type*} {T : ℕ}
    (H : TimestampedHypergraph V T) (hT : 0 < T) :
    H.fittedRatio =
      ((∑ t : Fin T, ((H.backwardExtract t).1 : ℝ)) / (T : ℝ)) /
        ((∑ t : Fin T, ((H.backwardExtract t).2 : ℝ)) / (T : ℝ)) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [TimestampedHypergraph.fittedRatio_def, Nat.cast_sum, Nat.cast_sum,
    div_div_div_cancel_right₀ hT_ne]

end BoundaryNLPAAndFitting

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- Fair Bernoulli probability mass function on `Bool` taking values `true` and `false` with
equal weight `1 / 2`. -/
def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fintype.sum_bool, ENNReal.add_halves])

/-- Two-point probability mass function on `ℕ × ℕ` taking values `a` and `b` with equal
probability `1 / 2`. -/
def twoPointStepPMF (a b : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  fairCoinPMF.map (fun t : Bool ↦ if t then a else b)

/-- Definitional unfolding of `twoPointStepPMF`. -/
lemma twoPointStepPMF_def (a b : ℕ × ℕ) :
    twoPointStepPMF a b = fairCoinPMF.map (fun t : Bool ↦ if t then a else b) := rfl

/-- Any real-valued function on `ℕ × ℕ` is integrable against `(twoPointStepPMF a b).toMeasure`,
with expectation `(g a + g b) / 2`. -/
theorem twoPointStepPMF_integrable_and_integral (a b : ℕ × ℕ) (g : ℕ × ℕ → ℝ) :
    Integrable g (twoPointStepPMF a b).toMeasure ∧
      ∫ xy : ℕ × ℕ, g xy ∂(twoPointStepPMF a b).toMeasure = (g a + g b) / 2 := by
  let f : Bool → ℕ × ℕ := fun t ↦ if t then a else b
  have hf : Measurable f := Measurable.of_discrete
  have hmeas_eq : (twoPointStepPMF a b).toMeasure = Measure.map f fairCoinPMF.toMeasure := by
    rw [twoPointStepPMF_def, ← PMF.toMeasure_map f fairCoinPMF hf]
  have hg_aesm : AEStronglyMeasurable g (Measure.map f fairCoinPMF.toMeasure) :=
    (Measurable.of_discrete (f := g)).aestronglyMeasurable
  have hint_bool : Integrable (g ∘ f) fairCoinPMF.toMeasure := Integrable.of_finite
  have hint : Integrable g (twoPointStepPMF a b).toMeasure := by
    rw [hmeas_eq]
    exact (integrable_map_measure hg_aesm hf.aemeasurable).mpr hint_bool
  have hval : ∫ xy : ℕ × ℕ, g xy ∂(twoPointStepPMF a b).toMeasure = (g a + g b) / 2 := by
    rw [hmeas_eq, integral_map hf.aemeasurable hg_aesm, PMF.integral_eq_sum]
    simp only [Fintype.sum_bool, smul_eq_mul, f, fairCoinPMF, PMF.ofFintype_apply,
      Bool.false_eq_true, ite_true, ite_false, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ring
  exact ⟨hint, hval⟩

/-- Membership in the support of `twoPointStepPMF a b`. -/
theorem mem_support_twoPointStepPMF_iff (a b xy : ℕ × ℕ) :
    xy ∈ (twoPointStepPMF a b).support ↔ xy = a ∨ xy = b := by
  rw [twoPointStepPMF_def, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨t, _, rfl⟩
    cases t
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨true, by simp [fairCoinPMF], rfl⟩
    · exact ⟨false, by simp [fairCoinPMF], rfl⟩

/-- **Intended-domain universality witness**: two genuinely distinct realistic hypergraph step laws
`Q₁ = twoPointStepPMF (1, 3) (2, 4)` and `Q₂ = twoPointStepPMF (0, 7) (6, 7)` (every support
element `(x, y)` satisfies `2 ≤ y` and `x ≤ y`) have the same mean ratio `p = 3 / 7 ∈ (0, 1)`,
power-law exponent `γ = 11 / 4 > 2`, and almost sure limiting mean-field AME distribution
`stationaryDist (3 / 7)` on their canonical `Measure.infinitePi` spaces. -/
theorem witness_universality_nonvacuous :
    let Q₁ := (twoPointStepPMF (1, 3) (2, 4)).toMeasure
    let Q₂ := (twoPointStepPMF (0, 7) (6, 7)).toMeasure
    twoPointStepPMF (1, 3) (2, 4) ≠ twoPointStepPMF (0, 7) (6, 7) ∧
      (∀ xy ∈ (twoPointStepPMF (1, 3) (2, 4)).support, 2 ≤ xy.2 ∧ xy.1 ≤ xy.2) ∧
      (∀ xy ∈ (twoPointStepPMF (0, 7) (6, 7)).support, 2 ≤ xy.2 ∧ xy.1 ≤ xy.2) ∧
      (∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁) / (∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₁) = 3 / 7 ∧
      (∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂) / (∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₂) = 3 / 7 ∧
      powerLawExponent (3 / 7) = 11 / 4 ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₁), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
        meanFieldAME (fun _ ↦ 3 / 2) (fun _ ↦ 7 / 2)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ))
          (fun d ↦ if d = 1 then 1 else 0) t d)
        atTop (𝓝 (stationaryDist (3 / 7) d))) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₂), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
        meanFieldAME (fun _ ↦ 3) (fun _ ↦ 7)
          (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
          (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ))
          (fun d ↦ if d = 1 then 1 else 0) t d)
        atTop (𝓝 (stationaryDist (3 / 7) d))) := by
  intro Q₁ Q₂
  obtain ⟨hX1_int, hX1_val⟩ := twoPointStepPMF_integrable_and_integral (1, 3) (2, 4) (fun z ↦ z.1)
  obtain ⟨hY1_int, hY1_val⟩ := twoPointStepPMF_integrable_and_integral (1, 3) (2, 4) (fun z ↦ z.2)
  obtain ⟨hX2_int, hX2_val⟩ := twoPointStepPMF_integrable_and_integral (0, 7) (6, 7) (fun z ↦ z.1)
  obtain ⟨hY2_int, hY2_val⟩ := twoPointStepPMF_integrable_and_integral (0, 7) (6, 7) (fun z ↦ z.2)
  have hX1_eq : ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁ = 3 / 2 := by
    dsimp [Q₁]; rw [hX1_val]; norm_num
  have hY1_eq : ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₁ = 7 / 2 := by
    dsimp [Q₁]; rw [hY1_val]; norm_num
  have hX2_eq : ∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂ = 3 := by
    dsimp [Q₂]; rw [hX2_val]; norm_num
  have hY2_eq : ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₂ = 7 := by
    dsimp [Q₂]; rw [hY2_val]; norm_num
  have hr1 : (∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₁) / (∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₁) = 3 / 7 := by
    rw [hX1_eq, hY1_eq]; norm_num
  have hr2 : (∫ xy : ℕ × ℕ, (xy.1 : ℝ) ∂Q₂) / (∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q₂) = 3 / 7 := by
    rw [hX2_eq, hY2_eq]
  have huniv := universality_of_mean_ratio Q₁ Q₂ (fun d ↦ if d = 1 then 1 else 0)
    (fun d ↦ if d = 1 then 1 else 0) hX1_int hY1_int hX2_int hY2_int
    (by rw [hX1_eq]; norm_num) (by rw [hX1_eq, hY1_eq]; norm_num)
    (by rw [hX2_eq]; norm_num) (by rw [hX2_eq, hY2_eq]; norm_num) (hr1.trans hr2.symm)
  have hne : twoPointStepPMF (1, 3) (2, 4) ≠ twoPointStepPMF (0, 7) (6, 7) := by
    intro h
    have hmem : (1, 3) ∈ (twoPointStepPMF (0, 7) (6, 7)).support := by
      rw [← h, mem_support_twoPointStepPMF_iff]; exact Or.inl rfl
    rw [mem_support_twoPointStepPMF_iff] at hmem
    simp only [Prod.mk.injEq] at hmem
    omega
  have hsupp1 : ∀ xy ∈ (twoPointStepPMF (1, 3) (2, 4)).support, 2 ≤ xy.2 ∧ xy.1 ≤ xy.2 := by
    intro xy hxy
    rw [mem_support_twoPointStepPMF_iff] at hxy
    rcases hxy with rfl | rfl <;> decide
  have hsupp2 : ∀ xy ∈ (twoPointStepPMF (0, 7) (6, 7)).support, 2 ≤ xy.2 ∧ xy.1 ≤ xy.2 := by
    intro xy hxy
    rw [mem_support_twoPointStepPMF_iff] at hxy
    rcases hxy with rfl | rfl <;> decide
  have hpow : powerLawExponent (3 / 7) = 11 / 4 := by
    rw [powerLawExponent_def]; norm_num
  have hAE1 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₁), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
      meanFieldAME (fun _ ↦ 3 / 2) (fun _ ↦ 7 / 2)
        (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
        (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ))
        (fun d ↦ if d = 1 then 1 else 0) t d)
      atTop (𝓝 (stationaryDist (3 / 7) d)) := by
    have h := huniv.2.2.2.2.1
    rw [hX1_eq, hY1_eq] at h
    have hratio1 : ((3 / 2 : ℝ) / (7 / 2 : ℝ)) = 3 / 7 := by norm_num
    rwa [hratio1] at h
  have hAE2 : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q₂), ∀ d : ℕ, Tendsto (fun t : ℕ ↦
      meanFieldAME (fun _ ↦ 3) (fun _ ↦ 7)
        (fun s ↦ (cumVerts (fun i x ↦ (x i).1) s ω : ℝ))
        (fun s ↦ (cumDegree (fun i x ↦ (x i).2) s ω : ℝ))
        (fun d ↦ if d = 1 then 1 else 0) t d)
      atTop (𝓝 (stationaryDist (3 / 7) d)) := by
    have h := huniv.2.2.2.2.2
    rw [hX1_eq, hY1_eq, hX2_eq, hY2_eq] at h
    have hratio1 : ((3 / 2 : ℝ) / (7 / 2 : ℝ)) = 3 / 7 := by norm_num
    rwa [hratio1] at h
  exact ⟨hne, hsupp1, hsupp2, hr1, hr2, hpow, hAE1, hAE2⟩

/-- **Bridge from finite empirical evolution to analytical Theorem 1**: evaluating
`sampleEvolution` gives `p̂ = 4 / 9 ∈ (0, 1)`, power-law exponent `14 / 5 > 2`, normalized
`stationaryDist (4 / 9)` with finite mean hyperdegree `9 / 4`, and `stationaryDist (4 / 9) 1 =
9 / 14`. -/
theorem witness_sampleEvolution_stationary :
    let p := sampleEvolution.fittedRatio
    p = 4 / 9 ∧ 0 < p ∧ p < 1 ∧
      powerLawExponent p = 14 / 5 ∧
      stationaryDist p 1 = 9 / 14 ∧
      stationaryCCDF p 1 = 5 / 14 ∧
      HasSum (stationaryDist p) 1 ∧
      HasSum (fun d : ℕ ↦ (d : ℝ) * stationaryDist p d) (9 / 4) ∧
      landrySimplicialFraction sampleEvolution.toHypergraph = 0 := by
  intro p
  have hp : p = 4 / 9 := sampleEvolution_spec.2.2.2.1
  have hp0 : 0 < p := by rw [hp]; norm_num
  have hp1 : p < 1 := by rw [hp]; norm_num
  have hmean : 1 / p = 9 / 4 := by rw [hp]; norm_num
  have hcard_all : ∀ t : Fin 3, (sampleEvolution.edge t).card = 3 := by
    intro t
    have hbe : (sampleEvolution.backwardExtract t).2 = 3 := by
      fin_cases t
      · exact congrArg Prod.snd sampleEvolution_spec.1
      · exact congrArg Prod.snd sampleEvolution_spec.2.1
      · exact congrArg Prod.snd sampleEvolution_spec.2.2.1
    simpa [TimestampedHypergraph.backwardExtract_snd, TimestampedHypergraph.edgeSize_def] using hbe
  have hlandry : landrySimplicialFraction sampleEvolution.toHypergraph = 0 := by
    rw [TimestampedHypergraph.toHypergraph_eq_hypergraphOfFinsets,
      landrySimplicialFraction_hypergraphOfFinsets]
    have hnum : ((Finset.univ.image sampleEvolution.edge).filter
        (fun s ↦ 3 ≤ s.card ∧ dpDownwardClosed 2
          (Finset.univ.image sampleEvolution.edge) s = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs ⟨_, hdp⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
      have hcard : (sampleEvolution.edge t).card = 3 := hcard_all t
      have hdc := (dpDownwardClosed_eq_true_iff 2
        (Finset.univ.image sampleEvolution.edge) (sampleEvolution.edge t)).mp hdp
      obtain ⟨e, he_sub, he_card⟩ :=
        Finset.exists_subset_card_eq (by omega : 2 ≤ (sampleEvolution.edge t).card)
      have he_mem := hdc.2 (e : Set (Fin 5)) e.finite_toSet
        (by rw [Set.ncard_coe_finset, he_card]) (Finset.coe_subset.mpr he_sub)
      obtain ⟨u, hu_img, hue⟩ := mem_edgeSet_hypergraphOfFinsets_iff.mp he_mem
      obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hu_img
      have hu_eq : sampleEvolution.edge t' = e := Finset.coe_injective hue
      have hce : (sampleEvolution.edge t').card = e.card := congrArg Finset.card hu_eq
      have hcard_t' : (sampleEvolution.edge t').card = 3 := hcard_all t'
      omega
    rw [hnum]
    norm_num
  refine ⟨hp, hp0, hp1, ?_, ?_, ?_, hasSum_stationaryDist_one hp1, ?_, hlandry⟩
  · rw [hp, powerLawExponent_def]; norm_num
  · rw [stationaryDist_one hp1, hp]; norm_num
  · rw [stationaryCCDF_one hp1, hp]; norm_num
  · rw [← hmean]; exact hasSum_mul_stationaryDist hp0 hp1

end IntendedDomainWitnesses

end Papers.arxiv_2608_09788
