module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Andreis, Luca Avena, Rajat Subhra
   Hazra, Elena Matteini, "Inhomogeneous random graphs: how heavy tails reshape connectivity",
   arXiv:2610.29564, https://arxiv.org/abs/2610.29564v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2610_29564.Model
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Expected Degree Asymptotics, Mixed-Poisson Limit, and Scale-Free Tail

This module formalizes the explicit edge-probability moment formulas, expected degree asymptotics,
mixed-Poisson convergence in distribution of a typical vertex degree, and scale-free power-law tail
of the limiting degree distribution for the inhomogeneous random graph model
$\mathbb{G}_n(\alpha, \varepsilon)$ under standard Lean axioms.

## Main declarations

- **Edge-probability moments**: `Papers.arxiv_2610_29564.condEdgeProbMoment`,
  `Papers.arxiv_2610_29564.edgeProbMoment`, `Papers.arxiv_2610_29564.avgEdgeProb`,
  `Papers.arxiv_2610_29564.modelLaw_real_adj`,
  `Papers.arxiv_2610_29564.integral_adj_modelLaw`.
- **Explicit moment formulas and erratum repair**:
  `Papers.arxiv_2610_29564.condEdgeProbMoment_eq`,
  `Papers.arxiv_2610_29564.edgeProbMoment_eq_of_le_one`,
  `Papers.arxiv_2610_29564.edgeProbMoment_eq_one_of_one_le`,
  `Papers.arxiv_2610_29564.edgeProbMoment_eq`,
  `Papers.arxiv_2610_29564.condEdgeProbMoment_one_eq`,
  `Papers.arxiv_2610_29564.avgEdgeProb_eq`,
  `Papers.arxiv_2610_29564.erratum_avgEdgeProb_gt_one_counterexample`.
- **Expected degree and asymptotics**: `Papers.arxiv_2610_29564.integral_degreeRV_modelLaw`,
  `Papers.arxiv_2610_29564.vertexZero`,
  `Papers.arxiv_2610_29564.tendsto_expected_degree_div`.
- **Mixed-Poisson limit and Lambert scaling witness**:
  `Papers.arxiv_2610_29564.degreeMixingLaw`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_degree_mixedPoisson_lt_one`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_degree_mixedPoisson_one`,
  `Papers.arxiv_2610_29564.exists_lambert_scaling`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_degree_mixedPoisson_one_lt`,
  `Papers.arxiv_2610_29564.tendstoInDistribution_degree_mixedPoisson`.
- **Scale-free power-law tail**: `Papers.arxiv_2610_29564.tendsto_mixedPoisson_tail_mul_rpow`.

## Source correspondence

`Arxiv_version_FINAL.tex`:
- Section 1.2.1:
  - Theorem 1 (`\label{thm:expecteddegree}`, eq. `\eqref{eq:mean_degree1}`, lines 573–595):
    `integral_degreeRV_modelLaw`, `tendsto_expected_degree_div`, `degreeMixingLaw`,
    `tendstoInDistribution_degree_mixedPoisson`, and `exists_lambert_scaling`.
  - Scale-free tail of $D_\infty$ (lines 597–605): `tendsto_mixedPoisson_tail_mul_rpow`.
- Appendix A.1 (`\label{modelfirstpropoerties}`, lines 2026–2117):
  - Eq. `\eqref{p1}`: `condEdgeProbMoment`, `edgeProbMoment`, `avgEdgeProb`,
    `modelLaw_real_adj`, `integral_adj_modelLaw`.
  - Lemma A.1: `condEdgeProbMoment_eq`, `edgeProbMoment_eq_of_le_one`,
    `edgeProbMoment_eq_one_of_one_le`, `edgeProbMoment_eq`.
  - Corollary A.2: `condEdgeProbMoment_one_eq`,
    `coe_condEdgeProbUnit_eq`.
  - Corollary A.3: `avgEdgeProb_eq_of_le_one`,
    `avgEdgeProb_eq_one_of_one_le`, `avgEdgeProb_eq`.
- Appendix A.2 (`\label{degreeofavertex}`, lines 2120–2180): PGF convergence and mixed-Poisson
  identification in `tendstoInDistribution_degree_mixedPoisson`.

## Formalization Notes

In `Arxiv_version_FINAL.tex`, Lemma A.1 (`\label{norma2}`,
lines 2048–2054) and Corollary A.3 (`\label{probabilityofanedge}`, lines 2106–2115) split the
outer expectation $\int_1^\infty = \int_1^{1/\varepsilon} + \int_{1/\varepsilon}^\infty$ without
recording the hypothesis $\varepsilon \le 1$; when $\varepsilon \ge 1$, `1 / \varepsilon \le 1`, so
$\mathbb{E}_x[p_{12}^m] = 1$ for all $x \ge 1$ and hence $\|p_{12}\|_m^m = \bar p = 1$. Evaluating
the unguarded formula at $\alpha = 2$, $\varepsilon = 2$, $m = 1$ yields
$4 \cdot 2 + 4 \ln 4 - 12 = 4 \ln 4 - 4 > 1$, which cannot be an edge probability. We repair
both statements (`edgeProbMoment_eq`, `avgEdgeProb_eq`) for all $\varepsilon > 0$ and prove the
counterexample `erratum_avgEdgeProb_gt_one_counterexample` on `(modelLaw 2 2 2)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2610_29564

/-! ### 1. Conditional and unconditional edge probability moments -/

/-- Conditional $m$-th moment $\mathbb{E}_x[p_{12}^m] = \mathbb{E}[\min(\varepsilon x W, 1)^m]$
given vertex weight $x$ under `paretoLaw α`. -/
def condEdgeProbMoment (α ε x m : ℝ) : ℝ :=
  ∫ y, ((edgeProbUnit ε x y : ℝ)) ^ m ∂paretoLaw α

/-- Definitional unfolding of `condEdgeProbMoment`. -/
theorem condEdgeProbMoment_def (α ε x m : ℝ) :
    condEdgeProbMoment α ε x m = ∫ y, ((edgeProbUnit ε x y : ℝ)) ^ m ∂paretoLaw α := rfl

/-- Unconditional $m$-th moment $\|p_{12}\|_m^m = \mathbb{E}[p_{12}^m]$ under `paretoLaw α`. -/
def edgeProbMoment (α ε m : ℝ) : ℝ :=
  ∫ x, condEdgeProbMoment α ε x m ∂paretoLaw α

/-- Definitional unfolding of `edgeProbMoment`. -/
theorem edgeProbMoment_def (α ε m : ℝ) :
    edgeProbMoment α ε m = ∫ x, condEdgeProbMoment α ε x m ∂paretoLaw α := rfl

/-- Average edge probability $\bar{p} = \mathbb{E}[p_{12}]$ in
$\mathbb{G}_n(\alpha, \varepsilon)$. -/
def avgEdgeProb (α ε : ℝ) : ℝ :=
  edgeProbMoment α ε 1

/-- Definitional unfolding of `avgEdgeProb`. -/
theorem avgEdgeProb_def (α ε : ℝ) :
    avgEdgeProb α ε = edgeProbMoment α ε 1 := rfl

/-- The real value of `condEdgeProbUnit α ε x` agrees with `condEdgeProbMoment α ε x 1`. -/
theorem coe_condEdgeProbUnit_eq_condEdgeProbMoment (α ε x : ℝ) :
    (condEdgeProbUnit α ε x : ℝ) = condEdgeProbMoment α ε x 1 := by
  rw [coe_condEdgeProbUnit, condEdgeProbMoment_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Real.rpow_one]

private lemma integrable_edgeProbUnit_pair (α ε : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (edgeProbUnit ε p.1 p.2 : ℝ))
      ((paretoLaw α).prod (paretoLaw α)) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun p ↦ ?_)
  · exact (measurable_subtype_coe.comp
      (measurable_uncurry_edgeProbUnit ε)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (edgeProbUnit ε p.1 p.2).2.1]
    exact (edgeProbUnit ε p.1 p.2).2.2

/-- Exact marginal probability of any edge $\{i, j\}$ ($i \ne j$) under `modelLaw n α ε`. -/
theorem modelLaw_real_adj {n : ℕ} (α ε : ℝ) {i j : Fin n} (hij : i ≠ j) :
    (modelLaw n α ε).real {ω : SampleSpace n | ω.2.Adj i j} = edgeProbMoment α ε 1 := by
  have hmeas_G : MeasurableSet {G : SimpleGraph (Fin n) | G.Adj i j} :=
    (Set.toFinite _).measurableSet
  have hmeas_ω : MeasurableSet {ω : SampleSpace n | ω.2.Adj i j} :=
    hmeas_G.preimage measurable_snd
  rw [measureReal_modelLaw_eq_integral n α ε hmeas_ω]
  have hker : ∀ w : Fin n → ℝ,
      (graphKernel n ε w).real (Prod.mk w ⁻¹' {ω : SampleSpace n | ω.2.Adj i j}) =
        (edgeProbUnit ε (w i) (w j) : ℝ) := fun w ↦ by
    have hnd : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.not.mpr hij
    have hset : Prod.mk w ⁻¹' {ω : SampleSpace n | ω.2.Adj i j} =
        {G : SimpleGraph (Fin n) | s(i, j) ∈ G.edgeSet} := rfl
    rw [hset, graphKernel_apply, SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem _ hnd]
    rfl
  simp_rw [hker]
  have hind := (iIndepFun_eval_weightLaw n α).indepFun hij
  have hprod : (weightLaw n α).map (fun w : Fin n → ℝ ↦ (w i, w j)) =
      (paretoLaw α).prod (paretoLaw α) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp hind,
      (hasLaw_eval_weightLaw n α i).map_eq, (hasLaw_eval_weightLaw n α j).map_eq]
  have hm_pair : Measurable (fun w : Fin n → ℝ ↦ (w i, w j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hm_ep : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (edgeProbUnit ε p.1 p.2 : ℝ))
      ((weightLaw n α).map (fun w : Fin n → ℝ ↦ (w i, w j))) :=
    (measurable_subtype_coe.comp (measurable_uncurry_edgeProbUnit ε)).aestronglyMeasurable
  calc
    ∫ w : Fin n → ℝ, (edgeProbUnit ε (w i) (w j) : ℝ) ∂weightLaw n α
      = ∫ p : ℝ × ℝ, (edgeProbUnit ε p.1 p.2 : ℝ) ∂((paretoLaw α).prod (paretoLaw α)) := by
          rw [← hprod, integral_map hm_pair.aemeasurable hm_ep]
    _ = ∫ x : ℝ, ∫ y : ℝ, (edgeProbUnit ε x y : ℝ) ∂paretoLaw α ∂paretoLaw α :=
          integral_prod _ (integrable_edgeProbUnit_pair α ε)
    _ = edgeProbMoment α ε 1 := by
          rw [edgeProbMoment_def]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [← coe_condEdgeProbUnit, coe_condEdgeProbUnit_eq_condEdgeProbMoment]

/-- Expectation of the indicator of `{ω | ω.2.Adj i j}` under `modelLaw n α ε`. -/
theorem integral_indicator_adj_modelLaw {n : ℕ} (α ε : ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω : SampleSpace n, ({ω' : SampleSpace n | ω'.2.Adj i j}).indicator
        (1 : SampleSpace n → ℝ) ω ∂modelLaw n α ε =
      edgeProbMoment α ε 1 := by
  have hmeas : MeasurableSet {ω : SampleSpace n | ω.2.Adj i j} :=
    (Set.toFinite {G : SimpleGraph (Fin n) | G.Adj i j}).measurableSet.preimage measurable_snd
  rw [integral_indicator_one hmeas, modelLaw_real_adj α ε hij]

/-- Expectation of the edge indicator `if ω.2.Adj i j then 1 else 0` under `modelLaw n α ε`. -/
theorem integral_adj_modelLaw {n : ℕ} (α ε : ℝ) {i j : Fin n} (hij : i ≠ j)
    [∀ G : SimpleGraph (Fin n), Decidable (G.Adj i j)] :
    ∫ ω : SampleSpace n, (if ω.2.Adj i j then (1 : ℝ) else 0) ∂modelLaw n α ε =
      edgeProbMoment α ε 1 := by
  have hind : (fun ω : SampleSpace n ↦ if ω.2.Adj i j then (1 : ℝ) else 0) =
      ({ω : SampleSpace n | ω.2.Adj i j}).indicator (1 : SampleSpace n → ℝ) := by
    ext ω; split_ifs with h <;> simp [h]
  rw [hind]
  exact integral_indicator_adj_modelLaw α ε hij

/-! ### 2. Explicit edge-moment formulas and source erratum counterexample -/

private lemma integral_Ioi_pareto_tail {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    ∫ y in Ioi u, α * y ^ (-(α + 1)) = u ^ (-α) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hu,
    show -(α + 1) + 1 = -α by ring]
  field_simp [hα.ne']

private lemma setIntegral_Ioi_one_eq_add {f : ℝ → ℝ} {u : ℝ} (hu : 1 ≤ u)
    (h1 : IntegrableOn f (Ioc 1 u)) (h2 : IntegrableOn f (Ioi u)) :
    ∫ x in Ioi (1 : ℝ), f x = (∫ x in (1 : ℝ)..u, f x) + ∫ x in Ioi u, f x := by
  have hsplit : Ioi (1 : ℝ) = Ioc 1 u ∪ Ioi u := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x u).imp (fun h ↦ ⟨hx, h⟩) id,
      fun hx ↦ hx.elim (fun h ↦ h.1) (hu.trans_lt ·)⟩
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
    intervalIntegral.integral_of_le hu]

private lemma integral_one_to_rpow {u q : ℝ} (hu : 1 ≤ u) (hq : q ≠ -1) :
    ∫ y in (1 : ℝ)..u, y ^ q = (u ^ (q + 1) - 1) / (q + 1) := by
  have hnot : (0 : ℝ) ∉ uIcc 1 u := by
    rw [uIcc_of_le hu]; exact fun h ↦ by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hq, hnot⟩), Real.one_rpow]

private lemma integral_one_to_log_mul_inv {u : ℝ} (hu : 1 ≤ u) :
    ∫ x in (1 : ℝ)..u, Real.log x * x⁻¹ = (Real.log u) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) u,
      HasDerivAt (fun t ↦ (Real.log t) ^ 2 / 2) (Real.log x * x⁻¹) x := fun x hx ↦ by
    rw [uIcc_of_le hu] at hx
    have hsq := ((Real.hasDerivAt_log (zero_lt_one.trans_le hx.1).ne').pow 2).div_const 2
    convert hsq using 1
    simp only [Nat.cast_ofNat]; ring
  have hcont : ContinuousOn (fun x ↦ Real.log x * x⁻¹) (uIcc 1 u) := by
    rw [uIcc_of_le hu]
    have hlog_c : ContinuousOn Real.log (Icc 1 u) :=
      Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
    have hinv_c : ContinuousOn Inv.inv (Icc 1 u) :=
      continuousOn_inv₀.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
    exact hlog_c.mul hinv_c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp [Real.log_one]

/-- For $1 / \varepsilon \le x$ and $\varepsilon > 0$, $\mathbb{E}_x[p_{12}^m] = 1$. -/
theorem condEdgeProbMoment_eq_one_of_inv_le {α ε x m : ℝ} (hε : 0 < ε) (hx : 1 / ε ≤ x) :
    condEdgeProbMoment α ε x m = 1 := by
  rw [condEdgeProbMoment_def]
  have hx_pos : 0 < x := lt_of_lt_of_le (one_div_pos.mpr hε) hx
  have h1 : 1 ≤ ε * x := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hx
  have hae : ∀ᵐ y ∂paretoLaw α, ((edgeProbUnit ε x y : ℝ)) ^ m = 1 := by
    filter_upwards [ae_one_le_paretoLaw α] with y hy
    rw [coe_edgeProbUnit_of_nonneg hε.le hx_pos.le (zero_le_one.trans hy),
      min_eq_right (one_le_mul_of_one_le_of_one_le h1 hy), Real.one_rpow]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- First part of Lemma A.1 for $0 < x \le 1 / \varepsilon$: explicit expression for
$\mathbb{E}_x[p_{12}^m]$. -/
theorem condEdgeProbMoment_eq_of_le_inv {α ε x m : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hx₀ : 0 < x) (hx₁ : x ≤ 1 / ε) (hm : 0 < m) :
    condEdgeProbMoment α ε x m =
      if α ≠ m then
        (m / (m - α)) * (ε * x) ^ α + (α / (α - m)) * (ε * x) ^ m
      else
        -(ε * x) ^ m * Real.log ((ε * x) ^ m) + (ε * x) ^ m := by
  have hex_pos : 0 < ε * x := mul_pos hε hx₀
  have hex_le : ε * x ≤ 1 := (le_div_iff₀' hε).mp hx₁
  rcases eq_or_lt_of_le hex_le with h1 | hlt1
  · have hx_inv : 1 / ε ≤ x := (div_le_iff₀' hε).mpr h1.symm.le
    rw [condEdgeProbMoment_eq_one_of_inv_le hε hx_inv, h1]
    split_ifs with hne
    · rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one]
      have hma : m - α ≠ 0 := sub_ne_zero.mpr hne.symm
      have ham : α - m ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hma, ham]; ring
    · simp
  · set u : ℝ := 1 / (ε * x)
    have hu : 1 < u := (one_lt_div hex_pos).mpr hlt1
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hIoc_fn : ∀ y ∈ Icc (1 : ℝ) u,
        α * y ^ (-(α + 1)) * ((edgeProbUnit ε x y : ℝ)) ^ m =
          (α * (ε * x) ^ m) * y ^ (m - α - 1) := fun y hy ↦ by
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      have hle1 : ε * x * y ≤ 1 :=
        (mul_le_mul_of_nonneg_left hy.2 hex_pos.le).trans_eq (mul_div_cancel₀ 1 hex_pos.ne')
      rw [coe_edgeProbUnit_of_nonneg hε.le hx₀.le hy_pos.le, min_eq_left hle1,
        Real.mul_rpow hex_pos.le hy_pos.le]
      have hpow : y ^ (-(α + 1)) * y ^ m = y ^ (m - α - 1) := by
        rw [← Real.rpow_add hy_pos]; congr 1; ring
      rw [mul_assoc, mul_left_comm (y ^ (-(α + 1))), hpow]; ring
    have hIoi_fn : EqOn (fun y ↦ α * y ^ (-(α + 1)) * ((edgeProbUnit ε x y : ℝ)) ^ m)
        (fun y ↦ α * y ^ (-(α + 1))) (Ioi u) := fun y hy ↦ by
      have hy_pos : 0 < y := hu_pos.trans hy
      have hge1 : 1 ≤ ε * x * y := by
        rw [← mul_div_cancel₀ 1 hex_pos.ne']; exact mul_le_mul_of_nonneg_left hy.le hex_pos.le
      dsimp only
      rw [coe_edgeProbUnit_of_nonneg hε.le hx₀.le hy_pos.le, min_eq_right hge1,
        Real.one_rpow, mul_one]
    have h_Ioc : IntegrableOn
        (fun y ↦ α * y ^ (-(α + 1)) * ((edgeProbUnit ε x y : ℝ)) ^ m) (Ioc 1 u) := by
      have hcont : ContinuousOn (fun y : ℝ ↦ (α * (ε * x) ^ m) * y ^ (m - α - 1)) (Icc 1 u) :=
        continuousOn_const.mul
          (continuousOn_id.rpow_const fun y hy ↦ Or.inl (zero_lt_one.trans_le hy.1).ne')
      exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun y hy ↦ (hIoc_fn y (Ioc_subset_Icc_self hy)).symm) measurableSet_Ioc
    have h_Ioi : IntegrableOn
        (fun y ↦ α * y ^ (-(α + 1)) * ((edgeProbUnit ε x y : ℝ)) ^ m) (Ioi u) :=
      IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (a := -(α + 1)) (by linarith) hu_pos).const_mul α)
        hIoi_fn.symm measurableSet_Ioi
    rw [condEdgeProbMoment_def, integral_paretoLaw_eq_setIntegral_Ioi hα]
    simp only [smul_eq_mul]
    rw [setIntegral_Ioi_one_eq_add hu.le h_Ioc h_Ioi,
      intervalIntegral.integral_congr (fun y hy ↦ hIoc_fn y (by rwa [uIcc_of_le hu.le] at hy)),
      intervalIntegral.integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hIoi_fn,
      integral_Ioi_pareto_tail hα hu_pos]
    have htail : u ^ (-α) = (ε * x) ^ α := by
      simp only [u, one_div, Real.inv_rpow hex_pos.le, ← Real.rpow_neg hex_pos.le, neg_neg]
    rw [htail]
    by_cases hne : α ≠ m
    · rw [ite_eq_left hne, integral_one_to_rpow hu.le (fun h ↦ hne (by linarith)),
        show m - α - 1 + 1 = m - α by ring]
      have hu_pow : u ^ (m - α) = (ε * x) ^ (-(m - α)) := by
        simp only [u, one_div, Real.inv_rpow hex_pos.le, ← Real.rpow_neg hex_pos.le]
      have hmul_pow : (ε * x) ^ m * (ε * x) ^ (-(m - α)) = (ε * x) ^ α := by
        rw [← Real.rpow_add hex_pos]; congr 1; ring
      rw [hu_pow, mul_div_assoc', mul_sub, mul_assoc α, hmul_pow, mul_one]
      have hma : m - α ≠ 0 := sub_ne_zero.mpr hne.symm
      have ham : α - m ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hma, ham]; ring
    · obtain rfl : α = m := not_not.mp hne
      rw [ite_eq_right (not_not.mpr rfl)]
      have hlog : ∫ y in (1 : ℝ)..u, y ^ (α - α - 1) = -Real.log (ε * x) := by
        have hc : ∫ y in (1 : ℝ)..u, y ^ (α - α - 1) = ∫ y in (1 : ℝ)..u, y⁻¹ :=
          intervalIntegral.integral_congr fun y _ ↦ by
            rw [show α - α - 1 = (-1 : ℝ) by ring, Real.rpow_neg_one]
        rw [hc, integral_inv_of_pos zero_lt_one hu_pos, div_one]
        simp only [u, one_div, Real.log_inv]
      rw [hlog, Real.log_rpow hex_pos]; ring

/-- First part of Lemma A.1: piecewise explicit formula for $\mathbb{E}_x[p_{12}^m]$ for all
$\alpha, \varepsilon, x, m > 0$. -/
theorem condEdgeProbMoment_eq {α ε x m : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hx : 0 < x) (hm : 0 < m) :
    condEdgeProbMoment α ε x m =
      if x ≤ 1 / ε then
        if α ≠ m then
          (m / (m - α)) * (ε * x) ^ α + (α / (α - m)) * (ε * x) ^ m
        else
          -(ε * x) ^ m * Real.log ((ε * x) ^ m) + (ε * x) ^ m
      else 1 := by
  by_cases hle : x ≤ 1 / ε
  · rw [ite_eq_left hle]; exact condEdgeProbMoment_eq_of_le_inv hα hε hx hle hm
  · rw [ite_eq_right hle]; exact condEdgeProbMoment_eq_one_of_inv_le hε (not_le.mp hle).le

/-- Corollary A.2: explicit formula for $\mathbb{E}_x[p_{12}]$ ($m = 1$) for all
$\alpha, \varepsilon, x > 0$. -/
theorem condEdgeProbMoment_one_eq {α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hx : 0 < x) :
    condEdgeProbMoment α ε x 1 =
      if x ≤ 1 / ε then
        if α ≠ 1 then
          (α / (α - 1)) * (ε * x) + (1 / (1 - α)) * (ε * x) ^ α
        else
          -x * ε * Real.log (ε * x) + ε * x
      else 1 := by
  rw [condEdgeProbMoment_eq hα hε hx zero_lt_one]
  by_cases hle : x ≤ 1 / ε
  · rw [ite_eq_left hle, ite_eq_left hle]
    by_cases hne : α ≠ 1
    · rw [ite_eq_left hne, ite_eq_left hne, Real.rpow_one]; ring
    · rw [ite_eq_right hne, ite_eq_right hne, Real.rpow_one]; ring
  · rw [ite_eq_right hle, ite_eq_right hle]

/-- Explicit closed-form formula for the conditional edge probability `(condEdgeProbUnit α ε x : ℝ)`
for all $\alpha, \varepsilon, x > 0$. -/
theorem coe_condEdgeProbUnit_eq {α ε x : ℝ} (hα : 0 < α) (hε : 0 < ε) (hx : 0 < x) :
    (condEdgeProbUnit α ε x : ℝ) =
      if x ≤ 1 / ε then
        if α ≠ 1 then
          (α / (α - 1)) * (ε * x) + (1 / (1 - α)) * (ε * x) ^ α
        else
          -x * ε * Real.log (ε * x) + ε * x
      else 1 := by
  rw [coe_condEdgeProbUnit_eq_condEdgeProbMoment, condEdgeProbMoment_one_eq hα hε hx]

/-- Second part of Lemma A.1 when $1 \le \varepsilon$: $\|p_{12}\|_m^m = 1$. -/
theorem edgeProbMoment_eq_one_of_one_le {α ε m : ℝ} (hε : 1 ≤ ε) :
    edgeProbMoment α ε m = 1 := by
  rw [edgeProbMoment_def]
  have h1 : 1 / ε ≤ 1 := (one_div_le (zero_lt_one.trans_le hε) zero_lt_one).mpr (by linarith)
  have hae : ∀ᵐ x ∂paretoLaw α, condEdgeProbMoment α ε x m = 1 := by
    filter_upwards [ae_one_le_paretoLaw α] with x hx
    exact condEdgeProbMoment_eq_one_of_inv_le (zero_lt_one.trans_le hε) (h1.trans hx)
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Second part of Lemma A.1 when $0 < \varepsilon \le 1$: explicit formula for
$\|p_{12}\|_m^m$. -/
theorem edgeProbMoment_eq_of_le_one {α ε m : ℝ}
    (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hm : 0 < m) :
    edgeProbMoment α ε m =
      if α ≠ m then
        (α / (α - m)) ^ 2 * ε ^ m - (m / (m - α)) * ε ^ α * Real.log (ε ^ α) +
          (1 - (α / (α - m)) ^ 2) * ε ^ α
      else
        (1 / 2) * ε ^ m * (Real.log (ε ^ m)) ^ 2 - ε ^ m * Real.log (ε ^ m) + ε ^ m := by
  set v : ℝ := 1 / ε
  have hv : 1 ≤ v := (one_le_div hε₀).mpr hε₁
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hIoi_fn : EqOn (fun x ↦ α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x m)
      (fun x ↦ α * x ^ (-(α + 1))) (Ioi v) := fun x hx ↦ by
    dsimp only; rw [condEdgeProbMoment_eq_one_of_inv_le hε₀ hx.le, mul_one]
  have h_Ioi : IntegrableOn (fun x ↦ α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x m)
      (Ioi v) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (a := -(α + 1)) (by linarith) hv_pos).const_mul α)
      hIoi_fn.symm measurableSet_Ioi
  have hIoi_eq : (∫ x in Ioi v, α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x m) = ε ^ α := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_fn, integral_Ioi_pareto_tail hα hv_pos]
    simp only [v, one_div, Real.inv_rpow hε₀.le, ← Real.rpow_neg hε₀.le, neg_neg]
  rw [edgeProbMoment_def, integral_paretoLaw_eq_setIntegral_Ioi hα]
  simp only [smul_eq_mul]
  by_cases hne : α ≠ m
  · have h_Ioc_fn : ∀ x ∈ Icc (1 : ℝ) v,
        α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x m =
          (α * m / (m - α) * ε ^ α) * x⁻¹ +
            (α ^ 2 / (α - m) * ε ^ m) * x ^ (m - α - 1) := fun x hx ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
      rw [condEdgeProbMoment_eq_of_le_inv hα hε₀ hx_pos hx.2 hm, ite_eq_left hne,
        Real.mul_rpow hε₀.le hx_pos.le, Real.mul_rpow hε₀.le hx_pos.le]
      have hx1 : x ^ (-(α + 1)) * x ^ α = x⁻¹ := by
        rw [← Real.rpow_add hx_pos, show -(α + 1) + α = (-1 : ℝ) by ring, Real.rpow_neg_one]
      have hx2 : x ^ (-(α + 1)) * x ^ m = x ^ (m - α - 1) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc
        α * x ^ (-(α + 1)) *
            (m / (m - α) * (ε ^ α * x ^ α) + α / (α - m) * (ε ^ m * x ^ m))
          = (α * m / (m - α) * ε ^ α) * (x ^ (-(α + 1)) * x ^ α) +
              (α ^ 2 / (α - m) * ε ^ m) * (x ^ (-(α + 1)) * x ^ m) := by ring
        _ = (α * m / (m - α) * ε ^ α) * x⁻¹ +
              (α ^ 2 / (α - m) * ε ^ m) * x ^ (m - α - 1) := by rw [hx1, hx2]
    have hcont1 : ContinuousOn (fun x : ℝ ↦ (α * m / (m - α) * ε ^ α) * x⁻¹) (Icc 1 v) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne')
    have hcont2 : ContinuousOn
        (fun x : ℝ ↦ (α ^ 2 / (α - m) * ε ^ m) * x ^ (m - α - 1)) (Icc 1 v) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne')
    have h_Ioc : IntegrableOn (fun x ↦ α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x m)
        (Ioc 1 v) :=
      ((hcont1.add hcont2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun x hx ↦ (h_Ioc_fn x (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
    have hadd : (∫ x in (1 : ℝ)..v, (α * m / (m - α) * ε ^ α) * x⁻¹ +
          (α ^ 2 / (α - m) * ε ^ m) * x ^ (m - α - 1)) =
        (α * m / (m - α) * ε ^ α) * (∫ x in (1 : ℝ)..v, x⁻¹) +
          (α ^ 2 / (α - m) * ε ^ m) * (∫ x in (1 : ℝ)..v, x ^ (m - α - 1)) := by
      rw [intervalIntegral.integral_add
        ((hcont1.mono (by rw [uIcc_of_le hv])).intervalIntegrable)
        ((hcont2.mono (by rw [uIcc_of_le hv])).intervalIntegrable),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [setIntegral_Ioi_one_eq_add hv h_Ioc h_Ioi, hIoi_eq,
      intervalIntegral.integral_congr (fun x hx ↦ h_Ioc_fn x (by rwa [uIcc_of_le hv] at hx)),
      hadd, integral_inv_of_pos zero_lt_one hv_pos, div_one,
      integral_one_to_rpow hv (fun h ↦ hne (by linarith)), show m - α - 1 + 1 = m - α by ring,
      ite_eq_left hne]
    have hv_log : Real.log v = -Real.log ε := by simp [v]
    have hv_pow : v ^ (m - α) = ε ^ (-(m - α)) := by
      simp only [v, one_div, Real.inv_rpow hε₀.le, ← Real.rpow_neg hε₀.le]
    have hmul_pow : ε ^ m * ε ^ (-(m - α)) = ε ^ α := by
      rw [← Real.rpow_add hε₀]; congr 1; ring
    rw [hv_log, hv_pow, mul_div_assoc', mul_sub, mul_assoc (α ^ 2 / (α - m)), hmul_pow, mul_one,
      Real.log_rpow hε₀]
    have hma : m - α ≠ 0 := sub_ne_zero.mpr hne.symm
    have ham : α - m ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hma, ham]; ring
  · obtain rfl : α = m := not_not.mp hne
    have h_Ioc_fn : ∀ x ∈ Icc (1 : ℝ) v,
        α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x α =
          (α * ε ^ α * (1 - α * Real.log ε)) * x⁻¹ -
            (α ^ 2 * ε ^ α) * (Real.log x * x⁻¹) := fun x hx ↦ by
      have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
      rw [condEdgeProbMoment_eq_of_le_inv hα hε₀ hx_pos hx.2 hm, ite_eq_right (not_not.mpr rfl),
        Real.log_rpow (mul_pos hε₀ hx_pos), Real.mul_rpow hε₀.le hx_pos.le,
        Real.log_mul hε₀.ne' hx_pos.ne']
      have hx1 : x ^ (-(α + 1)) * x ^ α = x⁻¹ := by
        rw [← Real.rpow_add hx_pos, show -(α + 1) + α = (-1 : ℝ) by ring, Real.rpow_neg_one]
      calc
        α * x ^ (-(α + 1)) *
            (-(ε ^ α * x ^ α) * (α * (Real.log ε + Real.log x)) + ε ^ α * x ^ α)
          = α * ε ^ α * (x ^ (-(α + 1)) * x ^ α) * (1 - α * Real.log ε - α * Real.log x) := by
              ring
        _ = (α * ε ^ α * (1 - α * Real.log ε)) * x⁻¹ -
              (α ^ 2 * ε ^ α) * (Real.log x * x⁻¹) := by rw [hx1]; ring
    have hcont1 : ContinuousOn (fun x : ℝ ↦ (α * ε ^ α * (1 - α * Real.log ε)) * x⁻¹)
        (Icc 1 v) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne')
    have hcont2 : ContinuousOn (fun x : ℝ ↦ (α ^ 2 * ε ^ α) * (Real.log x * x⁻¹)) (Icc 1 v) := by
      have hlog_c : ContinuousOn Real.log (Icc 1 v) :=
        Real.continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
      have hinv_c : ContinuousOn Inv.inv (Icc 1 v) :=
        continuousOn_inv₀.mono fun x hx ↦ (zero_lt_one.trans_le hx.1).ne'
      exact continuousOn_const.mul (hlog_c.mul hinv_c)
    have h_Ioc : IntegrableOn (fun x ↦ α * x ^ (-(α + 1)) * condEdgeProbMoment α ε x α)
        (Ioc 1 v) :=
      ((hcont1.sub hcont2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun x hx ↦ (h_Ioc_fn x (Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
    have hsub : (∫ x in (1 : ℝ)..v, (α * ε ^ α * (1 - α * Real.log ε)) * x⁻¹ -
          (α ^ 2 * ε ^ α) * (Real.log x * x⁻¹)) =
        (α * ε ^ α * (1 - α * Real.log ε)) * (∫ x in (1 : ℝ)..v, x⁻¹) -
          (α ^ 2 * ε ^ α) * (∫ x in (1 : ℝ)..v, Real.log x * x⁻¹) := by
      rw [intervalIntegral.integral_sub
        ((hcont1.mono (by rw [uIcc_of_le hv])).intervalIntegrable)
        ((hcont2.mono (by rw [uIcc_of_le hv])).intervalIntegrable),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [setIntegral_Ioi_one_eq_add hv h_Ioc h_Ioi, hIoi_eq,
      intervalIntegral.integral_congr (fun x hx ↦ h_Ioc_fn x (by rwa [uIcc_of_le hv] at hx)),
      hsub, integral_inv_of_pos zero_lt_one hv_pos, div_one,
      integral_one_to_log_mul_inv hv, ite_eq_right (not_not.mpr rfl)]
    have hv_log : Real.log v = -Real.log ε := by simp [v]
    rw [hv_log, neg_sq, Real.log_rpow hε₀]; ring

/-- Second part of Lemma A.1 for all $\alpha, \varepsilon, m > 0$ (with the $\varepsilon \le 1$
guard). -/
theorem edgeProbMoment_eq {α ε m : ℝ} (hα : 0 < α) (hε : 0 < ε) (hm : 0 < m) :
    edgeProbMoment α ε m =
      if ε ≤ 1 then
        if α ≠ m then
          (α / (α - m)) ^ 2 * ε ^ m - (m / (m - α)) * ε ^ α * Real.log (ε ^ α) +
            (1 - (α / (α - m)) ^ 2) * ε ^ α
        else
          (1 / 2) * ε ^ m * (Real.log (ε ^ m)) ^ 2 - ε ^ m * Real.log (ε ^ m) + ε ^ m
      else 1 := by
  by_cases hle : ε ≤ 1
  · rw [ite_eq_left hle]; exact edgeProbMoment_eq_of_le_one hα hε hle hm
  · rw [ite_eq_right hle]; exact edgeProbMoment_eq_one_of_one_le (not_le.mp hle).le

/-- Corollary A.3 for $0 < \varepsilon \le 1$: explicit formula for $\bar{p}$. -/
theorem avgEdgeProb_eq_of_le_one {α ε : ℝ} (hα : 0 < α) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    avgEdgeProb α ε =
      if α ≠ 1 then
        (α / (α - 1)) ^ 2 * ε - (1 / (1 - α)) * ε ^ α * Real.log (ε ^ α) +
          (1 - (α / (α - 1)) ^ 2) * ε ^ α
      else
        (1 / 2) * ε * (Real.log ε) ^ 2 - ε * Real.log ε + ε := by
  rw [avgEdgeProb_def, edgeProbMoment_eq_of_le_one hα hε₀ hε₁ zero_lt_one]
  by_cases hne : α ≠ 1
  · rw [ite_eq_left hne, ite_eq_left hne, Real.rpow_one]
  · obtain rfl : α = 1 := not_not.mp hne
    rw [ite_eq_right (not_not.mpr rfl), ite_eq_right (not_not.mpr rfl), Real.rpow_one]

/-- Corollary A.3 for $1 \le \varepsilon$: $\bar{p} = 1$. -/
theorem avgEdgeProb_eq_one_of_one_le {α ε : ℝ} (hε : 1 ≤ ε) :
    avgEdgeProb α ε = 1 :=
  edgeProbMoment_eq_one_of_one_le hε

/-- Corollary A.3 for all $\alpha, \varepsilon > 0$ (with the $\varepsilon \le 1$ guard). -/
theorem avgEdgeProb_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    avgEdgeProb α ε =
      if ε ≤ 1 then
        if α ≠ 1 then
          (α / (α - 1)) ^ 2 * ε - (1 / (1 - α)) * ε ^ α * Real.log (ε ^ α) +
            (1 - (α / (α - 1)) ^ 2) * ε ^ α
        else
          (1 / 2) * ε * (Real.log ε) ^ 2 - ε * Real.log ε + ε
      else 1 := by
  by_cases hle : ε ≤ 1
  · rw [ite_eq_left hle]; exact avgEdgeProb_eq_of_le_one hα hε hle
  · rw [ite_eq_right hle]; exact avgEdgeProb_eq_one_of_one_le (not_le.mp hle).le

/-- Source erratum counterexample on `(modelLaw 2 2 2)`: for $\alpha = 2$, $\varepsilon = 2 > 1$,
and $n = 2$, the actual edge probability between distinct vertices `0 ≠ 1 : Fin 2` is `1`
(`avgEdgeProb 2 2 = 1`), whereas the unguarded formula from Corollary A.3 evaluates to
$4 \ln 4 - 4 > 1$. -/
theorem erratum_avgEdgeProb_gt_one_counterexample :
    (modelLaw 2 2 2).real {ω : SampleSpace 2 | ω.2.Adj 0 1} = 1 ∧
      avgEdgeProb 2 2 = 1 ∧
      1 < (2 / (2 - 1 : ℝ)) ^ 2 * 2 -
        (1 / (1 - 2 : ℝ)) * (2 : ℝ) ^ (2 : ℝ) * Real.log ((2 : ℝ) ^ (2 : ℝ)) +
        (1 - (2 / (2 - 1 : ℝ)) ^ 2) * (2 : ℝ) ^ (2 : ℝ) := by
  have havg : avgEdgeProb 2 2 = 1 := avgEdgeProb_eq_one_of_one_le (by norm_num)
  have hadj : (modelLaw 2 2 2).real {ω : SampleSpace 2 | ω.2.Adj 0 1} = 1 := by
    rw [modelLaw_real_adj 2 2 (by decide : (0 : Fin 2) ≠ 1), ← avgEdgeProb_def, havg]
  have hlog4 : Real.log ((2 : ℝ) ^ (2 : ℝ)) = 2 * Real.log 2 := by
    rw [Real.log_rpow zero_lt_two]
  have hnum : (2 / (2 - 1 : ℝ)) ^ 2 * 2 -
      (1 / (1 - 2 : ℝ)) * (2 : ℝ) ^ (2 : ℝ) * Real.log ((2 : ℝ) ^ (2 : ℝ)) +
      (1 - (2 / (2 - 1 : ℝ)) ^ 2) * (2 : ℝ) ^ (2 : ℝ) = 8 * Real.log 2 - 4 := by
    rw [hlog4, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
  exact ⟨hadj, havg, by rw [hnum]; linarith [Real.log_two_gt_d9]⟩

/-! ### 3. Finite-$n$ expected degree and asymptotic formulas (Theorem 1, Part 1) -/

/-- Exact finite-$n$ expected degree: $\mathbb{E}[D_n(i)] = (n - 1) \bar{p}$. -/
theorem integral_degreeRV_modelLaw {n : ℕ} (α ε : ℝ) (i : Fin n) :
    ∫ ω, (degreeRV n i ω : ℝ) ∂modelLaw n α ε = ((n - 1 : ℕ) : ℝ) * avgEdgeProb α ε := by
  have h1 := integral_mul_degreeRV_modelLaw n α ε i (ψ := fun _ ↦ (1 : ℝ))
    (integrable_const 1) (fun k ↦ (k : ℝ))
  simp only [one_mul] at h1
  have hbin : ∀ x : ℝ, (∫ k : ℕ, (k : ℝ) ∂Bin(n - 1, condEdgeProbUnit α ε x)) =
      (condEdgeProbUnit α ε x : ℝ) * ((n - 1 : ℕ) : ℝ) := fun x ↦
    integral_of_hasLaw_binomial
      (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
        HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n - 1, condEdgeProbUnit α ε x)
          Bin(n - 1, condEdgeProbUnit α ε x))
  simp_rw [hbin] at h1
  rw [h1, integral_mul_const, mul_comm _ (((n - 1 : ℕ) : ℝ)), avgEdgeProb_def, edgeProbMoment_def]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ coe_condEdgeProbUnit_eq_condEdgeProbMoment α ε x)

/-- Canonical representative vertex degree $D_n(0)$ (equal to `0` when $n = 0$). By vertex
exchangeability (`map_degreeRV_eq`), all vertices share the same distribution. -/
noncomputable def vertexZero (n : ℕ) : SampleSpace n → ℕ :=
  fun ω ↦ if hn : 1 ≤ n then degreeRV n ⟨0, hn⟩ ω else 0

/-- Definitional unfolding of `vertexZero`. -/
theorem vertexZero_def (n : ℕ) (ω : SampleSpace n) :
    vertexZero n ω = if hn : 1 ≤ n then degreeRV n ⟨0, hn⟩ ω else 0 := rfl

/-- For $n \ge 1$, `vertexZero n ω` equals `degreeRV n ⟨0, hn⟩ ω`. -/
@[simp, grind =]
theorem vertexZero_eq_of_pos {n : ℕ} (hn : 1 ≤ n) (ω : SampleSpace n) :
    vertexZero n ω = degreeRV n ⟨0, hn⟩ ω :=
  dite_eq_left hn

/-- `vertexZero n` is measurable on `SampleSpace n`. -/
@[fun_prop]
theorem measurable_vertexZero (n : ℕ) : Measurable (vertexZero n) := by
  by_cases hn : 1 ≤ n
  · have h : vertexZero n = fun ω ↦ degreeRV n ⟨0, hn⟩ ω :=
      funext fun ω ↦ vertexZero_eq_of_pos hn ω
    rw [h]; exact measurable_degreeRV n ⟨0, hn⟩
  · have h0 : vertexZero n = fun _ ↦ 0 :=
      funext fun ω ↦ by rw [vertexZero_def, dite_eq_right hn]
    rw [h0]; exact measurable_const

/-- Exact finite-$n$ expectation of `vertexZero n` for $n \ge 1$. -/
theorem integral_vertexZero_modelLaw {n : ℕ} (hn : 1 ≤ n) (α ε : ℝ) :
    ∫ ω, (vertexZero n ω : ℝ) ∂modelLaw n α ε = ((n - 1 : ℕ) : ℝ) * avgEdgeProb α ε := by
  simp_rw [vertexZero_eq_of_pos hn]
  exact integral_degreeRV_modelLaw α ε ⟨0, hn⟩

private lemma tendsto_log_nhdsGT_zero_of_tendsto {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (ε n)) atTop atBot :=
  Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hε_lim (hε_pos.mono fun _ h ↦ h))

/-- Theorem 1, Part 1 for $\alpha \in (0, 1)$. -/
theorem tendsto_expected_degree_div_lt_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (vertexZero n ω : ℝ) ∂modelLaw n α (ε n)) /
      (-(((n - 1 : ℕ) : ℝ) / (1 - α)) * (ε n) ^ α * Real.log ((ε n) ^ α))) atTop (𝓝 1) := by
  have hlog_bot : Tendsto (fun n ↦ Real.log (ε n)) atTop atBot :=
    tendsto_log_nhdsGT_zero_of_tendsto hε_pos hε_lim
  have hinv_log : Tendsto (fun n ↦ (Real.log ((ε n) ^ α))⁻¹) atTop (𝓝 0) := by
    have hpow_bot : Tendsto (fun n ↦ Real.log ((ε n) ^ α)) atTop atBot :=
      (Tendsto.const_mul_atBot hα₀ hlog_bot).congr'
        (hε_pos.mono fun n hn ↦ (Real.log_rpow hn α).symm)
    exact hpow_bot.inv_tendsto_atBot
  have hrpow_zero : Tendsto (fun n ↦ (ε n) ^ (1 - α)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ) ^ (1 - α) from (Real.zero_rpow (sub_pos.mpr hα₁).ne').symm]
    exact (Real.continuous_rpow_const (sub_pos.mpr hα₁).le).tendsto 0 |>.comp hε_lim
  have hlim : Tendsto (fun n ↦
      -(1 - α) * (α / (α - 1)) ^ 2 * ((ε n) ^ (1 - α) * (Real.log ((ε n) ^ α))⁻¹) + 1 -
        (1 - α) * (1 - (α / (α - 1)) ^ 2) * (Real.log ((ε n) ^ α))⁻¹) atTop (𝓝 1) := by
    have h1 := (hrpow_zero.mul hinv_log).const_mul (-(1 - α) * (α / (α - 1)) ^ 2)
    have h2 := hinv_log.const_mul ((1 - α) * (1 - (α / (α - 1)) ^ 2))
    simpa using (h1.add tendsto_const_nhds).sub h2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hε_pos,
    hε_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hpos hlt
  have h1n : 1 ≤ n := by omega
  have hnm1_pos : 0 < n - 1 := by omega
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnm1_pos.ne'
  have hlog_ne : Real.log ((ε n) ^ α) ≠ 0 :=
    (Real.log_neg (Real.rpow_pos_of_pos hpos α)
      (Real.rpow_lt_one hpos.le (hlt.trans (by norm_num)) hα₀)).ne
  have hα_ne : α - 1 ≠ 0 := (sub_lt_zero.mpr hα₁).ne
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'
  have heα_ne : (ε n) ^ α ≠ 0 := (Real.rpow_pos_of_pos hpos α).ne'
  have hterm : (α / (α - 1)) ^ 2 * ε n =
      (α / (α - 1)) ^ 2 * ((ε n) ^ (1 - α) * (ε n) ^ α) := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  rw [integral_vertexZero_modelLaw h1n,
    avgEdgeProb_eq_of_le_one hα₀ hpos (hlt.le.trans (by norm_num)),
    ite_eq_left hα₁.ne, hterm]
  field_simp [hnm1, hlog_ne, hα_ne, h1α_ne, heα_ne]; ring

/-- Theorem 1, Part 1 for $\alpha = 1$. -/
theorem tendsto_expected_degree_div_one {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (vertexZero n ω : ℝ) ∂modelLaw n 1 (ε n)) /
      ((((n - 1 : ℕ) : ℝ) / 2) * ε n * (Real.log (ε n)) ^ 2)) atTop (𝓝 1) := by
  have hinv_log : Tendsto (fun n ↦ (Real.log (ε n))⁻¹) atTop (𝓝 0) :=
    (tendsto_log_nhdsGT_zero_of_tendsto hε_pos hε_lim).inv_tendsto_atBot
  have hlim : Tendsto (fun n ↦
      1 - 2 * (Real.log (ε n))⁻¹ + 2 * ((Real.log (ε n))⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (hinv_log.const_mul 2)).add ((hinv_log.pow 2).const_mul 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hε_pos,
    hε_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hpos hlt
  have h1n : 1 ≤ n := by omega
  have hnm1_pos : 0 < n - 1 := by omega
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnm1_pos.ne'
  have hlog_ne : Real.log (ε n) ≠ 0 := (Real.log_neg hpos (hlt.trans (by norm_num))).ne
  rw [integral_vertexZero_modelLaw h1n,
    avgEdgeProb_eq_of_le_one zero_lt_one hpos (hlt.le.trans (by norm_num)),
    ite_eq_right (not_not.mpr rfl)]
  field_simp [hnm1, hpos.ne', hlog_ne]

/-- Theorem 1, Part 1 for $\alpha > 1$. -/
theorem tendsto_expected_degree_div_one_lt {α : ℝ} (hα : 1 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (vertexZero n ω : ℝ) ∂modelLaw n α (ε n)) /
      (((n - 1 : ℕ) : ℝ) * (α / (α - 1)) ^ 2 * ε n)) atTop (𝓝 1) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim (hε_pos.mono fun _ h ↦ h)
  have hlog_mul : Tendsto (fun n ↦ Real.log (ε n) * (ε n) ^ (α - 1)) atTop (𝓝 0) :=
    (tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr hα)).comp hε_gt
  have hrpow_zero : Tendsto (fun n ↦ (ε n) ^ (α - 1)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (0 : ℝ) ^ (α - 1) from (Real.zero_rpow (sub_pos.mpr hα).ne').symm]
    exact (Real.continuous_rpow_const (sub_pos.mpr hα).le).tendsto 0 |>.comp hε_lim
  set C1 : ℝ := -(1 / (1 - α)) * α / (α / (α - 1)) ^ 2
  set C2 : ℝ := (1 - (α / (α - 1)) ^ 2) / (α / (α - 1)) ^ 2
  have hlim : Tendsto (fun n ↦
      1 + C1 * (Real.log (ε n) * (ε n) ^ (α - 1)) + C2 * (ε n) ^ (α - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add (hlog_mul.const_mul C1)).add (hrpow_zero.const_mul C2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hε_pos,
    hε_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hpos hlt
  have h1n : 1 ≤ n := by omega
  have hnm1_pos : 0 < n - 1 := by omega
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnm1_pos.ne'
  have hα_ne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h1α_ne : 1 - α ≠ 0 := (sub_neg.mpr hα).ne
  have hsplit_pow : (ε n) ^ α = (ε n) ^ (α - 1) * ε n := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  rw [integral_vertexZero_modelLaw h1n, avgEdgeProb_eq_of_le_one hα₀ hpos hlt.le,
    ite_eq_left hα.ne', Real.log_rpow hpos, hsplit_pow]
  simp only [C1, C2]
  field_simp [hnm1, hpos.ne', hα_ne, h1α_ne, hα₀.ne']; ring

/-- Theorem 1, Part 1 (combined statement): asymptotic expected degree across all three parameter
regimes $\alpha \in (0, 1)$, $\alpha = 1$, and $\alpha > 1$. -/
theorem tendsto_expected_degree_div {α : ℝ} (hα : 0 < α) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, (vertexZero n ω : ℝ) ∂modelLaw n α (ε n)) /
        if α < 1 then -(((n - 1 : ℕ) : ℝ) / (1 - α)) * (ε n) ^ α * Real.log ((ε n) ^ α)
        else if α = 1 then (((n - 1 : ℕ) : ℝ) / 2) * ε n * (Real.log (ε n)) ^ 2
        else ((n - 1 : ℕ) : ℝ) * (α / (α - 1)) ^ 2 * ε n) atTop (𝓝 1) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · simp only [hlt, ite_true]
    exact tendsto_expected_degree_div_lt_one hα hlt hε_pos hε_lim
  · simp only [lt_self_iff_false, ite_false, ite_true]
    exact tendsto_expected_degree_div_one hε_pos hε_lim
  · simp only [not_lt.mpr hgt.le, hgt.ne', ite_false]
    exact tendsto_expected_degree_div_one_lt hgt hε_pos hε_lim

/-! ### 4. Mixed-Poisson convergence in distribution (Theorem 1, Part 2) -/

/-- Rescaling map from Pareto vertex weight $w \in \mathbb{R}$ to the mixed-Poisson rate
$\Lambda(w) \in \mathbb{R}_{\ge 0}$ in Theorem 1. -/
def degreeMixingMap (α lam : ℝ) (w : ℝ) : ℝ≥0 :=
  Real.toNNReal <|
    if 0 < α ∧ α < 1 then (lam / (1 - α)) * w ^ α
    else if α = 1 then lam * w
    else if 1 < α then lam * (α / (α - 1)) * w
    else 0

/-- Definitional unfolding of `degreeMixingMap`. -/
theorem degreeMixingMap_def (α lam w : ℝ) :
    degreeMixingMap α lam w =
      Real.toNNReal (if 0 < α ∧ α < 1 then (lam / (1 - α)) * w ^ α
        else if α = 1 then lam * w
        else if 1 < α then lam * (α / (α - 1)) * w
        else 0) := rfl

/-- `degreeMixingMap α lam` is measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_degreeMixingMap (α lam : ℝ) : Measurable (degreeMixingMap α lam) := by
  rw [show degreeMixingMap α lam = fun w ↦ Real.toNNReal
      (if 0 < α ∧ α < 1 then (lam / (1 - α)) * w ^ α
        else if α = 1 then lam * w
        else if 1 < α then lam * (α / (α - 1)) * w
        else 0) from rfl]
  refine measurable_real_toNNReal.comp ?_
  split_ifs
  · exact measurable_const.mul (measurable_id.pow_const α)
  · exact measurable_const.mul measurable_id
  · exact measurable_const.mul measurable_id
  · exact measurable_const

/-- Distribution of the asymptotic mixed-Poisson rate parameter $\Lambda$ on $\mathbb{R}_{\ge 0}$,
obtained by pushing `paretoLaw α` forward along `degreeMixingMap α lam`. -/
def degreeMixingLaw (α lam : ℝ) : Measure ℝ≥0 :=
  (paretoLaw α).map (degreeMixingMap α lam)

/-- Definitional unfolding of `degreeMixingLaw`. -/
theorem degreeMixingLaw_def (α lam : ℝ) :
    degreeMixingLaw α lam = (paretoLaw α).map (degreeMixingMap α lam) := rfl

/-- `degreeMixingLaw α lam` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureDegreeMixingLaw (α lam : ℝ) :
    IsProbabilityMeasure (degreeMixingLaw α lam) := by
  rw [degreeMixingLaw_def]
  infer_instance

private lemma pgf_vertexZero_modelLaw {n : ℕ} (hn : 1 ≤ n) (α ε t : ℝ) :
    TauCeti.Probability.pgf (vertexZero n) (modelLaw n α ε) t =
      ∫ x, (1 + (t - 1) * (condEdgeProbUnit α ε x : ℝ)) ^ (n - 1) ∂paretoLaw α := by
  rw [TauCeti.Probability.pgf_def]
  have h1 := integral_mul_degreeRV_modelLaw n α ε ⟨0, hn⟩ (ψ := fun _ ↦ (1 : ℝ))
    (integrable_const 1) (fun k ↦ t ^ k)
  simp only [one_mul] at h1
  have hvz : (fun ω : SampleSpace n ↦ t ^ vertexZero n ω) =
      fun ω ↦ t ^ degreeRV n ⟨0, hn⟩ ω := by
    ext ω; rw [vertexZero_eq_of_pos hn]
  rw [hvz, h1]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hbin : ∫ k, t ^ k ∂Bin(n - 1, condEdgeProbUnit α ε x) =
      TauCeti.Probability.pgf id Bin(n - 1, condEdgeProbUnit α ε x) t := by
    rw [TauCeti.Probability.pgf_def]; rfl
  rw [hbin, TauCeti.Probability.pgf_binomial]
  congr 1; ring

private lemma tendsto_one_add_pow_sub_one_exp_of_tendsto {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 + g n) ^ (n - 1)) atTop (𝓝 (Real.exp L)) := by
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto hg
  have hg0 : Tendsto g atTop (𝓝 0) :=
    (hg.div_atTop tendsto_natCast_atTop_atTop).congr'
      (eventually_ne_atTop 0 |>.mono fun n hn ↦ mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn))
  have hbase : Tendsto (fun n : ℕ ↦ 1 + g n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hg0
  have hdiv : Tendsto (fun n : ℕ ↦ (1 + g n) ^ n / (1 + g n)) atTop (𝓝 (Real.exp L)) := by
    convert hpow.div hbase one_ne_zero using 1
    rw [div_one]
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hbase.eventually_ne one_ne_zero] with n hn hne
  have hpow_eq : (1 + g n) ^ n = (1 + g n) ^ (n - 1) * (1 + g n) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow_eq, mul_div_cancel_right₀ _ hne]

private lemma tendstoInDistribution_vertexZero_of_pointwise {α lam : ℝ} {ε : ℕ → ℝ}
    (hpoint : ∀ x : ℝ, 1 ≤ x →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (condEdgeProbUnit α (ε n) x : ℝ)) atTop
        (𝓝 (degreeMixingMap α lam x : ℝ))) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n α (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) := by
  refine ProbabilityTheory.tendstoInDistribution_nat_of_tendsto_pgf_Ioo
    (fun n ↦ (measurable_vertexZero n).aemeasurable) aemeasurable_id ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  have hpgf_lim :
      TauCeti.Probability.pgf id
          (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) t =
        ∫ x, Real.exp ((t - 1) * (degreeMixingMap α lam x : ℝ)) ∂paretoLaw α := by
    rw [TauCeti.Probability.pgf_mixedPoissonMeasure _ ht.1.le, mgf, degreeMixingLaw_def,
      integral_map (measurable_degreeMixingMap α lam).aemeasurable
        (by fun_prop : Continuous fun r : ℝ≥0 ↦ Real.exp ((t - 1) * (r : ℝ))).aestronglyMeasurable]
  rw [hpgf_lim]
  have hdct : Tendsto (fun n : ℕ ↦
      ∫ x, (1 + (t - 1) * (condEdgeProbUnit α (ε n) x : ℝ)) ^ (n - 1) ∂paretoLaw α) atTop
      (𝓝 (∫ x, Real.exp ((t - 1) * (degreeMixingMap α lam x : ℝ)) ∂paretoLaw α)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (F := fun n x ↦ (1 + (t - 1) * (condEdgeProbUnit α (ε n) x : ℝ)) ^ (n - 1))
      (fun n ↦ ?_) (integrable_const 1) ?_ ?_
    · have hm_c : Measurable (fun x : ℝ ↦ (condEdgeProbUnit α (ε n) x : ℝ)) := by
        simp_rw [coe_condEdgeProbUnit]
        have hsm : StronglyMeasurable (fun x : ℝ ↦
            ∫ y : ℝ, (edgeProbUnit (ε n) x y : ℝ) ∂paretoLaw α) :=
          (measurable_subtype_coe.comp
            (measurable_uncurry_edgeProbUnit (ε n))).stronglyMeasurable.integral_prod_right'
        exact hsm.measurable
      exact ((measurable_const.add (measurable_const.mul hm_c)).pow_const
        (n - 1)).aestronglyMeasurable
    · refine fun n ↦ ae_of_all _ fun x ↦ ?_
      set p := (condEdgeProbUnit α (ε n) x : ℝ)
      have hb0 : 0 ≤ 1 + (t - 1) * p := by nlinarith [ht.1, ht.2, (condEdgeProbUnit α (ε n) x).2.1,
        (condEdgeProbUnit α (ε n) x).2.2]
      have hb1 : 1 + (t - 1) * p ≤ 1 := by nlinarith [ht.2, (condEdgeProbUnit α (ε n) x).2.1]
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hb0]
      exact pow_le_one₀ hb0 hb1
    · filter_upwards [ae_one_le_paretoLaw α] with x hx
      exact tendsto_one_add_pow_sub_one_exp_of_tendsto
        (((hpoint x hx).const_mul (t - 1)).congr fun n ↦ by ring)
  exact hdct.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦
    (pgf_vertexZero_modelLaw hn α (ε n) t).symm)

private lemma tendsto_of_natCast_mul_tendsto {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 L)) :
    Tendsto g atTop (𝓝 0) :=
  (hg.div_atTop tendsto_natCast_atTop_atTop).congr'
    (eventually_ne_atTop 0 |>.mono fun _ hn ↦ mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn))

private lemma tendsto_rpow_zero_of_tendsto_zero {f : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n ↦ (f n) ^ p) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = (0 : ℝ) ^ p from (Real.zero_rpow hp.ne').symm]
  exact (Real.continuous_rpow_const hp.le).tendsto 0 |>.comp hf

private lemma tendsto_natCast_mul_of_eventually_eq_div {f : ℕ → ℝ} {lam : ℝ}
    (hf : ∀ᶠ n in atTop, f n = lam / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * f n) atTop (𝓝 lam) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hf] with n hn heq
  rw [heq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

private lemma eventually_pos_and_le_inv {ε : ℕ → ℝ} {x : ℝ} (hx_pos : 0 < x)
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < ε n ∧ x ≤ 1 / ε n := by
  filter_upwards [hε_pos,
    hε_zero.eventually (Iio_mem_nhds (one_div_pos.mpr hx_pos))] with n hpos hlt
  exact ⟨hpos, (le_div_iff₀' hpos).mpr (by rw [mul_comm]; exact ((lt_div_iff₀' hx_pos).mp hlt).le)⟩

private lemma tendsto_mul_condEdgeProbUnit_of_ne_one {α x L1 L2 : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hx_pos : 0 < x) {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop (𝓝 L1))
    (h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 L2)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (condEdgeProbUnit α (ε n) x : ℝ)) atTop
      (𝓝 (((α / (α - 1)) * x) * L1 + ((1 / (1 - α)) * x ^ α) * L2)) := by
  have hlim : Tendsto (fun n : ℕ ↦
      ((α / (α - 1)) * x) * ((n : ℝ) * ε n) +
        ((1 / (1 - α)) * x ^ α) * ((n : ℝ) * (ε n) ^ α)) atTop
      (𝓝 (((α / (α - 1)) * x) * L1 + ((1 / (1 - α)) * x ^ α) * L2)) :=
    (h1.const_mul _).add (h2.const_mul _)
  refine hlim.congr' ?_
  filter_upwards [eventually_pos_and_le_inv hx_pos hε_pos hε_zero] with n ⟨hpos, hle_inv⟩
  rw [coe_condEdgeProbUnit_eq hα₀ hpos hx_pos, ite_eq_left hle_inv, ite_eq_left hα₁,
    Real.mul_rpow hpos.le hx_pos.le]
  ring

/-- Theorem 1, Part 2 for $\alpha \in (0, 1)$ under asymptotic scaling
$n \varepsilon_n^\alpha \to \lambda$. -/
theorem tendstoInDistribution_degree_mixedPoisson_lt_one_of_tendsto {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 lam)) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n α (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) := by
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hrpow := tendsto_rpow_zero_of_tendsto_zero (one_div_pos.mpr hα₀)
      (tendsto_of_natCast_mul_tendsto hε_lim)
    exact hrpow.congr' (hε_pos.mono fun n hpos ↦ by
      rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hα₀.ne', Real.rpow_one])
  refine tendstoInDistribution_vertexZero_of_pointwise fun x hx ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (ε n) ^ α) * (ε n) ^ (1 - α)) atTop (𝓝 0) := by
    simpa using hε_lim.mul (tendsto_rpow_zero_of_tendsto_zero (sub_pos.mpr hα₁) hε_zero)
  have hn_eps : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop (𝓝 0) :=
    hmul.congr' (hε_pos.mono fun n hpos ↦ by
      rw [mul_assoc, ← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one])
  have htarget : (degreeMixingMap α lam x : ℝ) = (lam / (1 - α)) * x ^ α := by
    rw [degreeMixingMap_def, ite_eq_left ⟨hα₀, hα₁⟩, Real.coe_toNNReal]
    exact mul_nonneg (div_pos hlam (sub_pos.mpr hα₁)).le (Real.rpow_nonneg hx_pos.le α)
  rw [htarget]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    tendsto_mul_condEdgeProbUnit_of_ne_one hα₀ hα₁.ne hx_pos hε_pos hε_zero hn_eps hε_lim

/-- Theorem 1, Part 2 for $\alpha \in (0, 1)$ under exact scaling
$\varepsilon_n^\alpha = \lambda / n$. -/
theorem tendstoInDistribution_degree_mixedPoisson_lt_one {α lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hlam : 0 < lam) {ε : ℕ → ℝ}
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_eq : ∀ᶠ n in atTop, (ε n) ^ α = lam / (n : ℝ)) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n α (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) :=
  tendstoInDistribution_degree_mixedPoisson_lt_one_of_tendsto hα₀ hα₁ hlam hε_pos
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

/-- Theorem 1, Part 2 for $\alpha = 1$ under asymptotic scaling
$-n \varepsilon_n \ln \varepsilon_n \to \lambda$. -/
theorem tendstoInDistribution_degree_mixedPoisson_one_of_tendsto {lam : ℝ} (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (-ε n * Real.log (ε n))) atTop (𝓝 lam)) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n 1 (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw 1 lam)) := by
  have hneg_log_top : Tendsto (fun n : ℕ ↦ -Real.log (ε n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero_of_tendsto hε_pos hε_zero)
  have hn_eps : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop (𝓝 0) := by
    refine (hε_lim.div_atTop hneg_log_top).congr' ?_
    filter_upwards [hε_pos,
      hε_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hpos hlt
    have hlog_ne : Real.log (ε n) ≠ 0 := (Real.log_neg hpos (hlt.trans (by norm_num))).ne
    field_simp [hlog_ne]
  refine tendstoInDistribution_vertexZero_of_pointwise fun x hx ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have htarget : (degreeMixingMap 1 lam x : ℝ) = lam * x := by
    rw [degreeMixingMap_def, ite_eq_right (by norm_num), ite_eq_left rfl, Real.coe_toNNReal]
    exact mul_nonneg hlam.le hx_pos.le
  rw [htarget]
  have hlim : Tendsto (fun n : ℕ ↦
      x * ((n : ℝ) * (-ε n * Real.log (ε n))) +
        (x * (1 - Real.log x)) * ((n : ℝ) * ε n)) atTop (𝓝 (lam * x)) := by
    simpa [mul_zero, add_zero, mul_comm x lam] using
      (hε_lim.const_mul x).add (hn_eps.const_mul (x * (1 - Real.log x)))
  refine hlim.congr' ?_
  filter_upwards [eventually_pos_and_le_inv hx_pos hε_pos hε_zero] with n ⟨hpos, hle_inv⟩
  rw [coe_condEdgeProbUnit_eq zero_lt_one hpos hx_pos, ite_eq_left hle_inv,
    ite_eq_right (not_not.mpr rfl), Real.log_mul hpos.ne' hx_pos.ne']
  ring

/-- Theorem 1, Part 2 for $\alpha = 1$ under exact Lambert scaling
$-\varepsilon_n \ln \varepsilon_n = \lambda / n$. -/
theorem tendstoInDistribution_degree_mixedPoisson_one {lam : ℝ} (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hε_eq : ∀ᶠ n in atTop, -ε n * Real.log (ε n) = lam / (n : ℝ)) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n 1 (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw 1 lam)) :=
  tendstoInDistribution_degree_mixedPoisson_one_of_tendsto hlam hε_pos hε_zero
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

/-- Non-vacuity witness for the $\alpha = 1$ Lambert scaling hypothesis via the Intermediate Value
Theorem on $[0, e^{-1}]$. -/
theorem exists_lambert_scaling {lam : ℝ} (hlam : 0 < lam) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, -ε n * Real.log (ε n) = lam / (n : ℝ) := by
  let f : ℝ → ℝ := fun u ↦ -u * Real.log u
  have hf_cont : Continuous f := by
    rw [show f = Real.negMulLog from rfl]
    exact Real.continuous_negMulLog
  have hf_mono : StrictMonoOn f (Icc 0 (Real.exp (-1))) := fun x hx y hy hxy ↦ by
    dsimp only [f]; linarith [Real.mul_log_strictAntiOn hx hy hxy]
  have hf0 : f 0 = 0 := by simp [f]
  have hf_end : f (Real.exp (-1)) = Real.exp (-1) := by simp [f, Real.log_exp]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmem : ∀ n : ℕ, 1 ≤ n → lam / (n : ℝ) ≤ Real.exp (-1) →
      ∃ u ∈ Icc 0 (Real.exp (-1)), f u = lam / (n : ℝ) ∧ 0 < u := fun n hn hle ↦ by
    have hval_pos : 0 < lam / (n : ℝ) := div_pos hlam (Nat.cast_pos.mpr hn)
    have hivt : lam / (n : ℝ) ∈ f '' Icc 0 (Real.exp (-1)) :=
      intermediate_value_Icc hexp_pos.le hf_cont.continuousOn
        ⟨by rw [hf0]; exact hval_pos.le, by rw [hf_end]; exact hle⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := hivt
    exact ⟨u, hu_mem, hu_eq, lt_of_le_of_ne hu_mem.1 fun h0 ↦ by
      rw [← h0, hf0] at hu_eq; exact hval_pos.ne hu_eq⟩
  let ε : ℕ → ℝ := fun n ↦
    if h : 1 ≤ n ∧ lam / (n : ℝ) ≤ Real.exp (-1) then (hmem n h.1 h.2).choose
    else Real.exp (-1)
  have hdiv_zero : Tendsto (fun n : ℕ ↦ lam / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨ε, fun n ↦ ?_, ?_, ?_⟩
  · by_cases h : 1 ≤ n ∧ lam / (n : ℝ) ≤ Real.exp (-1)
    · simp only [ε, dite_eq_left h]; exact (hmem n h.1 h.2).choose_spec.2.2
    · simp only [ε, dite_eq_right h]; exact hexp_pos
  · rw [Metric.tendsto_nhds]; intro δ hδ
    set δ' : ℝ := min δ (Real.exp (-1))
    have hδ'_pos : 0 < δ' := lt_min hδ hexp_pos
    have hδ'_mem : δ' ∈ Icc 0 (Real.exp (-1)) := ⟨hδ'_pos.le, min_le_right _ _⟩
    have hfδ'_pos : 0 < f δ' := by
      rw [← hf0]; exact hf_mono ⟨le_rfl, hexp_pos.le⟩ hδ'_mem hδ'_pos
    filter_upwards [eventually_ge_atTop 1,
      hdiv_zero.eventually (Iio_mem_nhds (lt_min hexp_pos hfδ'_pos))] with n hn hlt
    have hle_exp : lam / (n : ℝ) ≤ Real.exp (-1) := (lt_of_lt_of_le hlt (min_le_left _ _)).le
    have hlt_fδ' : lam / (n : ℝ) < f δ' := lt_of_lt_of_le hlt (min_le_right _ _)
    have hspec := (hmem n hn hle_exp).choose_spec
    have hε_eq : ε n = (hmem n hn hle_exp).choose := dite_eq_left ⟨hn, hle_exp⟩
    have hlt_δ' : ε n < δ' := by
      by_contra hnot
      rw [hε_eq] at hnot
      have hmono := hf_mono.monotoneOn hδ'_mem hspec.1 (not_lt.mp hnot)
      rw [hspec.2.1] at hmono; linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_eq ▸ hspec.2.2)]
    exact hlt_δ'.trans_le (min_le_left _ _)
  · filter_upwards [eventually_ge_atTop 1,
      hdiv_zero.eventually (Iic_mem_nhds hexp_pos)] with n hn hle
    have hspec := (hmem n hn hle).choose_spec
    have hε_eq : ε n = (hmem n hn hle).choose := dite_eq_left ⟨hn, hle⟩
    change f (ε n) = lam / (n : ℝ); rw [hε_eq]; exact hspec.2.1

/-- Theorem 1, Part 2 for $\alpha > 1$ under asymptotic scaling $n \varepsilon_n \to \lambda$. -/
theorem tendstoInDistribution_degree_mixedPoisson_one_lt_of_tendsto {α lam : ℝ}
    (hα : 1 < α) (hlam : 0 < lam) {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop (𝓝 lam)) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n α (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_of_natCast_mul_tendsto hε_lim
  have hmul : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ε n) * (ε n) ^ (α - 1)) atTop (𝓝 0) := by
    simpa using hε_lim.mul (tendsto_rpow_zero_of_tendsto_zero (sub_pos.mpr hα) hε_zero)
  have hn_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ α) atTop (𝓝 0) :=
    hmul.congr' (hε_pos.mono fun n hpos ↦ by
      rw [mul_assoc, ← Real.rpow_one_add' hpos.le (by linarith), add_sub_cancel])
  refine tendstoInDistribution_vertexZero_of_pointwise fun x hx ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have htarget : (degreeMixingMap α lam x : ℝ) = lam * (α / (α - 1)) * x := by
    rw [degreeMixingMap_def, ite_eq_right (fun h ↦ by linarith [h.2]),
      ite_eq_right hα.ne', ite_eq_left hα, Real.coe_toNNReal]
    exact mul_nonneg (mul_nonneg hlam.le (div_pos hα₀ (sub_pos.mpr hα)).le) hx_pos.le
  rw [htarget]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    tendsto_mul_condEdgeProbUnit_of_ne_one hα₀ hα.ne' hx_pos hε_pos hε_zero hε_lim hn_pow

/-- Theorem 1, Part 2 for $\alpha > 1$ under exact scaling $\varepsilon_n = \lambda / n$. -/
theorem tendstoInDistribution_degree_mixedPoisson_one_lt {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n)
    (hε_eq : ∀ᶠ n in atTop, ε n = lam / (n : ℝ)) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n α (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) :=
  tendstoInDistribution_degree_mixedPoisson_one_lt_of_tendsto hα hlam hε_pos
    (tendsto_natCast_mul_of_eventually_eq_div hε_eq)

/-- Theorem 1, Part 2 (combined statement): convergence in distribution of `vertexZero n` to the
mixed-Poisson law `mixedPoissonMeasure (degreeMixingLaw α lam)` across all three regimes. -/
theorem tendstoInDistribution_degree_mixedPoisson {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hscale : (α < 1 → ∀ᶠ n in atTop, (ε n) ^ α = lam / (n : ℝ)) ∧
      (α = 1 → ∀ᶠ n in atTop, -ε n * Real.log (ε n) = lam / (n : ℝ)) ∧
      (1 < α → ∀ᶠ n in atTop, ε n = lam / (n : ℝ))) :
    TendstoInDistribution vertexZero atTop id (fun n ↦ modelLaw n α (ε n))
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · exact tendstoInDistribution_degree_mixedPoisson_lt_one hα hlt hlam hε_pos (hscale.1 hlt)
  · exact tendstoInDistribution_degree_mixedPoisson_one hlam hε_pos hε_lim (hscale.2.1 rfl)
  · exact tendstoInDistribution_degree_mixedPoisson_one_lt hgt hlam hε_pos (hscale.2.2 hgt)

/-! ### 5. Scale-free power-law tail of the limiting degree distribution -/

private lemma mixedPoissonMeasure_real_Ici_eq_integral (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (k : ℕ) :
    (TauCeti.Probability.mixedPoissonMeasure ρ).real (Set.Ici k) =
      ∫ r : ℝ≥0, (poissonMeasure r).real (Set.Ici k) ∂ρ := by
  have hmeas_fun : Measurable (fun r : ℝ≥0 ↦ (poissonMeasure r).real (Set.Ici k)) :=
    ((Measure.measurable_coe measurableSet_Ici).comp
      TauCeti.Probability.measurable_poissonMeasure).ennreal_toReal
  have hint : Integrable (fun r : ℝ≥0 ↦ (poissonMeasure r).real (Set.Ici k)) ρ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas_fun.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hlin : ∫⁻ r : ℝ≥0, ENNReal.ofReal ((poissonMeasure r).real (Set.Ici k)) ∂ρ =
      TauCeti.Probability.mixedPoissonMeasure ρ (Set.Ici k) := by
    rw [TauCeti.Probability.mixedPoissonMeasure_def,
      Measure.bind_apply measurableSet_Ici
        TauCeti.Probability.measurable_poissonMeasure.aemeasurable]
    exact lintegral_congr fun r ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [measureReal_def, ← hlin,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma poissonMeasure_real_Ici_le_exp_of_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {k : ℕ} {r : ℝ≥0} (hr : (r : ℝ) ≤ (1 - δ) * (k : ℝ)) :
    (poissonMeasure r).real (Set.Ici k) ≤ Real.exp ((δ + Real.log (1 - δ)) * (k : ℝ)) := by
  set t : ℝ := -Real.log (1 - δ)
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg h1mδ (by linarith))
  have hint_exp : Integrable (fun n : ℕ ↦ Real.exp (t * (n : ℝ))) (poissonMeasure r) := by
    have hmgf := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r t
    simpa only [Function.comp_def] using
      (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
        (by fun_prop) Measurable.of_discrete.aemeasurable).mp hmgf
  have hmean_exp : ∫ n : ℕ, Real.exp (t * (n : ℝ)) ∂poissonMeasure r =
      Real.exp ((r : ℝ) * (Real.exp t - 1)) := by
    have h := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) t
    rwa [mgf, integral_map Measurable.of_discrete.aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable] at h
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun n ↦ (Real.exp_pos _).le)
    hint_exp (Real.exp (t * (k : ℝ)))
  have hset : Set.Ici k = {n : ℕ | Real.exp (t * (k : ℝ)) ≤ Real.exp (t * (n : ℝ))} := by
    ext n
    simp only [mem_Ici, mem_ofPred_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ ht_pos, Nat.cast_le]
  rw [← hset, hmean_exp] at hmarkov
  have hle_exp : (poissonMeasure r).real (Set.Ici k) ≤
      Real.exp (-t * (k : ℝ) + (r : ℝ) * (Real.exp t - 1)) := by
    have hdiv : (poissonMeasure r).real (Set.Ici k) ≤
        Real.exp ((r : ℝ) * (Real.exp t - 1)) / Real.exp (t * (k : ℝ)) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1; ring
  refine hle_exp.trans (Real.exp_le_exp.mpr ?_)
  have hexpt : Real.exp t - 1 = δ / (1 - δ) := by
    rw [show t = -Real.log (1 - δ) from rfl, Real.exp_neg, Real.exp_log h1mδ]
    field_simp [h1mδ.ne']; ring
  have hsub : 0 ≤ Real.exp t - 1 := by rw [hexpt]; exact div_nonneg hδ₀.le h1mδ.le
  calc
    -t * (k : ℝ) + (r : ℝ) * (Real.exp t - 1)
      ≤ -t * (k : ℝ) + ((1 - δ) * (k : ℝ)) * (Real.exp t - 1) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hr hsub) (-t * (k : ℝ))
    _ = (δ + Real.log (1 - δ)) * (k : ℝ) := by
          rw [hexpt]; simp only [t, neg_neg]; field_simp [h1mδ.ne']; ring

private lemma poissonMeasure_real_Ici_ge_of_le {δ : ℝ} (hδ₀ : 0 < δ) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ≥0} (hr : (1 + δ) * (k : ℝ) ≤ (r : ℝ)) :
    1 - (1 + δ) / (δ ^ 2 * (k : ℝ)) ≤ (poissonMeasure r).real (Set.Ici k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1pδ : 0 < 1 + δ := by linarith
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (mul_pos h1pδ hk_pos) hr
  have hmem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure r) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
  set c : ℝ := (δ / (1 + δ)) * (r : ℝ)
  have hc_pos : 0 < c := mul_pos (div_pos hδ₀ h1pδ) hr_pos
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hc_pos
  rw [TauCeti.Probability.integral_natCast_poissonMeasure,
    TauCeti.Probability.variance_natCast_poissonMeasure] at hcheb
  have hsub : {n : ℕ | n < k} ⊆ {n : ℕ | c ≤ |(n : ℝ) - (r : ℝ)|} := fun n hn ↦ by
    have hnk : (n : ℝ) ≤ (k : ℝ) := (Nat.cast_lt.mpr hn).le
    have hkr : (k : ℝ) ≤ (r : ℝ) / (1 + δ) := (le_div_iff₀' h1pδ).mpr hr
    have h1 : (r : ℝ) - (r : ℝ) / (1 + δ) = c := by simp only [c]; field_simp [h1pδ.ne']; ring
    exact (show c ≤ (r : ℝ) - (n : ℝ) by linarith).trans
      (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
  have hle_lt : (poissonMeasure r).real {n : ℕ | n < k} ≤ (1 + δ) / (δ ^ 2 * (k : ℝ)) := by
    have hm1 : (poissonMeasure r).real {n : ℕ | n < k} ≤
        (poissonMeasure r).real {n : ℕ | c ≤ |(n : ℝ) - (r : ℝ)|} := measureReal_mono hsub
    have hm2 : (poissonMeasure r).real {n : ℕ | c ≤ |(n : ℝ) - (r : ℝ)|} ≤ (r : ℝ) / c ^ 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hcalc : (r : ℝ) / c ^ 2 = (1 + δ) ^ 2 / (δ ^ 2 * (r : ℝ)) := by
      simp only [c]; field_simp [hδ₀.ne', h1pδ.ne', hr_pos.ne']
    have hm3 : (1 + δ) ^ 2 / (δ ^ 2 * (r : ℝ)) ≤ (1 + δ) / (δ ^ 2 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hδ₀) hr_pos)
        (mul_pos (sq_pos_of_pos hδ₀) hk_pos)]
      calc
        (1 + δ) ^ 2 * (δ ^ 2 * (k : ℝ))
          = (1 + δ) * δ ^ 2 * ((1 + δ) * (k : ℝ)) := by ring
        _ ≤ (1 + δ) * δ ^ 2 * (r : ℝ) := by gcongr
        _ = (1 + δ) * (δ ^ 2 * (r : ℝ)) := by ring
    exact hm1.trans (hm2.trans (hcalc ▸ hm3))
  have hcompl : (Set.Ici k)ᶜ = {n : ℕ | n < k} := by ext n; simp
  have hreal_compl := measureReal_compl (μ := poissonMeasure r) (s := Set.Ici k) measurableSet_Ici
  rw [probReal_univ, hcompl] at hreal_compl
  linarith

private lemma tendsto_mixedPoisson_tail_of_pareto_tail {ρ : Measure ℝ≥0} [IsProbabilityMeasure ρ]
    {z₀ C β : ℝ} (hC : 0 < C) (hβ : 0 < β)
    (htail : ∀ z : ℝ, z₀ ≤ z → ρ.real {r : ℝ≥0 | z ≤ (r : ℝ)} = C * z ^ (-β)) :
    Tendsto (fun k : ℕ ↦ (TauCeti.Probability.mixedPoissonMeasure ρ).real (Set.Ici k) /
      (C * (k : ℝ) ^ (-β))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hε' : 0 < min ε 1 := lt_min hε zero_lt_one
  have hlim_p : Tendsto (fun d : ℝ ↦ (1 + d) ^ (-β)) (𝓝 0) (𝓝 1) := by
    simpa using (((continuousAt_const (x := (0 : ℝ)) (y := (1 : ℝ))).add continuousAt_id).rpow
      continuousAt_const (Or.inl (by norm_num))).tendsto
  have hlim_m : Tendsto (fun d : ℝ ↦ (1 - d) ^ (-β)) (𝓝 0) (𝓝 1) := by
    simpa using (((continuousAt_const (x := (0 : ℝ)) (y := (1 : ℝ))).sub continuousAt_id).rpow
      continuousAt_const (Or.inl (by norm_num))).tendsto
  obtain ⟨δ, hδ_pos, hδ_half, hδ_lo, hδ_hi⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
        1 - (min ε 1) / 2 < (1 + δ) ^ (-β) ∧ (1 - δ) ^ (-β) < 1 + (min ε 1) / 2 := by
    have h1 := (hlim_p.eventually (Ioi_mem_nhds (by linarith : 1 - (min ε 1) / 2 < 1))).and
      (hlim_m.eventually (Iio_mem_nhds (by linarith : 1 < 1 + (min ε 1) / 2)))
    obtain ⟨r, hr_pos, hr_mem⟩ := Metric.mem_nhds_iff.mp h1
    let δ : ℝ := min (r / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
    have hδ_ball : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    exact ⟨δ, hδ0, (min_le_right _ _).trans_lt (by norm_num),
      (hr_mem hδ_ball).1, (hr_mem hδ_ball).2⟩
  have h1mδ : 0 < 1 - δ := by linarith
  have hcδ_pos : 0 < -(δ + Real.log (1 - δ)) := by
    linarith [Real.log_lt_sub_one_of_pos h1mδ (by linarith)]
  set cδ : ℝ := -(δ + Real.log (1 - δ))
  have hexp_zero : Tendsto (fun k : ℕ ↦ (1 / C) * (k : ℝ) ^ β * Real.exp (-cδ * (k : ℝ)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_assoc] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β cδ hcδ_pos).const_mul (1 / C)).comp
        tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun k : ℕ ↦ (1 + δ) / (δ ^ 2 * (k : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr fun k ↦ by rw [div_div]
  have hk_large : ∀ᶠ k : ℕ in atTop, z₀ ≤ (1 - δ) * (k : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop h1mδ).eventually_ge_atTop z₀
  filter_upwards [eventually_ge_atTop 1, hk_large,
    hexp_zero.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (min ε 1) / 2)),
    hinv_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (min ε 1) / 2))] with
    k hk hk_z₀ hexp_lt hinv_lt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdenom_pos : 0 < C * (k : ℝ) ^ (-β) := mul_pos hC (Real.rpow_pos_of_pos hk_pos (-β))
  have hmeas_fun : Measurable (fun r : ℝ≥0 ↦ (poissonMeasure r).real (Set.Ici k)) :=
    ((Measure.measurable_coe measurableSet_Ici).comp
      TauCeti.Probability.measurable_poissonMeasure).ennreal_toReal
  have hint : Integrable (fun r : ℝ≥0 ↦ (poissonMeasure r).real (Set.Ici k)) ρ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas_fun.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  set S_lo : Set ℝ≥0 := {r : ℝ≥0 | (1 - δ) * (k : ℝ) ≤ (r : ℝ)}
  set S_hi : Set ℝ≥0 := {r : ℝ≥0 | (1 + δ) * (k : ℝ) ≤ (r : ℝ)}
  have hm_lo : MeasurableSet S_lo := measurableSet_le measurable_const measurable_coe_nnreal_real
  have hm_hi : MeasurableSet S_hi := measurableSet_le measurable_const measurable_coe_nnreal_real
  have hupper_int : (TauCeti.Probability.mixedPoissonMeasure ρ).real (Set.Ici k) ≤
      (1 - δ) ^ (-β) * (C * (k : ℝ) ^ (-β)) + Real.exp (-cδ * (k : ℝ)) := by
    rw [mixedPoissonMeasure_real_Ici_eq_integral ρ k, ← integral_add_compl hm_lo hint]
    have hpart1 : (∫ r in S_lo, (poissonMeasure r).real (Set.Ici k) ∂ρ) ≤
        (1 - δ) ^ (-β) * (C * (k : ℝ) ^ (-β)) := by
      have hle1 : (∫ r in S_lo, (poissonMeasure r).real (Set.Ici k) ∂ρ) ≤
          ∫ _ in S_lo, (1 : ℝ) ∂ρ :=
        setIntegral_mono_on hint.integrableOn (integrable_const 1).integrableOn hm_lo
          fun _ _ ↦ measureReal_le_one
      rw [setIntegral_const, smul_eq_mul, mul_one, htail ((1 - δ) * (k : ℝ)) hk_z₀,
        Real.mul_rpow h1mδ.le hk_pos.le] at hle1
      linarith [hle1]
    have hpart2 : (∫ r in S_loᶜ, (poissonMeasure r).real (Set.Ici k) ∂ρ) ≤
        Real.exp (-cδ * (k : ℝ)) := by
      have hle_exp : (∫ r in S_loᶜ, (poissonMeasure r).real (Set.Ici k) ∂ρ) ≤
          ∫ _ in S_loᶜ, Real.exp (-cδ * (k : ℝ)) ∂ρ :=
        setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
          hm_lo.compl fun r hr ↦
            (poissonMeasure_real_Ici_le_exp_of_le hδ_pos (by linarith) (not_le.mp hr).le).trans_eq
              (by simp [cδ])
      rw [setIntegral_const, smul_eq_mul] at hle_exp
      exact hle_exp.trans (mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one)
    exact add_le_add hpart1 hpart2
  have hlower_int : (1 - (1 + δ) / (δ ^ 2 * (k : ℝ))) * (1 + δ) ^ (-β) *
      (C * (k : ℝ) ^ (-β)) ≤ (TauCeti.Probability.mixedPoissonMeasure ρ).real (Set.Ici k) := by
    rw [mixedPoissonMeasure_real_Ici_eq_integral ρ k]
    have hk_hi_z₀ : z₀ ≤ (1 + δ) * (k : ℝ) := hk_z₀.trans (by nlinarith [hk_pos])
    have h1 := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ measureReal_nonneg) (s := S_hi)
    have h2 : (∫ _ in S_hi, (1 - (1 + δ) / (δ ^ 2 * (k : ℝ))) ∂ρ) ≤
        ∫ r in S_hi, (poissonMeasure r).real (Set.Ici k) ∂ρ :=
      setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn hm_hi
        fun r hr ↦ poissonMeasure_real_Ici_ge_of_le hδ_pos hk hr
    rw [setIntegral_const, smul_eq_mul, htail ((1 + δ) * (k : ℝ)) hk_hi_z₀,
      Real.mul_rpow (by linarith) hk_pos.le] at h2
    calc
      (1 - (1 + δ) / (δ ^ 2 * (k : ℝ))) * (1 + δ) ^ (-β) * (C * (k : ℝ) ^ (-β))
        = (C * ((1 + δ) ^ (-β) * (k : ℝ) ^ (-β))) * (1 - (1 + δ) / (δ ^ 2 * (k : ℝ))) := by ring
      _ ≤ ∫ r in S_hi, (poissonMeasure r).real (Set.Ici k) ∂ρ := h2
      _ ≤ ∫ r : ℝ≥0, (poissonMeasure r).real (Set.Ici k) ∂ρ := h1
  have hupper_ratio : (TauCeti.Probability.mixedPoissonMeasure ρ).real (Set.Ici k) /
      (C * (k : ℝ) ^ (-β)) < 1 + min ε 1 := by
    rw [div_lt_iff₀ hdenom_pos]
    have hexp_bound : Real.exp (-cδ * (k : ℝ)) < ((min ε 1) / 2) * (C * (k : ℝ) ^ (-β)) := by
      have hmul := mul_lt_mul_of_pos_right hexp_lt hdenom_pos
      have hcancel : (1 / C) * (k : ℝ) ^ β * Real.exp (-cδ * (k : ℝ)) * (C * (k : ℝ) ^ (-β)) =
          Real.exp (-cδ * (k : ℝ)) := by
        calc
          (1 / C) * (k : ℝ) ^ β * Real.exp (-cδ * (k : ℝ)) * (C * (k : ℝ) ^ (-β))
            = ((1 / C) * C) * ((k : ℝ) ^ β * (k : ℝ) ^ (-β)) * Real.exp (-cδ * (k : ℝ)) := by ring
          _ = Real.exp (-cδ * (k : ℝ)) := by
                rw [one_div_mul_cancel hC.ne', ← Real.rpow_add hk_pos, add_neg_cancel,
                  Real.rpow_zero, one_mul, one_mul]
      linarith [hcancel]
    have h1 := mul_lt_mul_of_pos_right hδ_hi hdenom_pos
    linarith
  have hlower_ratio : 1 - min ε 1 <
      (TauCeti.Probability.mixedPoissonMeasure ρ).real (Set.Ici k) / (C * (k : ℝ) ^ (-β)) := by
    rw [lt_div_iff₀ hdenom_pos]
    have hp_pos : 0 < (1 + δ) ^ (-β) := Real.rpow_pos_of_pos (by linarith) (-β)
    have hp_le1 : (1 + δ) ^ (-β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hβ.le)
    have hprod : 1 - min ε 1 < (1 - (1 + δ) / (δ ^ 2 * (k : ℝ))) * (1 + δ) ^ (-β) := by
      nlinarith [hinv_lt, hδ_lo]
    exact (mul_lt_mul_of_pos_right hprod hdenom_pos).trans_le hlower_int
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [min_le_left ε 1], by linarith [min_le_left ε 1]⟩

private lemma degreeMixingLaw_real_Ici_lt_one {α lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hlam : 0 < lam) {z : ℝ} (hz : lam / (1 - α) ≤ z) :
    (degreeMixingLaw α lam).real {r : ℝ≥0 | z ≤ (r : ℝ)} = (lam / (1 - α)) * z ^ (-1 : ℝ) := by
  set c : ℝ := lam / (1 - α)
  have hc_pos : 0 < c := div_pos hlam (sub_pos.mpr hα₁)
  have hz_pos : 0 < z := lt_of_lt_of_le hc_pos hz
  have hm_set : MeasurableSet {r : ℝ≥0 | z ≤ (r : ℝ)} :=
    measurableSet_le measurable_const measurable_coe_nnreal_real
  rw [degreeMixingLaw_def, map_measureReal_apply (measurable_degreeMixingMap α lam) hm_set]
  have hae : (degreeMixingMap α lam ⁻¹' {r : ℝ≥0 | z ≤ (r : ℝ)}) =ᵐ[paretoLaw α]
      Ici ((z / c) ^ (1 / α)) := by
    filter_upwards [ae_one_le_paretoLaw α] with w hw
    have hw_pos : 0 < w := zero_lt_one.trans_le hw
    simp only [mem_preimage, mem_ofPred_eq, degreeMixingMap_def, mem_Ici]
    rw [ite_eq_left (⟨hα₀, hα₁⟩ : 0 < α ∧ α < 1),
      Real.coe_toNNReal _ (mul_nonneg hc_pos.le (Real.rpow_nonneg hw_pos.le α))]
    have hiff : z ≤ c * w ^ α ↔ (z / c) ^ (1 / α) ≤ w := calc
      z ≤ c * w ^ α ↔ z / c ≤ w ^ α := (div_le_iff₀' hc_pos).symm
      _ ↔ (z / c) ^ (1 / α) ≤ (w ^ α) ^ (1 / α) :=
          (Real.rpow_le_rpow_iff (div_pos hz_pos hc_pos).le
            (Real.rpow_nonneg hw_pos.le α) (one_div_pos.mpr hα₀)).symm
      _ ↔ (z / c) ^ (1 / α) ≤ w := by
          rw [← Real.rpow_mul hw_pos.le, mul_one_div_cancel hα₀.ne', Real.rpow_one]
    exact hiff
  have hzc_ge1 : 1 ≤ (z / c) ^ (1 / α) :=
    Real.one_le_rpow ((one_le_div hc_pos).mpr hz) (one_div_pos.mpr hα₀).le
  rw [measureReal_congr hae, paretoLaw_real_Ici hα₀ hzc_ge1,
    ← Real.rpow_mul (div_pos hz_pos hc_pos).le, mul_neg, one_div_mul_cancel hα₀.ne',
    Real.rpow_neg_one, inv_div, div_eq_mul_inv, Real.rpow_neg_one]

private lemma degreeMixingLaw_real_Ici_one {lam : ℝ} (hlam : 0 < lam) {z : ℝ} (hz : lam ≤ z) :
    (degreeMixingLaw 1 lam).real {r : ℝ≥0 | z ≤ (r : ℝ)} = lam * z ^ (-1 : ℝ) := by
  have hm_set : MeasurableSet {r : ℝ≥0 | z ≤ (r : ℝ)} :=
    measurableSet_le measurable_const measurable_coe_nnreal_real
  rw [degreeMixingLaw_def, map_measureReal_apply (measurable_degreeMixingMap 1 lam) hm_set]
  have hae : (degreeMixingMap 1 lam ⁻¹' {r : ℝ≥0 | z ≤ (r : ℝ)}) =ᵐ[paretoLaw 1] Ici (z / lam) := by
    filter_upwards [ae_one_le_paretoLaw 1] with w hw
    have hw_pos : 0 < w := zero_lt_one.trans_le hw
    simp only [mem_preimage, mem_ofPred_eq, mem_Ici]
    rw [degreeMixingMap_def, ite_eq_right (by norm_num : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1)),
      ite_eq_left (rfl : (1 : ℝ) = 1), Real.coe_toNNReal _ (mul_nonneg hlam.le hw_pos.le)]
    exact (div_le_iff₀' hlam).symm
  rw [measureReal_congr hae, paretoLaw_real_Ici zero_lt_one ((one_le_div hlam).mpr hz),
    Real.rpow_neg_one, inv_div, div_eq_mul_inv, Real.rpow_neg_one]

private lemma degreeMixingLaw_real_Ici_one_lt {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam)
    {z : ℝ} (hz : lam * (α / (α - 1)) ≤ z) :
    (degreeMixingLaw α lam).real {r : ℝ≥0 | z ≤ (r : ℝ)} =
      (lam ^ α * (α / (α - 1)) ^ α) * z ^ (-α) := by
  set c : ℝ := lam * (α / (α - 1))
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hc_pos : 0 < c := mul_pos hlam (div_pos hα₀ (sub_pos.mpr hα))
  have hz_pos : 0 < z := lt_of_lt_of_le hc_pos hz
  have hm_set : MeasurableSet {r : ℝ≥0 | z ≤ (r : ℝ)} :=
    measurableSet_le measurable_const measurable_coe_nnreal_real
  rw [degreeMixingLaw_def, map_measureReal_apply (measurable_degreeMixingMap α lam) hm_set]
  have hae : (degreeMixingMap α lam ⁻¹' {r : ℝ≥0 | z ≤ (r : ℝ)}) =ᵐ[paretoLaw α] Ici (z / c) := by
    filter_upwards [ae_one_le_paretoLaw α] with w hw
    have hw_pos : 0 < w := zero_lt_one.trans_le hw
    simp only [mem_preimage, mem_ofPred_eq, mem_Ici]
    rw [degreeMixingMap_def, ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_right hα.ne',
      ite_eq_left hα, Real.coe_toNNReal _ (mul_nonneg hc_pos.le hw_pos.le)]
    exact (div_le_iff₀' hc_pos).symm
  rw [measureReal_congr hae, paretoLaw_real_Ici hα₀ ((one_le_div hc_pos).mpr hz),
    Real.rpow_neg (div_pos hz_pos hc_pos).le, Real.div_rpow hz_pos.le hc_pos.le,
    inv_div, div_eq_mul_inv, ← Real.rpow_neg hz_pos.le,
    show c ^ α = lam ^ α * (α / (α - 1)) ^ α from
      Real.mul_rpow hlam.le (div_pos hα₀ (sub_pos.mpr hα)).le]

/-- Scale-free power-law tail of $D_\infty$ for $\alpha \in (0, 1)$:
$\mathbb{P}(D_\infty \ge k) \sim \frac{\lambda}{1 - \alpha} k^{-1}$. -/
theorem tendsto_mixedPoisson_tail_mul_rpow_lt_one {α lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)).real (Set.Ici k) /
        ((lam / (1 - α)) * (k : ℝ) ^ (-1 : ℝ))) atTop (𝓝 1) :=
  tendsto_mixedPoisson_tail_of_pareto_tail
    (div_pos hlam (sub_pos.mpr hα₁)) zero_lt_one
    (fun _ hz ↦ degreeMixingLaw_real_Ici_lt_one hα₀ hα₁ hlam hz)

/-- Scale-free power-law tail of $D_\infty$ for $\alpha = 1$:
$\mathbb{P}(D_\infty \ge k) \sim \lambda k^{-1}$. -/
theorem tendsto_mixedPoisson_tail_mul_rpow_one {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw 1 lam)).real (Set.Ici k) /
        (lam * (k : ℝ) ^ (-1 : ℝ))) atTop (𝓝 1) :=
  tendsto_mixedPoisson_tail_of_pareto_tail hlam zero_lt_one
    (fun _ hz ↦ degreeMixingLaw_real_Ici_one hlam hz)

/-- Scale-free power-law tail of $D_\infty$ for $\alpha > 1$: $\mathbb{P}(D_\infty \ge k) \sim
\lambda^\alpha \left(\frac{\alpha}{\alpha - 1}\right)^\alpha k^{-\alpha}$. -/
theorem tendsto_mixedPoisson_tail_mul_rpow_one_lt {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)).real (Set.Ici k) /
        (lam ^ α * (α / (α - 1)) ^ α * (k : ℝ) ^ (-α))) atTop (𝓝 1) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hC_pos : 0 < lam ^ α * (α / (α - 1)) ^ α :=
    mul_pos (Real.rpow_pos_of_pos hlam α) (Real.rpow_pos_of_pos (div_pos hα₀ (sub_pos.mpr hα)) α)
  exact tendsto_mixedPoisson_tail_of_pareto_tail hC_pos hα₀
    (fun _ hz ↦ degreeMixingLaw_real_Ici_one_lt hα hlam hz)

/-- Scale-free power-law tail of the limiting degree distribution $D_\infty$ across all three
regimes $\alpha \in (0, 1)$, $\alpha = 1$, and $\alpha > 1$. -/
theorem tendsto_mixedPoisson_tail_mul_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Tendsto (fun k : ℕ ↦
      (TauCeti.Probability.mixedPoissonMeasure (degreeMixingLaw α lam)).real (Set.Ici k) /
        if α < 1 then (lam / (1 - α)) * (k : ℝ) ^ (-1 : ℝ)
        else if α = 1 then lam * (k : ℝ) ^ (-1 : ℝ)
        else lam ^ α * (α / (α - 1)) ^ α * (k : ℝ) ^ (-α)) atTop (𝓝 1) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · simp only [hlt, ite_true]
    exact tendsto_mixedPoisson_tail_mul_rpow_lt_one hα hlt hlam
  · simp only [lt_self_iff_false, ite_false, ite_true]
    exact tendsto_mixedPoisson_tail_mul_rpow_one hlam
  · simp only [not_lt.mpr hgt.le, hgt.ne', ite_false]
    exact tendsto_mixedPoisson_tail_mul_rpow_one_lt hgt hlam

end Papers.arxiv_2610_29564

end
