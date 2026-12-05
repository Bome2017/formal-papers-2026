module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28162.FisherIdentities
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Second-Order KL Curvature and Divergence-to-Fisher Reduction

Formalization of the second-order KL curvature lemma, quadratic Taylor expansion, and
conditional derivation of the Amari–Kobayashi conjecture from the correlated Boolean divergence
conjecture in Section 4 of Jun Chen, Shun Watanabe, and Lei Yu, *On The Most Discriminative
Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`).

## Main declarations

- `Papers.arxiv_2607_28162.deriv_klDiv_eq_zero`
- `Papers.arxiv_2607_28162.iteratedDeriv_two_klDiv_eq_correlatedFisherInfo`
- `Papers.arxiv_2607_28162.tendsto_two_mul_klDiv_div_sq_eq_correlatedFisherInfo`
- `Papers.arxiv_2607_28162.amariKobayashiConjecture_of_correlatedBooleanDivergenceConjecture`

## Source correspondence

- `Most-Discriminative-Function.tex`, Section 4, the curvature lemma
  (`\frac{d^2}{d\rho_0^2} D(\dots)\big|_{\rho_0=\rho} = G`) and the Taylor-limit implication from
  `\eqref{eq:divergence-conjecture}` to `\eqref{eq:AK-conjecture}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open Filter MeasureTheory
open scoped BigOperators BooleanFunction ENNReal Topology

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

private def cornerProb {n : ℕ} (f g : Ω[n] → ℝ) (u v : Bool) (r : ℝ) : ℝ :=
  (if u then marginalNeg f else marginalPos f) *
    (if v then marginalNeg g else marginalPos g) +
    σ u * σ v * crossCorrCoeff f g r

private def cornerProbDeriv {n : ℕ} (f g : Ω[n] → ℝ) (u v : Bool) (r : ℝ) : ℝ :=
  σ u * σ v * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
    (S.card : ℝ) * r ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) / 4

private lemma cornerProb_eq_real_singleton {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (u v : Bool) :
    (realOutputJointFamily f g r).real {(σ u, σ v)} = cornerProb f g u v r := by
  rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hr),
    realOutputJointMeasure_real_singleton_boolSign hf hg r (Set.Ioo_subset_Icc_self hr) u v]
  rfl

private lemma cornerProb_pos {n : ℕ} {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (u v : Bool) :
    0 < cornerProb f g u v r := by
  rw [← cornerProb_eq_real_singleton hf hg hr u v,
    realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hr)]
  exact realOutputJointMeasure_singleton_pos_of_not_const hf hg hf_nc hg_nc hr u v

private lemma sum_cornerProb_eq_one {n : ℕ} (f g : Ω[n] → ℝ) (r : ℝ) :
    ∑ u : Bool, ∑ v : Bool, cornerProb f g u v r = 1 := by
  simp only [cornerProb, marginalPos_def, marginalNeg_def, Fintype.sum_bool,
    ↓reduceIte, Bool.false_eq_true, boolSign_false, boolSign_true]
  ring

private lemma hasDerivAt_cornerProb {n : ℕ} (f g : Ω[n] → ℝ) (u v : Bool) (r : ℝ) :
    HasDerivAt (cornerProb f g u v) (cornerProbDeriv f g u v r) r := by
  have hcc : cornerProb f g u v = fun x : ℝ ↦
      (if u then marginalNeg f else marginalPos f) * (if v then marginalNeg g else marginalPos g) +
      σ u * σ v * ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        x ^ S.card * fourierCoeff f S * fourierCoeff g S) / 4) := by
    ext x; simp only [cornerProb, crossCorrCoeff_eq_sum]
  rw [hcc]
  have hsum : HasDerivAt (fun x : ℝ ↦
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        x ^ S.card * fourierCoeff f S * fourierCoeff g S)
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        (S.card : ℝ) * r ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) r :=
    HasDerivAt.fun_sum fun S _ ↦ by
      simpa [mul_assoc] using
        ((hasDerivAt_pow S.card r).mul_const (fourierCoeff f S)).mul_const (fourierCoeff g S)
  exact ((hasDerivAt_const r _).add ((hsum.div_const 4).const_mul (σ u * σ v))).congr_deriv
    (by dsimp [cornerProbDeriv]; ring)

private lemma differentiable_cornerProbDeriv {n : ℕ} (f g : Ω[n] → ℝ) (u v : Bool) :
    Differentiable ℝ (cornerProbDeriv f g u v) := by
  have hfn : cornerProbDeriv f g u v = fun r : ℝ ↦
      (σ u * σ v * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        (S.card : ℝ) * r ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) / 4 := rfl
  rw [hfn]
  refine (Differentiable.const_mul (Differentiable.fun_sum fun S _ ↦ ?_) _).div_const 4
  exact ((differentiable_pow (S.card - 1)).const_mul _ |>.mul_const _).mul_const _

private lemma sum_cornerProbDeriv_eq_zero {n : ℕ} (f g : Ω[n] → ℝ) (r : ℝ) :
    ∑ u : Bool, ∑ v : Bool, cornerProbDeriv f g u v r = 0 := by
  have hd : HasDerivAt (fun x ↦ ∑ u : Bool, ∑ v : Bool, cornerProb f g u v x)
      (∑ u : Bool, ∑ v : Bool, cornerProbDeriv f g u v r) r :=
    HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ hasDerivAt_cornerProb f g u v r
  have hconst : (fun x ↦ ∑ u : Bool, ∑ v : Bool, cornerProb f g u v x) = fun _ ↦ 1 :=
    funext (sum_cornerProb_eq_one f g)
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const r 1)

private lemma sum_deriv_cornerProbDeriv_eq_zero {n : ℕ} (f g : Ω[n] → ℝ) (r : ℝ) :
    ∑ u : Bool, ∑ v : Bool, deriv (cornerProbDeriv f g u v) r = 0 := by
  have hd : HasDerivAt (fun x ↦ ∑ u : Bool, ∑ v : Bool, cornerProbDeriv f g u v x)
      (∑ u : Bool, ∑ v : Bool, deriv (cornerProbDeriv f g u v) r) r :=
    HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦
      (differentiable_cornerProbDeriv f g u v r).hasDerivAt
  have hconst : (fun x ↦ ∑ u : Bool, ∑ v : Bool, cornerProbDeriv f g u v x) = fun _ ↦ 0 :=
    funext (sum_cornerProbDeriv_eq_zero f g)
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const r 0)

private def klApprox {n : ℕ} (f g : Ω[n] → ℝ) (ρ r : ℝ) : ℝ :=
  ∑ u : Bool, ∑ v : Bool,
    cornerProb f g u v r * Real.log (cornerProb f g u v r / cornerProb f g u v ρ)

private def klApproxDeriv {n : ℕ} (f g : Ω[n] → ℝ) (ρ r : ℝ) : ℝ :=
  ∑ u : Bool, ∑ v : Bool,
    (cornerProbDeriv f g u v r * Real.log (cornerProb f g u v r / cornerProb f g u v ρ) +
      cornerProbDeriv f g u v r)

private lemma toReal_klDiv_eq_klApprox {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {r ρ : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (InformationTheory.klDiv (realOutputJointFamily f g r)
      (realOutputJointFamily f g ρ)).toReal = klApprox f g ρ r := by
  rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hr),
    realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ)]
  set μ := realOutputJointMeasure f g r (Set.Ioo_subset_Icc_self hr)
  set ν := realOutputJointMeasure f g ρ (Set.Ioo_subset_Icc_self hρ)
  have hν_ne : ∀ u v : Bool, ν {(σ u, σ v)} ≠ 0 := fun u v h0 ↦ by
    have hp := realOutputJointMeasure_singleton_pos_of_not_const hf hg hf_nc hg_nc hρ u v
    simp [ν, Measure.real, h0] at hp
  have hac := realOutputJointMeasure_ac_of_not_const hf hg hf_nc hg_nc hr hρ
  have hint : Integrable (llr μ ν) μ := by
    dsimp only [μ]
    rw [realOutputJointMeasure_def, integrable_map_measure
      (measurable_llr _ _).aestronglyMeasurable (measurable_of_finite _).aemeasurable]
    exact Integrable.of_finite
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_realOutputJointMeasure_of_boolValued hf hg r
      (Set.Ioo_subset_Icc_self hr) _]
  have hsum : (∑ u : Bool, ∑ v : Bool, μ.real {(σ u, σ v)} * llr μ ν (σ u, σ v)) =
      klApprox f g ρ r := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν (σ u, σ v) (hν_ne u v)
      (measure_ne_top ν _)]
    change (realOutputJointMeasure f g r (Set.Ioo_subset_Icc_self hr)).real {(σ u, σ v)} *
        Real.log ((realOutputJointMeasure f g r (Set.Ioo_subset_Icc_self hr)).real {(σ u, σ v)} /
          (realOutputJointMeasure f g ρ (Set.Ioo_subset_Icc_self hρ)).real {(σ u, σ v)}) =
      cornerProb f g u v r * Real.log (cornerProb f g u v r / cornerProb f g u v ρ)
    rw [← realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hr),
      ← realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ),
      cornerProb_eq_real_singleton hf hg hr u v, cornerProb_eq_real_singleton hf hg hρ u v]
  rw [hsum]
  refine ENNReal.toReal_ofReal ?_
  have hgibbs : ∑ u : Bool, ∑ v : Bool, (cornerProb f g u v r - cornerProb f g u v ρ) ≤
      klApprox f g ρ r := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    have hpr := cornerProb_pos hf hg hf_nc hg_nc hr u v
    have hpρ := cornerProb_pos hf hg hf_nc hg_nc hρ u v
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpρ hpr)
    have hmul := mul_le_mul_of_nonneg_left hlog hpr.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpr.ne'] at hmul
    have hlog_neg : Real.log (cornerProb f g u v ρ / cornerProb f g u v r) =
        -Real.log (cornerProb f g u v r / cornerProb f g u v ρ) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_neg, mul_neg] at hmul
    linarith
  have hzero : ∑ u : Bool, ∑ v : Bool, (cornerProb f g u v r - cornerProb f g u v ρ) = 0 := by
    simp_rw [Finset.sum_sub_distrib, sum_cornerProb_eq_one, sub_self]
  linarith

private lemma hasDerivAt_klApprox {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {ρ r : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (klApprox f g ρ) (klApproxDeriv f g ρ r) r := by
  refine HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
  have hpr := cornerProb_pos hf hg hf_nc hg_nc hr u v
  have hpρ := cornerProb_pos hf hg hf_nc hg_nc hρ u v
  have hd_p := hasDerivAt_cornerProb f g u v r
  have hd_div : HasDerivAt (fun x ↦ cornerProb f g u v x / cornerProb f g u v ρ)
      (cornerProbDeriv f g u v r / cornerProb f g u v ρ) r := hd_p.div_const _
  have hd_log : HasDerivAt (fun x ↦ Real.log (cornerProb f g u v x / cornerProb f g u v ρ))
      ((cornerProbDeriv f g u v r / cornerProb f g u v ρ) /
        (cornerProb f g u v r / cornerProb f g u v ρ)) r :=
    hd_div.log (div_pos hpr hpρ).ne'
  refine (hd_p.mul hd_log).congr_deriv ?_
  field_simp [hpr.ne', hpρ.ne']

private lemma klApprox_self {n : ℕ} (f g : Ω[n] → ℝ) (ρ : ℝ) : klApprox f g ρ ρ = 0 := by
  simp only [klApprox]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases h0 : cornerProb f g u v ρ = 0
  · simp [h0]
  · simp [div_self h0]

private lemma klApproxDeriv_self {n : ℕ} (f g : Ω[n] → ℝ) (ρ : ℝ) :
    klApproxDeriv f g ρ ρ = 0 := by
  simp only [klApproxDeriv]
  have h1 : ∀ u v : Bool, cornerProbDeriv f g u v ρ *
      Real.log (cornerProb f g u v ρ / cornerProb f g u v ρ) + cornerProbDeriv f g u v ρ =
      cornerProbDeriv f g u v ρ := fun u v ↦ by
    by_cases h0 : cornerProb f g u v ρ = 0
    · simp [h0]
    · simp [div_self h0]
  simp_rw [h1]
  exact sum_cornerProbDeriv_eq_zero f g ρ

private lemma hasDerivAt_klApproxDeriv {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (klApproxDeriv f g ρ) (correlatedFisherInfo n f g ρ) ρ := by
  have hpρ : ∀ u v : Bool, 0 < cornerProb f g u v ρ := cornerProb_pos hf hg hf_nc hg_nc hρ
  have hd : HasDerivAt (klApproxDeriv f g ρ)
      (∑ u : Bool, ∑ v : Bool,
        ((deriv (cornerProbDeriv f g u v) ρ *
            Real.log (cornerProb f g u v ρ / cornerProb f g u v ρ) +
          cornerProbDeriv f g u v ρ * ((cornerProbDeriv f g u v ρ / cornerProb f g u v ρ) /
            (cornerProb f g u v ρ / cornerProb f g u v ρ))) +
          deriv (cornerProbDeriv f g u v) ρ)) ρ := by
    refine HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
    have hd_p' := (differentiable_cornerProbDeriv f g u v ρ).hasDerivAt
    have hd_log := ((hasDerivAt_cornerProb f g u v ρ).div_const (cornerProb f g u v ρ)).log
      (div_pos (hpρ u v) (hpρ u v)).ne'
    exact (hd_p'.mul hd_log).add hd_p'
  refine hd.congr_deriv ?_
  have hterm : ∀ u v : Bool,
      (deriv (cornerProbDeriv f g u v) ρ *
          Real.log (cornerProb f g u v ρ / cornerProb f g u v ρ) +
        cornerProbDeriv f g u v ρ * ((cornerProbDeriv f g u v ρ / cornerProb f g u v ρ) /
          (cornerProb f g u v ρ / cornerProb f g u v ρ))) +
        deriv (cornerProbDeriv f g u v) ρ =
      cornerProbDeriv f g u v ρ ^ 2 / cornerProb f g u v ρ +
        deriv (cornerProbDeriv f g u v) ρ := fun u v ↦ by
    have hpos := hpρ u v
    rw [div_self hpos.ne', Real.log_one, mul_zero, zero_add]
    field_simp [hpos.ne']
  simp_rw [hterm, Finset.sum_add_distrib, sum_deriv_cornerProbDeriv_eq_zero, add_zero]
  rw [correlatedFisherInfo_eq_scoreSqSum hf hg hρ]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [cornerProb_eq_real_singleton hf hg hρ u v, ite_eq_left (hpρ u v)]
  rfl

/-- First derivative of $r \mapsto D_{\mathrm{KL}}(P_{f(X^n)g(Y^n), r} \,\|\,
P_{f(X^n)g(Y^n), \rho})$ at $r = \rho$ vanishes. -/
lemma deriv_klDiv_eq_zero {n : ℕ} {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun r : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g r)
      (realOutputJointFamily f g ρ)).toReal) ρ = 0 := by
  by_cases hconst : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d)
  · have hzero : (fun r : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g r)
        (realOutputJointFamily f g ρ)).toReal) = fun _ ↦ 0 := funext fun r ↦ by
      rw [realOutputJointFamily_eq_const_of_isConst hf hg hconst r ρ,
        InformationTheory.klDiv_self, ENNReal.toReal_zero]
    rw [hzero, deriv_const]
  · obtain ⟨hf_nc, hg_nc⟩ := not_or.mp hconst
    have hev : (fun r : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g r)
        (realOutputJointFamily f g ρ)).toReal) =ᶠ[𝓝 ρ] klApprox f g ρ := by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
      exact toReal_klDiv_eq_klApprox hf hg hf_nc hg_nc hr hρ
    rw [hev.deriv_eq, (hasDerivAt_klApprox hf hg hf_nc hg_nc hρ hρ).deriv, klApproxDeriv_self]

/-- **Second-order KL curvature identity**: for Boolean-valued $f, g$ and $\rho \in (-1, 1)$,
$\frac{d^2}{dr^2} D_{\mathrm{KL}}(P_{f(X^n)g(Y^n), r} \,\|\, P_{f(X^n)g(Y^n), \rho})\big|_{r=\rho}
= G(n, f, g, \rho)$. -/
theorem iteratedDeriv_two_klDiv_eq_correlatedFisherInfo {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (fun r : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g r)
      (realOutputJointFamily f g ρ)).toReal) ρ = correlatedFisherInfo n f g ρ := by
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply', Function.iterate_one]
  by_cases hconst : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d)
  · have hzero : (fun r : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g r)
        (realOutputJointFamily f g ρ)).toReal) = fun _ ↦ 0 := funext fun r ↦ by
      rw [realOutputJointFamily_eq_const_of_isConst hf hg hconst r ρ,
        InformationTheory.klDiv_self, ENNReal.toReal_zero]
    have hfam : realOutputJointFamily f g = fun _ ↦ realOutputJointFamily f g ρ :=
      funext fun r ↦ realOutputJointFamily_eq_const_of_isConst hf hg hconst r ρ
    rw [hzero, show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0,
      deriv_const, correlatedFisherInfo_apply, hfam, InformationTheory.fisherInfo_const,
      ENNReal.toReal_zero]
  · obtain ⟨hf_nc, hg_nc⟩ := not_or.mp hconst
    have hev_deriv : deriv (fun r : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g r)
        (realOutputJointFamily f g ρ)).toReal) =ᶠ[𝓝 ρ] klApproxDeriv f g ρ := by
      filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
      have hev_r : (fun x : ℝ ↦ (InformationTheory.klDiv (realOutputJointFamily f g x)
          (realOutputJointFamily f g ρ)).toReal) =ᶠ[𝓝 r] klApprox f g ρ := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
        exact toReal_klDiv_eq_klApprox hf hg hf_nc hg_nc hx hρ
      rw [hev_r.deriv_eq, (hasDerivAt_klApprox hf hg hf_nc hg_nc hρ hr).deriv]
    rw [hev_deriv.deriv_eq, (hasDerivAt_klApproxDeriv hf hg hf_nc hg_nc hρ).deriv]

private lemma exists_cauchy_mvt_klApprox_aux {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {ρ δ a b : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Ioo (-1 : ℝ) 1)
    (heq_ab : (a = ρ ∧ b = ρ + δ) ∨ (a = ρ + δ ∧ b = ρ)) (hδ : δ ≠ 0) :
    ∃ c : ℝ, c ≠ ρ ∧ |c - ρ| ≤ |δ| ∧
      2 * klApprox f g ρ (ρ + δ) / δ ^ 2 = slope (klApproxDeriv f g ρ) ρ c := by
  have hKd : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (klApprox f g ρ) (klApproxDeriv f g ρ x) x :=
    fun x hx ↦ hasDerivAt_klApprox hf hg hf_nc hg_nc hρ hx
  have hKc : ContinuousOn (klApprox f g ρ) (Set.Ioo (-1 : ℝ) 1) :=
    fun x hx ↦ (hKd x hx).continuousAt.continuousWithinAt
  have hsq_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (y - ρ) * (y - ρ)) (2 * (x - ρ)) x := fun x ↦
    (((hasDerivAt_id x).sub_const ρ).mul ((hasDerivAt_id x).sub_const ρ)).congr_deriv
      (by dsimp; ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (klApprox f g ρ) (klApproxDeriv f g ρ) hab
    (hKc.mono hsub) (fun x hx ↦ hKd x (hsub (Set.Ioo_subset_Icc_self hx)))
    (fun x ↦ (x - ρ) * (x - ρ)) (fun x ↦ 2 * (x - ρ)) (by fun_prop) fun x _ ↦ hsq_deriv x
  rcases heq_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hc_ne : c ≠ a := hc.1.ne'
    have hpos : 0 < δ := by linarith
    have hc_abs : |c - a| ≤ |δ| := by
      rw [abs_of_pos hpos]; exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hcma : c - a ≠ 0 := sub_ne_zero.mpr hc_ne
    rw [klApprox_self] at hratio
    refine ⟨c, hc_ne, hc_abs, ?_⟩
    rw [slope_def_field, klApproxDeriv_self, sub_zero]
    field_simp [hδ, hcma]
    linarith
  · have hc_ne : c ≠ b := hc.2.ne
    have hneg : δ < 0 := by linarith
    have hc_abs : |c - b| ≤ |δ| := by
      rw [abs_of_neg hneg]; exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hcmb : c - b ≠ 0 := sub_ne_zero.mpr hc_ne
    rw [klApprox_self] at hratio
    refine ⟨c, hc_ne, hc_abs, ?_⟩
    rw [slope_def_field, klApproxDeriv_self, sub_zero]
    field_simp [hδ, hcmb]
    linarith

private lemma exists_cauchy_mvt_klApprox {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {ρ δ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hρδ : ρ + δ ∈ Set.Ioo (-1 : ℝ) 1) (hδ : δ ≠ 0) :
    ∃ c : ℝ, c ≠ ρ ∧ |c - ρ| ≤ |δ| ∧
      2 * klApprox f g ρ (ρ + δ) / δ ^ 2 = slope (klApproxDeriv f g ρ) ρ c := by
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · exact exists_cauchy_mvt_klApprox_aux hf hg hf_nc hg_nc hρ (by linarith : ρ + δ < ρ)
      (fun x hx ↦ ⟨hρδ.1.trans_le hx.1, hx.2.trans_lt hρ.2⟩) (Or.inr ⟨rfl, rfl⟩) hδ
  · exact exists_cauchy_mvt_klApprox_aux hf hg hf_nc hg_nc hρ (by linarith : ρ < ρ + δ)
      (fun x hx ↦ ⟨hρ.1.trans_le hx.1, hx.2.trans_lt hρδ.2⟩) (Or.inl ⟨rfl, rfl⟩) hδ

/-- Second-order Taylor limit for KL divergence along correlated Boolean sources:
$\lim_{\delta \to 0} \frac{2 D_{\mathrm{KL}}(P_{f(X^n)g(Y^n), \rho + \delta} \,\|\,
P_{f(X^n)g(Y^n), \rho})}{\delta^2} = G(n, f, g, \rho)$. -/
theorem tendsto_two_mul_klDiv_div_sq_eq_correlatedFisherInfo {n : ℕ}
    {f g : Ω[n] → ℝ} (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦
      2 * (InformationTheory.klDiv (realOutputJointFamily f g (ρ + δ))
        (realOutputJointFamily f g ρ)).toReal / δ ^ 2)
      (𝓝[≠] 0) (𝓝 (correlatedFisherInfo n f g ρ)) := by
  by_cases hconst : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d)
  · have hzero : (fun δ : ℝ ↦ 2 * (InformationTheory.klDiv (realOutputJointFamily f g (ρ + δ))
        (realOutputJointFamily f g ρ)).toReal / δ ^ 2) = fun _ ↦ 0 := funext fun δ ↦ by
      rw [realOutputJointFamily_eq_const_of_isConst hf hg hconst (ρ + δ) ρ,
        InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, zero_div]
    have hfam : realOutputJointFamily f g = fun _ ↦ realOutputJointFamily f g ρ :=
      funext fun r ↦ realOutputJointFamily_eq_const_of_isConst hf hg hconst r ρ
    rw [hzero, correlatedFisherInfo_apply, hfam, InformationTheory.fisherInfo_const,
      ENNReal.toReal_zero]
    exact tendsto_const_nhds
  · obtain ⟨hf_nc, hg_nc⟩ := not_or.mp hconst
    classical
    have hshift : Tendsto (fun δ : ℝ ↦ ρ + δ) (𝓝[≠] 0) (𝓝 ρ) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds (x := ρ)).add
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    have hev_mem : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ρ + δ ∈ Set.Ioo (-1 : ℝ) 1 :=
      hshift.eventually (Ioo_mem_nhds hρ.1 hρ.2)
    let cFun : ℝ → ℝ := fun δ ↦
      if h : ρ + δ ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ ≠ 0 then
        (exists_cauchy_mvt_klApprox hf hg hf_nc hg_nc hρ h.1 h.2).choose
      else ρ + δ
    have hc_eq : ∀ δ : ℝ, ρ + δ ∈ Set.Ioo (-1 : ℝ) 1 → δ ≠ 0 →
        ∃ h : ρ + δ ∈ Set.Ioo (-1 : ℝ) 1 ∧ δ ≠ 0,
          cFun δ = (exists_cauchy_mvt_klApprox hf hg hf_nc hg_nc hρ h.1 h.2).choose := by
      intro δ hρδ hδ'
      refine ⟨⟨hρδ, hδ'⟩, ?_⟩
      dsimp only [cFun]
      split_ifs with h
      · rfl
      · exact absurd ⟨hρδ, hδ'⟩ h
    have hc_tendsto : Tendsto cFun (𝓝[≠] 0) (𝓝[≠] ρ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [tendsto_iff_norm_sub_tendsto_zero]
        have habs : Tendsto (fun δ : ℝ ↦ |δ|) (𝓝[≠] 0) (𝓝 0) := by
          simpa only [abs_zero] using
            (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ habs
        filter_upwards [hev_mem, self_mem_nhdsWithin] with δ hρδ hδ
        obtain ⟨h, heq⟩ := hc_eq δ hρδ hδ
        rw [heq, Real.norm_eq_abs]
        exact (exists_cauchy_mvt_klApprox hf hg hf_nc hg_nc hρ h.1 h.2).choose_spec.2.1
      · filter_upwards [hev_mem, self_mem_nhdsWithin] with δ hρδ hδ
        obtain ⟨h, heq⟩ := hc_eq δ hρδ hδ
        rw [heq]
        exact (exists_cauchy_mvt_klApprox hf hg hf_nc hg_nc hρ h.1 h.2).choose_spec.1
    have hslope := (hasDerivAt_klApproxDeriv hf hg hf_nc hg_nc hρ).tendsto_slope.comp hc_tendsto
    refine hslope.congr' ?_
    filter_upwards [hev_mem, self_mem_nhdsWithin] with δ hρδ hδ
    obtain ⟨h, heq⟩ := hc_eq δ hρδ hδ
    have hspec := (exists_cauchy_mvt_klApprox hf hg hf_nc hg_nc hρ h.1 h.2).choose_spec
    dsimp [Function.comp_def]
    rw [heq, ← hspec.2.2, toReal_klDiv_eq_klApprox hf hg hf_nc hg_nc hρδ hρ]

/-- **Conditional Theorem**: if the correlated Boolean divergence conjecture holds, then the
Amari–Kobayashi conjecture holds. -/
theorem amariKobayashiConjecture_of_correlatedBooleanDivergenceConjecture :
    InformationTheory.CorrelatedBooleanDivergenceConjecture →
      InformationTheory.AmariKobayashiConjecture := by
  intro hdiv
  rw [correlatedBooleanDivergenceConjecture_eq] at hdiv
  rw [amariKobayashiConjecture_iff_sSup_Icc]
  intro n ρ hρ f g hf hg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact InformationTheory.amariKobayashiConjecture_zero ρ f g
  · set M : ℝ := sSup ((fun k : ℕ ↦
      (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) '' Set.Icc 1 n)
    by_contra! hlt
    set ε : ℝ := (correlatedFisherInfo n f g ρ - M) / 2
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
    have hlt_F : M + ε < correlatedFisherInfo n f g ρ := by dsimp only [ε]; linarith
    have hF_lim := tendsto_two_mul_klDiv_div_sq_eq_correlatedFisherInfo hf hg hρ
    have hF_ev : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), M + ε <
        2 * (InformationTheory.klDiv (realOutputJointFamily f g (ρ + δ))
          (realOutputJointFamily f g ρ)).toReal / δ ^ 2 :=
      hF_lim.eventually (lt_mem_nhds hlt_F)
    have hshift : Tendsto (fun δ : ℝ ↦ ρ + δ) (𝓝[≠] 0) (𝓝 ρ) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds (x := ρ)).add
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    have hG_ev : ∀ k ∈ Finset.Icc 1 n, ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
        2 * (InformationTheory.binaryKL
          ⟨(1 + clampCorr (ρ + δ) ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (clampCorr_mem_Icc (ρ + δ)) k⟩
          ⟨(1 + ρ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (Set.Ioo_subset_Icc_self hρ) k⟩).toReal / δ ^ 2 < M + ε := by
      intro k hk
      have hk_mem : k ∈ Set.Icc 1 n := Finset.mem_Icc.mp hk
      obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_fin]; exact hk_mem.2)
      have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ hk_mem.1)
      have hS_lim := tendsto_two_mul_klDiv_div_sq_eq_correlatedFisherInfo
        (walshChar_eq_one_or_neg_one S) (walshChar_eq_one_or_neg_one S) hρ
      rw [correlatedFisherInfo_parity hSne hρ, hScard] at hS_lim
      have hLk_le : (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k)) ≤ M :=
        le_csSup ((Set.finite_Icc 1 n).image _).bddAbove ⟨k, hk_mem, rfl⟩
      have hlt_G : (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k)) < M + ε := by linarith
      filter_upwards [hS_lim.eventually (gt_mem_nhds hlt_G),
        hshift.eventually (Ioo_mem_nhds hρ.1 hρ.2)] with δ hδ_lt hρδ
      have hbench := (walshChar_benchmark hSne (ρ + δ) ρ hρδ hρ).1
      rw [← realOutputJointFamily_eq_of_mem_Icc (walshChar S) (walshChar S)
          (Set.Ioo_subset_Icc_self hρδ),
        ← realOutputJointFamily_eq_of_mem_Icc (walshChar S) (walshChar S)
          (Set.Ioo_subset_Icc_self hρ)] at hbench
      have hbin_eq : InformationTheory.binaryKL
          ⟨(1 + (ρ + δ) ^ S.card) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (Set.Ioo_subset_Icc_self hρδ) S.card⟩
          ⟨(1 + ρ ^ S.card) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (Set.Ioo_subset_Icc_self hρ) S.card⟩ =
          InformationTheory.binaryKL
          ⟨(1 + clampCorr (ρ + δ) ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (clampCorr_mem_Icc (ρ + δ)) k⟩
          ⟨(1 + ρ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (Set.Ioo_subset_Icc_self hρ) k⟩ := by
        congr 1 <;> apply Subtype.ext <;>
          simp [hScard, clampCorr_of_mem_Icc (Set.Ioo_subset_Icc_self hρδ)]
      rwa [hbench, hbin_eq] at hδ_lt
    have hev := (hF_ev.and (((Finset.Icc 1 n).finite_toSet.eventually_all.mpr hG_ev).and
      (hshift.eventually (Ioo_mem_nhds hρ.1 hρ.2)))).and self_mem_nhdsWithin
    obtain ⟨δ, ⟨hF_gt, hG_lt, hρδ⟩, hδ0⟩ := hev.exists
    have hdiv_δ := hdiv n (ρ + δ) ρ hρδ hρ f g hf hg
    have hδ_pos : 0 < 2 / δ ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero hδ0)
    have hmul_le := mul_le_mul_of_nonneg_left hdiv_δ hδ_pos.le
    rw [div_mul_eq_mul_div] at hmul_le
    let Gδ : ℕ → ℝ := fun k ↦ 2 * (InformationTheory.binaryKL
      ⟨(1 + (ρ + δ) ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
        (Set.Ioo_subset_Icc_self hρδ) k⟩
      ⟨(1 + ρ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
        (Set.Ioo_subset_Icc_self hρ) k⟩).toReal / δ ^ 2
    obtain ⟨k₀, hk₀, hk₀_max⟩ :=
      (Finset.Icc 1 n).exists_max_image Gδ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hsup_le : (2 / δ ^ 2) * sSup ((fun k : ℕ ↦ (InformationTheory.binaryKL
        ⟨(1 + (ρ + δ) ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
          (Set.Ioo_subset_Icc_self hρδ) k⟩
        ⟨(1 + ρ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
          (Set.Ioo_subset_Icc_self hρ) k⟩).toReal) '' Set.Icc 1 n) ≤ Gδ k₀ := by
      have h1 : sSup ((fun k : ℕ ↦ (InformationTheory.binaryKL
          ⟨(1 + (ρ + δ) ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (Set.Ioo_subset_Icc_self hρδ) k⟩
          ⟨(1 + ρ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
            (Set.Ioo_subset_Icc_self hρ) k⟩).toReal) '' Set.Icc 1 n) ≤
          (InformationTheory.binaryKL
            ⟨(1 + (ρ + δ) ^ k₀) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
              (Set.Ioo_subset_Icc_self hρδ) k₀⟩
            ⟨(1 + ρ ^ k₀) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
              (Set.Ioo_subset_Icc_self hρ) k₀⟩).toReal := by
        refine csSup_le (Set.Nonempty.image _ ⟨1, ⟨le_rfl, hn⟩⟩) fun _ ⟨k, hk, heq⟩ ↦ ?_
        have hle := hk₀_max k (Finset.mem_Icc.mpr hk)
        dsimp [Gδ] at hle
        rw [div_le_div_iff_of_pos_right (sq_pos_of_ne_zero hδ0),
          mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)] at hle
        exact heq ▸ hle
      calc (2 / δ ^ 2) * sSup _ ≤ (2 / δ ^ 2) * (InformationTheory.binaryKL _ _).toReal :=
            mul_le_mul_of_nonneg_left h1 hδ_pos.le
        _ = Gδ k₀ := by dsimp [Gδ]; ring
    have hGk₀_lt : Gδ k₀ < M + ε := by
      have h := hG_lt k₀ (Finset.mem_coe.mpr hk₀)
      simpa only [Gδ, clampCorr_of_mem_Icc (Set.Ioo_subset_Icc_self hρδ)] using h
    linarith

end Papers.arxiv_2607_28162
