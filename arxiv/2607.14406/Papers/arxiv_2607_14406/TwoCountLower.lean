module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_14406.Problem

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Hellinger
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Pathwise zCDP Group Privacy and Two-Count Lower Bounds

Pathwise quadratic group-privacy amplification for zero-concentrated differential privacy (zCDP)
along finite neighbor chains, finite-sample and asymptotic $\Omega_r(n^{-2})$ lower bounds on the
count-dependent privacy budget $v(n)$ for any mechanism achieving relative expected absolute error
$r \in (0, 1)$ at positive counts, and exact optimality of the $1/128$ small-$r$ constant within
the two-count Markov--Pinsker proof template, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.14406».pathwise_zcdp_renyiDiv_le`,
  `Papers.«arxiv-2607.14406».pathwise_zcdp_group_privacy`: one-sided and two-sided pathwise
  quadratic group-privacy bounds $D_\alpha(P_0 \Vert P_k) \le \alpha k^2 \rho$ along a chain of
  $k$ consecutive edges each bounded by $\rho$-zCDP.
- `Papers.«arxiv-2607.14406».isGroupZCDP_replicate_renyiDiv_le`,
  `Papers.«arxiv-2607.14406».isGroupZCDP_replicate_klDiv_le`: Rényi and Kullback--Leibler
  divergence bounds between $n$-fold and $m$-fold replicated datasets ($n \le m$) under
  count-dependent $v$-group-wise zCDP.
- `Papers.«arxiv-2607.14406».twoCountConstant`,
  `Papers.«arxiv-2607.14406».twoCountConstant_def`,
  `Papers.«arxiv-2607.14406».two_count_lower_bound_finite`,
  `Papers.«arxiv-2607.14406».two_count_lower_bound_liminf`: finite-sample and asymptotic
  two-count lower bounds on $v(n)$ for $0 < r < 1$.
- `Papers.«arxiv-2607.14406».twoCountTemplateFormula`,
  `Papers.«arxiv-2607.14406».twoCountTemplateFormula_def`,
  `Papers.«arxiv-2607.14406».twoCountTemplateFormula_le_inv_128`,
  `Papers.«arxiv-2607.14406».twoCountTemplateFormula_attained`,
  `Papers.«arxiv-2607.14406».tendsto_two_count_small_r_coeff`: sharp upper bound $1/128$ and
  attainment at $(a, \theta) = (8, 1/2)$ for the two-count Markov--Pinsker template, matching the
  $r \downarrow 0$ limit of the asymptotic two-count lower bound.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`):
- Section `\label{sec:lower}` (lines 531--624):
  - `\label[lemma]{lem:pathwise-group}`: `pathwise_zcdp_renyiDiv_le`,
    `pathwise_zcdp_group_privacy`, `isGroupZCDP_replicate_renyiDiv_le`,
    `isGroupZCDP_replicate_klDiv_le`.
  - `\label[proposition]{prop:two-count-lower}`, `\eqref{eq:two-count-finite}`,
    `\eqref{eq:two-count-asymptotic}`: `twoCountConstant`, `twoCountConstant_def`,
    `two_count_lower_bound_finite`, `two_count_lower_bound_liminf`.
- Section `\label{sec:discussion}` (lines 1029--1038, two-count template optimality):
  `twoCountTemplateFormula`, `twoCountTemplateFormula_def`,
  `twoCountTemplateFormula_le_inv_128`, `twoCountTemplateFormula_attained`,
  `tendsto_two_count_small_r_coeff`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_14406

/-! ### Pathwise zCDP group privacy via Hölder's inequality -/

section PathwiseGroupPrivacy

private lemma renyiDiv_ofReal_eq_top_of_not_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {α : ℝ} (hα : 1 < α) (hμν : ¬ μ ≪ ν) :
    renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    hellingerIntegral_of_one_lt_of_not_ac hα hμν,
    ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα)),
    EReal.toENNReal_top]

private lemma ac_of_renyiDiv_ofReal_le_ofReal {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {α c : ℝ} (hα : 1 < α)
    (h : renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal c) : μ ≪ ν := by
  by_contra hnot
  exact (h.trans_lt ENNReal.ofReal_lt_top).ne (renyiDiv_ofReal_eq_top_of_not_ac hα hnot)

private lemma exp_mul_renyiDiv_ofReal {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) :
    EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) μ ν : EReal)) =
      hellingerIntegral α μ ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα.ne' (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  have hexp := exp_mul_renyiDiv (μ := μ) (ν := ν) h0 h1 ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hα₀.le] at hexp

private lemma hellingerIntegral_le_exp_of_renyiDiv_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c)
    (h : renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal c) :
    hellingerIntegral α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * c)) := by
  have htop : renyiDiv (ENNReal.ofReal α) μ ν ≠ ⊤ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← exp_mul_renyiDiv_ofReal μ ν hα, ← ENNReal.ofReal_toReal htop,
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul,
    EReal.exp_coe]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((ENNReal.ofReal_le_ofReal_iff hc).mp ((ENNReal.ofReal_toReal htop).symm ▸ h))
    (sub_pos.mpr hα).le))

private lemma renyiDiv_le_of_hellingerIntegral_le_exp {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {α c : ℝ} (hα : 1 < α)
    (h : hellingerIntegral α μ ν ≤ ENNReal.ofReal (Real.exp ((α - 1) * c))) :
    renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal c := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : 0 < α - 1 := sub_pos.mpr hα
  rw [renyiDiv_ofReal hα₀ hα.ne']
  have hlog : ENNReal.log (hellingerIntegral α μ ν) ≤ (((α - 1) * c : ℝ) : EReal) := by
    calc ENNReal.log (hellingerIntegral α μ ν)
        ≤ ENNReal.log (ENNReal.ofReal (Real.exp ((α - 1) * c))) := ENNReal.log_monotone h
      _ = (((α - 1) * c : ℝ) : EReal) := by
          rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hmul : (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α μ ν) ≤
      (c : EReal) := by
    calc (((α - 1)⁻¹ : ℝ) : EReal) * ENNReal.log (hellingerIntegral α μ ν)
        ≤ (((α - 1)⁻¹ : ℝ) : EReal) * (((α - 1) * c : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (inv_nonneg.mpr hα₁.le))
      _ = (c : EReal) := by
          rw [← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hα₁.ne', one_mul]
  exact (EReal.toENNReal_le_toENNReal hmul).trans_eq (EReal.real_coe_toENNReal c)

/-- **One-sided pathwise zCDP group privacy**: if consecutive probability measures along a chain
of length $k$ satisfy $D_\beta(P_j \Vert P_{j+1}) \le \beta \rho$ for all $\beta > 1$, then
$D_\alpha(P_0 \Vert P_k) \le \alpha k^2 \rho$ for all $\alpha > 1$. -/
theorem pathwise_zcdp_renyiDiv_le {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Fin (k + 1) → Measure X) [∀ j, IsProbabilityMeasure (P j)] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hedge : ∀ j : Fin k, ∀ α : ℝ, 1 < α →
      renyiDiv (ENNReal.ofReal α) (P j.castSucc) (P j.succ) ≤ ENNReal.ofReal (α * ρ))
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (P 0) (P (Fin.last k)) ≤ ENNReal.ofReal (α * (k : ℝ) ^ 2 * ρ) := by
  induction k generalizing α with
  | zero =>
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, renyiDiv_self]
    exact bot_le
  | succ m ih =>
    cases m with
    | zero =>
      simpa using hedge 0 α hα
    | succ m' =>
      set mr : ℝ := ((m' + 1 : ℕ) : ℝ)
      set M : ℝ := ((m' + 1 + 1 : ℕ) : ℝ)
      have hmr_pos : 0 < mr := Nat.cast_pos.mpr (Nat.succ_pos m')
      have hM_eq : M = mr + 1 := by simp [M, mr]
      have hα₀ : 0 < α := zero_lt_one.trans hα
      have hα1 : 0 < α - 1 := sub_pos.mpr hα
      have hnum : 0 < M * α - 1 := by nlinarith
      set α₁ : ℝ := (M * α - 1) / mr
      set α₂ : ℝ := M * α
      set p : ℝ := (M * α - 1) / (mr * α)
      set q : ℝ := (M * α - 1) / (α - 1)
      have hα₁ : 1 < α₁ := by
        dsimp [α₁]
        rw [lt_div_iff₀ hmr_pos]
        nlinarith
      have hα₂ : 1 < α₂ := by
        dsimp [α₂]
        nlinarith
      have hp_gt : 1 < p := by
        dsimp [p]
        rw [lt_div_iff₀ (mul_pos hmr_pos hα₀)]
        nlinarith
      have hα₂_eq : α₂ = (mr + 1) * α := hM_eq ▸ rfl
      have hpq_sum : p⁻¹ + q⁻¹ = 1 := by
        dsimp [p, q]
        rw [inv_div, inv_div, ← add_div, div_eq_one_iff_eq hnum.ne', hα₂_eq]
        ring
      have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp_gt, hpq_sum⟩
      have hαp : α * p = α₁ := by
        dsimp [α₁, p]
        field_simp [hmr_pos.ne', hα₀.ne']
      have hαq : (α - 1 / p) * q = α₂ := by
        have hsub_p : α - 1 / p = M * α * (α - 1) / (M * α - 1) := by
          dsimp [p]
          rw [one_div, inv_div, sub_div' hnum.ne', hα₂_eq, hM_eq]
          congr 1
          ring
        dsimp [α₂, q]
        rw [hsub_p, div_mul_div_cancel₀ hnum.ne', mul_div_cancel_right₀ _ hα1.ne']
      have hsub_nn : 0 ≤ α - 1 / p := by
        have hp_inv : 1 / p < 1 := (div_lt_one (zero_lt_one.trans hp_gt)).mpr hp_gt
        linarith
      have hα₁_sub : α₁ - 1 = M * (α - 1) / mr := by
        dsimp [α₁]
        rw [div_sub' hmr_pos.ne', hM_eq]
        congr 1
        ring
      have hterm1 : ((α₁ - 1) * (α₁ * mr ^ 2 * ρ)) * (1 / p) =
          mr * M * α * (α - 1) * ρ := by
        have hp_inv : 1 / p = mr * α / (M * α - 1) := by
          dsimp [p]; rw [one_div, inv_div]
        have hmr2 : α₁ * mr ^ 2 = (M * α - 1) * mr := by
          dsimp [α₁]
          rw [sq, ← mul_assoc, div_mul_cancel₀ _ hmr_pos.ne']
        rw [hα₁_sub, hmr2, hp_inv]
        have hcancel : (M * (α - 1) / mr) * ((M * α - 1) * mr * ρ) * (mr * α / (M * α - 1)) =
            ((M * (α - 1) / mr) * mr) * (((M * α - 1) * (mr * α / (M * α - 1))) * ρ) := by
          ring
        rw [hcancel, div_mul_cancel₀ _ hmr_pos.ne', mul_div_cancel₀ _ hnum.ne']
        ring
      have hterm2 : ((α₂ - 1) * (α₂ * ρ)) * (1 / q) = M * α * (α - 1) * ρ := by
        have hq_inv : 1 / q = (α - 1) / (M * α - 1) := by
          dsimp [q]; rw [one_div, inv_div]
        dsimp [α₂]
        rw [hq_inv]
        have hcancel : (M * α - 1) * (M * α * ρ) * ((α - 1) / (M * α - 1)) =
            ((M * α - 1) * ((α - 1) / (M * α - 1))) * (M * α * ρ) := by ring
        rw [hcancel, mul_div_cancel₀ _ hnum.ne']
        ring
      have hexp_eq :
          ((α₁ - 1) * (α₁ * mr ^ 2 * ρ)) * (1 / p) + ((α₂ - 1) * (α₂ * ρ)) * (1 / q) =
            (α - 1) * (α * M ^ 2 * ρ) := by
        rw [hterm1, hterm2, hM_eq]
        ring
      let P' : Fin (m' + 1 + 1) → Measure X := fun j ↦ P j.castSucc
      have hP'0 : P' 0 = P 0 := rfl
      have hP'last : P' (Fin.last (m' + 1)) = P (Fin.last (m' + 1)).castSucc := rfl
      have hedge' : ∀ j : Fin (m' + 1), ∀ β : ℝ, 1 < β →
          renyiDiv (ENNReal.ofReal β) (P' j.castSucc) (P' j.succ) ≤ ENNReal.ofReal (β * ρ) := by
        intro j β hβ
        dsimp [P']
        exact hedge j.castSucc β hβ
      let μ : Measure X := P 0
      let ν : Measure X := P (Fin.last (m' + 1)).castSucc
      let η : Measure X := P (Fin.last (m' + 1 + 1))
      have hdiv₁ : renyiDiv (ENNReal.ofReal α₁) μ ν ≤ ENNReal.ofReal (α₁ * mr ^ 2 * ρ) := by
        simpa only [P', hP'0, hP'last, mr] using ih P' hedge' hα₁
      have hdiv₂ : renyiDiv (ENNReal.ofReal α₂) ν η ≤ ENNReal.ofReal (α₂ * ρ) := by
        have hsucc : (Fin.last (m' + 1) : Fin (m' + 1 + 1)).succ = Fin.last (m' + 1 + 1) :=
          Fin.ext rfl
        simpa only [ν, η, hsucc] using hedge (Fin.last (m' + 1)) α₂ hα₂
      have hμν : μ ≪ ν := ac_of_renyiDiv_ofReal_le_ofReal hα₁ hdiv₁
      have hνη : ν ≪ η := ac_of_renyiDiv_ofReal_le_ofReal hα₂ hdiv₂
      have hμη : μ ≪ η := hμν.trans hνη
      let f : X → ℝ≥0∞ := fun x ↦ μ.rnDeriv ν x ^ α * ν.rnDeriv η x ^ (1 / p)
      let g : X → ℝ≥0∞ := fun x ↦ ν.rnDeriv η x ^ (α - 1 / p)
      have hf_meas : AEMeasurable f η :=
        (((Measure.measurable_rnDeriv μ ν).pow_const α).mul
          ((Measure.measurable_rnDeriv ν η).pow_const (1 / p))).aemeasurable
      have hg_meas : AEMeasurable g η :=
        ((Measure.measurable_rnDeriv ν η).pow_const (α - 1 / p)).aemeasurable
      have hH_split : hellingerIntegral α μ η = ∫⁻ x, (f * g) x ∂η := by
        rw [hellingerIntegral_of_one_lt_of_ac hα hμη]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := η) hμν] with x hx
        calc μ.rnDeriv η x ^ α
            = (μ.rnDeriv ν x * ν.rnDeriv η x) ^ α := by rw [← hx, Pi.mul_apply]
          _ = μ.rnDeriv ν x ^ α * ν.rnDeriv η x ^ α := ENNReal.mul_rpow_of_nonneg _ _ hα₀.le
          _ = μ.rnDeriv ν x ^ α * (ν.rnDeriv η x ^ (1 / p) * ν.rnDeriv η x ^ (α - 1 / p)) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hsub_nn, add_sub_cancel]
          _ = (f * g) x := by dsimp [f, g]; ring
      have hf_int : ∫⁻ x, f x ^ p ∂η = hellingerIntegral α₁ μ ν := by
        rw [hellingerIntegral_of_one_lt_of_ac hα₁ hμν,
          ← lintegral_rnDeriv_mul hνη ((Measure.measurable_rnDeriv μ ν).pow_const α₁).aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        dsimp [f]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          hαp, one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one, mul_comm]
      have hg_int : ∫⁻ x, g x ^ q ∂η = hellingerIntegral α₂ ν η := by
        rw [hellingerIntegral_of_one_lt_of_ac hα₂ hνη]
        refine lintegral_congr fun x ↦ ?_
        dsimp [g]
        rw [← ENNReal.rpow_mul, hαq]
      have hH₁ : hellingerIntegral α₁ μ ν ≤
          ENNReal.ofReal (Real.exp ((α₁ - 1) * (α₁ * mr ^ 2 * ρ))) :=
        hellingerIntegral_le_exp_of_renyiDiv_le hα₁ (by positivity) hdiv₁
      have hH₂ : hellingerIntegral α₂ ν η ≤ ENNReal.ofReal (Real.exp ((α₂ - 1) * (α₂ * ρ))) :=
        hellingerIntegral_le_exp_of_renyiDiv_le hα₂ (by positivity) hdiv₂
      have hH_le : hellingerIntegral α μ η ≤
          ENNReal.ofReal (Real.exp ((α - 1) * (α * M ^ 2 * ρ))) := by
        calc hellingerIntegral α μ η
            = ∫⁻ x, (f * g) x ∂η := hH_split
          _ ≤ (∫⁻ x, f x ^ p ∂η) ^ (1 / p) * (∫⁻ x, g x ^ q ∂η) ^ (1 / q) :=
              ENNReal.lintegral_mul_le_Lp_mul_Lq η hpq hf_meas hg_meas
          _ = hellingerIntegral α₁ μ ν ^ (1 / p) * hellingerIntegral α₂ ν η ^ (1 / q) := by
              rw [hf_int, hg_int]
          _ ≤ ENNReal.ofReal (Real.exp ((α₁ - 1) * (α₁ * mr ^ 2 * ρ))) ^ (1 / p) *
                ENNReal.ofReal (Real.exp ((α₂ - 1) * (α₂ * ρ))) ^ (1 / q) :=
              mul_le_mul' (ENNReal.rpow_le_rpow hH₁ (by positivity))
                (ENNReal.rpow_le_rpow hH₂ (by positivity))
          _ = ENNReal.ofReal (Real.exp (((α₁ - 1) * (α₁ * mr ^ 2 * ρ)) * (1 / p))) *
                ENNReal.ofReal (Real.exp (((α₂ - 1) * (α₂ * ρ)) * (1 / q))) := by
              rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
                ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul]
          _ = ENNReal.ofReal (Real.exp ((α - 1) * (α * M ^ 2 * ρ))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hexp_eq]
      exact renyiDiv_le_of_hellingerIntegral_le_exp hα hH_le

/-- **Pathwise zCDP group privacy**: if consecutive probability measures $P_0, \ldots, P_k$
along a chain of $k$ edges satisfy two-sided $\rho$-zCDP at every step, then
$\max\{D_\alpha(P_0 \Vert P_k), D_\alpha(P_k \Vert P_0)\} \le \alpha k^2 \rho$ for all
$\alpha > 1$. -/
theorem pathwise_zcdp_group_privacy {X : Type*} [MeasurableSpace X] {k : ℕ}
    (P : Fin (k + 1) → Measure X) [∀ j, IsProbabilityMeasure (P j)] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hedge : ∀ j : Fin k, ∀ α : ℝ, 1 < α →
      max (renyiDiv (ENNReal.ofReal α) (P j.castSucc) (P j.succ))
        (renyiDiv (ENNReal.ofReal α) (P j.succ) (P j.castSucc)) ≤ ENNReal.ofReal (α * ρ))
    {α : ℝ} (hα : 1 < α) :
    max (renyiDiv (ENNReal.ofReal α) (P 0) (P (Fin.last k)))
      (renyiDiv (ENNReal.ofReal α) (P (Fin.last k)) (P 0)) ≤
      ENNReal.ofReal (α * (k : ℝ) ^ 2 * ρ) := by
  have hfwd : renyiDiv (ENNReal.ofReal α) (P 0) (P (Fin.last k)) ≤
      ENNReal.ofReal (α * (k : ℝ) ^ 2 * ρ) :=
    pathwise_zcdp_renyiDiv_le P hρ (fun j β hβ ↦ (le_max_left _ _).trans (hedge j β hβ)) hα
  let Q : Fin (k + 1) → Measure X := fun j ↦ P j.rev
  have hQ0 : Q 0 = P (Fin.last k) := by
    have hrev : (0 : Fin (k + 1)).rev = Fin.last k := by ext; simp
    simp [Q, hrev]
  have hQlast : Q (Fin.last k) = P 0 := by
    have hrev : (Fin.last k : Fin (k + 1)).rev = 0 := by ext; simp
    simp [Q, hrev]
  have hbwd : renyiDiv (ENNReal.ofReal α) (P (Fin.last k)) (P 0) ≤
      ENNReal.ofReal (α * (k : ℝ) ^ 2 * ρ) := by
    rw [← hQ0, ← hQlast]
    refine pathwise_zcdp_renyiDiv_le Q hρ (fun j β hβ ↦ ?_) hα
    have hcs : j.castSucc.rev = j.rev.succ := by ext; simp; omega
    have hsc : j.succ.rev = j.rev.castSucc := by ext; simp
    dsimp [Q]
    rw [hcs, hsc]
    exact (le_max_right _ _).trans (hedge j.rev β hβ)
  exact max_le hfwd hbwd

/-- **Replicate-chain Rényi divergence bound**: under count-dependent $v$-group-wise zCDP,
for any record $u_0$, counts $n \le m$, and order $\alpha > 1$,
$D_\alpha(\mathcal{M}(u_0^n) \Vert \mathcal{M}(u_0^m)) \le \alpha (m - n)^2 v(n)$. -/
theorem isGroupZCDP_replicate_renyiDiv_le {U Y : Type*} [MeasurableSpace Y] {k : ℕ}
    {groupOf : U → Fin k} {M : Multiset U → Measure Y} [∀ D, IsProbabilityMeasure (M D)]
    {v : ℕ → ℝ} (hpriv : IsGroupZCDP groupOf M v) (u₀ : U) {n m : ℕ} (hnm : n ≤ m)
    {α : ℝ} (hα : 1 < α) :
    renyiDiv (ENNReal.ofReal α) (M (Multiset.replicate n u₀)) (M (Multiset.replicate m u₀)) ≤
      ENNReal.ofReal (α * ((m - n : ℕ) : ℝ) ^ 2 * v n) := by
  let d : ℕ := m - n
  let P : Fin (d + 1) → Measure Y := fun j ↦ M (Multiset.replicate (n + j.val) u₀)
  have hP0 : P 0 = M (Multiset.replicate n u₀) := by simp [P]
  have hPlast : P (Fin.last d) = M (Multiset.replicate m u₀) := by
    simp [P, d, Nat.add_sub_of_le hnm]
  obtain ⟨_, hv_anti, hbound⟩ := (isGroupZCDP_def groupOf M v).mp hpriv
  have hedge : ∀ j : Fin d, ∀ β : ℝ, 1 < β →
      max (renyiDiv (ENNReal.ofReal β) (P j.castSucc) (P j.succ))
        (renyiDiv (ENNReal.ofReal β) (P j.succ) (P j.castSucc)) ≤
        ENNReal.ofReal (β * v n) := by
    intro j β hβ
    have hadj : NeighborInGroup groupOf (groupOf u₀)
        (Multiset.replicate (n + j.val) u₀) (Multiset.replicate (n + j.val + 1) u₀) :=
      neighborInGroup_replicate_succ rfl (n + j.val)
    have hc1 : groupCount groupOf (groupOf u₀) (Multiset.replicate (n + j.val) u₀) = n + j.val :=
      groupCount_replicate_self rfl (n + j.val)
    have hc2 : groupCount groupOf (groupOf u₀) (Multiset.replicate (n + j.val + 1) u₀) =
        n + j.val + 1 :=
      groupCount_replicate_self rfl (n + j.val + 1)
    have hstep := hbound hadj β hβ
    rw [hc1, hc2, max_eq_right (Nat.le_succ _), Nat.succ_eq_add_one] at hstep
    have hassoc : n + (j.val + 1) = n + j.val + 1 := (Nat.add_assoc n j.val 1).symm
    dsimp [P]
    rw [hassoc]
    exact hstep.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hv_anti (by omega)) (zero_lt_one.trans hβ).le))
  have hgp := pathwise_zcdp_group_privacy P (hpriv.nonneg n) hedge hα
  rw [hP0, hPlast] at hgp
  exact (le_max_left _ _).trans hgp

/-- **Replicate-chain KL divergence bound**: taking $\alpha \downarrow 1$ in the Rényi group
privacy bound yields $D_{\mathrm{KL}}(\mathcal{M}(u_0^n) \Vert \mathcal{M}(u_0^m)) \le
(m - n)^2 v(n)$ for all $n \le m$. -/
theorem isGroupZCDP_replicate_klDiv_le {U Y : Type*} [MeasurableSpace Y] {k : ℕ}
    {groupOf : U → Fin k} {M : Multiset U → Measure Y} [∀ D, IsProbabilityMeasure (M D)]
    {v : ℕ → ℝ} (hpriv : IsGroupZCDP groupOf M v) (u₀ : U) {n m : ℕ} (hnm : n ≤ m) :
    klDiv (M (Multiset.replicate n u₀)) (M (Multiset.replicate m u₀)) ≤
      ENNReal.ofReal (((m - n : ℕ) : ℝ) ^ 2 * v n) := by
  let μ := M (Multiset.replicate n u₀)
  let ν := M (Multiset.replicate m u₀)
  have hfin : renyiDiv (ENNReal.ofReal 2) μ ν ≠ ⊤ :=
    ((isGroupZCDP_replicate_renyiDiv_le hpriv u₀ hnm (by norm_num : (1 : ℝ) < 2)).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hlim_kl := tendsto_renyiDiv_ofReal_nhdsGT_one (μ := μ) (ν := ν) (by norm_num : (1 : ℝ) < 2)
    hfin
  have hcont : Continuous (fun α : ℝ ↦ ENNReal.ofReal (α * ((m - n : ℕ) : ℝ) ^ 2 * v n)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim_rhs : Filter.Tendsto (fun α : ℝ ↦ ENNReal.ofReal (α * ((m - n : ℕ) : ℝ) ^ 2 * v n))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (ENNReal.ofReal (((m - n : ℕ) : ℝ) ^ 2 * v n))) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim_kl hlim_rhs ?_
  filter_upwards [eventually_mem_nhdsWithin] with α hα
  exact isGroupZCDP_replicate_renyiDiv_le hpriv u₀ hnm hα

end PathwiseGroupPrivacy

/-! ### Two-count rate lower bound for $0 < r < 1$ -/

section TwoCountLowerBound

/-- Threshold ratio $C_r = \left(\frac{1 + 3r}{1 - r}\right)^2$ used in the two-count lower-bound
argument. -/
noncomputable def twoCountConstant (r : ℝ) : ℝ :=
  ((1 + 3 * r) / (1 - r)) ^ 2

/-- Definitional unfolding of `twoCountConstant`. -/
lemma twoCountConstant_def (r : ℝ) :
    twoCountConstant r = ((1 + 3 * r) / (1 - r)) ^ 2 := rfl

private lemma one_lt_twoCountConstant {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    1 < twoCountConstant r := by
  rw [twoCountConstant_def]
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hgt : 1 < (1 + 3 * r) / (1 - r) := by
    rw [one_lt_div h1r]
    linarith
  nlinarith

private lemma tail_sum_le_of_sqrt_ge {r q : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hq : (1 + 3 * r) / (1 - r) ≤ q) :
    r * (q + 1) / (q - 1) ≤ (1 + r) / 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hq_gt : 1 < q := by
    have hgt : 1 < (1 + 3 * r) / (1 - r) := (one_lt_div h1r).mpr (by linarith)
    exact hgt.trans_le hq
  have hmul : 1 + 3 * r ≤ q * (1 - r) := (div_le_iff₀ h1r).mp hq
  rw [div_le_div_iff₀ (sub_pos.mpr hq_gt) zero_lt_two]
  nlinarith

private lemma markov_tail_gt {P : Measure ℝ} [IsProbabilityMeasure P] {n t r : ℝ}
    (htn : n < t) (hint : Integrable (fun z : ℝ ↦ |z - n|) P)
    (hexp : ∫ z, |z - n| ∂P ≤ r * n) :
    P.real (Set.Ioi t) ≤ r * n / (t - n) := by
  have hsub : Set.Ioi t ⊆ {z : ℝ | t - n ≤ |z - n|} := fun z hz ↦ by
    have hzt : t < z := hz
    exact (sub_le_sub_right hzt.le n).trans (le_abs_self (z - n))
  have hmono : P.real (Set.Ioi t) ≤ P.real {z : ℝ | t - n ≤ |z - n|} :=
    measureReal_mono hsub (measure_ne_top P _)
  have hmarkov : (t - n) * P.real {z : ℝ | t - n ≤ |z - n|} ≤ ∫ z, |z - n| ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint (t - n)
  rw [le_div_iff₀' (sub_pos.mpr htn)]
  exact (mul_le_mul_of_nonneg_left hmono (sub_pos.mpr htn).le).trans (hmarkov.trans hexp)

private lemma markov_tail_le {P : Measure ℝ} [IsProbabilityMeasure P] {m t r : ℝ}
    (htm : t < m) (hint : Integrable (fun z : ℝ ↦ |z - m|) P)
    (hexp : ∫ z, |z - m| ∂P ≤ r * m) :
    P.real (Set.Iic t) ≤ r * m / (m - t) := by
  have hsub : Set.Iic t ⊆ {z : ℝ | m - t ≤ |z - m|} := fun z hz ↦ by
    have hzt : z ≤ t := hz
    calc m - t ≤ m - z := sub_le_sub_left hzt m
      _ = -(z - m) := by ring
      _ ≤ |z - m| := neg_le_abs (z - m)
  have hmono : P.real (Set.Iic t) ≤ P.real {z : ℝ | m - t ≤ |z - m|} :=
    measureReal_mono hsub (measure_ne_top P _)
  have hmarkov : (m - t) * P.real {z : ℝ | m - t ≤ |z - m|} ≤ ∫ z, |z - m| ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint (m - t)
  rw [le_div_iff₀' (sub_pos.mpr htm)]
  exact (mul_le_mul_of_nonneg_left hmono (sub_pos.mpr htm).le).trans (hmarkov.trans hexp)

/-- **Finite-sample two-count lower bound**: for any $0 < r < 1$, any mechanism satisfying
positive-count relative accuracy `SatisfiesPositiveUtility` at level $r$ and count-dependent
$v$-group-wise zCDP must satisfy $v(n) \ge \frac{(1 - r)^2}{2(\lceil C_r n \rceil - n)^2}$ for
every $n \ge 1$. -/
theorem two_count_lower_bound_finite {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : Multiset U → Measure (Fin k → ℝ))
    [∀ D, IsProbabilityMeasure (M D)] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hutil : SatisfiesPositiveUtility groupOf M r) {v : ℕ → ℝ}
    (hpriv : IsGroupZCDP groupOf M v) {n : ℕ} (hn : 1 ≤ n) :
    (1 - r) ^ 2 / (2 * ((Nat.ceil (twoCountConstant r * (n : ℝ)) : ℝ) - (n : ℝ)) ^ 2) ≤ v n := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let i : Fin k := groupOf u₀
  let m : ℕ := Nat.ceil (twoCountConstant r * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hC_gt : 1 < twoCountConstant r := one_lt_twoCountConstant hr₀ hr₁
  have hceil : twoCountConstant r * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hnm_real : (n : ℝ) < (m : ℝ) := by nlinarith
  have hnm : n ≤ m := Nat.cast_le.mp hnm_real.le
  have hm1 : 1 ≤ m := hn.trans hnm
  let q : ℝ := Real.sqrt ((m : ℝ) / (n : ℝ))
  let t : ℝ := Real.sqrt ((m : ℝ) * (n : ℝ))
  have hq_sq : q ^ 2 = (m : ℝ) / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hq_ge : (1 + 3 * r) / (1 - r) ≤ q := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr₁
    have hdiv : ((1 + 3 * r) / (1 - r)) ^ 2 ≤ (m : ℝ) / (n : ℝ) := by
      rw [← twoCountConstant_def, le_div_iff₀ hn_pos]
      exact hceil
    have hsqrt := Real.sqrt_le_sqrt hdiv
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hq_gt : 1 < q := by
    have hgt : 1 < (1 + 3 * r) / (1 - r) := (one_lt_div (sub_pos.mpr hr₁)).mpr (by linarith)
    exact hgt.trans_le hq_ge
  have ht_eq : t = q * (n : ℝ) := by
    dsimp [t, q]
    have hmul : (m : ℝ) * (n : ℝ) = ((m : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq hn_pos.le]
  have hm_eq : (m : ℝ) = q ^ 2 * (n : ℝ) := by
    rw [hq_sq]
    field_simp [hn_pos.ne']
  have htn : (n : ℝ) < t := by rw [ht_eq]; nlinarith
  have htm : t < (m : ℝ) := by rw [ht_eq, hm_eq]; nlinarith
  let D_n : Multiset U := Multiset.replicate n u₀
  let D_m : Multiset U := Multiset.replicate m u₀
  let proj : (Fin k → ℝ) → ℝ := fun y ↦ y i
  have hproj : Measurable proj := measurable_pi_apply i
  let P_n : Measure ℝ := (M D_n).map proj
  let P_m : Measure ℝ := (M D_m).map proj
  have hutil_n : Integrable (fun z : ℝ ↦ |z - (n : ℝ)|) P_n ∧
      ∫ z, |z - (n : ℝ)| ∂P_n ≤ r * (n : ℝ) := by
    have hcn : groupCount groupOf i D_n = n := groupCount_replicate_self rfl n
    obtain ⟨hint, hexp⟩ := (satisfiesPositiveUtility_def groupOf M r).mp hutil D_n i (hcn ▸ hn)
    rw [hcn] at hint hexp
    refine ⟨(integrable_map_measure (g := fun z : ℝ ↦ |z - (n : ℝ)|)
      (by fun_prop) hproj.aemeasurable).mpr hint, ?_⟩
    rw [integral_map hproj.aemeasurable (f := fun z : ℝ ↦ |z - (n : ℝ)|) (by fun_prop)]
    exact hexp
  have hutil_m : Integrable (fun z : ℝ ↦ |z - (m : ℝ)|) P_m ∧
      ∫ z, |z - (m : ℝ)| ∂P_m ≤ r * (m : ℝ) := by
    have hcm : groupCount groupOf i D_m = m := groupCount_replicate_self rfl m
    obtain ⟨hint, hexp⟩ := (satisfiesPositiveUtility_def groupOf M r).mp hutil D_m i (hcm ▸ hm1)
    rw [hcm] at hint hexp
    refine ⟨(integrable_map_measure (g := fun z : ℝ ↦ |z - (m : ℝ)|)
      (by fun_prop) hproj.aemeasurable).mpr hint, ?_⟩
    rw [integral_map hproj.aemeasurable (f := fun z : ℝ ↦ |z - (m : ℝ)|) (by fun_prop)]
    exact hexp
  have htail_n : P_n.real (Set.Ioi t) ≤ r / (q - 1) := by
    refine (markov_tail_gt htn hutil_n.1 hutil_n.2).trans_eq ?_
    rw [ht_eq]
    have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq_gt).ne'
    field_simp [hn_pos.ne', hq1]
  have htail_m : P_m.real (Set.Iic t) ≤ r * q / (q - 1) := by
    refine (markov_tail_le htm hutil_m.1 hutil_m.2).trans_eq ?_
    rw [ht_eq, hm_eq]
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq_gt).ne'
    have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq_gt).ne'
    have hfactor : q ^ 2 * (n : ℝ) - q * (n : ℝ) = q * (q - 1) * (n : ℝ) := by ring
    rw [hfactor]
    field_simp [hn_pos.ne', hq0, hq1]
  have hcompl_n : P_n.real (Set.Iic t) + P_n.real (Set.Ioi t) = 1 := by
    rw [← Set.compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic, probReal_univ]
  have hsum_le : r / (q - 1) + r * q / (q - 1) ≤ (1 + r) / 2 := by
    have hrew : r / (q - 1) + r * q / (q - 1) = r * (q + 1) / (q - 1) := by ring
    rw [hrew]
    exact tail_sum_le_of_sqrt_ge hr₀ hr₁ hq_ge
  have hdiff : (1 - r) / 2 ≤ P_n.real (Set.Iic t) - P_m.real (Set.Iic t) := by
    linarith
  have hsq : (1 - r) ^ 2 / 2 ≤ 2 * (P_n.real (Set.Iic t) - P_m.real (Set.Iic t)) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hdiff 2
    linarith
  have hpinsker : ENNReal.ofReal ((1 - r) ^ 2 / 2) ≤
      ENNReal.ofReal (((m - n : ℕ) : ℝ) ^ 2 * v n) := by
    calc ENNReal.ofReal ((1 - r) ^ 2 / 2)
        ≤ ENNReal.ofReal (2 * (P_n.real (Set.Iic t) - P_m.real (Set.Iic t)) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ ≤ klDiv P_n P_m := TauCeti.two_mul_sq_measureReal_sub_le_klDiv measurableSet_Iic
      _ ≤ klDiv (M D_n) (M D_m) := klDiv_map_le (M D_n) (M D_m) hproj
      _ ≤ ENNReal.ofReal (((m - n : ℕ) : ℝ) ^ 2 * v n) :=
          isGroupZCDP_replicate_klDiv_le hpriv u₀ hnm
  have hreal : (1 - r) ^ 2 / 2 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 * v n := by
    have hrhs_nn : 0 ≤ ((m - n : ℕ) : ℝ) ^ 2 * v n :=
      mul_nonneg (sq_nonneg _) (hpriv.nonneg n)
    have hle := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hpinsker
    rwa [Nat.cast_sub hnm] at hle
  have hmn_pos : 0 < 2 * ((m : ℝ) - (n : ℝ)) ^ 2 := by
    have : 0 < (m : ℝ) - (n : ℝ) := sub_pos.mpr hnm_real
    positivity
  rw [div_le_iff₀ hmn_pos]
  linarith

/-- **Asymptotic two-count lower bound**: for any $0 < r < 1$ and any mechanism satisfying
`SatisfiesPositiveUtility` at level $r$ and count-dependent $v$-group-wise zCDP,
$\liminf_{n \to \infty} n^2 v(n) \ge \frac{(1 - r)^6}{128 r^2 (1 + r)^2}$. -/
theorem two_count_lower_bound_liminf {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : Multiset U → Measure (Fin k → ℝ))
    [∀ D, IsProbabilityMeasure (M D)] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hutil : SatisfiesPositiveUtility groupOf M r) {v : ℕ → ℝ}
    (hpriv : IsGroupZCDP groupOf M v) :
    (((1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2) : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (((n : ℝ) ^ 2 * v n : ℝ) : EReal)) Filter.atTop := by
  let C : ℝ := twoCountConstant r
  have hC_gt : 1 < C := one_lt_twoCountConstant hr₀ hr₁
  have hC1_pos : 0 < C - 1 := sub_pos.mpr hC_gt
  let q_seq : ℕ → ℝ := fun n ↦ ((Nat.ceil (C * (n : ℝ)) : ℝ) - (n : ℝ)) / (n : ℝ)
  have hq_lim : Filter.Tendsto q_seq Filter.atTop (nhds (C - 1)) := by
    have hupper : Filter.Tendsto (fun n : ℕ ↦ C - 1 + 1 / (n : ℝ)) Filter.atTop (nhds (C - 1)) := by
      simpa using (tendsto_const_nhds (x := C - 1)).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have hceil : C * (n : ℝ) ≤ (Nat.ceil (C * (n : ℝ)) : ℝ) := Nat.le_ceil _
      calc C - 1 = (C * (n : ℝ) - (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ q_seq n := div_le_div_of_nonneg_right (sub_le_sub_right hceil _) hn_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have hCn_nn : 0 ≤ C * (n : ℝ) := mul_nonneg ((zero_lt_one.trans hC_gt).le) hn_pos.le
      have hceil : (Nat.ceil (C * (n : ℝ)) : ℝ) < C * (n : ℝ) + 1 := Nat.ceil_lt_add_one hCn_nn
      calc q_seq n ≤ (C * (n : ℝ) + 1 - (n : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (sub_le_sub_right hceil.le _) hn_pos.le
        _ = C - 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  let g : ℝ → ℝ := fun x ↦ (1 - r) ^ 2 / (2 * x ^ 2)
  have hg_cont : ContinuousAt g (C - 1) := by
    dsimp [g]
    exact ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuousAt_id.pow 2)) (by positivity)
  have hg_lim : Filter.Tendsto (fun n : ℕ ↦ g (q_seq n)) Filter.atTop (nhds (g (C - 1))) :=
    hg_cont.tendsto.comp hq_lim
  have hg_val : g (C - 1) = (1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2) := by
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'
    have hC_sub : C - 1 = 8 * r * (1 + r) / (1 - r) ^ 2 := by
      dsimp [C]
      rw [twoCountConstant_def, div_pow, div_sub' (pow_ne_zero 2 h1r)]
      congr 1
      ring
    dsimp [g]
    rw [hC_sub, div_pow, ← pow_mul, mul_div_assoc', div_div_eq_mul_div, ← pow_add]
    congr 1
    ring
  have hereal_lim : Filter.Tendsto (fun n : ℕ ↦ ((g (q_seq n) : ℝ) : EReal)) Filter.atTop
      (nhds (((1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2) : ℝ) : EReal)) := by
    rw [← hg_val]
    exact (continuous_coe_real_ereal.tendsto _).comp hg_lim
  have hliminf_eq : Filter.liminf (fun n : ℕ ↦ ((g (q_seq n) : ℝ) : EReal)) Filter.atTop =
      (((1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2) : ℝ) : EReal) :=
    hereal_lim.liminf_eq
  rw [← hliminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hfin := two_count_lower_bound_finite groupOf M hr₀ hr₁ hutil hpriv hn
  have hg_eq : g (q_seq n) = (n : ℝ) ^ 2 *
      ((1 - r) ^ 2 / (2 * ((Nat.ceil (twoCountConstant r * (n : ℝ)) : ℝ) - (n : ℝ)) ^ 2)) := by
    dsimp [g, q_seq, C]
    field_simp [hn_pos.ne']
  exact EReal.coe_le_coe_iff.mpr (hg_eq ▸ mul_le_mul_of_nonneg_left hfin (sq_nonneg _))

end TwoCountLowerBound

/-! ### Optimality of the $1/128$ constant in the two-count template -/

section TwoCountTemplateOptimality

/-- Small-$r$ asymptotic lower-bound coefficient $\frac{2}{a^2} \max\left(1 -
\frac{1}{a\theta(1-\theta)}, 0\right)^2$ yielded by the two-count Markov--Pinsker template
with gap $m - n = a r n$ and threshold $t = n + \theta(m - n)$. -/
noncomputable def twoCountTemplateFormula (a θ : ℝ) : ℝ :=
  (2 / a ^ 2) * (max (1 - 1 / (a * θ * (1 - θ))) 0) ^ 2

/-- Definitional unfolding of `twoCountTemplateFormula`. -/
lemma twoCountTemplateFormula_def (a θ : ℝ) :
    twoCountTemplateFormula a θ =
      (2 / a ^ 2) * (max (1 - 1 / (a * θ * (1 - θ))) 0) ^ 2 := rfl

/-- **Two-count template upper bound**: for every $a > 0$ and $\theta \in (0, 1)$, the two-count
Markov--Pinsker template yields a small-$r$ leading coefficient of at most $1/128$. -/
theorem twoCountTemplateFormula_le_inv_128 {a θ : ℝ} (ha : 0 < a) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    twoCountTemplateFormula a θ ≤ 1 / 128 := by
  rw [twoCountTemplateFormula_def]
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  let u : ℝ := a * θ * (1 - θ)
  have hu_pos : 0 < u := mul_pos (mul_pos ha hθ₀) h1θ
  rcases le_or_gt u 1 with hu_le | hu_gt
  · have h1u : 1 ≤ 1 / u := (one_le_div hu_pos).mpr hu_le
    rw [max_eq_right (sub_nonpos.mpr h1u)]
    norm_num
  · have h1u : 1 / u < 1 := (div_lt_one hu_pos).mpr hu_gt
    rw [max_eq_left (sub_nonneg.mpr h1u.le)]
    have hθ_prod : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 / 2 - θ)]
    have h4u_le_a : 4 * u ≤ a := by
      have hu_le_a4 : u ≤ a * (1 / 4) := by
        dsimp [u]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hθ_prod ha.le
      linarith
    have h16u2 : 16 * u ^ 2 ≤ a ^ 2 := by nlinarith
    have h4u1_le_u2 : 4 * (u - 1) ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 2)]
    have h16u1 : 16 * (u - 1) ^ 2 ≤ u ^ 4 := by
      have hpow := pow_le_pow_left₀ (by linarith) h4u1_le_u2 2
      linarith
    have hrew : (2 / a ^ 2) * (1 - 1 / u) ^ 2 = (2 * (u - 1) ^ 2) / (a ^ 2 * u ^ 2) := by
      field_simp [hu_pos.ne']
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg u]

/-- **Attainment of $1/128$**: the two-count template achieves $1/128$ at $a = 8$ and
$\theta = 1/2$. -/
theorem twoCountTemplateFormula_attained :
    twoCountTemplateFormula 8 (1 / 2) = 1 / 128 := by
  rw [twoCountTemplateFormula_def]
  norm_num

/-- **Small-$r$ limit of the two-count asymptotic coefficient**: as $r \downarrow 0$,
$r^2 \cdot \frac{(1 - r)^6}{128 r^2 (1 + r)^2} \to \frac{1}{128}$. -/
theorem tendsto_two_count_small_r_coeff :
    Filter.Tendsto (fun r : ℝ ↦ r ^ 2 * ((1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 128)) := by
  let g : ℝ → ℝ := fun r ↦ (1 - r) ^ 6 / (128 * (1 + r) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    exact ContinuousAt.div ((continuousAt_const.sub continuousAt_id).pow 6)
      (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow 2)) (by norm_num)
  have hg_lim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 128)) := by
    have h0 : g 0 = 1 / 128 := by norm_num [g]
    rw [← h0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hg_lim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have hr_ne : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
  dsimp [g]
  field_simp [hr_ne]

end TwoCountTemplateOptimality

end Papers.arxiv_2607_14406
