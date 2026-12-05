module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_08262.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Online Fractional Primal-Dual Algorithm for the Parking Permit Problem

This module formalizes Algorithm 2 (`alg:onlinefractional`) and Lemma 3
(`lem:deterministicfractionalalgorithm`) of Christian Coester and Alex Turoczy,
*Primal-Dual Online Algorithms for the Parking Permit Problem* (`arXiv:2607.08262`).

## Main definitions

* `fracCompetitiveBound`: the exact non-asymptotic competitive bound
  `(1 + 1 / ln K) * ln (1 + K * ln K)` achieved by Algorithm 2 for `K ≥ 2`.
* `fracPrimalDualAlg`: Algorithm 2 (`alg:onlinefractional`), the primal-dual online algorithm for
  the fractional PPP.

## Main results

* `fracPrimalDualAlg_isCompetitive`: exact non-asymptotic competitiveness of Algorithm 2 with ratio
  `fracCompetitiveBound K` for every `K ≥ 2`.
* `tendsto_fracCompetitiveBound_sub`: asymptotic expansion
  `fracCompetitiveBound K = ln K + ln ln K + 1 + o(1)` as `K → ∞`.
* `fracPrimalDualAlg_asymptotic_competitive`: Lemma 3 (`lem:deterministicfractionalalgorithm`),
  showing Algorithm 2 is `(ln K + ln ln K + 2 + o(1))`-competitive for fractional PPP.
-/

open scoped BigOperators
open Filter Topology

public section

namespace Papers.arxiv_2607_08262

/-- Exact non-asymptotic competitive ratio bound `(1 + 1 / ln K) * ln (1 + K * ln K)` for
Algorithm 2 (`K ≥ 2`). -/
noncomputable def fracCompetitiveBound (K : ℕ) : ℝ :=
  (1 + 1 / Real.log (K : ℝ)) * Real.log (1 + (K : ℝ) * Real.log (K : ℝ))

theorem fracCompetitiveBound_eq (K : ℕ) :
    fracCompetitiveBound K =
      (1 + 1 / Real.log (K : ℝ)) * Real.log (1 + (K : ℝ) * Real.log (K : ℝ)) := by
  rfl

/-- Base additive weight `α_K = 1 / (K ln K)` used in Line 5 of Algorithm 2. -/
private noncomputable def fracBase (K : ℕ) : ℝ :=
  1 / ((K : ℝ) * Real.log (K : ℝ))

private theorem log_pos_of_two_le {K : ℕ} (hK : 2 ≤ K) : 0 < Real.log (K : ℝ) := by
  apply Real.log_pos
  have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  linarith

private theorem fracBase_pos {K : ℕ} (hK : 2 ≤ K) : 0 < fracBase K := by
  unfold fracBase
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog : 0 < Real.log (K : ℝ) := log_pos_of_two_le hK
  positivity

private theorem log_one_add_mul_log_pos {K : ℕ} (hK : 2 ≤ K) :
    0 < Real.log (1 + (K : ℝ) * Real.log (K : ℝ)) := by
  apply Real.log_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog : 0 < Real.log (K : ℝ) := log_pos_of_two_le hK
  linarith [mul_pos hKpos hlog]

theorem fracCompetitiveBound_nonneg {K : ℕ} (hK : 2 ≤ K) : 0 ≤ fracCompetitiveBound K := by
  rw [fracCompetitiveBound_eq]
  have hlog := log_pos_of_two_le hK
  have hL := log_one_add_mul_log_pos hK
  positivity

/-! ### Step-by-step construction of Algorithm 2 -/

/-- State of Algorithm 2 after processing a prefix of days. -/
private structure FracPDState (K : ℕ) where
  xs : List (Fin K → ℝ)
  ys : List ℝ

private def fracPDInit (K : ℕ) : FracPDState K :=
  ⟨[], []⟩

/-- Existing type-`k` coverage of day `xs.length` from earlier days `s < xs.length`. -/
private def prevPermitCov {K : ℕ} (spec : PermitSpec K) (xs : List (Fin K → ℝ))
    (k : Fin K) : ℝ :=
  ∑ s : Fin xs.length, if xs.length < s.val + spec.duration k then xs[s] k else 0

/-- Line 5 update rule of Algorithm 2 as a function of the dual increment `u`. -/
private noncomputable def fracStepX {K : ℕ} (spec : PermitSpec K) (xs : List (Fin K → ℝ))
    (u : ℝ) (k : Fin K) : ℝ :=
  (fracBase K + prevPermitCov spec xs k) * (Real.exp (u / spec.cost k) - 1)

/-- Total coverage of day `xs.length` as a function of the dual increment `u`. -/
private noncomputable def fracStepCov {K : ℕ} (spec : PermitSpec K) (xs : List (Fin K → ℝ))
    (u : ℝ) : ℝ :=
  ∑ k : Fin K, (prevPermitCov spec xs k + fracStepX spec xs u k)

private theorem fracStepX_zero {K : ℕ} (spec : PermitSpec K) (xs : List (Fin K → ℝ))
    (k : Fin K) : fracStepX spec xs 0 k = 0 := by
  simp [fracStepX]

private theorem fracStepCov_zero {K : ℕ} (spec : PermitSpec K) (xs : List (Fin K → ℝ)) :
    fracStepCov spec xs 0 = ∑ k : Fin K, prevPermitCov spec xs k := by
  simp [fracStepCov, fracStepX_zero]

private theorem fracStepCov_mono {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    {xs : List (Fin K → ℝ)} (hnn : ∀ (s : Fin xs.length) (k : Fin K), 0 ≤ xs[s] k) :
    Monotone (fracStepCov spec xs) := by
  intro u v huv
  unfold fracStepCov fracStepX
  refine Finset.sum_le_sum fun k _ => ?_
  have hprev : 0 ≤ prevPermitCov spec xs k := by
    unfold prevPermitCov
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · exact hnn s k
    · exact le_rfl
  have hbase : 0 < fracBase K := fracBase_pos hK
  have hc : 0 < spec.cost k := spec.cost_pos k
  have hexp : Real.exp (u / spec.cost k) ≤ Real.exp (v / spec.cost k) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right huv (le_of_lt hc))
  nlinarith

private theorem exists_fracStepCov_eq_one {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    {xs : List (Fin K → ℝ)} (hnn : ∀ (s : Fin xs.length) (k : Fin K), 0 ≤ xs[s] k)
    (hle : ∑ k : Fin K, prevPermitCov spec xs k ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ fracStepCov spec xs u = 1 := by
  have hcont : Continuous (fracStepCov spec xs) := by
    unfold fracStepCov fracStepX
    fun_prop
  have h0 : fracStepCov spec xs 0 ≤ 1 := by
    rw [fracStepCov_zero]; exact hle
  let k₀ : Fin K := ⟨0, by omega⟩
  have hbase : 0 < fracBase K := fracBase_pos hK
  have hc : 0 < spec.cost k₀ := spec.cost_pos k₀
  have hprev_nn : ∀ k : Fin K, 0 ≤ prevPermitCov spec xs k := fun k => by
    unfold prevPermitCov
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · exact hnn s k
    · exact le_rfl
  let U : ℝ := spec.cost k₀ * Real.log (1 + 1 / fracBase K)
  have hU_nonneg : 0 ≤ U := by
    have hlog : 0 ≤ Real.log (1 + 1 / fracBase K) :=
      Real.log_nonneg (by linarith [div_pos one_pos hbase])
    exact mul_nonneg (le_of_lt hc) hlog
  have hU_ge : 1 ≤ fracStepCov spec xs U := by
    have hsingle : 1 ≤ prevPermitCov spec xs k₀ + fracStepX spec xs U k₀ := by
      unfold fracStepX
      have hdiv : U / spec.cost k₀ = Real.log (1 + 1 / fracBase K) := by
        dsimp only [U]
        exact mul_div_cancel_left₀ _ (ne_of_gt hc)
      rw [hdiv, Real.exp_log (by positivity)]
      have hterm : fracBase K * (1 / fracBase K) = 1 := mul_one_div_cancel (ne_of_gt hbase)
      have hp0 := hprev_nn k₀
      have h1 : 0 ≤ prevPermitCov spec xs k₀ * (1 / fracBase K) := by positivity
      linarith [show (fracBase K + prevPermitCov spec xs k₀) * (1 + 1 / fracBase K - 1) =
        fracBase K * (1 / fracBase K) + prevPermitCov spec xs k₀ * (1 / fracBase K) by ring]
    unfold fracStepCov
    have hall_nn : ∀ k : Fin K, 0 ≤ prevPermitCov spec xs k + fracStepX spec xs U k := fun k => by
      unfold fracStepX
      have hexp : 1 ≤ Real.exp (U / spec.cost k) :=
        Real.one_le_exp (div_nonneg hU_nonneg (le_of_lt (spec.cost_pos k)))
      have hp := hprev_nn k
      nlinarith
    have hle_sum := Finset.single_le_sum (fun k _ => hall_nn k) (Finset.mem_univ k₀)
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (fracStepCov spec xs 0) (fracStepCov spec xs U) := ⟨h0, hU_ge⟩
  obtain ⟨u, huIcc, huEq⟩ := intermediate_value_Icc hU_nonneg hcont.continuousOn hmem
  exact ⟨u, huIcc.1, huEq⟩

/-- Dual increment chosen on day `st.xs.length` when rain flag `b` arrives. -/
private noncomputable def fracStepY {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    (xs : List (Fin K → ℝ)) (b : Bool) : ℝ :=
  if h : b = true ∧ (∀ (s : Fin xs.length) (k : Fin K), 0 ≤ xs[s] k) ∧
      ∑ k : Fin K, prevPermitCov spec xs k ≤ 1 then
    Classical.choose (exists_fracStepCov_eq_one hK spec h.2.1 h.2.2)
  else
    0

/-- One online step of Algorithm 2. -/
private noncomputable def fracPDStep {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    (st : FracPDState K) (b : Bool) : FracPDState K :=
  let yNew := fracStepY hK spec st.xs b
  let xNew := fracStepX spec st.xs yNew
  ⟨st.xs ++ [xNew], st.ys ++ [yNew]⟩

private noncomputable def fracPDRun {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) :
    List Bool → FracPDState K :=
  List.foldl (fracPDStep hK spec) (fracPDInit K)

private theorem fracPDRun_snoc {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    (σ : List Bool) (b : Bool) :
    fracPDRun hK spec (σ ++ [b]) = fracPDStep hK spec (fracPDRun hK spec σ) b := by
  simp [fracPDRun, List.foldl_append]

private theorem fracPDRun_lengths {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) (σ : List Bool) :
    (fracPDRun hK spec σ).xs.length = σ.length ∧
      (fracPDRun hK spec σ).ys.length = σ.length := by
  induction σ using List.reverseRecOn with
  | nil => simp [fracPDRun, fracPDInit]
  | append_singleton σ b ih =>
    rw [fracPDRun_snoc]
    simp [fracPDStep, ih.1, ih.2]

private theorem fracPDRun_prefix_xs {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    (σ₁ σ₂ : List Bool) (t : ℕ) (ht : t < σ₁.length) :
    (fracPDRun hK spec (σ₁ ++ σ₂)).xs[t]'(by
        rw [(fracPDRun_lengths hK spec _).1, List.length_append]; omega) =
      (fracPDRun hK spec σ₁).xs[t]'(by rw [(fracPDRun_lengths hK spec _).1]; exact ht) := by
  induction σ₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ₂ b ih =>
    have hlt : t < (fracPDRun hK spec (σ₁ ++ σ₂)).xs.length := by
      rw [(fracPDRun_lengths hK spec _).1, List.length_append]; omega
    simp only [← List.append_assoc, fracPDRun_snoc, fracPDStep, List.getElem_append_left hlt]
    exact ih

/-- Differential inequality for Claim 2 of Lemma 3: on a single rainy step,
`∑ k, C_k * x_{k,t} ≤ (1 + 1 / ln K) * y_t`. -/
private theorem fracStep_primal_le_dual {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    {xs : List (Fin K → ℝ)} (hnn : ∀ (s : Fin xs.length) (k : Fin K), 0 ≤ xs[s] k)
    {y : ℝ} (hy0 : 0 ≤ y) (hcov : fracStepCov spec xs y ≤ 1) :
    (∑ k : Fin K, spec.cost k * fracStepX spec xs y k) ≤
      (1 + 1 / Real.log (K : ℝ)) * y := by
  by_cases hy : y = 0
  · subst hy
    simp [fracStepX_zero]
  · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    let g : ℝ → ℝ := fun u => ∑ k : Fin K, spec.cost k * fracStepX spec xs u k
    let g' : ℝ → ℝ := fun u =>
      ∑ k : Fin K, (fracBase K + prevPermitCov spec xs k) * Real.exp (u / spec.cost k)
    have hderiv : ∀ u : ℝ, HasDerivAt g (g' u) u := by
      intro u
      have hterm : ∀ k : Fin K,
          HasDerivAt (fun v => spec.cost k * fracStepX spec xs v k)
            ((fracBase K + prevPermitCov spec xs k) * Real.exp (u / spec.cost k)) u := by
        intro k
        have hc : spec.cost k ≠ 0 := ne_of_gt (spec.cost_pos k)
        have h1 : HasDerivAt (fun v => v / spec.cost k) (1 / spec.cost k) u :=
          (hasDerivAt_id u).div_const (spec.cost k)
        have h2 : HasDerivAt (fun v => Real.exp (v / spec.cost k) - 1)
            (Real.exp (u / spec.cost k) * (1 / spec.cost k)) u :=
          (h1.exp).sub_const 1
        have h3 : HasDerivAt (fun v => spec.cost k *
            ((fracBase K + prevPermitCov spec xs k) * (Real.exp (v / spec.cost k) - 1)))
            (spec.cost k * ((fracBase K + prevPermitCov spec xs k) *
              (Real.exp (u / spec.cost k) * (1 / spec.cost k)))) u :=
          (h2.const_mul _).const_mul _
        have hval : spec.cost k * ((fracBase K + prevPermitCov spec xs k) *
            (Real.exp (u / spec.cost k) * (1 / spec.cost k))) =
            (fracBase K + prevPermitCov spec xs k) * Real.exp (u / spec.cost k) := by
          field_simp [hc]
        rw [hval] at h3
        exact h3
      exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    have hcont : ContinuousOn g (Set.Icc 0 y) :=
      fun u _ => (hderiv u).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo 0 y, HasDerivAt g (g' u) u := fun u _ => hderiv u
    obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope g g' hypos hcont hdiff
    have hg0 : g 0 = 0 := by simp [g, fracStepX_zero]
    have hgc : g' c = 1 / Real.log (K : ℝ) + fracStepCov spec xs c := by
      unfold g' fracStepCov fracStepX
      have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
      have hsplit : ∀ k : Fin K,
          (fracBase K + prevPermitCov spec xs k) * Real.exp (c / spec.cost k) =
            fracBase K + (prevPermitCov spec xs k +
              (fracBase K + prevPermitCov spec xs k) * (Real.exp (c / spec.cost k) - 1)) := by
        intro k; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, fracBase]
      field_simp [hKne]
    have hcov_c : fracStepCov spec xs c ≤ 1 :=
      le_trans (fracStepCov_mono hK spec hnn (le_of_lt hcIoo.2)) hcov
    have hg'_le : g' c ≤ 1 + 1 / Real.log (K : ℝ) := by linarith
    have hgy : g y = g' c * y := by
      rw [hg0, sub_zero, sub_zero] at hslope
      have := (eq_div_iff (ne_of_gt hypos)).mp hslope
      linarith
    change g y ≤ (1 + 1 / Real.log (K : ℝ)) * y
    rw [hgy]
    exact mul_le_mul_of_nonneg_right hg'_le hy0

/-- Combined invariant maintained by Algorithm 2 across all days. -/
private structure FracPDInv {K : ℕ} (spec : PermitSpec K) (σ : List Bool)
    (st : FracPDState K) : Prop where
  xs_len : st.xs.length = σ.length
  ys_len : st.ys.length = σ.length
  xs_nonneg : ∀ (t : Fin σ.length) (k : Fin K), 0 ≤ (st.xs[t.val]'(by omega)) k
  ys_nonneg : ∀ t : Fin σ.length, 0 ≤ st.ys[t.val]'(by omega)
  dry_zero : ∀ t : Fin σ.length, σ[t] = false →
    st.ys[t.val]'(by omega) = 0 ∧ ∀ k : Fin K, (st.xs[t.val]'(by omega)) k = 0
  rainy_exact : ∀ t : Fin σ.length, σ[t] = true →
    dayCoverage spec (fun s => st.xs[s.val]'(by omega)) t = 1
  day_cov_le_one : ∀ t : Fin σ.length,
    dayCoverage spec (fun s => st.xs[s.val]'(by omega)) t ≤ 1
  step_update : ∀ (t : Fin σ.length) (k : Fin K),
    (st.xs[t.val]'(by omega)) k =
      (fracBase K + ∑ s : Fin σ.length,
        if s.val < t.val ∧ t.val < s.val + spec.duration k then
          (st.xs[s.val]'(by omega)) k
        else 0) *
      (Real.exp ((st.ys[t.val]'(by omega)) / spec.cost k) - 1)
  step_cost_le : ∀ t : Fin σ.length,
    (∑ k : Fin K, spec.cost k * (st.xs[t.val]'(by omega)) k) ≤
      (1 + 1 / Real.log (K : ℝ)) * st.ys[t.val]'(by omega)

private theorem getElem_append_singleton_last {α : Type*} (l : List α) (a : α) (i : ℕ)
    (hi : i = l.length) (h : i < (l ++ [a]).length) : (l ++ [a])[i]'h = a := by
  subst hi
  simp

private theorem prevPermitCov_sum_le_one {K : ℕ} {spec : PermitSpec K} {σ : List Bool}
    {st : FracPDState K} (hinv : FracPDInv spec σ st) :
    ∑ k : Fin K, prevPermitCov spec st.xs k ≤ 1 := by
  have hxlen : st.xs.length = σ.length := hinv.xs_len
  by_cases h0 : σ.length = 0
  · have hzero : ∀ k : Fin K, prevPermitCov spec st.xs k = 0 := fun k => by
      unfold prevPermitCov
      refine Finset.sum_eq_zero fun s _ => ?_
      have := s.isLt; omega
    simp [hzero]
  · let tLast : Fin σ.length := ⟨σ.length - 1, by omega⟩
    calc
      ∑ k : Fin K, prevPermitCov spec st.xs k
        ≤ dayCoverage spec (fun s => st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) tLast := by
          rw [dayCoverage_eq]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [permitCoverage_eq]
          unfold prevPermitCov
          have hreidx :
              (∑ s : Fin st.xs.length,
                  if st.xs.length < s.val + spec.duration k then st.xs[s] k else 0) =
                ∑ s : Fin σ.length,
                  if σ.length < s.val + spec.duration k then
                    (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k
                  else 0 :=
            Fintype.sum_equiv (finCongr hxlen) _ _ fun s => by
              simp only [finCongr_apply, Fin.val_cast, hxlen]
              rfl
          rw [hreidx]
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rw [covers_iff]
            dsimp only [tLast]
            have := s.isLt; omega
          · exact hinv.xs_nonneg s k
          · exact le_rfl
      _ ≤ 1 := hinv.day_cov_le_one tLast

private theorem fracPDInv_snoc {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    {σ : List Bool} {st : FracPDState K} (hinv : FracPDInv spec σ st) (b : Bool) :
    FracPDInv spec (σ ++ [b]) (fracPDStep hK spec st b) := by
  have hxlen : st.xs.length = σ.length := hinv.xs_len
  have hylen : st.ys.length = σ.length := hinv.ys_len
  have hlen' : (σ ++ [b]).length = σ.length + 1 := by simp
  have hnn : ∀ (s : Fin st.xs.length) (k : Fin K), 0 ≤ st.xs[s] k := fun s k =>
    hinv.xs_nonneg ⟨s.val, by omega⟩ k
  have hprev_sum_le : ∑ k : Fin K, prevPermitCov spec st.xs k ≤ 1 := prevPermitCov_sum_le_one hinv
  set yNew := fracStepY hK spec st.xs b
  set xNew := fracStepX spec st.xs yNew
  have hstep : fracPDStep hK spec st b = ⟨st.xs ++ [xNew], st.ys ++ [yNew]⟩ := rfl
  have hxlen' : (st.xs ++ [xNew]).length = (σ ++ [b]).length := by simp [hxlen]
  have hylen' : (st.ys ++ [yNew]).length = (σ ++ [b]).length := by simp [hylen]
  have hyNew_nonneg : 0 ≤ yNew := by
    dsimp only [yNew, fracStepY]
    split_ifs with h
    · exact (Classical.choose_spec (exists_fracStepCov_eq_one hK spec h.2.1 h.2.2)).1
    · exact le_rfl
  have hcov_new_le : fracStepCov spec st.xs yNew ≤ 1 := by
    dsimp only [yNew, fracStepY]
    split_ifs with h
    · exact le_of_eq (Classical.choose_spec (exists_fracStepCov_eq_one hK spec h.2.1 h.2.2)).2
    · rw [fracStepCov_zero]; exact hprev_sum_le
  have hcov_new_eq_of_true : b = true → fracStepCov spec st.xs yNew = 1 := by
    intro hb
    have hcond : b = true ∧ (∀ (s : Fin st.xs.length) (k : Fin K), 0 ≤ st.xs[s] k) ∧
        ∑ k : Fin K, prevPermitCov spec st.xs k ≤ 1 := ⟨hb, hnn, hprev_sum_le⟩
    dsimp only [yNew, fracStepY]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact (Classical.choose_spec (exists_fracStepCov_eq_one hK spec hnn hprev_sum_le)).2
  have hyNew_of_false : b = false → yNew = 0 := by
    intro hb
    dsimp only [yNew, fracStepY]
    simp only [hb, Bool.false_eq_true, false_and, ↓reduceDIte]
  have hxNew_nonneg : ∀ k : Fin K, 0 ≤ xNew k := by
    intro k
    dsimp only [xNew, fracStepX]
    have hbase := fracBase_pos hK
    have hprev : 0 ≤ prevPermitCov spec st.xs k := by
      unfold prevPermitCov
      refine Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact hnn s k
      · exact le_rfl
    have hexp : 1 ≤ Real.exp (yNew / spec.cost k) :=
      Real.one_le_exp (div_nonneg hyNew_nonneg (le_of_lt (spec.cost_pos k)))
    nlinarith
  have hdayCov_old : ∀ (t : Fin (σ ++ [b]).length) (ht : t.val < σ.length),
      dayCoverage spec (fun s => (st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) t =
        dayCoverage spec (fun s => st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) ⟨t.val, ht⟩ := by
    intro t ht
    rw [dayCoverage_eq, dayCoverage_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [permitCoverage_eq, permitCoverage_eq]
    have h1 := Fintype.sum_equiv (finCongr hlen')
      (fun s : Fin (σ ++ [b]).length =>
        if covers spec k s.val t.val then
          ((st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) k
        else 0)
      (fun s : Fin (σ.length + 1) =>
        if covers spec k s.val t.val then
          ((st.xs ++ [xNew])[s.val]'(by
            rw [List.length_append, List.length_singleton, hxlen]; exact s.isLt)) k
        else 0)
      (fun _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]
    have hlast : (if covers spec k (Fin.last σ.length).val t.val then
        ((st.xs ++ [xNew])[(Fin.last σ.length).val]'(by
          rw [List.length_append, List.length_singleton, hxlen]; exact (Fin.last σ.length).isLt)) k
        else 0) = 0 := by
      have hnot : ¬ covers spec k σ.length t.val := fun hc => by
        have := covers_le hc; omega
      simp only [Fin.val_last, hnot, ↓reduceIte]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hlt : s.val < st.xs.length := by rw [hxlen]; exact s.isLt
    simp only [Fin.val_castSucc, List.getElem_append_left hlt]
  have hdayCov_last : ∀ (t : Fin (σ ++ [b]).length), t.val = σ.length →
      dayCoverage spec (fun s => (st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) t =
        fracStepCov spec st.xs yNew := by
    intro t hteq
    rw [dayCoverage_eq]
    unfold fracStepCov
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [permitCoverage_eq]
    have h1 := Fintype.sum_equiv (finCongr hlen')
      (fun s : Fin (σ ++ [b]).length =>
        if covers spec k s.val t.val then
          ((st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) k
        else 0)
      (fun s : Fin (σ.length + 1) =>
        if covers spec k s.val t.val then
          ((st.xs ++ [xNew])[s.val]'(by
            rw [List.length_append, List.length_singleton, hxlen]; exact s.isLt)) k
        else 0)
      (fun _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]
    congr 1
    · unfold prevPermitCov
      symm
      refine Fintype.sum_equiv (finCongr hxlen) _ _ fun s => ?_
      have hlt : s.val < st.xs.length := s.isLt
      have hiff : st.xs.length < s.val + spec.duration k ↔ covers spec k s.val t.val := by
        rw [covers_iff]; omega
      simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, hiff]
      have hlt' : ((finCongr hxlen) s).val < st.xs.length := hlt
      rw [List.getElem_append_left hlt']
      rfl
    · have hcov_self : covers spec k σ.length t.val := by
        rw [hteq]; exact covers_self spec k σ.length
      simp only [Fin.val_last, hcov_self, ↓reduceIte,
        getElem_append_singleton_last st.xs xNew σ.length hxlen.symm]
      rfl
  rw [hstep]
  refine
    { xs_len := hxlen'
      ys_len := hylen'
      xs_nonneg := ?_
      ys_nonneg := ?_
      dry_zero := ?_
      rainy_exact := ?_
      day_cov_le_one := ?_
      step_update := ?_
      step_cost_le := ?_ }
  · intro t k
    by_cases ht : t.val < σ.length
    · have hlt : t.val < st.xs.length := by omega
      simp only [List.getElem_append_left hlt]
      exact hinv.xs_nonneg ⟨t.val, ht⟩ k
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      rw [getElem_append_singleton_last st.xs xNew t.val (by omega)]
      exact hxNew_nonneg k
  · intro t
    by_cases ht : t.val < σ.length
    · have hlt : t.val < st.ys.length := by omega
      simp only [List.getElem_append_left hlt]
      exact hinv.ys_nonneg ⟨t.val, ht⟩
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      rw [getElem_append_singleton_last st.ys yNew t.val (by omega)]
      exact hyNew_nonneg
  · intro t hdry
    by_cases ht : t.val < σ.length
    · have hlt_x : t.val < st.xs.length := by omega
      have hlt_y : t.val < st.ys.length := by omega
      have hdry' : σ[t.val]'ht = false := by
        simpa [List.getElem_append_left ht] using hdry
      simp only [List.getElem_append_left hlt_x, List.getElem_append_left hlt_y]
      exact hinv.dry_zero ⟨t.val, ht⟩ hdry'
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      have hb : b = false := by
        have hget := getElem_append_singleton_last σ b t.val hteq t.isLt
        have hdry' : (σ ++ [b])[t.val] = false := hdry
        rw [hget] at hdry'
        exact hdry'
      have hy0 : yNew = 0 := hyNew_of_false hb
      rw [getElem_append_singleton_last st.ys yNew t.val (by omega),
        getElem_append_singleton_last st.xs xNew t.val (by omega)]
      exact ⟨hy0, fun k => by simp [xNew, hy0, fracStepX_zero]⟩
  · intro t hrain
    by_cases ht : t.val < σ.length
    · rw [hdayCov_old t ht]
      have hrain' : σ[t.val]'ht = true := by
        simpa [List.getElem_append_left ht] using hrain
      exact hinv.rainy_exact ⟨t.val, ht⟩ hrain'
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      have hb : b = true := by
        have hget := getElem_append_singleton_last σ b t.val hteq t.isLt
        have hrain' : (σ ++ [b])[t.val] = true := hrain
        rw [hget] at hrain'
        exact hrain'
      rw [hdayCov_last t hteq]
      exact hcov_new_eq_of_true hb
  · intro t
    by_cases ht : t.val < σ.length
    · rw [hdayCov_old t ht]
      exact hinv.day_cov_le_one ⟨t.val, ht⟩
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      rw [hdayCov_last t hteq]
      exact hcov_new_le
  · intro t k
    have hsum_reidx :
        (∑ s : Fin (σ ++ [b]).length,
            if s.val < t.val ∧ t.val < s.val + spec.duration k then
              ((st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) k
            else 0) =
          ∑ s : Fin σ.length,
            if s.val < t.val ∧ t.val < s.val + spec.duration k then
              (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k
            else 0 := by
      have h1 := Fintype.sum_equiv (finCongr hlen')
        (fun s : Fin (σ ++ [b]).length =>
          if s.val < t.val ∧ t.val < s.val + spec.duration k then
            ((st.xs ++ [xNew])[s.val]'(by rw [hxlen']; exact s.isLt)) k
          else 0)
        (fun s : Fin (σ.length + 1) =>
          if s.val < t.val ∧ t.val < s.val + spec.duration k then
            ((st.xs ++ [xNew])[s.val]'(by
              rw [List.length_append, List.length_singleton, hxlen]; exact s.isLt)) k
          else 0)
        (fun _ => rfl)
      rw [h1, Fin.sum_univ_castSucc]
      have hlast : (if (Fin.last σ.length).val < t.val ∧
            t.val < (Fin.last σ.length).val + spec.duration k then
          ((st.xs ++ [xNew])[(Fin.last σ.length).val]'(by
            rw [List.length_append, List.length_singleton, hxlen];
            exact (Fin.last σ.length).isLt)) k
          else 0) = 0 := by
        have hnot : ¬ σ.length < t.val := by
          have := t.isLt; simp at this; omega
        simp only [Fin.val_last, hnot, false_and, ↓reduceIte]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hlt : s.val < st.xs.length := by rw [hxlen]; exact s.isLt
      simp only [Fin.val_castSucc, List.getElem_append_left hlt]
    rw [hsum_reidx]
    by_cases ht : t.val < σ.length
    · have hlt_x : t.val < st.xs.length := by omega
      have hlt_y : t.val < st.ys.length := by omega
      simp only [List.getElem_append_left hlt_x, List.getElem_append_left hlt_y]
      exact hinv.step_update ⟨t.val, ht⟩ k
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      rw [getElem_append_singleton_last st.xs xNew t.val (by omega),
        getElem_append_singleton_last st.ys yNew t.val (by omega)]
      have hprev_eq :
          (∑ s : Fin σ.length,
              if s.val < t.val ∧ t.val < s.val + spec.duration k then
                (st.xs[s.val]'(by rw [hxlen]; exact s.isLt)) k
              else 0) = prevPermitCov spec st.xs k := by
        unfold prevPermitCov
        symm
        refine Fintype.sum_equiv (finCongr hxlen) _ _ fun s => ?_
        have hiff : st.xs.length < s.val + spec.duration k ↔
            s.val < t.val ∧ t.val < s.val + spec.duration k := by have := s.isLt; omega
        simp only [finCongr_apply, Fin.val_cast, hiff]
        rfl
      rw [hprev_eq]
      rfl
  · intro t
    by_cases ht : t.val < σ.length
    · have hlt_x : t.val < st.xs.length := by omega
      have hlt_y : t.val < st.ys.length := by omega
      simp only [List.getElem_append_left hlt_x, List.getElem_append_left hlt_y]
      exact hinv.step_cost_le ⟨t.val, ht⟩
    · have hteq : t.val = σ.length := by have := t.isLt; simp at this; omega
      rw [getElem_append_singleton_last st.xs xNew t.val (by omega),
        getElem_append_singleton_last st.ys yNew t.val (by omega)]
      exact fracStep_primal_le_dual hK spec hnn hyNew_nonneg hcov_new_le

private theorem fracPDRun_inv {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) (σ : List Bool) :
    FracPDInv spec σ (fracPDRun hK spec σ) := by
  induction σ using List.reverseRecOn with
  | nil =>
    refine
      { xs_len := rfl
        ys_len := rfl
        xs_nonneg := fun t => Fin.elim0 t
        ys_nonneg := fun t => Fin.elim0 t
        dry_zero := fun t => Fin.elim0 t
        rainy_exact := fun t => Fin.elim0 t
        day_cov_le_one := fun t => Fin.elim0 t
        step_update := fun t => Fin.elim0 t
        step_cost_le := fun t => Fin.elim0 t }
  | append_singleton σ b ih =>
    rw [fracPDRun_snoc]
    exact fracPDInv_snoc hK spec ih b

/-- Algorithm 2 (`alg:onlinefractional`): the primal-dual online algorithm for the fractional
Parking Permit Problem (`K ≥ 2`). -/
noncomputable def fracPrimalDualAlg {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) :
    FracOnlineAlg spec where
  sol σ t := (fracPDRun hK spec σ).xs[t.val]'(by
    rw [(fracPDRun_lengths hK spec σ).1]; exact t.isLt)
  feasible σ := by
    have hinv := fracPDRun_inv hK spec σ
    rw [isFracFeasible_iff]
    refine ⟨hinv.xs_nonneg, fun t => ?_⟩
    cases hσ : σ[t]
    · simp only [rainVal_false]
      exact dayCoverage_nonneg spec hinv.xs_nonneg t
    · simp only [rainVal_true]
      exact le_of_eq (hinv.rainy_exact t hσ).symm
  monotone σ₁ σ₂ t k := by
    have hpref := fracPDRun_prefix_xs hK spec σ₁ σ₂ t.val t.isLt
    exact le_of_eq (congr_fun hpref k).symm

/-- Equation (6) in Claim 3 of Lemma 3: exponential growth of cumulative `x_{k,s}` over any
contiguous sub-window `[s₀, s₀ + m]` of length `< D_k`. -/
private theorem fracPD_window_exp_lower {K : ℕ} (spec : PermitSpec K)
    {σ : List Bool} {st : FracPDState K} (hinv : FracPDInv spec σ st)
    (k : Fin K) (s₀ : ℕ) :
    ∀ (m : ℕ) (hlt : s₀ + m < σ.length), m < spec.duration k →
      fracBase K * Real.exp
          ((∑ j : Fin (m + 1), st.ys[s₀ + j.val]'(by rw [hinv.ys_len]; have := j.isLt; omega)) /
            spec.cost k) ≤
        fracBase K + ∑ j : Fin (m + 1),
          (st.xs[s₀ + j.val]'(by rw [hinv.xs_len]; have := j.isLt; omega)) k := by
  intro m
  induction m with
  | zero =>
    intro hlt _
    have hupd := hinv.step_update ⟨s₀, by omega⟩ k
    dsimp only at hupd
    have hprev_nn : 0 ≤ ∑ s : Fin σ.length,
        if s.val < s₀ ∧ s₀ < s.val + spec.duration k then
          (st.xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
        else 0 := by
      refine Finset.sum_nonneg fun s _ => ?_
      split_ifs
      · exact hinv.xs_nonneg s k
      · exact le_rfl
    have hexp_nn : 0 ≤ Real.exp ((st.ys[s₀]'(by rw [hinv.ys_len]; omega)) / spec.cost k) - 1 := by
      have hy0 := hinv.ys_nonneg ⟨s₀, by omega⟩
      have := Real.one_le_exp (div_nonneg hy0 (le_of_lt (spec.cost_pos k)))
      linarith
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.add_zero]
    nlinarith
  | succ m ih =>
    intro hlt hm
    have ih' := ih (by omega) (by omega)
    set t : Fin σ.length := ⟨s₀ + (m + 1), hlt⟩
    have hupd := hinv.step_update t k
    have hsum_le_prev :
        (∑ j : Fin (m + 1), (st.xs[s₀ + j.val]'(by rw [hinv.xs_len]; have := j.isLt; omega)) k) ≤
          ∑ s : Fin σ.length,
            if s.val < t.val ∧ t.val < s.val + spec.duration k then
              (st.xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
            else 0 := by
      let f : Fin (m + 1) → Fin σ.length := fun j => ⟨s₀ + j.val, by have := j.isLt; omega⟩
      have hinj : Function.Injective f := fun a b hab => Fin.ext (by
        have hval := congr_arg Fin.val hab; dsimp only [f] at hval; omega)
      calc
        (∑ j : Fin (m + 1), (st.xs[s₀ + j.val]'(by rw [hinv.xs_len]; have := j.isLt; omega)) k)
          = ∑ j : Fin (m + 1),
              if (f j).val < t.val ∧ t.val < (f j).val + spec.duration k then
                (st.xs[(f j).val]'(by rw [hinv.xs_len]; exact (f j).isLt)) k
              else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcond : (f j).val < t.val ∧ t.val < (f j).val + spec.duration k := by
              have := j.isLt; dsimp only [f, t]; omega
            simp only [hcond.1, hcond.2, and_self, ↓reduceIte, f]
        _ = ∑ s ∈ Finset.univ.image f,
              if s.val < t.val ∧ t.val < s.val + spec.duration k then
                (st.xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
              else 0 := (Finset.sum_image (f := fun s : Fin σ.length =>
                if s.val < t.val ∧ t.val < s.val + spec.duration k then
                  (st.xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
                else 0) (g := f) (fun a _ b _ hab => hinj hab)).symm
        _ ≤ ∑ s : Fin σ.length,
              if s.val < t.val ∧ t.val < s.val + spec.duration k then
                (st.xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
              else 0 := Finset.sum_le_univ_sum_of_nonneg fun s => by
                split_ifs
                · exact hinv.xs_nonneg s k
                · exact le_rfl
    have hy_nn := hinv.ys_nonneg t
    have hexp_ge_one : 1 ≤ Real.exp ((st.ys[t.val]'(by rw [hinv.ys_len]; exact t.isLt)) /
        spec.cost k) :=
      Real.one_le_exp (div_nonneg hy_nn (le_of_lt (spec.cost_pos k)))
    have hx_ge : (fracBase K +
        ∑ j : Fin (m + 1), (st.xs[s₀ + j.val]'(by rw [hinv.xs_len]; have := j.isLt; omega)) k) *
        (Real.exp ((st.ys[t.val]'(by rw [hinv.ys_len]; exact t.isLt)) / spec.cost k) - 1) ≤
        (st.xs[t.val]'(by rw [hinv.xs_len]; exact t.isLt)) k := by
      rw [hupd]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsplit_x :
        (∑ j : Fin (m + 2), (st.xs[s₀ + j.val]'(by rw [hinv.xs_len]; have := j.isLt; omega)) k) =
          (∑ j : Fin (m + 1), (st.xs[s₀ + j.val]'(by rw [hinv.xs_len]; have := j.isLt; omega)) k) +
            (st.xs[t.val]'(by rw [hinv.xs_len]; exact t.isLt)) k := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hsplit_y :
        (∑ j : Fin (m + 2), st.ys[s₀ + j.val]'(by rw [hinv.ys_len]; have := j.isLt; omega)) =
          (∑ j : Fin (m + 1), st.ys[s₀ + j.val]'(by rw [hinv.ys_len]; have := j.isLt; omega)) +
            st.ys[t.val]'(by rw [hinv.ys_len]; exact t.isLt) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit_x, hsplit_y, add_div, Real.exp_add, ← mul_assoc]
    have hexp_pos : 0 ≤ Real.exp ((st.ys[t.val]'(by rw [hinv.ys_len]; exact t.isLt)) /
        spec.cost k) := le_of_lt (Real.exp_pos _)
    have hstep1 := mul_le_mul_of_nonneg_right ih' hexp_pos
    linarith

/-- Exact non-asymptotic competitiveness of Algorithm 2 (Lemma 3, non-asymptotic form): for every
`K ≥ 2` and permit catalog `spec : PermitSpec K`, Algorithm 2 is `fracCompetitiveBound K`-
competitive for fractional PPP. -/
theorem fracPrimalDualAlg_isCompetitive {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K) :
    (fracPrimalDualAlg hK spec).IsCompetitive (fracCompetitiveBound K) := by
  rw [FracOnlineAlg.isCompetitive_iff]
  intro σ
  have hinv := fracPDRun_inv hK spec σ
  let y : Fin σ.length → ℝ := fun t => (fracPDRun hK spec σ).ys[t.val]'(by
    rw [hinv.ys_len]; exact t.isLt)
  set L : ℝ := Real.log (1 + (K : ℝ) * Real.log (K : ℝ))
  have hLpos : 0 < L := log_one_add_mul_log_pos hK
  have hy_dual_bound : ∀ (s₀ : Fin σ.length) (k : Fin K),
      dualWindowSum spec y k s₀ ≤ spec.cost k * L := by
    intro s₀ k
    set m : ℕ := min (σ.length - 1 - s₀.val) (spec.duration k - 1)
    have hsm_lt : s₀.val + m < σ.length := by have := s₀.isLt; omega
    have hm_lt : m < spec.duration k := by have := spec.duration_pos k; omega
    have hexp := fracPD_window_exp_lower spec hinv k s₀.val m hsm_lt hm_lt
    let f : Fin (m + 1) → Fin σ.length := fun j => ⟨s₀.val + j.val, by have := j.isLt; omega⟩
    have hinj : Function.Injective f := fun a b hab => Fin.ext (by
      have hval := congr_arg Fin.val hab; dsimp only [f] at hval; omega)
    have hwin_eq : dualWindowSum spec y k s₀ =
        ∑ j : Fin (m + 1), (fracPDRun hK spec σ).ys[s₀.val + j.val]'(by
          rw [hinv.ys_len]; have := j.isLt; omega) := by
      rw [dualWindowSum_eq]
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun t : Fin σ.length => covers spec k s₀.val t.val) := by
        ext t
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          rw [covers_iff]; dsimp only [f]; have := j.isLt; omega
        · intro hcov
          rw [covers_iff] at hcov
          refine ⟨⟨t.val - s₀.val, by have := t.isLt; omega⟩, ?_⟩
          apply Fin.ext
          dsimp only [f]
          omega
      rw [← Finset.sum_filter, ← himg,
        Finset.sum_image (f := y) (g := f) (fun a _ b _ hab => hinj hab)]
    have hx_le_one :
        (∑ j : Fin (m + 1), ((fracPDRun hK spec σ).xs[s₀.val + j.val]'(by
          rw [hinv.xs_len]; have := j.isLt; omega)) k) ≤ 1 := by
      let tEnd : Fin σ.length := ⟨s₀.val + m, hsm_lt⟩
      calc
        (∑ j : Fin (m + 1), ((fracPDRun hK spec σ).xs[s₀.val + j.val]'(by
            rw [hinv.xs_len]; have := j.isLt; omega)) k)
          = ∑ j : Fin (m + 1),
              if covers spec k (f j).val tEnd.val then
                ((fracPDRun hK spec σ).xs[(f j).val]'(by rw [hinv.xs_len]; exact (f j).isLt)) k
              else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcov : covers spec k (f j).val tEnd.val := by
              rw [covers_iff]; dsimp only [f, tEnd]; have := j.isLt; omega
            simp only [hcov, ↓reduceIte, f]
        _ = ∑ s ∈ Finset.univ.image f,
              if covers spec k s.val tEnd.val then
                ((fracPDRun hK spec σ).xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
              else 0 := (Finset.sum_image (f := fun s : Fin σ.length =>
                if covers spec k s.val tEnd.val then
                  ((fracPDRun hK spec σ).xs[s.val]'(by rw [hinv.xs_len]; exact s.isLt)) k
                else 0) (g := f) (fun a _ b _ hab => hinj hab)).symm
        _ ≤ permitCoverage spec (fun s => (fracPDRun hK spec σ).xs[s.val]'(by
              rw [hinv.xs_len]; exact s.isLt)) k tEnd := by
            rw [permitCoverage_eq]
            exact Finset.sum_le_univ_sum_of_nonneg fun s => by
              split_ifs
              · exact hinv.xs_nonneg s k
              · exact le_rfl
        _ ≤ dayCoverage spec (fun s => (fracPDRun hK spec σ).xs[s.val]'(by
              rw [hinv.xs_len]; exact s.isLt)) tEnd := by
            rw [dayCoverage_eq]
            exact Finset.single_le_sum
              (fun j _ => permitCoverage_nonneg spec hinv.xs_nonneg j tEnd) (Finset.mem_univ k)
        _ ≤ 1 := hinv.day_cov_le_one tEnd
    rw [← hwin_eq] at hexp
    have hbase := fracBase_pos hK
    have hexp_le : Real.exp (dualWindowSum spec y k s₀ / spec.cost k) ≤
        1 + (K : ℝ) * Real.log (K : ℝ) := by
      have hmul : fracBase K * Real.exp (dualWindowSum spec y k s₀ / spec.cost k) ≤
          fracBase K * (1 + (K : ℝ) * Real.log (K : ℝ)) := by
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have hlog := log_pos_of_two_le hK
        have hrhs : fracBase K * (1 + (K : ℝ) * Real.log (K : ℝ)) = fracBase K + 1 := by
          unfold fracBase
          field_simp [ne_of_gt hKpos, ne_of_gt hlog]
        linarith
      exact le_of_mul_le_mul_left hmul hbase
    have hlog_le : dualWindowSum spec y k s₀ / spec.cost k ≤ L := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h1
    simpa [mul_comm] using (div_le_iff₀ (spec.cost_pos k)).mp hlog_le
  have hy_scaled_feas : IsDualFeasible spec (fun t => y t / L) := by
    rw [isDualFeasible_iff]
    refine ⟨fun t => div_nonneg (hinv.ys_nonneg t) (le_of_lt hLpos), fun s k => ?_⟩
    rw [dualWindowSum_eq]
    have hdiv_sum :
        (∑ t : Fin σ.length, if covers spec k s.val t.val then y t / L else 0) =
          dualWindowSum spec y k s / L := by
      rw [dualWindowSum_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [hdiv_sum, div_le_iff₀ hLpos]
    exact hy_dual_bound s k
  have hdual_le_opt : dualObj σ y ≤ L * optFrac spec σ := by
    have h1 := dualObj_le_optFrac (by omega) spec hy_scaled_feas
    have hobj : dualObj σ (fun t => y t / L) = dualObj σ y / L := by
      rw [dualObj_eq, dualObj_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hobj, div_le_iff₀ hLpos] at h1
    linarith
  have hdual_sum_eq : dualObj σ y = ∑ t : Fin σ.length, y t := by
    rw [dualObj_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hσ : σ[t]
    · simp [(hinv.dry_zero t hσ).1, y]
    · simp
  have hprimal_le_dual : (fracPrimalDualAlg hK spec).cost σ ≤
      (1 + 1 / Real.log (K : ℝ)) * dualObj σ y := by
    rw [FracOnlineAlg.cost_eq, fracCost_eq, hdual_sum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => hinv.step_cost_le t
  have hfac_nn : 0 ≤ 1 + 1 / Real.log (K : ℝ) := by
    have := log_pos_of_two_le hK; positivity
  rw [fracCompetitiveBound_eq]
  calc
    (fracPrimalDualAlg hK spec).cost σ
      ≤ (1 + 1 / Real.log (K : ℝ)) * dualObj σ y := hprimal_le_dual
    _ ≤ (1 + 1 / Real.log (K : ℝ)) * (L * optFrac spec σ) :=
        mul_le_mul_of_nonneg_left hdual_le_opt hfac_nn
    _ = (1 + 1 / Real.log (K : ℝ)) * L * optFrac spec σ := by ring

/-- Exact coverage property of Algorithm 2 (used in rounding): dry days receive zero purchase and
rainy days have total coverage exactly `1`. -/
theorem fracPrimalDualAlg_dry_and_exact {K : ℕ} (hK : 2 ≤ K) (spec : PermitSpec K)
    (σ : List Bool) :
    (∀ t : Fin σ.length, σ[t] = false → ∀ k : Fin K, (fracPrimalDualAlg hK spec).sol σ t k = 0) ∧
    (∀ t : Fin σ.length, σ[t] = true → dayCoverage spec ((fracPrimalDualAlg hK spec).sol σ) t = 1)
    := by
  have hinv := fracPDRun_inv hK spec σ
  exact ⟨fun t ht => (hinv.dry_zero t ht).2, hinv.rainy_exact⟩

/-! ### Asymptotics of `fracCompetitiveBound` -/

/-- Asymptotic expansion: `fracCompetitiveBound K = ln K + ln ln K + 1 + o(1)` as `K → ∞`. -/
theorem tendsto_fracCompetitiveBound_sub :
    Tendsto (fun K : ℕ =>
      fracCompetitiveBound K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 1))
      atTop (𝓝 0) := by
  have hK_top : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogK_top : Tendsto (fun K : ℕ => Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hK_top
  have hKlogK_top : Tendsto (fun K : ℕ => (K : ℝ) * Real.log (K : ℝ)) atTop atTop :=
    hK_top.atTop_mul_atTop₀ hlogK_top
  have hinv_KlogK : Tendsto (fun K : ℕ => 1 / ((K : ℝ) * Real.log (K : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hKlogK_top
  have hlog_err : Tendsto (fun K : ℕ => Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => 1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_KlogK
    have h2 : Tendsto (fun K : ℕ => Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))))
        atTop (𝓝 (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa using h2
  have hloglog_div : Tendsto (fun K : ℕ => Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h0.comp hlogK_top
  have hinv_logK : Tendsto (fun K : ℕ => 1 / Real.log (K : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogK_top
  have hsum : Tendsto (fun K : ℕ =>
      Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) +
      Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) +
      Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) * (1 / Real.log (K : ℝ)))
      atTop (𝓝 0) := by
    have h := (hlog_err.add hloglog_div).add (hlog_err.mul hinv_logK)
    simpa using h
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlogpos : 0 < Real.log (K : ℝ) := log_pos_of_two_le hK
  have hKlogpos : 0 < (K : ℝ) * Real.log (K : ℝ) := mul_pos hKpos hlogpos
  have hlog_split : Real.log (1 + (K : ℝ) * Real.log (K : ℝ)) =
      Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) +
        Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) := by
    have hprod : 1 + (K : ℝ) * Real.log (K : ℝ) =
        ((K : ℝ) * Real.log (K : ℝ)) * (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) := by
      field_simp [ne_of_gt hKlogpos]
      ring
    rw [hprod, Real.log_mul (ne_of_gt hKlogpos) (by positivity),
      Real.log_mul (ne_of_gt hKpos) (ne_of_gt hlogpos)]
  rw [fracCompetitiveBound_eq, hlog_split]
  have hlogne : Real.log (K : ℝ) ≠ 0 := ne_of_gt hlogpos
  field_simp [hlogne]
  ring

/-- Non-asymptotic uniform upper bound: `fracCompetitiveBound K ≤ ln K + ln ln K + 5` for all
`K ≥ 2`. -/
theorem fracCompetitiveBound_le_log_add_five {K : ℕ} (hK : 2 ≤ K) :
    fracCompetitiveBound K ≤ Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 5 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogpos : 0 < Real.log (K : ℝ) := log_pos_of_two_le hK
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (K : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (K : ℝ) := Real.log_le_log (by norm_num) hK2
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_lt_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    linarith
  have hKlogpos : 0 < (K : ℝ) * Real.log (K : ℝ) := mul_pos hKpos hlogpos
  have hKlog_ge1 : 1 ≤ (K : ℝ) * Real.log (K : ℝ) := by nlinarith
  have hlog_split : Real.log (1 + (K : ℝ) * Real.log (K : ℝ)) =
      Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) +
        Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) := by
    have hprod : 1 + (K : ℝ) * Real.log (K : ℝ) =
        ((K : ℝ) * Real.log (K : ℝ)) * (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) := by
      field_simp [ne_of_gt hKlogpos]
      ring
    rw [hprod, Real.log_mul (ne_of_gt hKlogpos) (by positivity),
      Real.log_mul (ne_of_gt hKpos) (ne_of_gt hlogpos)]
  have herr_le : Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) ≤
      1 / ((K : ℝ) * Real.log (K : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((K : ℝ) * Real.log (K : ℝ)))
    linarith
  have herr_le1 : Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) ≤ 1 := by
    have : 1 / ((K : ℝ) * Real.log (K : ℝ)) ≤ 1 := by
      rw [div_le_one hKlogpos]; exact hKlog_ge1
    linarith
  have hloglog_le : Real.log (Real.log (K : ℝ)) ≤ Real.log (K : ℝ) := by
    have := Real.log_le_sub_one_of_pos hlogpos
    linarith
  have hdiv_le1 : Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) ≤ 1 := by
    rw [div_le_one hlogpos]; exact hloglog_le
  have hinv_le2 : 1 / Real.log (K : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hlogpos]; linarith
  have herr_nn : 0 ≤ Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) :=
    Real.log_nonneg (by linarith [div_pos one_pos hKlogpos])
  rw [fracCompetitiveBound_eq, hlog_split]
  have hlogne : Real.log (K : ℝ) ≠ 0 := ne_of_gt hlogpos
  have hexpand :
      (1 + 1 / Real.log (K : ℝ)) *
        (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) +
          Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ)))) =
        Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 1 +
          Real.log (Real.log (K : ℝ)) / Real.log (K : ℝ) +
          Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) * (1 + 1 / Real.log (K : ℝ)) := by
    field_simp [hlogne]
    ring
  rw [hexpand]
  have hprod_le : Real.log (1 + 1 / ((K : ℝ) * Real.log (K : ℝ))) *
      (1 + 1 / Real.log (K : ℝ)) ≤ 1 * 3 := by
    nlinarith
  linarith

/-- Lemma 3 (`lem:deterministicfractionalalgorithm`): Algorithm 2 is
`(ln K + ln ln K + 2 + o(1))`-competitive for the fractional Parking Permit Problem. -/
theorem fracPrimalDualAlg_asymptotic_competitive :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ K : ℕ, (hK : 2 ≤ K) → ∀ spec : PermitSpec K,
        (fracPrimalDualAlg hK spec).IsCompetitive
          (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2 + ε K) := by
  let ε : ℕ → ℝ := fun K =>
    max 0 (fracCompetitiveBound K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2))
  refine ⟨ε, ?_, ?_⟩
  · have hsub : Tendsto (fun K : ℕ =>
        fracCompetitiveBound K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2))
        atTop (𝓝 (-1)) := by
      have h := tendsto_fracCompetitiveBound_sub.sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [zero_sub] at h
      exact h.congr fun K => by ring
    have hmax := tendsto_const_nhds (x := (0 : ℝ)) |>.max hsub
    have hzero : max (0 : ℝ) (-1) = 0 := by norm_num
    simpa [ε, hzero] using hmax
  · intro K hK spec
    rw [FracOnlineAlg.isCompetitive_iff]
    intro σ
    have hcomp :=
      (FracOnlineAlg.isCompetitive_iff _ _).mp (fracPrimalDualAlg_isCompetitive hK spec) σ
    have hle : fracCompetitiveBound K ≤
        Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2 + ε K := by
      dsimp only [ε]
      linarith [le_max_right (0 : ℝ)
        (fracCompetitiveBound K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) + 2))]
    have hopt_nn := optFrac_nonneg (by omega) spec σ
    exact le_trans hcomp (mul_le_mul_of_nonneg_right hle hopt_nn)

end Papers.arxiv_2607_08262
