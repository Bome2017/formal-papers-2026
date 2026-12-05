module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.DemandORBase
public import Papers.arxiv_2610_18777.RandUpperBoundTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised `k`-Round Lower Bound: Hard Distribution and Transcript Analysis

Formalizes Sections 3.1–3.4 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `k-round-lb-updated.tex:68-443`):

- `layeredConfigDist` (Definition `def:hard-distribution`): the layered random bipartite graph
  distribution `μ_{k,δ}` (and its expected-size variant `μ^{exp}_{k,δ}`), parameterized by dense
  layer mass `α` with `k * α ≤ 1 / 2`.
- `obs_dense_size` (Observation `obs:dense-size`): tail bounds on `|D|` and `|T_k|`.
- `lem_large_matching` (Lemma `lem:large-matching`): `μ(G) ≥ n / 10` with probability
  `1 - exp(-Ω(n))`.
- `condPMF` and `condPMF_pi_rectangle` (Observation `obs:column-independence`, Definition
  `def:transcript-events`, Lemma `lem:transcript-independence`): conditioning a product PMF on a
  coordinate-wise transcript rectangle preserves independence across right vertices.
- `lem_posterior_mass` (Lemma `lem:posterior-mass`): `Pr[v ∈ T_i | E_τ] ≥ (1 / 4) Pr[v ∈ T_i]`.
- `lem_edge_probability` (`lem:edge-probability`): `Pr[(u, v) ∈ E | E_τ] ≥ (1 / 4) n^{-r/k} α`.
- `lem_query_prefix` (Lemma `lem:query-prefix`): prefix truncation bound with general exponent.
- `lem_new_pairs` (Lemma `lem:new-pairs`): bound on newly certified pairs in round `r + 1`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

/-! ### General Bernoulli tail bounds (reusable across Sections 3 and 4) -/

/-- Moment generating function of a Bernoulli sum over `S : Finset ι`. -/
theorem pmfExpect_exp_mul_bernoulli_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) (θ : ℝ) :
    pmfExpect (pi fun _ : ι ↦ bernoulliPMF p hp0 hp1)
      (fun ω ↦ Real.exp (θ * ((S.filter fun i ↦ ω i = true).card : ℝ))) =
      (1 - p + p * Real.exp θ) ^ S.card := by
  classical
  have hber : ∀ (_i : ι),
      pmfExpect (bernoulliPMF p hp0 hp1)
        (fun b : Bool ↦ Real.exp (θ * (if b = true then (1 : ℝ) else 0))) =
      1 - p + p * Real.exp θ := by
    intro _
    rw [pmfExpect_eq_sum, Fintype.sum_bool]
    simp only [bernoulliPMF_toReal p hp0 hp1, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      Real.exp_zero]
    ring
  have hprod : ∀ ω : ι → Bool,
      Real.exp (θ * ((S.filter fun i ↦ ω i = true).card : ℝ)) =
        ∏ i : ι, (if i ∈ S then Real.exp (θ * (if ω i = true then (1 : ℝ) else 0)) else 1) := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, ← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    have hfilt : (Finset.univ.filter fun i ↦ i ∈ S) = S := by ext i; simp
    rw [hfilt, Finset.sum_boole]
  rw [pmfExpect_congr_fun _ hprod,
    pmfExpect_pi_prod (fun _ : ι ↦ bernoulliPMF p hp0 hp1)
      (fun i b ↦ if i ∈ S then Real.exp (θ * (if b = true then (1 : ℝ) else 0)) else 1)]
  have hterm : ∀ i : ι,
      pmfExpect (bernoulliPMF p hp0 hp1)
        (fun b ↦ if i ∈ S then Real.exp (θ * (if b = true then (1 : ℝ) else 0)) else 1) =
      if i ∈ S then 1 - p + p * Real.exp θ else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact hber i
    · simp only [hi, ↓reduceIte, pmfExpect_const]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : (Finset.univ.filter fun i ↦ i ∈ S) = S := by ext i; simp
  rw [hfilt, Finset.prod_const]

/-- Additive-multiplicative upper tail for a sum of independent `Bernoulli(p)` variables using
`θ = log 2`: `Pr[X > t] ≤ exp(|S| p - t log 2)`. In particular, for `t = 2 |S| p + u`,
`Pr[X > 2 |S| p + u] ≤ exp(-(1/4) |S| p - (5/8) u)`. -/
theorem pmfProb_bernoulli_sum_gt_add {ι : Type*} [Fintype ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) {t : ℝ} :
    pmfProb (pi fun _ : ι ↦ bernoulliPMF p hp0 hp1)
      {ω | t < ((S.filter fun i ↦ ω i = true).card : ℝ)} ≤
      Real.exp ((S.card : ℝ) * p - Real.log 2 * t) := by
  classical
  set μ := pi fun _ : ι ↦ bernoulliPMF p hp0 hp1
  set θ : ℝ := Real.log 2
  have hθ_pos : 0 < θ := Real.log_pos (by norm_num)
  have hmarkov : Real.exp (θ * t) *
      pmfProb μ {ω | t < ((S.filter fun i ↦ ω i = true).card : ℝ)} ≤
      pmfExpect μ (fun ω ↦ Real.exp (θ * ((S.filter fun i ↦ ω i = true).card : ℝ))) := by
    rw [pmfProb_eq_expect, ← pmfExpect_smul]
    refine pmfExpect_mono μ fun ω ↦ ?_
    split_ifs with h
    · rw [mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt h) hθ_pos.le)
    · rw [mul_zero]; exact (Real.exp_pos _).le
  rw [pmfExpect_exp_mul_bernoulli_sum p hp0 hp1 S θ] at hmarkov
  have hbase : 1 - p + p * Real.exp θ ≤ Real.exp p := by
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.add_one_le_exp p]
  have hpow : (1 - p + p * Real.exp θ) ^ S.card ≤ Real.exp ((S.card : ℝ) * p) := by
    have hnn : 0 ≤ 1 - p + p * Real.exp θ := by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]; linarith
    calc
      (1 - p + p * Real.exp θ) ^ S.card ≤ (Real.exp p) ^ S.card := pow_le_pow_left₀ hnn hbase _
      _ = Real.exp ((S.card : ℝ) * p) := by rw [← Real.exp_nat_mul]
  have h1 := hmarkov.trans hpow
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- Lower bound `5 / 8 ≤ Real.log 2`. -/
theorem five_eighths_le_log_two : (5 / 8 : ℝ) ≤ Real.log 2 := by
  have hexp5 : Real.exp (5 / 8 : ℝ) ^ 8 ≤ 2 ^ 8 := by
    rw [← Real.exp_nat_mul]
    have h5 : (8 : ℕ) * (5 / 8 : ℝ) = (5 : ℕ) * (1 : ℝ) := by norm_num
    rw [h5, Real.exp_nat_mul]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h35 : (Real.exp 1) ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 5
    norm_num at h35 ⊢
    linarith
  have hexp_le : Real.exp (5 / 8 : ℝ) ≤ 2 := by
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ) ^ 8 < Real.exp (5 / 8 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by omega)
    linarith
  rw [← Real.log_exp (5 / 8 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) hexp_le

/-- Lower tail for a sum of independent `Bernoulli(p)` variables using `θ = -1`:
`Pr[X < t] ≤ exp(t - (5/8) |S| p)`. -/
theorem pmfProb_bernoulli_sum_lt {ι : Type*} [Fintype ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) (t : ℝ) :
    pmfProb (pi fun _ : ι ↦ bernoulliPMF p hp0 hp1)
      {ω | ((S.filter fun i ↦ ω i = true).card : ℝ) < t} ≤
      Real.exp (t - (5 / 8 : ℝ) * (S.card : ℝ) * p) := by
  classical
  set μ := pi fun _ : ι ↦ bernoulliPMF p hp0 hp1
  have hmarkov : Real.exp (-t) *
      pmfProb μ {ω | ((S.filter fun i ↦ ω i = true).card : ℝ) < t} ≤
      pmfExpect μ (fun ω ↦ Real.exp ((-1 : ℝ) * ((S.filter fun i ↦ ω i = true).card : ℝ))) := by
    rw [pmfProb_eq_expect, ← pmfExpect_smul]
    refine pmfExpect_mono μ fun ω ↦ ?_
    split_ifs with h
    · rw [mul_one]
      have hlt : ((S.filter fun i ↦ ω i = true).card : ℝ) < t := h
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [mul_zero]; exact (Real.exp_pos _).le
  rw [pmfExpect_exp_mul_bernoulli_sum p hp0 hp1 S (-1)] at hmarkov
  have heinv : Real.exp (-1 : ℝ) ≤ 3 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hbase : 1 - p + p * Real.exp (-1 : ℝ) ≤ Real.exp (-(5 / 8 : ℝ) * p) := by
    have h1 : 1 - p + p * Real.exp (-1 : ℝ) ≤ 1 - (5 / 8 : ℝ) * p := by nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (-(5 / 8 : ℝ) * p)])
  have hpow : (1 - p + p * Real.exp (-1 : ℝ)) ^ S.card ≤
      Real.exp (-(5 / 8 : ℝ) * (S.card : ℝ) * p) := by
    have hnn : 0 ≤ 1 - p + p * Real.exp (-1 : ℝ) := by
      have : 0 ≤ p * Real.exp (-1 : ℝ) := mul_nonneg hp0 (Real.exp_pos _).le
      linarith
    calc
      (1 - p + p * Real.exp (-1 : ℝ)) ^ S.card
          ≤ (Real.exp (-(5 / 8 : ℝ) * p)) ^ S.card := pow_le_pow_left₀ hnn hbase _
      _ = Real.exp (-(5 / 8 : ℝ) * (S.card : ℝ) * p) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 := hmarkov.trans hpow
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  convert hmul using 2
  ring

/-! ### Conditional PMFs and Rectangle Independence (`lem:transcript-independence`) -/

/-- Conditioning a finite `PMF` on a positive-probability event `E`. -/
noncomputable def condPMF {Ω : Type*} [Fintype Ω] (p : PMF Ω) (E : Set Ω)
    (hpos : 0 < pmfProb p E) : PMF Ω :=
  let _ : DecidablePred (· ∈ E) := Classical.decPred _
  PMF.ofFintype (fun ω ↦ if ω ∈ E then ENNReal.ofReal ((p ω).toReal / pmfProb p E) else 0) (by
    classical
    have hsum_real : ∑ ω : Ω, (if ω ∈ E then (p ω).toReal / pmfProb p E else 0) = 1 := by
      have hrewrite : ∀ ω : Ω,
          (if ω ∈ E then (p ω).toReal / pmfProb p E else 0) =
          (if ω ∈ E then (p ω).toReal else 0) / pmfProb p E := fun ω ↦ by
        split_ifs <;> simp
      simp_rw [hrewrite, ← Finset.sum_div, ← pmfProb_eq_sum]
      exact div_self hpos.ne'
    have hnn : ∀ ω : Ω, 0 ≤ if ω ∈ E then (p ω).toReal / pmfProb p E else 0 := fun ω ↦ by
      split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg hpos.le
      · exact le_rfl
    have hcongr : ∀ ω : Ω,
        (if ω ∈ E then ENNReal.ofReal ((p ω).toReal / pmfProb p E) else 0) =
        ENNReal.ofReal (if ω ∈ E then (p ω).toReal / pmfProb p E else 0) := fun ω ↦ by
      split_ifs <;> simp
    simp_rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnn ω), hsum_real,
      ENNReal.ofReal_one])

/-- `toReal` evaluation of `condPMF`. -/
theorem condPMF_toReal {Ω : Type*} [Fintype Ω] (p : PMF Ω) (E : Set Ω)
    (hpos : 0 < pmfProb p E) (ω : Ω) [Decidable (ω ∈ E)] :
    (condPMF p E hpos ω).toReal =
      if ω ∈ E then (p ω).toReal / pmfProb p E else 0 := by
  classical
  simp only [condPMF, PMF.ofFintype_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)
  · simp

/-- Bayes formula for `pmfProb (condPMF p E hpos) A`: `Pr[A | E] = Pr[A ∩ E] / Pr[E]`. -/
theorem pmfProb_condPMF {Ω : Type*} [Fintype Ω] (p : PMF Ω) (E A : Set Ω)
    (hpos : 0 < pmfProb p E) :
    pmfProb (condPMF p E hpos) A = pmfProb p (A ∩ E) / pmfProb p E := by
  classical
  rw [pmfProb_eq_sum, pmfProb_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [condPMF_toReal]
  by_cases hA : ω ∈ A <;> by_cases hE : ω ∈ E <;> simp [hA, hE]

/-- Probability of a coordinate-wise rectangle under a product PMF factors as the product of
coordinate probabilities. -/
theorem pmfProb_pi_rectangle {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (P : ∀ i, Set (α i)) :
    pmfProb (pi p) {ω | ∀ i, ω i ∈ P i} = ∏ i : ι, pmfProb (p i) (P i) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  rw [pmfProb_eq_expect]
  have hprod : ∀ ω : ∀ i, α i,
      (if ω ∈ {ω | ∀ i, ω i ∈ P i} then (1 : ℝ) else 0) =
      ∏ i : ι, (if ω i ∈ P i then (1 : ℝ) else 0) := by
    intro ω
    by_cases h : ∀ i, ω i ∈ P i
    · have hmem : ω ∈ {ω | ∀ i, ω i ∈ P i} := h
      simp only [hmem, ↓reduceIte]
      symm; exact Finset.prod_eq_one fun i _ ↦ by simp [h i]
    · have hmem : ω ∉ {ω | ∀ i, ω i ∈ P i} := h
      simp only [hmem, ↓reduceIte]
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [pmfExpect_congr_fun _ hprod,
    pmfExpect_pi_prod p (fun i x ↦ if x ∈ P i then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pmfProb_eq_expect]

/-- Conditioning a product PMF `pi p` on a positive-probability rectangle `{ω | ∀ i, ω i ∈ P i}`
produces the product of the conditioned coordinate PMFs! -/
theorem condPMF_pi_rectangle {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (P : ∀ i, Set (α i))
    (hpos : 0 < pmfProb (pi p) {ω | ∀ i, ω i ∈ P i}) :
    have hpos_i : ∀ i, 0 < pmfProb (p i) (P i) := fun i ↦ by
      rw [pmfProb_pi_rectangle] at hpos
      by_contra hle
      have h0 : pmfProb (p i) (P i) = 0 := le_antisymm (not_lt.mp hle) (pmfProb_nonneg _ _)
      have : (∏ j : ι, pmfProb (p j) (P j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      linarith
    condPMF (pi p) {ω | ∀ i, ω i ∈ P i} hpos =
      pi (fun i ↦ condPMF (p i) (P i) (hpos_i i)) := by
  classical
  intro hpos_i
  ext ω
  have hreal : (condPMF (pi p) {ω | ∀ i, ω i ∈ P i} hpos ω).toReal =
      (pi (fun i ↦ condPMF (p i) (P i) (hpos_i i)) ω).toReal := by
    rw [condPMF_toReal, pi_apply, pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
    rw [Finset.prod_congr rfl fun i _ ↦ condPMF_toReal (p i) (P i) (hpos_i i) (ω i)]
    by_cases h : ∀ i, ω i ∈ P i
    · have hmem : ω ∈ {ω | ∀ i, ω i ∈ P i} := h
      simp only [hmem, ↓reduceIte, pmfProb_pi_rectangle]
      have hcongr : (∏ i : ι, if ω i ∈ P i then (p i (ω i)).toReal / pmfProb (p i) (P i) else 0) =
          ∏ i : ι, (p i (ω i)).toReal / pmfProb (p i) (P i) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [h i]
      rw [hcongr, Finset.prod_div_distrib]
    · have hmem : ω ∉ {ω | ∀ i, ω i ∈ P i} := h
      simp only [hmem, ↓reduceIte]
      push Not at h
      rcases h with ⟨i₀, hi₀⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal

/-- Law of total expectation by partitioning over a finite-range map `f : Ω → τ`. -/
theorem pmfExpect_total_prob {Ω τ : Type*} [Fintype Ω] [DecidableEq τ]
    (p : PMF Ω) (f : Ω → τ) (g : Ω → ℝ) :
    pmfExpect p g =
      ∑ t ∈ Finset.univ.image f,
        if h : 0 < pmfProb p {ω | f ω = t} then
          pmfProb p {ω | f ω = t} * pmfExpect (condPMF p {ω | f ω = t} h) g
        else 0 := by
  classical
  have hterm : ∀ t : τ,
      (if h : 0 < pmfProb p {ω | f ω = t} then
        pmfProb p {ω | f ω = t} * pmfExpect (condPMF p {ω | f ω = t} h) g
       else 0) =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ f ω = t), (p ω).toReal * g ω := by
    intro t
    by_cases h : 0 < pmfProb p {ω | f ω = t}
    · simp only [h, ↓reduceDIte, pmfExpect_eq_sum, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [condPMF_toReal]
      by_cases hft : f ω = t
      · have hmem : ω ∈ {ω | f ω = t} := hft
        simp only [hmem, ↓reduceIte, hft]
        have hne : pmfProb p {ω | f ω = t} ≠ 0 := h.ne'
        field_simp
      · have hmem : ω ∉ {ω | f ω = t} := hft
        simp [hmem, hft]
    · simp only [h, ↓reduceDIte]
      have h0 : pmfProb p {ω | f ω = t} = 0 := le_antisymm (not_lt.mp h) (pmfProb_nonneg _ _)
      rw [pmfProb_eq_sum] at h0
      have hall0 : ∀ ω ∈ Finset.univ.filter (fun ω ↦ f ω = t), (p ω).toReal = 0 := by
        intro ω hω
        have hft : f ω = t := (Finset.mem_filter.mp hω).2
        have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]).mp h0 ω (Finset.mem_univ ω)
        have hmem : ω ∈ {ω | f ω = t} := hft
        simpa [hmem] using hsum0
      symm
      refine Finset.sum_eq_zero fun ω hω ↦ by rw [hall0 ω hω, zero_mul]
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t)]
  rw [pmfExpect_eq_sum]
  exact (Finset.sum_fiberwise_of_maps_to (fun ω _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ ω))
    (fun ω ↦ (p ω).toReal * g ω)).symm

/-- Law of total probability for `pmfProb`: if `Pr[A | f = t] ≤ B` for every positive-probability
fibre `t`, then `Pr[A] ≤ B`. -/
theorem pmfProb_le_of_cond_le {Ω τ : Type*} [Fintype Ω]
    (p : PMF Ω) (f : Ω → τ) (A : Set Ω) {B : ℝ}
    (hB : ∀ t : τ, ∀ h : 0 < pmfProb p {ω | f ω = t},
      pmfProb (condPMF p {ω | f ω = t} h) A ≤ B) :
    pmfProb p A ≤ B := by
  classical
  rw [pmfProb_eq_expect, pmfExpect_total_prob p f]
  have hle : (∑ t ∈ Finset.univ.image f,
      if h : 0 < pmfProb p {ω | f ω = t} then
        pmfProb p {ω | f ω = t} *
          pmfExpect (condPMF p {ω | f ω = t} h) (fun ω ↦ if ω ∈ A then (1 : ℝ) else 0)
      else 0) ≤
      ∑ t ∈ Finset.univ.image f, pmfProb p {ω | f ω = t} * B := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with h
    · rw [← pmfProb_eq_expect]
      exact mul_le_mul_of_nonneg_left (hB t h) h.le
    · have h0 : pmfProb p {ω | f ω = t} = 0 := le_antisymm (not_lt.mp h) (pmfProb_nonneg _ _)
      rw [h0, zero_mul]
  refine hle.trans ?_
  rw [← Finset.sum_mul]
  have hsum1 : ∑ t ∈ Finset.univ.image f, pmfProb p {ω | f ω = t} = 1 := by
    have h1 := pmfExpect_total_prob p f (fun _ ↦ (1 : ℝ))
    rw [pmfExpect_const] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [pmfExpect_const, mul_one]
    · exact le_antisymm (not_lt.mp h) (pmfProb_nonneg _ _)
  rw [hsum1, one_mul]

/-- Law of total expectation bound: if `E[g | f = t] ≤ B` for every positive-probability fibre `t`,
then `E[g] ≤ B`. -/
theorem pmfExpect_le_of_cond_le {Ω τ : Type*} [Fintype Ω]
    (p : PMF Ω) (f : Ω → τ) (g : Ω → ℝ) {B : ℝ}
    (hB : ∀ t : τ, ∀ h : 0 < pmfProb p {ω | f ω = t},
      pmfExpect (condPMF p {ω | f ω = t} h) g ≤ B) :
    pmfExpect p g ≤ B := by
  classical
  rw [pmfExpect_total_prob p f g]
  have hle : (∑ t ∈ Finset.univ.image f,
      if h : 0 < pmfProb p {ω | f ω = t} then
        pmfProb p {ω | f ω = t} * pmfExpect (condPMF p {ω | f ω = t} h) g
      else 0) ≤
      ∑ t ∈ Finset.univ.image f, pmfProb p {ω | f ω = t} * B := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hB t h) h.le
    · have h0 : pmfProb p {ω | f ω = t} = 0 := le_antisymm (not_lt.mp h) (pmfProb_nonneg _ _)
      rw [h0, zero_mul]
  refine hle.trans ?_
  rw [← Finset.sum_mul]
  have hsum1 : ∑ t ∈ Finset.univ.image f, pmfProb p {ω | f ω = t} = 1 := by
    have h1 := pmfExpect_total_prob p f (fun _ ↦ (1 : ℝ))
    rw [pmfExpect_const] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [pmfExpect_const, mul_one]
    · exact le_antisymm (not_lt.mp h) (pmfProb_nonneg _ _)
  rw [hsum1, one_mul]

/-! ### Section 3.1: The Hard Distribution (`def:hard-distribution`) -/

/-- Random data at a single right vertex `v ∈ R`: its layer assignment `j ∈ Fin (k + 1)` and its
column of incident edges `L → Bool`. -/
abbrev ColumnState (n k : ℕ) : Type := Fin (k + 1) × (Fin n → Bool)

/-- Full configuration of the layered graph distribution: independent column data for each right
vertex `v ∈ Fin n`. -/
abbrev LayeredConfig (n k : ℕ) : Type := Fin n → ColumnState n k

/-- Underlying `BipartiteGraph n` of a `LayeredConfig n k`. -/
def LayeredConfig.graph {n k : ℕ} (ω : LayeredConfig n k) : BipartiteGraph n :=
  fun e ↦ (ω e.2).2 e.1

/-- Layer index `j ∈ Fin (k + 1)` assigned to right vertex `v`. -/
def LayeredConfig.layer {n k : ℕ} (ω : LayeredConfig n k) (v : Fin n) : Fin (k + 1) :=
  (ω v).1

/-- Union of dense layers `D = ⋃_{j < k} T_j`. -/
def LayeredConfig.denseSet {n k : ℕ} (ω : LayeredConfig n k) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ (ω v).1.1 < k

/-- Sparse layer `T_k = {v ∈ R | layer v = k}`. -/
def LayeredConfig.sparseSet {n k : ℕ} (ω : LayeredConfig n k) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ (ω v).1.1 = k

/-- Layer assignment probability: `α` for each dense layer `j < k`, and `1 - k α` for `j = k`. -/
def layerProb (k : ℕ) (α : ℝ) (j : Fin (k + 1)) : ℝ :=
  if j.1 < k then α else 1 - (k : ℝ) * α

/-- Edge inclusion probability `p_j = n^{-j/k}` for layer `j ∈ Fin (k + 1)`. -/
noncomputable def layerEdgeProb (n k : ℕ) (j : Fin (k + 1)) : ℝ :=
  ((n : ℝ) ^ ((j.1 : ℝ) / (k : ℝ)))⁻¹

/-- `layerEdgeProb n k j` lies in `[0, 1]` for `1 ≤ n, 1 ≤ k`. -/
theorem layerEdgeProb_mem_Icc {n k : ℕ} (hn : 1 ≤ n) (j : Fin (k + 1)) :
    0 ≤ layerEdgeProb n k j ∧ layerEdgeProb n k j ≤ 1 := by
  unfold layerEdgeProb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((j.1 : ℝ) / (k : ℝ)) :=
    Real.one_le_rpow hn1 (by positivity)
  exact ⟨by positivity, inv_le_one_of_one_le₀ hge1⟩

/-- Edge probability at the sparse layer `j = k` equals `1 / n`. -/
theorem layerEdgeProb_last {n k : ℕ} (hk : 1 ≤ k) :
    layerEdgeProb n k (Fin.last k) = (n : ℝ)⁻¹ := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  simp [layerEdgeProb, div_self hk0]

/-- Layer distribution on `Fin (k + 1)` with dense-layer mass `α` (`k * α ≤ 1`). -/
noncomputable def layerPMF (k : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1) :
    PMF (Fin (k + 1)) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (layerProb k α j)) (by
    have hnn : ∀ j : Fin (k + 1), 0 ≤ layerProb k α j := fun j ↦ by
      unfold layerProb; split_ifs <;> linarith
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j)]
    have hsum : ∑ j : Fin (k + 1), layerProb k α j = 1 := by
      rw [Fin.sum_univ_castSucc]
      have hlt : ∀ j : Fin k, layerProb k α j.castSucc = α := fun j ↦ by
        simp [layerProb, j.isLt]
      have hlast : layerProb k α (Fin.last k) = 1 - (k : ℝ) * α := by
        simp [layerProb]
      rw [Finset.sum_congr rfl (fun j _ ↦ hlt j), hlast, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, ENNReal.ofReal_one])

/-- `toReal` evaluation of `layerPMF`. -/
theorem layerPMF_toReal (k : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (j : Fin (k + 1)) :
    (layerPMF k α hα0 hkα j).toReal = layerProb k α j := by
  simp only [layerPMF, PMF.ofFintype_apply]
  apply ENNReal.toReal_ofReal
  unfold layerProb; split_ifs <;> linarith

/-- Edge-column PMF conditional on layer `j`: independent `Bernoulli(n^{-j/k})` bits. -/
noncomputable def colEdgesPMF {n k : ℕ} (hn : 1 ≤ n) (j : Fin (k + 1)) : PMF (Fin n → Bool) :=
  pi fun _ : Fin n ↦
    bernoulliPMF (layerEdgeProb n k j) (layerEdgeProb_mem_Icc hn j).1
      (layerEdgeProb_mem_Icc hn j).2

/-- Single-column joint PMF of `(layer, incident edges)` for one right vertex `v ∈ R`. -/
noncomputable def columnDist {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1) :
    PMF (ColumnState n k) :=
  (layerPMF k α hα0 hkα).bind fun j ↦ (colEdgesPMF hn j).map fun col ↦ (j, col)

/-- Pointwise `toReal` formula for `columnDist`. -/
theorem columnDist_toReal {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1)
    (c : ColumnState n k) :
    (columnDist (n := n) (k := k) hn α hα0 hkα c).toReal =
      layerProb k α c.1 * (colEdgesPMF hn c.1 c.2).toReal := by
  have hraw : columnDist (n := n) (k := k) hn α hα0 hkα c =
      layerPMF k α hα0 hkα c.1 * colEdgesPMF hn c.1 c.2 := by
    simp only [columnDist, PMF.bind_apply, PMF.map_apply]
    rw [tsum_eq_single c.1]
    · congr 1
      rw [tsum_eq_single c.2]
      · simp
      · intro col hcol
        have hne : c ≠ (c.1, col) := fun h ↦ hcol (congrArg Prod.snd h).symm
        simp [hne]
    · intro j hj
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun col ↦ ?_)
      have hne : c ≠ (j, col) := fun h ↦ hj (congrArg Prod.fst h).symm
      simp [hne]
  rw [hraw, ENNReal.toReal_mul, layerPMF_toReal]

/-- **Definition `def:hard-distribution`** (`k-round-lb-updated.tex:71`):
Product distribution over right vertices `v ∈ Fin n` with dense layer probability `α` (`k α ≤ 1`).
Specializes to `μ_{k,δ}` when `α = n^{-β} √(log n)` and to `μ^{exp}_{k,δ}` when `α = n^{-β}`. -/
noncomputable def layeredConfigDist {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (hkα : (k : ℝ) * α ≤ 1) : PMF (LayeredConfig n k) :=
  pi fun _ : Fin n ↦ columnDist hn α hα0 hkα

/-- Marginal probability of a column event depending only on the layer `c.1` equals the layer
probability under `layerPMF`. -/
theorem pmfProb_columnDist_layer {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (hkα : (k : ℝ) * α ≤ 1) (P : Fin (k + 1) → Prop) :
    pmfProb (columnDist (n := n) (k := k) hn α hα0 hkα) {c | P c.1} =
      pmfProb (layerPMF k α hα0 hkα) {j | P j} := by
  classical
  rw [pmfProb_eq_sum, pmfProb_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : P j
  · have hmem : j ∈ {j | P j} := hj
    simp only [hmem, ↓reduceIte, layerPMF_toReal]
    have hcongr : ∀ col : Fin n → Bool,
        (if (j, col) ∈ {c : ColumnState n k | P c.1} then
          (columnDist hn α hα0 hkα (j, col)).toReal else 0) =
        layerProb k α j * (colEdgesPMF hn j col).toReal := fun col ↦ by
      have hmc : (j, col) ∈ {c : ColumnState n k | P c.1} := hj
      simp only [hmc, ↓reduceIte, columnDist_toReal]
    simp_rw [hcongr, ← Finset.mul_sum]
    have h1 : ∑ col : Fin n → Bool, (colEdgesPMF hn j col).toReal = 1 := by
      have := pmfExpect_const (colEdgesPMF hn j) (1 : ℝ)
      rw [pmfExpect_eq_sum] at this; simpa using this
    rw [h1, mul_one]
  · have hmem : j ∉ {j | P j} := hj
    simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have hmc : (j, col) ∉ {c : ColumnState n k | P c.1} := hj
    simp [hmc]

/-- Expected dense-layer size `E[|D|] = n * k * α`. -/
theorem expect_denseSet_card {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1) :
    pmfExpect (layeredConfigDist (n := n) (k := k) hn α hα0 hkα)
      (fun ω ↦ (ω.denseSet.card : ℝ)) = (n : ℝ) * (k : ℝ) * α := by
  classical
  have hsum : ∀ ω : LayeredConfig n k,
      (ω.denseSet.card : ℝ) = ∑ v : Fin n, if (ω v).1.1 < k then (1 : ℝ) else 0 := fun ω ↦ by
    unfold LayeredConfig.denseSet
    rw [Finset.sum_boole]
  rw [pmfExpect_congr_fun _ hsum, pmfExpect_eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ v : Fin n,
      (∑ ω : LayeredConfig n k,
        (layeredConfigDist hn α hα0 hkα ω).toReal * (if (ω v).1.1 < k then (1 : ℝ) else 0)) =
      (k : ℝ) * α := by
    intro v
    have hprob : (∑ ω : LayeredConfig n k,
        (layeredConfigDist hn α hα0 hkα ω).toReal * (if (ω v).1.1 < k then (1 : ℝ) else 0)) =
        pmfProb (layeredConfigDist hn α hα0 hkα) {ω | ∀ w : Fin n, w = v → (ω w).1.1 < k} := by
      rw [pmfProb_eq_expect, pmfExpect_eq_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp
    rw [hprob]
    dsimp only [layeredConfigDist]
    have hrect := pmfProb_pi_rectangle (fun _ : Fin n ↦ columnDist hn α hα0 hkα)
      (fun w ↦ {c : ColumnState n k | w = v → c.1.1 < k})
    have hrect' : pmfProb (pi fun _ : Fin n ↦ columnDist hn α hα0 hkα)
        {ω | ∀ w : Fin n, w = v → (ω w).1.1 < k} =
        ∏ w : Fin n, pmfProb (columnDist hn α hα0 hkα) {c : ColumnState n k | w = v → c.1.1 < k} :=
      by simpa only [Set.mem_ofPred_eq] using hrect
    rw [hrect']
    have hother : ∀ w : Fin n, w ≠ v →
        pmfProb (columnDist hn α hα0 hkα) {c : ColumnState n k | w = v → c.1.1 < k} = 1 := by
      intro w hw
      rw [pmfProb_eq_expect]
      simp [hw, pmfExpect_const]
    rw [Finset.prod_eq_single v (fun w _ hw ↦ hother w hw) (by simp)]
    have hset : {c : ColumnState n k | v = v → c.1.1 < k} = {c : ColumnState n k | c.1.1 < k} := by
      ext c; simp
    rw [hset, pmfProb_columnDist_layer hn α hα0 hkα (fun j ↦ j.1 < k), pmfProb_eq_sum]
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last k ∉ {j : Fin (k + 1) | j.1 < k}) := by simp
    simp only [hlast, ↓reduceIte, add_zero]
    have hlt : ∀ j : Fin k,
        (if j.castSucc ∈ {j : Fin (k + 1) | j.1 < k} then
          (layerPMF k α hα0 hkα j.castSucc).toReal else 0) = α := fun j ↦ by
      have hmem : j.castSucc ∈ {j : Fin (k + 1) | j.1 < k} := j.isLt
      simp [hmem, layerPMF_toReal, layerProb, j.isLt]
    rw [Finset.sum_congr rfl (fun j _ ↦ hlt j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun v _ ↦ hterm v), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Observation `obs:dense-size`** (`k-round-lb-updated.tex:100`):
Under `layeredConfigDist` with `k * α ≤ 1 / 2`:
(1) For any `c ≥ 1`, `Pr[|D| > 2 n k α + 2 c log n] ≤ n^{-c}` (for `n ≥ 2`).
(2) `Pr[|T_k| < n / 3] ≤ exp(-n / 24)`. -/
theorem obs_dense_size {n k : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1 / 2) :
    (∀ c : ℝ, 0 ≤ c →
      pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 (by linarith))
        {ω | 2 * (n : ℝ) * (k : ℝ) * α + 2 * c * Real.log (n : ℝ) < (ω.denseSet.card : ℝ)} ≤
      (n : ℝ) ^ (-c)) ∧
    pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 (by linarith))
      {ω | (ω.sparseSet.card : ℝ) < (n : ℝ) / 3} ≤ Real.exp (-(n : ℝ) / 24) := by
  classical
  set p := (k : ℝ) * α
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by linarith
  have hn1 : 1 ≤ n := by omega
  -- Pushforward of `layeredConfigDist` under `ω ↦ (fun v ↦ decide ((ω v).1.1 < k))` is
  -- `pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1)`!
  let proj : LayeredConfig n k → (Fin n → Bool) := fun ω v ↦ decide ((ω v).1.1 < k)
  have hpush_one :
      (columnDist (n := n) (k := k) hn1 α hα0 (by linarith)).map (fun c ↦ decide (c.1.1 < k)) =
      bernoulliPMF p hp0 hp1 := by
    have htrue : pmfProb (columnDist (n := n) (k := k) hn1 α hα0 (by linarith))
        {c | c.1.1 < k} = p := by
      rw [pmfProb_columnDist_layer hn1 α hα0 (by linarith) (fun j ↦ j.1 < k), pmfProb_eq_sum,
        Fin.sum_univ_castSucc]
      have hlast : (Fin.last k ∉ {j : Fin (k + 1) | j.1 < k}) := by simp
      simp only [hlast, ↓reduceIte, add_zero]
      have hlt : ∀ j : Fin k,
          (if j.castSucc ∈ {j : Fin (k + 1) | j.1 < k} then
            (layerPMF k α hα0 (by linarith) j.castSucc).toReal else 0) = α := fun j ↦ by
        have hm : j.castSucc ∈ {j : Fin (k + 1) | j.1 < k} := j.isLt
        simp [hm, layerPMF_toReal, layerProb, j.isLt]
      rw [Finset.sum_congr rfl (fun j _ ↦ hlt j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    ext b
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [bernoulliPMF_toReal]
    have hmap : (((columnDist (n := n) (k := k) hn1 α hα0 (by linarith)).map
        (fun c ↦ decide (c.1.1 < k))) b).toReal =
        pmfProb (columnDist (n := n) (k := k) hn1 α hα0 (by linarith))
          {c | decide (c.1.1 < k) = b} := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; simp]), pmfProb_eq_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hcb : decide (c.1.1 < k) = b
      · have hm : c ∈ {c : ColumnState n k | decide (c.1.1 < k) = b} := hcb
        simp [hcb, hm]
      · have hm : c ∉ {c : ColumnState n k | decide (c.1.1 < k) = b} := hcb
        have hne : b ≠ decide (c.1.1 < k) := Ne.symm hcb
        simp [hne, hm]
    rw [hmap]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcompl : {c : ColumnState n k | decide (c.1.1 < k) = false} =
          {c : ColumnState n k | c.1.1 < k}ᶜ := by ext c; simp
      rw [hcompl, pmfProb_compl, htrue]
    · simp only [↓reduceIte]
      have hset : {c : ColumnState n k | decide (c.1.1 < k) = true} =
          {c : ColumnState n k | c.1.1 < k} := by ext c; simp
      rw [hset, htrue]
  have hpush : (layeredConfigDist (n := n) (k := k) hn1 α hα0 (by linarith)).map proj =
      pi (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1) := by
    unfold layeredConfigDist
    dsimp only [proj]
    rw [← pi_map (fun _ : Fin n ↦ columnDist hn1 α hα0 (by linarith))
      (fun (_ : Fin n) (c : ColumnState n k) ↦ decide (c.1.1 < k))]
    congr 1; funext _; exact hpush_one
  have hprob_pull : ∀ E : Set (Fin n → Bool),
      pmfProb (layeredConfigDist hn1 α hα0 (by linarith)) {ω | proj ω ∈ E} =
      pmfProb (pi fun _ : Fin n ↦ bernoulliPMF p hp0 hp1) E := by
    intro E
    rw [← hpush, pmfProb_map]
    rfl
  constructor
  · intro c hc
    have hset : {ω : LayeredConfig n k |
        2 * (n : ℝ) * (k : ℝ) * α + 2 * c * Real.log (n : ℝ) < (ω.denseSet.card : ℝ)} =
        {ω | proj ω ∈ {b : Fin n → Bool |
          2 * (n : ℝ) * p + 2 * c * Real.log (n : ℝ) <
            ((Finset.univ.filter fun v ↦ b v = true).card : ℝ)}} := by
      ext ω
      have hc_eq : ω.denseSet = Finset.univ.filter fun v ↦ proj ω v = true := by
        ext v; simp [LayeredConfig.denseSet, proj]
      simp [hc_eq, p, mul_assoc]
    rw [hset, hprob_pull]
    have hb := pmfProb_bernoulli_sum_gt_add p hp0 hp1 (Finset.univ : Finset (Fin n))
      (t := 2 * (n : ℝ) * p + 2 * c * Real.log (n : ℝ))
    simp only [Finset.card_univ, Fintype.card_fin] at hb
    refine hb.trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    have hlog2 := five_eighths_le_log_two
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hnp_nn : 0 ≤ (n : ℝ) * p := by positivity
    have hclog_nn : 0 ≤ c * Real.log (n : ℝ) := mul_nonneg hc hlogn_nn
    nlinarith
  · let q : ℝ := 1 - p
    have hq0 : 0 ≤ q := by linarith
    have hq1 : q ≤ 1 := by linarith
    have hq_half : (1 / 2 : ℝ) ≤ q := by linarith
    have hnot : (pi fun _ : Fin n ↦ bernoulliPMF p hp0 hp1).map (fun b v ↦ !b v) =
        pi fun _ : Fin n ↦ bernoulliPMF q hq0 hq1 := by
      rw [← pi_map (fun _ : Fin n ↦ bernoulliPMF p hp0 hp1) (fun (_ : Fin n) (b : Bool) ↦ !b)]
      congr 1; funext _
      ext x
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add
        (by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])
        (by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
      cases x <;> simp [q]
    have hset_Tk : {ω : LayeredConfig n k | (ω.sparseSet.card : ℝ) < (n : ℝ) / 3} =
        {ω | (fun v ↦ !proj ω v) ∈ {b : Fin n → Bool |
          ((Finset.univ.filter fun v ↦ b v = true).card : ℝ) < (n : ℝ) / 3}} := by
      ext ω
      have hc_eq : ω.sparseSet = Finset.univ.filter fun v ↦ !proj ω v = true := by
        ext v
        have hvlt : (ω v).1.1 < k + 1 := (ω v).1.isLt
        simp only [LayeredConfig.sparseSet, proj, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : (ω v).1.1 < k <;> simp [hlt] <;> omega
      simp [hc_eq]
    have hprob_Tk :
        pmfProb (layeredConfigDist hn1 α hα0 (by linarith))
          {ω | (ω.sparseSet.card : ℝ) < (n : ℝ) / 3} =
        pmfProb (pi fun _ : Fin n ↦ bernoulliPMF q hq0 hq1)
          {b : Fin n → Bool |
            ((Finset.univ.filter fun v ↦ b v = true).card : ℝ) < (n : ℝ) / 3} := by
      rw [hset_Tk, ← hnot, ← hpush, PMF.map_comp, pmfProb_map]
      rfl
    rw [hprob_Tk]
    -- Markov with `θ = -Real.log 2`:
    set μq := pi fun _ : Fin n ↦ bernoulliPMF q hq0 hq1
    have hmarkov : Real.exp (-(Real.log 2) * ((n : ℝ) / 3)) *
        pmfProb μq {b : Fin n → Bool |
          ((Finset.univ.filter fun v ↦ b v = true).card : ℝ) < (n : ℝ) / 3} ≤
        pmfExpect μq (fun b ↦
          Real.exp (-(Real.log 2) * ((Finset.univ.filter fun v ↦ b v = true).card : ℝ))) := by
      rw [pmfProb_eq_expect, ← pmfExpect_smul]
      refine pmfExpect_mono μq fun b ↦ ?_
      split_ifs with h
      · rw [mul_one]
        have hlt : ((Finset.univ.filter fun v ↦ b v = true).card : ℝ) < (n : ℝ) / 3 := h
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [mul_zero]; exact (Real.exp_pos _).le
    rw [pmfExpect_exp_mul_bernoulli_sum q hq0 hq1 Finset.univ (-Real.log 2)] at hmarkov
    simp only [Finset.card_univ, Fintype.card_fin] at hmarkov
    have hbase : 1 - q + q * Real.exp (-Real.log 2) ≤ 3 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpow : (1 - q + q * Real.exp (-Real.log 2)) ^ n ≤ (3 / 4 : ℝ) ^ n := by
      have hnn : 0 ≤ 1 - q + q * Real.exp (-Real.log 2) := by
        have := Real.exp_pos (-Real.log 2); nlinarith
      exact pow_le_pow_left₀ hnn hbase n
    have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans hpow)
      (Real.exp_pos (Real.log 2 * ((n : ℝ) / 3))).le
    rw [← mul_assoc, ← Real.exp_add, show Real.log 2 * ((n : ℝ) / 3) +
      -(Real.log 2) * ((n : ℝ) / 3) = 0 by ring, Real.exp_zero, one_mul] at hmul
    refine hmul.trans ?_
    -- Show `exp(log 2 * (n / 3)) * (3 / 4)^n ≤ exp(-n / 24)`, i.e. `2^{1/3} * (3/4) ≤ exp(-1/24)`.
    -- Equivalently, `((3/4)^3 * 2)^8 = (27/32)^8 ≤ exp(-1)` since `(32/27)^8 > 3 > e`.
    have hrhs : Real.exp (Real.log 2 * ((n : ℝ) / 3)) * (3 / 4 : ℝ) ^ n =
        (Real.exp (Real.log 2 / 3) * (3 / 4 : ℝ)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hrhs]
    have hstep : Real.exp (Real.log 2 / 3) * (3 / 4 : ℝ) ≤ Real.exp (-(1 / 24 : ℝ)) := by
      have hpow24 : (Real.exp (Real.log 2 / 3) * (3 / 4 : ℝ)) ^ 24 ≤
          Real.exp (-(1 / 24 : ℝ)) ^ 24 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have h1 : (24 : ℕ) * (Real.log 2 / 3) = (8 : ℕ) * Real.log 2 := by push_cast; ring
        have h2 : (24 : ℕ) * (-(1 / 24 : ℝ)) = -1 := by push_cast; ring
        rw [h1, h2, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he3
        have hnum : (2 : ℝ) ^ 8 * (3 / 4 : ℝ) ^ 24 ≤ 1 / 3 := by norm_num
        linarith
      by_contra hlt
      push Not at hlt
      have : Real.exp (-(1 / 24 : ℝ)) ^ 24 < (Real.exp (Real.log 2 / 3) * (3 / 4 : ℝ)) ^ 24 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
      linarith
    calc
      (Real.exp (Real.log 2 / 3) * (3 / 4 : ℝ)) ^ n
          ≤ Real.exp (-(1 / 24 : ℝ)) ^ n :=
            pow_le_pow_left₀ (by positivity) hstep n
      _ = Real.exp (-(n : ℝ) / 24) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-! ### Lemma `lem:large-matching` -/

/-- Helper: given `m` i.i.d. `Bernoulli(1/n)` columns (`m = n / 3`, `n ≥ 100`), greedy matching
fails to reach size `n / 10` with probability at most `exp(-n / 100)`. -/
private lemma greedy_sparse_columns_prob_lt {n : ℕ} (hn : 100 ≤ n) :
    let p : PMF (Fin n → Bool) :=
      pi fun _ : Fin n ↦ bernoulliPMF ((n : ℝ)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))
    let m : ℕ := n / 3
    let upd : Fin m → Finset (Fin n) → (Fin n → Bool) → Finset (Fin n) := fun _ U col ↦
      match (List.finRange n).find? fun u ↦ u ∈ U ∧ col u = true with
      | some u => U.erase u
      | none => U
    pmfProb (pi fun _ : Fin m ↦ p)
      {cols | ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10} ≤
      Real.exp (-(n : ℝ) / 100) := by
  classical
  set p : PMF (Fin n → Bool) :=
    pi fun _ : Fin n ↦ bernoulliPMF ((n : ℝ)⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))
  set m : ℕ := n / 3
  let upd : Fin m → Finset (Fin n) → (Fin n → Bool) → Finset (Fin n) := fun _ U col ↦
    match (List.finRange n).find? fun u ↦ u ∈ U ∧ col u = true with
    | some u => U.erase u
    | none => U
  -- Step indicator: `1` if a match is found OR we already matched `≥ n / 10` left vertices.
  let val : Fin m → Finset (Fin n) → (Fin n → Bool) → ℝ := fun _ U col ↦
    if (∃ u ∈ U, col u = true) ∨ (n : ℝ) / 10 ≤ ((n - U.card : ℕ) : ℝ) then 1 else 0
  have h01 : ∀ i U col, val i U col = 0 ∨ val i U col = 1 := fun _ _ _ ↦ by
    dsimp only [val]; split_ifs <;> simp
  -- Step conditional probability is always `≥ 59 / 100`.
  have hstep_ge : ∀ (i : Fin m) (U : Finset (Fin n)), (59 / 100 : ℝ) ≤ pmfExpect p (val i U) := by
    intro i U
    by_cases hdone : (n : ℝ) / 10 ≤ ((n - U.card : ℕ) : ℝ)
    · have h1 : ∀ col, val i U col = 1 := fun col ↦ by simp [val, hdone]
      rw [pmfExpect_congr_fun _ h1, pmfExpect_const]; norm_num
    · push Not at hdone
      have hU_ge : (9 / 10 : ℝ) * (n : ℝ) ≤ (U.card : ℝ) := by
        have hle : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
        have hsub : ((n - U.card : ℕ) : ℝ) = (n : ℝ) - (U.card : ℝ) := Nat.cast_sub hle
        linarith
      -- `E[val i U] = 1 - Pr[∀ u ∈ U, col u = false] = 1 - (1 - 1/n)^{|U|}`.
      have hval_eq : ∀ col : Fin n → Bool,
          val i U col =
            1 - ∏ u : Fin n, if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1 := by
        intro col
        dsimp only [val]
        have hnot_done : ¬ ((n : ℝ) / 10 ≤ ((n - U.card : ℕ) : ℝ)) := not_le.mpr hdone
        simp only [hnot_done, or_false]
        by_cases hex : ∃ u ∈ U, col u = true
        · simp only [hex, ↓reduceIte]
          rcases hex with ⟨u₀, hu₀, hcu₀⟩
          have h0 : (∏ u : Fin n,
              if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀, hcu₀])
          rw [h0, sub_zero]
        · simp only [hex, ↓reduceIte]
          have h1 : (∏ u : Fin n,
              if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1) = 1 := by
            refine Finset.prod_eq_one fun u _ ↦ ?_
            split_ifs with hu hcf
            · rfl
            · exfalso
              cases hcu : col u
              · exact hcf hcu
              · exact hex ⟨u, hu, hcu⟩
            · rfl
          rw [h1, sub_self]
      rw [pmfExpect_congr_fun _ hval_eq]
      have hsub_exp : pmfExpect p (fun col ↦
          1 - ∏ u : Fin n, if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1) =
          1 - pmfExpect p (fun col ↦
            ∏ u : Fin n, if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1) := by
        have h := pmfExpect_add p (fun _ ↦ (1 : ℝ)) (fun col ↦
          -(∏ u : Fin n, if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1))
        have hneg := pmfExpect_smul p (-1 : ℝ) (fun col ↦
          ∏ u : Fin n, if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1)
        rw [pmfExpect_const] at h
        have h1 : (fun col : Fin n → Bool ↦ 1 - ∏ u : Fin n,
            if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1) =
            fun col : Fin n → Bool ↦ (1 : ℝ) + -(∏ u : Fin n,
              if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1) := by
          funext col; ring
        have h2 : (fun col : Fin n → Bool ↦ -(∏ u : Fin n,
            if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1)) =
            fun col : Fin n → Bool ↦ (-1 : ℝ) * ∏ u : Fin n,
              if u ∈ U then (if col u = false then (1 : ℝ) else 0) else 1 := by
          funext col; ring
        rw [h1, h, h2, hneg]; ring
      rw [hsub_exp]
      dsimp only [p]
      rw [pmfExpect_pi_prod
        (fun _ : Fin n ↦ bernoulliPMF ((n : ℝ)⁻¹) (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))))
        (fun u b ↦ if u ∈ U then (if b = false then (1 : ℝ) else 0) else 1)]
      have hfac : ∀ u : Fin n,
          pmfExpect (bernoulliPMF ((n : ℝ)⁻¹) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))))
            (fun b ↦ if u ∈ U then (if b = false then (1 : ℝ) else 0) else 1) =
          if u ∈ U then 1 - (n : ℝ)⁻¹ else 1 := by
        intro u
        split_ifs with hu
        · rw [pmfExpect_eq_sum, Fintype.sum_bool, bernoulliPMF_toReal, bernoulliPMF_toReal]
          simp
        · rw [pmfExpect_const]
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      have hfilt : (Finset.univ.filter fun u : Fin n ↦ u ∈ U) = U := by ext u; simp
      rw [hfilt, Finset.prod_const]
      -- Bound `(1 - 1/n)^{|U|} ≤ exp(-|U| / n) ≤ exp(-9/10) ≤ 41 / 100`.
      have hnn : 0 ≤ 1 - (n : ℝ)⁻¹ := by
        have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
        linarith
      have hpow_le : (1 - (n : ℝ)⁻¹) ^ U.card ≤ Real.exp (-(9 / 10 : ℝ)) := by
        calc
          (1 - (n : ℝ)⁻¹) ^ U.card ≤ (Real.exp (-(n : ℝ)⁻¹)) ^ U.card :=
            pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp (-(n : ℝ)⁻¹)]) _
          _ = Real.exp (-((U.card : ℝ) / (n : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(9 / 10 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have : (9 / 10 : ℝ) ≤ (U.card : ℝ) / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos]; linarith
            linarith
      have hexp9 : Real.exp (-(9 / 10 : ℝ)) ≤ 41 / 100 := by
        rw [Real.exp_neg]
        have hpow10 : (100 / 41 : ℝ) ^ 10 ≤ Real.exp (9 / 10 : ℝ) ^ 10 := by
          rw [← Real.exp_nat_mul]
          have h9 : (10 : ℕ) * (9 / 10 : ℝ) = (9 : ℕ) * (1 : ℝ) := by push_cast; ring
          rw [h9, Real.exp_nat_mul]
          have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h1 : (27 / 10 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) he27 9
          have h2 : (100 / 41 : ℝ) ^ 10 ≤ (27 / 10 : ℝ) ^ 9 := by norm_num
          linarith
        have hbase : (100 / 41 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
          by_contra hlt
          push Not at hlt
          have : Real.exp (9 / 10 : ℝ) ^ 10 < (100 / 41 : ℝ) ^ 10 :=
            pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
          linarith
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
  -- Lower bound `runStepComp ≥ (59 / 100) * m` and compare `runStepSum` with `n - |U_final|`.
  -- whenever `n - |U_final| < n / 10`.
  have hcomp_ge : ∀ cols : Fin m → (Fin n → Bool),
      (59 / 100 : ℝ) * (m : ℝ) ≤
        runStepComp (fun _ : Fin m ↦ p) upd val Finset.univ cols := by
    have hgen : ∀ (d : ℕ) (hd : d ≤ m) (U : Finset (Fin n)) (cols : Fin d → (Fin n → Bool)),
        (59 / 100 : ℝ) * (d : ℝ) ≤
          runStepComp (fun _ : Fin d ↦ p) (fun _ ↦ upd ⟨0, by omega⟩)
            (fun _ ↦ val ⟨0, by omega⟩) U cols := by
      intro d
      induction d with
      | zero => intro _ _ _; simp [runStepComp_zero]
      | succ d ih =>
        intro hd U cols
        rw [runStepComp_succ]
        have h1 := hstep_ge ⟨0, by omega⟩ U
        have h2 := ih (by omega) (upd ⟨0, by omega⟩ U (cols 0)) (fun i ↦ cols i.succ)
        push_cast; linarith
    intro cols
    exact hgen m le_rfl Finset.univ cols
  have hsum_eq : ∀ cols : Fin m → (Fin n → Bool),
      ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10 →
      runStepSum upd val Finset.univ cols =
        ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) := by
    have hgen : ∀ (d : ℕ) (U : Finset (Fin n)) (cols : Fin d → (Fin n → Bool)),
        ((n - (runStepState (fun _ : Fin d ↦ upd ⟨0, by omega⟩) U cols).card : ℕ) : ℝ) <
          (n : ℝ) / 10 →
        runStepSum (fun _ : Fin d ↦ upd ⟨0, by omega⟩) (fun _ : Fin d ↦ val ⟨0, by omega⟩) U cols +
          ((n - U.card : ℕ) : ℝ) =
        ((n - (runStepState (fun _ : Fin d ↦ upd ⟨0, by omega⟩) U cols).card : ℕ) : ℝ) := by
      intro d
      induction d with
      | zero => intro U cols _; simp [runStepSum_zero, runStepState_zero]
      | succ d ih =>
        intro U cols hlt
        rw [runStepState_succ] at hlt ⊢
        rw [runStepSum_succ]
        have hmono : ∀ (r : ℕ) (V : Finset (Fin n)) (cs : Fin r → (Fin n → Bool)),
            (runStepState (fun _ : Fin r ↦ upd ⟨0, by omega⟩) V cs).card ≤ V.card := by
          intro r
          induction r with
          | zero => intro V _; simp [runStepState_zero]
          | succ r ihr =>
            intro V cs
            rw [runStepState_succ]
            refine (ihr _ _).trans ?_
            dsimp only [upd]
            cases (List.finRange n).find? fun u ↦ u ∈ V ∧ cs 0 u = true with
            | none => exact le_rfl
            | some u => exact Finset.card_erase_le
        have hcard_le : (runStepState (fun _ : Fin d ↦ upd ⟨0, by omega⟩)
            (upd ⟨0, by omega⟩ U (cols 0)) (fun i ↦ cols i.succ)).card ≤ U.card := by
          refine (hmono d _ _).trans ?_
          dsimp only [upd]
          cases (List.finRange n).find? fun u ↦ u ∈ U ∧ cols 0 u = true with
          | none => exact le_rfl
          | some u => exact Finset.card_erase_le
        have hU_lt : ((n - U.card : ℕ) : ℝ) < (n : ℝ) / 10 := by
          have : n - U.card ≤ n - (runStepState (fun _ : Fin d ↦ upd ⟨0, by omega⟩)
              (upd ⟨0, by omega⟩ U (cols 0)) (fun i ↦ cols i.succ)).card :=
            Nat.sub_le_sub_left hcard_le n
          exact lt_of_le_of_lt (by exact_mod_cast this) hlt
        have hstep : val ⟨0, by omega⟩ U (cols 0) + ((n - U.card : ℕ) : ℝ) =
            ((n - (upd ⟨0, by omega⟩ U (cols 0)).card : ℕ) : ℝ) := by
          dsimp only [val, upd]
          have hnot_done : ¬ ((n : ℝ) / 10 ≤ ((n - U.card : ℕ) : ℝ)) := not_le.mpr hU_lt
          simp only [hnot_done, or_false]
          cases hfind : (List.finRange n).find? fun u ↦ u ∈ U ∧ cols 0 u = true with
          | none =>
            have hno : ¬ ∃ u ∈ U, cols 0 u = true := by
              rintro ⟨u, hu, hcu⟩
              have hf := List.find?_eq_none.mp hfind u (List.mem_finRange u)
              simp [hu, hcu] at hf
            simp [hno]
          | some u =>
            have hspec := List.find?_some hfind
            simp only [decide_eq_true_eq] at hspec
            have hex : ∃ u ∈ U, cols 0 u = true := ⟨u, hspec.1, hspec.2⟩
            simp only [hex, ↓reduceIte]
            have hpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨u, hspec.1⟩
            have hle : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
            have her : (U.erase u).card = U.card - 1 := Finset.card_erase_of_mem hspec.1
            rw [her]
            have hnat : n - (U.card - 1) = n - U.card + 1 := by omega
            rw [hnat]; push_cast; ring
        have hih := ih (upd ⟨0, by omega⟩ U (cols 0)) (fun i ↦ cols i.succ) hlt
        linarith
    intro cols hlt
    have h := hgen m Finset.univ cols hlt
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero, add_zero] at h
    exact h
  -- Apply `pmfExpect_exp_neg_runStepSum_le_one` + Markov!
  have hmgf := pmfExpect_exp_neg_runStepSum_le_one (fun _ : Fin m ↦ p) upd val h01 Finset.univ
  have he_lb : (63 / 100 : ℝ) ≤ 1 - (Real.exp 1)⁻¹ := by
    have he271 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ ≤ 100 / 271 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  have hm_ge : (n : ℝ) / 3 - 1 ≤ (m : ℝ) := by
    have h1 : n < 3 * (n / 3 + 1) := by omega
    have h2 : (n : ℝ) < 3 * ((m : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hgap : (n : ℝ) / 100 ≤ (1 - (Real.exp 1)⁻¹) * ((59 / 100 : ℝ) * (m : ℝ)) - (n : ℝ) / 10 := by
    have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (63 / 100 : ℝ) * ((59 / 100 : ℝ) * (m : ℝ)) ≤
        (1 - (Real.exp 1)⁻¹) * ((59 / 100 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right he_lb (by positivity)
    nlinarith
  have hmarkov : Real.exp ((n : ℝ) / 100) *
      pmfProb (pi fun _ : Fin m ↦ p)
        {cols | ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10} ≤
      pmfExpect (pi fun _ : Fin m ↦ p) (fun cols ↦
        Real.exp (-runStepSum upd val Finset.univ cols +
          (1 - (Real.exp 1)⁻¹) * runStepComp (fun _ : Fin m ↦ p) upd val Finset.univ cols)) := by
    rw [pmfProb_eq_expect, ← pmfExpect_smul]
    refine pmfExpect_mono _ fun cols ↦ ?_
    split_ifs with h
    · rw [mul_one]
      have hlt : ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10 := h
      rw [hsum_eq cols hlt]
      apply Real.exp_le_exp.mpr
      have hc := hcomp_ge cols
      have h1 : (1 - (Real.exp 1)⁻¹) * ((59 / 100 : ℝ) * (m : ℝ)) ≤
          (1 - (Real.exp 1)⁻¹) * runStepComp (fun _ : Fin m ↦ p) upd val Finset.univ cols :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      linarith
    · rw [mul_zero]; exact (Real.exp_pos _).le
  have hmgf1 : pmfExpect (pi fun _ : Fin m ↦ p) (fun cols ↦
      Real.exp (-runStepSum upd val Finset.univ cols +
        (1 - (Real.exp 1)⁻¹) * runStepComp (fun _ : Fin m ↦ p) upd val Finset.univ cols)) ≤ 1 := by
    simpa [Real.exp_neg, neg_one_mul] using hmgf 1
  have h1 := hmarkov.trans hmgf1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(n : ℝ) / 100)).le
  rw [← mul_assoc, ← Real.exp_add, show -(n : ℝ) / 100 + (n : ℝ) / 100 = 0 by ring,
    Real.exp_zero, one_mul, mul_one] at h2
  exact h2

/-- **Lemma `lem:large-matching`** (`k-round-lb-updated.tex:122`):
For `n ≥ 100`, `1 ≤ k`, and `k * α ≤ 1 / 2`, a graph sampled from `layeredConfigDist` satisfies
`μ(G) ≥ n / 10` with probability at least `1 - 2 * exp(-n / 100)`. -/
theorem lem_large_matching {n k : ℕ} (hn : 100 ≤ n) (hk : 1 ≤ k) (α : ℝ) (hα0 : 0 ≤ α)
    (hkα : (k : ℝ) * α ≤ 1 / 2) :
    pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 (by linarith))
      {ω | (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10} ≤
      2 * Real.exp (-(n : ℝ) / 100) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set μ := layeredConfigDist (n := n) (k := k) hn1 α hα0 (by linarith)
  -- Split into `|T_k| < n / 3` and `|T_k| ≥ n / 3`.
  have hunion : pmfProb μ {ω | (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10} ≤
      pmfProb μ {ω | (ω.sparseSet.card : ℝ) < (n : ℝ) / 3} +
      pmfProb μ {ω | (n : ℝ) / 3 ≤ (ω.sparseSet.card : ℝ) ∧
        (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10} := by
    refine (pmfProb_mono μ ?_).trans (pmfProb_union_le μ _ _)
    intro ω hω
    by_cases hTk : (ω.sparseSet.card : ℝ) < (n : ℝ) / 3
    · exact Or.inl hTk
    · exact Or.inr ⟨not_lt.mp hTk, hω⟩
  have h1 : pmfProb μ {ω | (ω.sparseSet.card : ℝ) < (n : ℝ) / 3} ≤ Real.exp (-(n : ℝ) / 100) :=
    (obs_dense_size (by omega) α hα0 hkα).2.trans
      (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  -- Bound the second term by conditioning on the full layer assignment `L : Fin n → Fin (k + 1)`.
  have h2 : pmfProb μ {ω | (n : ℝ) / 3 ≤ (ω.sparseSet.card : ℝ) ∧
      (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10} ≤ Real.exp (-(n : ℝ) / 100) := by
    refine pmfProb_le_of_cond_le μ (fun ω v ↦ (ω v).1) _ fun L hpos ↦ ?_
    set Tk : Finset (Fin n) := Finset.univ.filter fun v ↦ (L v).1 = k
    by_cases hTk : (Tk.card : ℝ) < (n : ℝ) / 3
    · -- On this fibre `ω.sparseSet = Tk`, so the event is empty!
      rw [pmfProb_condPMF]
      have hemp : ({ω : LayeredConfig n k | (n : ℝ) / 3 ≤ (ω.sparseSet.card : ℝ) ∧
            (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10} ∩
            {ω : LayeredConfig n k | (fun v ↦ (ω v).1) = L}) = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hcond hL
        have hsp : ω.sparseSet = Tk := by
          ext v; simp [LayeredConfig.sparseSet, Tk, ← hL]
        rw [hsp] at hcond
        linarith
      rw [hemp]
      have h0 : pmfProb μ ∅ = 0 := pmfProb_empty μ
      rw [h0, zero_div]; exact (Real.exp_pos _).le
    · push Not at hTk
      set m : ℕ := n / 3
      have hm_le : m ≤ Tk.card := by
        have h1 : (m : ℝ) ≤ (n : ℝ) / 3 := by
          have : 3 * m ≤ n := Nat.mul_div_le n 3
          have : (3 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        exact_mod_cast (h1.trans hTk)
      -- Pick an injection `vs : Fin m → Fin n` whose image lies in `Tk`.
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hm_le
      let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
      let vs : Fin m → Fin n := fun i ↦ (eS i).1
      have hvs_inj : Function.Injective vs := fun i j hij ↦
        eS.injective (Subtype.ext hij)
      have hvs_Tk : ∀ i : Fin m, L (vs i) = Fin.last k := fun i ↦ by
        have hv : vs i ∈ Tk := hSsub (eS i).2
        ext; exact (Finset.mem_filter.mp hv).2
      -- Under `condPMF μ {ω | (fun v ↦ (ω v).1) = L} hpos`, the columns `ω ↦ fun i ↦ (ω (vs i)).2`
      -- are i.i.d. `colEdgesPMF hn1 (Fin.last k)` = `Bernoulli(1/n)`!
      have hrect_eq : {ω : LayeredConfig n k | (fun v ↦ (ω v).1) = L} =
          {ω | ∀ v : Fin n, ω v ∈ {c : ColumnState n k | c.1 = L v}} := by
        ext ω; simp [funext_iff]
      have hcond_eq : condPMF μ {ω | (fun v ↦ (ω v).1) = L} hpos =
          pi (fun v : Fin n ↦ (colEdgesPMF hn1 (L v)).map fun col ↦ (L v, col)) := by
        have hpos' : 0 < pmfProb μ {ω | ∀ v : Fin n, ω v ∈ {c : ColumnState n k | c.1 = L v}} := by
          rwa [← hrect_eq]
        have h1 : condPMF μ {ω | (fun v ↦ (ω v).1) = L} hpos =
            condPMF μ {ω | ∀ v : Fin n, ω v ∈ {c : ColumnState n k | c.1 = L v}} hpos' := by
          ext ω; simp [condPMF, hrect_eq]
        rw [h1]
        dsimp only [μ, layeredConfigDist] at hpos' ⊢
        rw [condPMF_pi_rectangle]
        congr 1; funext v
        -- Show `condPMF (columnDist ...) {c | c.1 = L v} _ = (colEdgesPMF hn1 (L v)).map (L v, ·)`.
        have hpos_v : 0 < pmfProb (columnDist (n := n) (k := k) hn1 α hα0 (by linarith))
            {c : ColumnState n k | c.1 = L v} := by
          rw [pmfProb_pi_rectangle] at hpos'
          by_contra hle
          have h0 : pmfProb (columnDist (n := n) (k := k) hn1 α hα0 (by linarith))
              {c : ColumnState n k | c.1 = L v} = 0 :=
            le_antisymm (not_lt.mp hle) (pmfProb_nonneg _ _)
          have : (∏ w : Fin n, pmfProb (columnDist hn1 α hα0 (by linarith))
              {c : ColumnState n k | c.1 = L w}) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ v) h0
          linarith
        have hprob_v : pmfProb (columnDist (n := n) (k := k) hn1 α hα0 (by linarith))
            {c : ColumnState n k | c.1 = L v} = layerProb k α (L v) := by
          rw [pmfProb_columnDist_layer hn1 α hα0 (by linarith) (fun j ↦ j = L v), pmfProb_eq_sum]
          rw [Finset.sum_eq_single (L v)]
          · simp [layerPMF_toReal]
          · intro j _ hj; simp [hj]
          · simp
        ext c
        apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
        rw [condPMF_toReal, hprob_v, PMF.map_apply, tsum_fintype]
        by_cases hc : c.1 = L v
        · have hmem : c ∈ {c : ColumnState n k | c.1 = L v} := hc
          simp only [hmem, ↓reduceIte, columnDist_toReal, hc]
          have hlp_pos : 0 < layerProb k α (L v) := by rwa [← hprob_v]
          rw [mul_div_cancel_left₀ _ hlp_pos.ne']
          rw [Finset.sum_eq_single c.2]
          · have : c = (L v, c.2) := Prod.ext hc rfl
            simp only [← this, ↓reduceIte]
          · intro col _ hne
            have : c ≠ (L v, col) := fun h ↦ hne (congrArg Prod.snd h).symm
            simp [this]
          · simp
        · have hmem : c ∉ {c : ColumnState n k | c.1 = L v} := hc
          simp only [hmem, ↓reduceIte]
          symm
          rw [ENNReal.toReal_eq_zero_iff]
          left
          refine Finset.sum_eq_zero fun col _ ↦ ?_
          have hne : c ≠ (L v, col) := fun h ↦ hc (congrArg Prod.fst h)
          simp [hne]
      -- Greedy matching along `vs 0, ..., vs (m - 1)` yields a matching in `ω.graph` of size
      -- `n - (runStepState upd Finset.univ (fun i ↦ (ω (vs i)).2)).card`!
      let upd : Fin m → Finset (Fin n) → (Fin n → Bool) → Finset (Fin n) := fun _ U col ↦
        match (List.finRange n).find? fun u ↦ u ∈ U ∧ col u = true with
        | some u => U.erase u
        | none => U
      have hgreedy_le_mu : ∀ ω : LayeredConfig n k,
          n - (runStepState upd Finset.univ (fun i : Fin m ↦ (ω (vs i)).2)).card ≤
            maxMatchingSize ω.graph := by
        intro ω
        -- Directly invoke `hstep_rel` without redundant wrapper!
        have hstep_rel' : ∀ (d : ℕ) (hd : d ≤ m) (U : Finset (Fin n))
            (M : Finset (Fin n × Fin n)),
            IsMatching ω.graph M →
            (∀ e ∈ M, ∀ j : Fin m, m - d ≤ j.1 → e.2 ≠ vs j) →
            U = Finset.univ \ M.image Prod.fst →
            ∃ M' : Finset (Fin n × Fin n), IsMatching ω.graph M' ∧
              M'.card = n - (runStepState
                (fun i : Fin d ↦ upd ⟨m - d + i.1, by have := i.isLt; omega⟩) U
                (fun i : Fin d ↦ (ω (vs ⟨m - d + i.1, by have := i.isLt; omega⟩)).2)).card := by
          intro d
          induction d with
          | zero =>
            intro _ U M hM _ hU
            refine ⟨M, hM, ?_⟩
            rw [runStepState_zero, hU, Finset.card_sdiff,
              Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
            have hfst : (M.image Prod.fst).card = M.card :=
              Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
                Prod.ext heq (hM.2.1 e₁.1 e₁.2 e₂.2 h₁ (heq ▸ h₂))
            have hle : M.card ≤ n :=
              (card_le_maxMatchingSize_of_isMatching hM).trans (maxMatchingSize_le_n _)
            rw [hfst]; omega
          | succ d ih =>
            intro hd U M hM hdisj hU
            rw [runStepState_succ]
            set idx : Fin m := ⟨m - (d + 1), by omega⟩
            have hcast : ∀ (f₁ f₂ : Fin d → Fin m), (∀ i, f₁ i = f₂ i) → ∀ V,
                runStepState (fun i ↦ upd (f₁ i)) V (fun i ↦ (ω (vs (f₁ i))).2) =
                runStepState (fun i ↦ upd (f₂ i)) V (fun i ↦ (ω (vs (f₂ i))).2) := by
              intro f₁ f₂ hf V; have : f₁ = f₂ := funext hf; subst this; rfl
            have hidx_eq : ∀ i : Fin d,
                (⟨m - (d + 1) + i.succ.1, by have := i.isLt; omega⟩ : Fin m) =
                ⟨m - d + i.1, by have := i.isLt; omega⟩ := fun i ↦ Fin.ext (by simp; omega)
            rw [hcast _ _ hidx_eq]
            have hidx0 : (⟨m - (d + 1) + (0 : Fin (d + 1)).1, by omega⟩ : Fin m) = idx :=
              Fin.ext (by simp [idx])
            have hupd_step : upd ⟨m - (d + 1) + (0 : Fin (d + 1)).1, by omega⟩ U
                (ω (vs ⟨m - (d + 1) + (0 : Fin (d + 1)).1, by omega⟩)).2 =
                match (List.finRange n).find? fun u ↦ u ∈ U ∧ (ω (vs idx)).2 u = true with
                | some u => U.erase u
                | none => U := by
              rw [hidx0]
            rw [hupd_step]
            cases hfind : (List.finRange n).find? fun u ↦ u ∈ U ∧ (ω (vs idx)).2 u = true with
            | none => exact ih (by omega) U M hM (fun e he j hj ↦ hdisj e he j (by omega)) hU
            | some u =>
              have hspec := List.find?_some hfind
              simp only [decide_eq_true_eq] at hspec
              have hM' : IsMatching ω.graph (insert (u, vs idx) M) := by
                refine ⟨?_, ?_, ?_⟩
                · intro e he; rcases Finset.mem_insert.mp he with rfl | heM
                  · exact hspec.2
                  · exact hM.1 e heM
                · intro a b₁ b₂ h₁ h₂
                  rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
                  rcases Finset.mem_insert.mp h₂ with h2 | h2
                  · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
                  · exfalso; have ha : a = u := (Prod.mk.inj h1).1; subst ha
                    have huM : a ∈ M.image Prod.fst := Finset.mem_image.mpr ⟨(a, b₂), h2, rfl⟩
                    rw [hU, Finset.mem_sdiff] at hspec; exact hspec.1.2 huM
                  · exfalso; have ha : a = u := (Prod.mk.inj h2).1; subst ha
                    have huM : a ∈ M.image Prod.fst := Finset.mem_image.mpr ⟨(a, b₁), h1, rfl⟩
                    rw [hU, Finset.mem_sdiff] at hspec; exact hspec.1.2 huM
                  · exact hM.2.1 a b₁ b₂ h1 h2
                · intro a₁ a₂ b h₁ h₂
                  rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
                  rcases Finset.mem_insert.mp h₂ with h2 | h2
                  · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
                  · exfalso; have hb : b = vs idx := (Prod.mk.inj h1).2; subst hb
                    exact hdisj (a₂, vs idx) h2 idx le_rfl rfl
                  · exfalso; have hb : b = vs idx := (Prod.mk.inj h2).2; subst hb
                    exact hdisj (a₁, vs idx) h1 idx le_rfl rfl
                  · exact hM.2.2 a₁ a₂ b h1 h2
              have hdisj' : ∀ e ∈ insert (u, vs idx) M, ∀ j : Fin m, m - d ≤ j.1 → e.2 ≠ vs j := by
                intro e he j hj
                rcases Finset.mem_insert.mp he with rfl | heM
                · intro heq; have hval : idx.1 = j.1 := congrArg Fin.val (hvs_inj heq)
                  dsimp only [idx] at hval; omega
                · exact hdisj e heM j (by omega)
              have hU' : U.erase u = Finset.univ \ (insert (u, vs idx) M).image Prod.fst := by
                ext x; simp only [Finset.mem_erase, hU, Finset.mem_sdiff, Finset.mem_univ, true_and,
                  Finset.image_insert, Finset.mem_insert, not_or]
              exact ih (by omega) (U.erase u) (insert (u, vs idx) M) hM' hdisj' hU'
        obtain ⟨M', hM', hcard⟩ := hstep_rel' m le_rfl Finset.univ ∅
          (by simp [IsMatching]) (by simp) (by simp)
        have hcast0 : ∀ (f₁ f₂ : Fin m → Fin m), (∀ i, f₁ i = f₂ i) →
            runStepState (fun i ↦ upd (f₁ i)) Finset.univ (fun i ↦ (ω (vs (f₁ i))).2) =
            runStepState (fun i ↦ upd (f₂ i)) Finset.univ (fun i ↦ (ω (vs (f₂ i))).2) := by
          intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
        have hidx0 : ∀ i : Fin m, (⟨m - m + i.1, by have := i.isLt; omega⟩ : Fin m) = i :=
          fun i ↦ Fin.ext (by simp)
        rw [hcast0 _ id hidx0] at hcard
        dsimp only [id_eq] at hcard
        rw [← hcard]
        exact card_le_maxMatchingSize_of_isMatching hM'
      -- Pushforward `condPMF` along `ω ↦ fun i ↦ (ω (vs i)).2`!
      rw [hcond_eq]
      let projVs : LayeredConfig n k → (Fin m → (Fin n → Bool)) := fun ω i ↦ (ω (vs i)).2
      have hsub_ev : {ω : LayeredConfig n k | (n : ℝ) / 3 ≤ (ω.sparseSet.card : ℝ) ∧
            (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10} ⊆
          {ω | projVs ω ∈ {cols |
            ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10}} := by
        intro ω hω
        have hle : ((n - (runStepState upd Finset.univ (projVs ω)).card : ℕ) : ℝ) ≤
            (maxMatchingSize ω.graph : ℝ) := by exact_mod_cast hgreedy_le_mu ω
        exact lt_of_le_of_lt hle hω.2
      refine (pmfProb_mono _ hsub_ev).trans ?_
      -- Pushforward of `pi fun v ↦ (colEdgesPMF hn1 (L v)).map (L v, ·)` along `projVs`.
      set pSparse : PMF (Fin n → Bool) :=
        pi fun _ : Fin n ↦ bernoulliPMF ((n : ℝ)⁻¹) (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hn1))
      have hpush_vs :
          (pi fun v : Fin n ↦ (colEdgesPMF hn1 (L v)).map fun col ↦ (L v, col)).map projVs =
          pi (fun _ : Fin m ↦ pSparse) := by
        have h1 : (pi fun v : Fin n ↦ (colEdgesPMF hn1 (L v)).map fun col ↦ (L v, col)).map
            (fun ω v ↦ (ω v).2) = pi (fun v : Fin n ↦ colEdgesPMF hn1 (L v)) := by
          rw [← pi_map]
          congr 1; funext v
          rw [PMF.map_comp]
          have : (Prod.snd ∘ fun col : Fin n → Bool ↦ (L v, col)) = id := rfl
          rw [this, PMF.map_id]
        have h2 : projVs = (fun (f : Fin n → Fin n → Bool) (i : Fin m) ↦ f (vs i)) ∘
            (fun ω v ↦ (ω v).2) := rfl
        rw [h2, ← PMF.map_comp, h1]
        -- Pushforward of `pi` along injective `vs` via `pi_apply`!
        have hinj_map : ∀ {α : Type} [Fintype α] (q : Fin n → PMF α),
            (pi q).map (fun (f : Fin n → α) (i : Fin m) ↦ f (vs i)) = pi (fun i ↦ q (vs i)) := by
          intro α _ q
          ext c
          rw [PMF.map_apply, pi_apply]
          -- Partition `Fin n` into `img = Finset.univ.image vs` and `rest = Finset.univ \ img`.
          let img : Finset (Fin n) := Finset.univ.image vs
          let eSplit : (Fin n → α) ≃ (Fin m → α) × ({v : Fin n // v ∉ img} → α) :=
            { toFun := fun f ↦ (fun i ↦ f (vs i), fun w ↦ f w.1)
              invFun := fun p v ↦
                if hv : v ∈ img then p.1 (Finset.mem_image.mp hv).choose else p.2 ⟨v, hv⟩
              left_inv := fun f ↦ by
                funext v
                by_cases hv : v ∈ img
                · simp only [hv, ↓reduceDIte]
                  exact congrArg f (Finset.mem_image.mp hv).choose_spec.2
                · simp [hv]
              right_inv := fun ⟨a, b⟩ ↦ by
                ext i
                · have hvi : vs i ∈ img := Finset.mem_image_of_mem vs (Finset.mem_univ i)
                  simp only [hvi, ↓reduceDIte]
                  have heq := (Finset.mem_image.mp hvi).choose_spec.2
                  exact congrArg a (hvs_inj heq)
                · simp [i.2] }
          rw [tsum_fintype, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single c]
          · have hterm_eq : ∀ b : {v : Fin n // v ∉ img} → α,
                (if c = fun i ↦ (eSplit.symm (c, b)) (vs i) then (pi q) (eSplit.symm (c, b))
                  else 0) =
                (∏ i : Fin m, q (vs i) (c i)) *
                  ∏ w : {v : Fin n // v ∉ img}, q w.1 (b w) := by
              intro b
              have heq_c : (fun i ↦ (eSplit.symm (c, b)) (vs i)) = c :=
                congrArg Prod.fst (eSplit.right_inv (c, b))
              simp only [heq_c, ↓reduceIte]
              dsimp only [eSplit, Equiv.coe_fn_symm_mk]
              rw [pi_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ img)]
              congr 1
              · refine Finset.prod_bij (fun v hv ↦ (Finset.mem_image.mp
                    (Finset.mem_filter.mp hv).2).choose) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro v₁ hv₁ v₂ hv₂ heq
                  have h1 := (Finset.mem_image.mp (Finset.mem_filter.mp hv₁).2).choose_spec.2
                  have h2 := (Finset.mem_image.mp (Finset.mem_filter.mp hv₂).2).choose_spec.2
                  rw [← h1, ← h2, heq]
                · intro i _
                  have hvi : vs i ∈ img := Finset.mem_image_of_mem vs (Finset.mem_univ i)
                  refine ⟨vs i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, ?_⟩
                  exact hvs_inj (Finset.mem_image.mp hvi).choose_spec.2
                · intro v hv
                  have hvI : v ∈ img := (Finset.mem_filter.mp hv).2
                  simp only [hvI, ↓reduceDIte]
                  have heq := (Finset.mem_image.mp hvI).choose_spec.2
                  rw [heq]
              · refine Finset.prod_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro _ _ _ _ heq; exact congrArg Subtype.val heq
                · intro w _; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩, rfl⟩
                · intro v hv
                  have hvn : v ∉ img := (Finset.mem_filter.mp hv).2
                  simp only [hvn, ↓reduceDIte]
            trans (∑ y : {v : Fin n // v ∉ img} → α,
                (∏ i : Fin m, q (vs i) (c i)) * ∏ w : {v : Fin n // v ∉ img}, q w.1 (y w))
            · exact Finset.sum_congr rfl fun y _ ↦ by convert hterm_eq y
            rw [← Finset.mul_sum]
            have hsum1 : (∑ b : {v : Fin n // v ∉ img} → α,
                ∏ w : {v : Fin n // v ∉ img}, q w.1 (b w)) = 1 := by
              rw [← Fintype.prod_sum]
              exact Finset.prod_eq_one fun w _ ↦
                (tsum_fintype (q w.1)).symm.trans (q w.1).tsum_coe
            rw [hsum1, mul_one]
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hne : c ≠ fun i ↦ (eSplit.symm (a, b)) (vs i) := by
              have heq : (fun i ↦ (eSplit.symm (a, b)) (vs i)) = a :=
                congrArg Prod.fst (eSplit.right_inv (a, b))
              rw [heq]; exact ha.symm
            simp [hne]
          · simp
        rw [hinj_map]
        congr 1; funext i
        rw [hvs_Tk i]
        unfold colEdgesPMF pSparse
        congr 1; funext _
        simp [layerEdgeProb_last hk]
      have hpull : pmfProb (pi fun v : Fin n ↦ (colEdgesPMF hn1 (L v)).map fun col ↦ (L v, col))
          {ω | projVs ω ∈ {cols |
            ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10}} =
          pmfProb (pi fun _ : Fin m ↦ pSparse)
            {cols | ((n - (runStepState upd Finset.univ cols).card : ℕ) : ℝ) < (n : ℝ) / 10} := by
        rw [← hpush_vs, pmfProb_map]
        rfl
      rw [hpull]
      exact greedy_sparse_columns_prob_lt hn
  linarith

/-- Equation lemma for `LayeredConfig.graph`. -/
@[simp] theorem LayeredConfig.graph_apply {n k : ℕ} (ω : LayeredConfig n k) (e : Fin n × Fin n) :
    ω.graph e = (ω e.2).2 e.1 := by rfl

/-- Equation lemma for `LayeredConfig.layer`. -/
@[simp] theorem LayeredConfig.layer_apply {n k : ℕ} (ω : LayeredConfig n k) (v : Fin n) :
    ω.layer v = (ω v).1 := by rfl

/-- Equation lemma for `LayeredConfig.denseSet`. -/
theorem LayeredConfig.denseSet_eq {n k : ℕ} (ω : LayeredConfig n k) :
    ω.denseSet = Finset.univ.filter fun v ↦ (ω v).1.1 < k := by rfl

/-- Equation lemma for `LayeredConfig.sparseSet`. -/
theorem LayeredConfig.sparseSet_eq {n k : ℕ} (ω : LayeredConfig n k) :
    ω.sparseSet = Finset.univ.filter fun v ↦ (ω v).1.1 = k := by rfl

/-- Equation lemma for `layerProb`. -/
theorem layerProb_eq (k : ℕ) (α : ℝ) (j : Fin (k + 1)) :
    layerProb k α j = if j.1 < k then α else 1 - (k : ℝ) * α := by rfl

/-- Equation lemma for `layerEdgeProb`. -/
theorem layerEdgeProb_eq (n k : ℕ) (j : Fin (k + 1)) :
    layerEdgeProb n k j = ((n : ℝ) ^ ((j.1 : ℝ) / (k : ℝ)))⁻¹ := by rfl

/-- Equation lemma for `colEdgesPMF`. -/
theorem colEdgesPMF_eq {n k : ℕ} (hn : 1 ≤ n) (j : Fin (k + 1)) :
    colEdgesPMF hn j = pi fun _ : Fin n ↦
      bernoulliPMF (layerEdgeProb n k j) (layerEdgeProb_mem_Icc hn j).1
        (layerEdgeProb_mem_Icc hn j).2 := by rfl

/-- Equation lemma for `layeredConfigDist`. -/
theorem layeredConfigDist_eq {n k : ℕ} (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (hkα : (k : ℝ) * α ≤ 1) :
    layeredConfigDist (n := n) (k := k) hn α hα0 hkα =
      pi fun _ : Fin n ↦ columnDist hn α hα0 hkα := by rfl

end Papers.arxiv_2610_18777
