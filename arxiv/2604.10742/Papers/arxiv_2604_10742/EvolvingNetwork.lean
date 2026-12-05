module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Minyu Feng, Yuhan Li, and Jürgen Kurths, "Epidemic Transmission Modelling on the Birth-death
Evolving Network with Indirect Contacts", arXiv:2604.10742 (v1),
https://arxiv.org/abs/2604.10742, DOI: https://doi.org/10.1016/j.apm.2026.116905. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Birth-Death Evolving Network Model with Heritable Disconnections

This module formalizes the birth-death evolving network model with heritable disconnections and
indirect contacts from Sections 2.1 and 2.2 of Minyu Feng, Yuhan Li, and Jürgen Kurths,
*Epidemic Transmission Modelling on the Birth-death Evolving Network with Indirect Contacts*
(`arXiv:2604.10742v1`), stated on canonical `Mathlib` and `PaperLib` carriers
(`ProbabilityTheory.expMeasure`, `ProbabilityTheory.cdf`, `ProbabilityTheory.poissonMeasure`,
`PMF`, `SimpleGraph`, `SimpleGraph.induce`, and `SimpleGraph.averageDegree`).

## Main declarations

- `Papers.arxiv_2604_10742.lifespanCdf_eq_piecewise`,
  `Papers.arxiv_2604_10742.hasDerivAt_lifespanCdf`,
  `Papers.arxiv_2604_10742.tendsto_lifespanCdf_atTop`: exponential node lifespan CDF
  `P(t) = cdf (expMeasure μ) t` (Equation 1).
- `Papers.arxiv_2604_10742.poissonIncrementProb_eq`,
  `Papers.arxiv_2604_10742.poissonIncrementProb_one`,
  `Papers.arxiv_2604_10742.hasSum_poissonIncrementProb`,
  `Papers.arxiv_2604_10742.poissonIncrement_conv`: Poisson increment probabilities for population
  inflow and outflow via `ProbabilityTheory.poissonMeasure` (Equations 3 and 4).
- `Papers.arxiv_2604_10742.prefAttachmentProb`,
  `Papers.arxiv_2604_10742.prefAttachmentPMF`: Barabási–Albert preferential attachment
  distribution `Π_i = k_i / ∑_j k_j` (Equation 2).
- `Papers.arxiv_2604_10742.brutalDelete`, `Papers.arxiv_2604_10742.heritableDelete`,
  `Papers.arxiv_2604_10742.indirectContacts`: brutal deletion (`G.induce {v | v ≠ a}`) vs.
  totally heritable deletion on the remaining vertex set `{v : V // v ≠ a}`, and newly created
  indirect contacts (Sections 2.1–2.2, Figure 1(a)).
- `Papers.arxiv_2604_10742.degree_heritableDelete_inheritor`,
  `Papers.arxiv_2604_10742.averageDegree_heritableDelete_sub_brutalDelete`,
  `Papers.arxiv_2604_10742.averageDegree_brutalDelete_lt_heritableDelete`: exact degree and
  `SimpleGraph.averageDegree` increase under totally heritable deletion.
- `Papers.arxiv_2604_10742.fig1a_heritableDelete_spec`,
  `Papers.arxiv_2604_10742.fig1aGraph`,
  `Papers.arxiv_2604_10742.indirectContacts_fig1aGraph`: general and concrete verification of
  the Figure 1(a) heritable-disconnection configuration (`a, a', b, c`).

## Source correspondence

- `main_revised-2round.tex` (`arXiv:2604.10742v1`):
  - Section 2.1, Equation (1) (lines 162–169): exponential node lifespan CDF
    via `ProbabilityTheory.cdf (ProbabilityTheory.expMeasure μ)`.
  - Section 2.1, Equation (2) (`\label{pa}`, lines 173–176):
    `prefAttachmentProb`, `prefAttachmentPMF`, `sum_prefAttachmentProb`.
  - Section 2.1–2.2 (`\label{sec:II1}`, Figure 1(a), lines 178–211, 256):
    `brutalDelete`, `heritableDelete`, `indirectContacts`, `fig1a_heritableDelete_spec`,
    `fig1aGraph`.
  - Section 2.2, Equations (3) and (4) (lines 230–248): Poisson inflow and
    outflow laws via `ProbabilityTheory.poissonMeasure`.
-/

public section

namespace Papers.arxiv_2604_10742

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Node Lifespan Distribution (Section 2.1, Equation 1) -/

/-- Equation (1): the cumulative distribution function `P(t) = cdf (expMeasure μ) t` of an
exponentially distributed node lifespan with rate `μ > 0` equals `1 - e^{-μ t}` for `t ≥ 0` and
`0` for `t < 0`. -/
theorem lifespanCdf_eq_piecewise {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    cdf (expMeasure μ) t = if 0 ≤ t then 1 - Real.exp (-μ * t) else 0 := by
  rw [cdf_expMeasure_eq hμ t, neg_mul]

private lemma lifespanCdf_of_nonneg {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    cdf (expMeasure μ) t = 1 - Real.exp (-μ * t) := by
  rw [lifespanCdf_eq_piecewise hμ t, ite_eq_left ht]

private lemma lifespanCdf_of_neg {μ t : ℝ} (hμ : 0 < μ) (ht : t < 0) :
    cdf (expMeasure μ) t = 0 := by
  rw [lifespanCdf_eq_piecewise hμ t, ite_eq_right (not_le.mpr ht)]

/-- For positive departure rate `μ > 0`, the node lifespan CDF is everywhere non-negative. -/
theorem lifespanCdf_nonneg {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    0 ≤ cdf (expMeasure μ) t := by
  by_cases ht : 0 ≤ t
  · rw [lifespanCdf_of_nonneg hμ ht, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · rw [lifespanCdf_of_neg hμ (lt_of_not_ge ht)]

/-- For `μ > 0`, the node lifespan CDF never exceeds `1`. -/
theorem lifespanCdf_le_one {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    cdf (expMeasure μ) t ≤ 1 := by
  by_cases ht : 0 ≤ t
  · rw [lifespanCdf_of_nonneg hμ ht]
    linarith [Real.exp_pos (-μ * t)]
  · rw [lifespanCdf_of_neg hμ (lt_of_not_ge ht)]
    exact zero_le_one

/-- For `μ > 0` and `t ≥ 0`, the node lifespan CDF satisfies `P(t) < 1`. -/
theorem lifespanCdf_lt_one {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    cdf (expMeasure μ) t < 1 := by
  rw [lifespanCdf_of_nonneg hμ ht]
  linarith [Real.exp_pos (-μ * t)]

/-- For `μ > 0`, the node lifespan CDF is monotone non-decreasing on `ℝ`. -/
theorem monotone_lifespanCdf {μ : ℝ} (hμ : 0 < μ) :
    Monotone (cdf (expMeasure μ)) := by
  intro t₁ t₂ hle
  by_cases ht₁ : 0 ≤ t₁
  · have ht₂ : 0 ≤ t₂ := le_trans ht₁ hle
    rw [lifespanCdf_of_nonneg hμ ht₁, lifespanCdf_of_nonneg hμ ht₂]
    have hexp : Real.exp (-μ * t₂) ≤ Real.exp (-μ * t₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · rw [lifespanCdf_of_neg hμ (lt_of_not_ge ht₁)]
    exact lifespanCdf_nonneg hμ t₂

/-- For `μ > 0`, the node lifespan CDF converges to `1` as `t → +∞`. -/
theorem tendsto_lifespanCdf_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (cdf (expMeasure μ)) atTop (𝓝 1) := by
  have h_eq : cdf (expMeasure μ) =ᶠ[atTop] fun t ↦ 1 - Real.exp (-μ * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact lifespanCdf_of_nonneg hμ ht
  rw [tendsto_congr' h_eq]
  have h_lin : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot := by
    simpa [mul_comm] using Tendsto.atTop_mul_const_of_neg (by linarith : -μ < 0) tendsto_id
  have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_lin
  simpa using tendsto_const_nhds.sub h_exp

/-- For `μ > 0` and `t > 0`, the derivative of the node lifespan CDF is the exponential density
`μ e^{-μ t}`. -/
theorem hasDerivAt_lifespanCdf {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    HasDerivAt (cdf (expMeasure μ)) (μ * Real.exp (-μ * t)) t := by
  have h_eq : cdf (expMeasure μ) =ᶠ[𝓝 t] fun s ↦ 1 - Real.exp (-μ * s) := by
    filter_upwards [eventually_ge_nhds ht] with s hs
    exact lifespanCdf_of_nonneg hμ hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : HasDerivAt (fun s : ℝ ↦ -μ * s) (-μ) t := by
    simpa using (hasDerivAt_id t).const_mul (-μ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s)) (Real.exp (-μ * t) * (-μ)) t :=
    h1.exp
  have h3 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-μ * s)) (0 - Real.exp (-μ * t) * (-μ)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h2
  convert h3 using 1
  ring

/-! ### 2. Poisson Flow Increment Probabilities (Section 2.2, Equations 3 and 4) -/

/-- Equations (3) and (4): for a Poisson population inflow or outflow process of rate `r : ℝ≥0` over
an interval of duration `τ : ℝ≥0`, the increment probability `P{N(t + τ) - N(t) = n}` given by
`ProbabilityTheory.poissonMeasure (r * τ)` equals `e^{-r τ} (r τ)^n / n!`. -/
theorem poissonIncrementProb_eq (r τ : ℝ≥0) (n : ℕ) :
    (poissonMeasure (r * τ)).real {n} =
      Real.exp (-(r : ℝ) * (τ : ℝ)) * ((r : ℝ) * (τ : ℝ)) ^ n / (n.factorial : ℝ) := by
  rw [poissonMeasure_real_singleton]
  push_cast
  rw [neg_mul]

/-- The probability of exactly one arrival or departure during an interval `τ` is
`r τ e^{-r τ}` (used in the proof of Lemma 1). -/
theorem poissonIncrementProb_one (r τ : ℝ≥0) :
    (poissonMeasure (r * τ)).real {1} =
      (r : ℝ) * (τ : ℝ) * Real.exp (-(r : ℝ) * (τ : ℝ)) := by
  simp [poissonIncrementProb_eq, mul_comm]

/-- The Poisson increment probabilities are non-negative. -/
theorem poissonIncrementProb_nonneg (r τ : ℝ≥0) (n : ℕ) :
    0 ≤ (poissonMeasure (r * τ)).real {n} :=
  measureReal_nonneg

/-- The Poisson increment probabilities sum to `1` over `n ∈ ℕ`. -/
theorem hasSum_poissonIncrementProb (r τ : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (poissonMeasure (r * τ)).real {n}) 1 := by
  simpa [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure (r * τ)

/-- The total sum `∑' n, P{N(t + τ) - N(t) = n}` equals `1`. -/
theorem tsum_poissonIncrementProb (r τ : ℝ≥0) :
    (∑' n : ℕ, (poissonMeasure (r * τ)).real {n}) = 1 :=
  (hasSum_poissonIncrementProb r τ).tsum_eq

/-- Independent Poisson increments over adjacent intervals of lengths `τ₁` and `τ₂` convolve to the
Poisson increment law over `τ₁ + τ₂`. -/
theorem poissonIncrement_conv (r τ₁ τ₂ : ℝ≥0) :
    poissonMeasure (r * τ₁) ∗ poissonMeasure (r * τ₂) = poissonMeasure (r * (τ₁ + τ₂)) := by
  rw [poissonMeasure_conv_poissonMeasure, mul_add]

/-! ### 3. Preferential Attachment Distribution (Section 2.1, Equation 2 `\label{pa}`) -/

section PreferentialAttachment

variable {V : Type*} [Fintype V]

/-- Preferential attachment probability `Π_i = k_i / ∑_j k_j` that a new edge attaches to vertex
`i` in `G` (Equation 2). -/
noncomputable def prefAttachmentProb (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  (G.degree i : ℝ) / (∑ j : V, (G.degree j : ℝ))

lemma prefAttachmentProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    prefAttachmentProb G i = (G.degree i : ℝ) / (∑ j : V, (G.degree j : ℝ)) := by rfl

/-- Preferential attachment probabilities are non-negative. -/
theorem prefAttachmentProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    0 ≤ prefAttachmentProb G i := by
  rw [prefAttachmentProb_def]
  positivity

/-- Each preferential attachment probability is at most `1`. -/
theorem prefAttachmentProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    prefAttachmentProb G i ≤ 1 := by
  rw [prefAttachmentProb_def]
  by_cases hsum : (∑ j : V, (G.degree j : ℝ)) = 0
  · simp [hsum]
  · have hnn : 0 ≤ ∑ j : V, (G.degree j : ℝ) :=
      sum_nonneg fun v _ ↦ Nat.cast_nonneg (G.degree v)
    have hpos : 0 < ∑ j : V, (G.degree j : ℝ) := lt_of_le_of_ne hnn (Ne.symm hsum)
    rw [div_le_one hpos]
    exact single_le_sum (fun v _ ↦ Nat.cast_nonneg (G.degree v)) (mem_univ i)

/-- The preferential attachment probability is monotone with respect to vertex degree. -/
theorem prefAttachmentProb_mono (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V}
    (h : G.degree i ≤ G.degree j) :
    prefAttachmentProb G i ≤ prefAttachmentProb G j := by
  rw [prefAttachmentProb_def, prefAttachmentProb_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
    (sum_nonneg fun v _ ↦ Nat.cast_nonneg (G.degree v))

/-- On any finite simple graph with at least one edge (`G.edgeFinset.Nonempty`), the sum of
vertex degrees is strictly positive. -/
theorem sum_degree_pos_of_edgeFinset_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset.Nonempty) :
    0 < ∑ j : V, (G.degree j : ℝ) := by
  have hcard : 0 < G.edgeFinset.card := card_pos.mpr h
  have hsum_nat : (∑ j : V, G.degree j) = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hcast : (∑ j : V, (G.degree j : ℝ)) = (∑ j : V, G.degree j : ℕ) := by simp
  rw [hcast, hsum_nat]
  exact Nat.cast_pos.mpr (by omega)

/-- On any finite simple graph with at least one edge, the preferential attachment probabilities
`Π_i` sum to `1` across all vertices `i ∈ V` (Equation 2). -/
theorem sum_prefAttachmentProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset.Nonempty) :
    (∑ i : V, prefAttachmentProb G i) = 1 := by
  simp only [prefAttachmentProb_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (sum_degree_pos_of_edgeFinset_nonempty G h))

/-- Canonical Mathlib `PMF V` representing the Barabási–Albert preferential attachment distribution
`Π_i = k_i / ∑_j k_j` on any finite simple graph with at least one edge (Equation 2). -/
noncomputable def prefAttachmentPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset.Nonempty) : PMF V :=
  PMF.ofFintype (fun i : V ↦ ENNReal.ofReal (prefAttachmentProb G i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ prefAttachmentProb_nonneg G i),
      sum_prefAttachmentProb G h, ENNReal.ofReal_one])

@[simp]
lemma prefAttachmentPMF_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset.Nonempty) (i : V) :
    prefAttachmentPMF G h i = ENNReal.ofReal (prefAttachmentProb G i) := by
  rfl

/-- Converting `prefAttachmentPMF G h i` to `ℝ` recovers `prefAttachmentProb G i = k_i / ∑_j k_j`.
-/
theorem prefAttachmentPMF_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset.Nonempty) (i : V) :
    (prefAttachmentPMF G h i).toReal = prefAttachmentProb G i := by
  rw [prefAttachmentPMF_apply, ENNReal.toReal_ofReal (prefAttachmentProb_nonneg G i)]

end PreferentialAttachment

/-! ### 4. Brutal vs. Totally Heritable Deletion and Indirect Contacts (Section 2.1–2.2) -/

section Disconnection

variable {V : Type*}

/-- Brutal deletion of a leaving vertex `a` from a simple graph `G`: vertex `a` and all edges
incident to `a` are removed, leaving the induced subgraph `G.induce {v : V | v ≠ a}` on the
remaining vertex set `{v : V // v ≠ a}` (Section 2.1). -/
def brutalDelete (G : SimpleGraph V) (a : V) : SimpleGraph {v : V // v ≠ a} :=
  G.induce {v : V | v ≠ a}

lemma brutalDelete_eq_induce (G : SimpleGraph V) (a : V) :
    brutalDelete G a = G.induce {v : V | v ≠ a} := by rfl

@[simp]
lemma brutalDelete_adj (G : SimpleGraph V) (a : V) (u v : {v : V // v ≠ a}) :
    (brutalDelete G a).Adj u v ↔ G.Adj u.1 v.1 := by rfl

instance instDecidableRelBrutalDeleteAdj (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    DecidableRel (brutalDelete G a).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- Totally heritable deletion of a leaving vertex `a` with inheritor vertex `a' : {v : V // v ≠ a}`
on the remaining vertex set `{v : V // v ≠ a}`: vertex `a` and its incident edges are removed, and
every remaining neighbor `v ≠ a'` of `a` becomes adjacent to `a'` without creating self-loops or
multi-edges (Sections 2.1–2.2, Figure 1(a)). -/
def heritableDelete (G : SimpleGraph V) (a : V) (a' : {v : V // v ≠ a}) :
    SimpleGraph {v : V // v ≠ a} where
  Adj u v := u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u = a' ∧ G.Adj a v.1) ∨ (v = a' ∧ G.Adj a u.1))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with huv | ⟨rfl, hav⟩ | ⟨rfl, hau⟩
    · exact Or.inl (G.symm.1 _ _ huv)
    · exact Or.inr (Or.inr ⟨rfl, hav⟩)
    · exact Or.inr (Or.inl ⟨rfl, hau⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma heritableDelete_adj (G : SimpleGraph V) (a : V) (a' u v : {v : V // v ≠ a}) :
    (heritableDelete G a a').Adj u v ↔
      u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u = a' ∧ G.Adj a v.1) ∨ (v = a' ∧ G.Adj a u.1)) := by rfl

instance instDecidableRelHeritableDeleteAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (a : V) (a' : {v : V // v ≠ a}) :
    DecidableRel (heritableDelete G a a').Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u = a' ∧ G.Adj a v.1) ∨ (v = a' ∧ G.Adj a u.1))))

/-- Brutal deletion is a spanning subgraph of totally heritable deletion on the remaining vertex
set `{v : V // v ≠ a}`. -/
theorem brutalDelete_le_heritableDelete (G : SimpleGraph V) (a : V) (a' : {v : V // v ≠ a}) :
    brutalDelete G a ≤ heritableDelete G a a' := by
  intro u v h
  rw [brutalDelete_adj] at h
  rw [heritableDelete_adj]
  exact ⟨fun heq ↦ G.ne_of_adj h (congrArg Subtype.val heq), Or.inl h⟩

variable [Fintype V] [DecidableEq V]

/-- The finset of newly created indirect contacts formed when vertex `a` leaves and inheritor
`a' : {v : V // v ≠ a}` inherits `a`'s connections: remaining vertices `c ≠ a'` that were adjacent
to `a` in `G` and not previously adjacent to `a'` in `G` (Section 2.2, Figure 1(a)). -/
def indirectContacts (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) : Finset {v : V // v ≠ a} :=
  univ.filter fun c ↦ c ≠ a' ∧ G.Adj a c.1 ∧ ¬G.Adj a'.1 c.1

lemma indirectContacts_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) :
    indirectContacts G a a' =
      univ.filter fun c ↦ c ≠ a' ∧ G.Adj a c.1 ∧ ¬G.Adj a'.1 c.1 := by rfl

@[simp]
lemma mem_indirectContacts (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' c : {v : V // v ≠ a}} :
    c ∈ indirectContacts G a a' ↔ c ≠ a' ∧ G.Adj a c.1 ∧ ¬G.Adj a'.1 c.1 := by
  simp [indirectContacts_def]

/-- Every newly created indirect contact `c ∈ indirectContacts G a a'` is adjacent to `a'` after
totally heritable deletion, whereas it is not adjacent to `a'` under brutal deletion. -/
theorem heritableDelete_adj_of_mem_indirectContacts (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' c : {v : V // v ≠ a}} (hc : c ∈ indirectContacts G a a') :
    (heritableDelete G a a').Adj a' c ∧ ¬(brutalDelete G a).Adj a' c := by
  rw [mem_indirectContacts] at hc
  rcases hc with ⟨hcne, hac, hnot⟩
  refine ⟨?_, ?_⟩
  · rw [heritableDelete_adj]
    exact ⟨hcne.symm, Or.inr (Or.inl ⟨rfl, hac⟩)⟩
  · rw [brutalDelete_adj]
    exact hnot

/-- The neighbor finset of the inheritor `a'` under totally heritable deletion is the union of its
retained direct contacts under brutal deletion and the newly created indirect contacts
`indirectContacts G a a'`. -/
theorem neighborFinset_heritableDelete_inheritor (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) :
    (heritableDelete G a a').neighborFinset a' =
      (brutalDelete G a).neighborFinset a' ∪ indirectContacts G a a' := by
  ext c
  rw [SimpleGraph.mem_neighborFinset, mem_union, SimpleGraph.mem_neighborFinset,
    brutalDelete_adj, mem_indirectContacts, heritableDelete_adj]
  constructor
  · rintro ⟨ha'c, hcases⟩
    by_cases hadj : G.Adj a'.1 c.1
    · exact Or.inl hadj
    · rcases hcases with h1 | ⟨_, hac⟩ | ⟨hca', _⟩
      · exact False.elim (hadj h1)
      · exact Or.inr ⟨ha'c.symm, hac, hadj⟩
      · exact False.elim (ha'c hca'.symm)
  · rintro (hadj | ⟨hca', hac, _⟩)
    · exact ⟨fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h), Or.inl hadj⟩
    · exact ⟨hca'.symm, Or.inr (Or.inl ⟨rfl, hac⟩)⟩

/-- The retained direct contacts of `a'` under brutal deletion and the newly created indirect
contacts `indirectContacts G a a'` are disjoint. -/
theorem disjoint_neighborFinset_brutalDelete_indirectContacts
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (a' : {v : V // v ≠ a}) :
    Disjoint ((brutalDelete G a).neighborFinset a') (indirectContacts G a a') := by
  rw [disjoint_left]
  intro c hbrut hind
  rw [SimpleGraph.mem_neighborFinset, brutalDelete_adj] at hbrut
  rw [mem_indirectContacts] at hind
  exact hind.2.2 hbrut

/-- The degree of the inheritor `a'` after totally heritable deletion equals its degree after
brutal deletion plus the number of newly created indirect contacts. -/
theorem degree_heritableDelete_inheritor (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) :
    (heritableDelete G a a').degree a' =
      (brutalDelete G a).degree a' + (indirectContacts G a a').card := by
  simp only [SimpleGraph.degree, neighborFinset_heritableDelete_inheritor G a a']
  exact card_union_of_disjoint (disjoint_neighborFinset_brutalDelete_indirectContacts G a a')

/-- For any remaining vertex `v ≠ a'`, its neighbor finset after totally heritable deletion gains
`a'` if and only if `v ∈ indirectContacts G a a'`. -/
theorem neighborFinset_heritableDelete_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' v : {v : V // v ≠ a}} (hv : v ≠ a') :
    (heritableDelete G a a').neighborFinset v =
      if v ∈ indirectContacts G a a' then
        insert a' ((brutalDelete G a).neighborFinset v)
      else
        (brutalDelete G a).neighborFinset v := by
  split_ifs with hmem
  · rw [mem_indirectContacts] at hmem
    ext u
    rw [SimpleGraph.mem_neighborFinset, mem_insert, SimpleGraph.mem_neighborFinset,
      heritableDelete_adj, brutalDelete_adj]
    constructor
    · rintro ⟨hvu, huv | ⟨hva', _⟩ | ⟨rfl, _⟩⟩
      · exact Or.inr huv
      · exact False.elim (hv hva')
      · exact Or.inl rfl
    · rintro (rfl | huv)
      · exact ⟨hv, Or.inr (Or.inr ⟨rfl, hmem.2.1⟩)⟩
      · exact ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩
  · ext u
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      heritableDelete_adj, brutalDelete_adj]
    constructor
    · rintro ⟨hvu, huv | ⟨hva', _⟩ | ⟨rfl, hav⟩⟩
      · exact huv
      · exact False.elim (hv hva')
      · by_contra hnot
        have hnot' : ¬G.Adj u.1 v.1 := fun h ↦ hnot (G.symm.1 _ _ h)
        exact hmem ((mem_indirectContacts G).mpr ⟨hv, hav, hnot'⟩)
    · intro huv
      exact ⟨fun h ↦ G.ne_of_adj huv (congrArg Subtype.val h), Or.inl huv⟩

/-- For any remaining vertex `v ≠ a'`, its degree after totally heritable deletion increases by `1`
if `v ∈ indirectContacts G a a'` and is unchanged otherwise. -/
theorem degree_heritableDelete_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' v : {v : V // v ≠ a}} (hv : v ≠ a') :
    (heritableDelete G a a').degree v =
      (brutalDelete G a).degree v + if v ∈ indirectContacts G a a' then 1 else 0 := by
  simp only [SimpleGraph.degree, neighborFinset_heritableDelete_of_ne G hv]
  split_ifs with hmem
  · have hnot : a' ∉ (brutalDelete G a).neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset, brutalDelete_adj]
      intro hadj
      exact ((mem_indirectContacts G).mp hmem).2.2 (G.symm.1 _ _ hadj)
    rw [card_insert_of_notMem hnot]
  · simp

/-- Exact total-degree increase: totally heritable deletion adds exactly
`2 * #(indirectContacts G a a')` to the sum of vertex degrees compared to brutal deletion. -/
theorem sum_degrees_heritableDelete (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) :
    (∑ v : {v : V // v ≠ a}, (heritableDelete G a a').degree v) =
      (∑ v : {v : V // v ≠ a}, (brutalDelete G a).degree v) +
        2 * (indirectContacts G a a').card := by
  have hsplit_h :
      (∑ v : {v : V // v ≠ a}, (heritableDelete G a a').degree v) =
        (heritableDelete G a a').degree a' +
          ∑ v ∈ univ.erase a', (heritableDelete G a a').degree v :=
    (add_sum_erase univ _ (mem_univ a')).symm
  have hsplit_b :
      (∑ v : {v : V // v ≠ a}, (brutalDelete G a).degree v) =
        (brutalDelete G a).degree a' +
          ∑ v ∈ univ.erase a', (brutalDelete G a).degree v :=
    (add_sum_erase univ _ (mem_univ a')).symm
  rw [hsplit_h, hsplit_b, degree_heritableDelete_inheritor G a a']
  have herase :
      (∑ v ∈ univ.erase a', (heritableDelete G a a').degree v) =
        (∑ v ∈ univ.erase a', (brutalDelete G a).degree v) +
          (indirectContacts G a a').card := by
    have hcongr :
        (∑ v ∈ univ.erase a', (heritableDelete G a a').degree v) =
          ∑ v ∈ univ.erase a',
            ((brutalDelete G a).degree v + if v ∈ indirectContacts G a a' then 1 else 0) :=
      sum_congr rfl fun v hv ↦ degree_heritableDelete_of_ne G (ne_of_mem_erase hv)
    rw [hcongr, sum_add_distrib, sum_boole]
    have hfilt : (univ.erase a').filter (fun v ↦ v ∈ indirectContacts G a a') =
        indirectContacts G a a' := by
      ext v
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨((mem_indirectContacts G).mp h).1, h⟩⟩
    rw [hfilt, Nat.cast_id]
  rw [herase]
  omega

/-- Exact quantitative increase of the canonical `SimpleGraph.averageDegree` under totally
heritable deletion compared to brutal deletion on `{v : V // v ≠ a}`:
`averageDegree (heritableDelete G a a') - averageDegree (brutalDelete G a) =
  2 * #(indirectContacts G a a') / |{v : V // v ≠ a}|`. -/
theorem averageDegree_heritableDelete_sub_brutalDelete (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) :
    (heritableDelete G a a').averageDegree - (brutalDelete G a).averageDegree =
      (2 * ((indirectContacts G a a').card : ℝ)) / (Fintype.card {v : V // v ≠ a} : ℝ) := by
  rw [SimpleGraph.averageDegree_eq_sum_degrees_div, SimpleGraph.averageDegree_eq_sum_degrees_div,
    ← sub_div]
  congr 1
  have hcast :
      (∑ v : {v : V // v ≠ a}, ((heritableDelete G a a').degree v : ℝ)) =
        (∑ v : {v : V // v ≠ a}, ((brutalDelete G a).degree v : ℝ)) +
          2 * ((indirectContacts G a a').card : ℝ) := by
    have hnat := sum_degrees_heritableDelete G a a'
    exact_mod_cast hnat
  linarith

/-- Average degree under brutal deletion is at most average degree under totally heritable
deletion. -/
theorem averageDegree_brutalDelete_le_heritableDelete (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (a' : {v : V // v ≠ a}) :
    (brutalDelete G a).averageDegree ≤ (heritableDelete G a a').averageDegree :=
  SimpleGraph.averageDegree_mono (brutalDelete_le_heritableDelete G a a')

/-- When at least one new indirect contact is formed (`(indirectContacts G a a').Nonempty`),
totally heritable deletion strictly increases the canonical `SimpleGraph.averageDegree` of the
remaining network `{v : V // v ≠ a}` compared to brutal deletion. -/
theorem averageDegree_brutalDelete_lt_heritableDelete (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' : {v : V // v ≠ a}} (hne : (indirectContacts G a a').Nonempty) :
    (brutalDelete G a).averageDegree < (heritableDelete G a a').averageDegree := by
  have hdiff := averageDegree_heritableDelete_sub_brutalDelete G a a'
  have hcard : 0 < (indirectContacts G a a').card := card_pos.mpr hne
  have hV : 0 < Fintype.card {v : V // v ≠ a} := Fintype.card_pos_iff.mpr ⟨a'⟩
  have hpos : 0 < (2 * ((indirectContacts G a a').card : ℝ)) /
      (Fintype.card {v : V // v ≠ a} : ℝ) := by
    positivity
  linarith

end Disconnection

/-! ### 5. Verification of the Figure 1(a) Heritable-Disconnection Mechanism (Section 2.2) -/

/-- General specification of Figure 1(a) (Section 2.2, lines 209 and 256): if leaving individual
`a` is connected solely to `b` and `c`, and inheritor `a' ≠ a` is already connected to `b` but not
`c` (with `a', b, c` distinct from `a` and `b ≠ a'`, `c ≠ a'`), then totally heritable deletion
creates the unique new indirect contact `{c}`, makes `a'` adjacent to both `b` and `c` as simple
edges, and strictly increases `SimpleGraph.averageDegree` over brutal deletion. -/
theorem fig1a_heritableDelete_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a : V} {a' b c : {v : V // v ≠ a}}
    (hbne : b ≠ a') (hcne : c ≠ a')
    (hNa : ∀ v : {v : V // v ≠ a}, G.Adj a v.1 ↔ v = b ∨ v = c)
    (ha'b : G.Adj a'.1 b.1) (ha'c : ¬G.Adj a'.1 c.1) :
    indirectContacts G a a' = {c} ∧
    (heritableDelete G a a').Adj a' b ∧
    (heritableDelete G a a').Adj a' c ∧
    (brutalDelete G a).averageDegree < (heritableDelete G a a').averageDegree := by
  have hind : indirectContacts G a a' = {c} := by
    ext v
    rw [mem_indirectContacts, mem_singleton, hNa v]
    constructor
    · rintro ⟨hvne, rfl | rfl, hnot⟩
      · exact False.elim (hnot ha'b)
      · rfl
    · rintro rfl
      exact ⟨hcne, Or.inr rfl, ha'c⟩
  refine ⟨hind, ?_, ?_, ?_⟩
  · rw [heritableDelete_adj]
    exact ⟨hbne.symm, Or.inl ha'b⟩
  · exact (heritableDelete_adj_of_mem_indirectContacts G
      (by rw [hind]; exact mem_singleton_self c)).1
  · refine averageDegree_brutalDelete_lt_heritableDelete G ?_
    rw [hind]
    exact singleton_nonempty c

/-- Concrete 4-vertex network `{a, a', b, c}` (`Fin 4`) realizing the Figure 1(a) heritable
disconnection configuration (lines 209 and 256): edges `a-b`, `a-c`, and `a'-b`, with `a'` not
initially adjacent to `c`. -/
def fig1aGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3))) ∨
    ((u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2))
  symm := ⟨fun u v h ↦ by
    rcases h with (h1 | h2) | (h3 | h4)
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h4)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with (⟨rfl, h | h⟩ | ⟨rfl, h | h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

instance instDecidableRelFig1aGraphAdj : DecidableRel fig1aGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable
      ((((u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3))) ∨
        ((u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2)))))

/-- Concrete verification of Figure 1(a) on `fig1aGraph` (`a = 0, a' = 1, b = 2, c = 3`):
`indirectContacts = {c}`, both `a'-b` and `a'-c` are edges after heritable deletion, and
`averageDegree` strictly increases from `2 / 3` (brutal deletion) to `4 / 3` (heritable deletion).
-/
theorem indirectContacts_fig1aGraph :
    let a : Fin 4 := 0
    let a' : {v : Fin 4 // v ≠ a} := ⟨1, by decide⟩
    let b : {v : Fin 4 // v ≠ a} := ⟨2, by decide⟩
    let c : {v : Fin 4 // v ≠ a} := ⟨3, by decide⟩
    indirectContacts fig1aGraph a a' = {c} ∧
    (heritableDelete fig1aGraph a a').Adj a' b ∧
    (heritableDelete fig1aGraph a a').Adj a' c ∧
    (brutalDelete fig1aGraph a).averageDegree = 2 / 3 ∧
    (heritableDelete fig1aGraph a a').averageDegree = 4 / 3 ∧
    (brutalDelete fig1aGraph a).averageDegree <
      (heritableDelete fig1aGraph a a').averageDegree := by
  intro a a' b c
  have hspec :
      indirectContacts fig1aGraph a a' = {c} ∧
      (heritableDelete fig1aGraph a a').Adj a' b ∧
      (heritableDelete fig1aGraph a a').Adj a' c ∧
      (brutalDelete fig1aGraph a).averageDegree <
        (heritableDelete fig1aGraph a a').averageDegree := by
    refine fig1a_heritableDelete_spec fig1aGraph (b := b) (c := c) (by decide) (by decide) ?_
      (by decide) (by decide)
    intro v
    rcases v with ⟨v, hv⟩
    fin_cases v
    · exact False.elim (hv rfl)
    · simp [fig1aGraph, a, b, c]
    · simp [fig1aGraph, a, b, c]
    · simp [fig1aGraph, a, b, c]
  have hbrut : (brutalDelete fig1aGraph a).averageDegree = 2 / 3 := by
    rw [SimpleGraph.averageDegree_eq_sum_degrees_div]
    have hdeg : (∑ v : {v : Fin 4 // v ≠ a}, (brutalDelete fig1aGraph a).degree v) = 2 := by
      decide
    have hcard : Fintype.card {v : Fin 4 // v ≠ a} = 3 := by decide
    have hsum_cast :
        (∑ v : {v : Fin 4 // v ≠ a}, ((brutalDelete fig1aGraph a).degree v : ℝ)) = 2 := by
      exact_mod_cast hdeg
    rw [hsum_cast, hcard]
    norm_num
  have hherit : (heritableDelete fig1aGraph a a').averageDegree = 4 / 3 := by
    have hdiff := averageDegree_heritableDelete_sub_brutalDelete fig1aGraph a a'
    rw [hspec.1, card_singleton, hbrut] at hdiff
    have hcard : Fintype.card {v : Fin 4 // v ≠ a} = 3 := by decide
    rw [hcard] at hdiff
    norm_num at hdiff
    linarith
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hbrut, hherit, hspec.2.2.2⟩

end Papers.arxiv_2604_10742
