module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Martin Schirneck, "Near-Optimal Replacement Path Coverings", arXiv:2608.07124,
   https://arxiv.org/abs/2608.07124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_07124.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacement Path Coverings: Randomized Upper Bound

Formalization of Section 2 and Theorem 2 of Bilò, Choudhary, Cohen, and
Schirneck, *Near-Optimal Replacement Path Coverings* (`arXiv:2608.07124`).

Each edge of the input graph is removed independently with the optimal probability `f / (f + L)`,
and `k = ⌈(c + 2f + 3) · ln(n) · (L + f)^(L + f) / (f^f · L^L)⌉` independent spanning subgraphs
are sampled. Using `Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.iid`, we prove that the
resulting family is an `(L, f)`-RPC with probability at least `1 - n^(-c)` for arbitrary `c > 0`,
for both weighted directed graphs and undirected weighted simple graphs.

## Main definitions

* `Papers.arxiv_2608_07124.optimalRemovalProb`: the optimal edge deletion probability
  `f / (f + L)`.
* `Papers.arxiv_2608_07124.optimalCoveringRatio`: the core covering-value ratio
  `(L + f)^(L + f) / (f^f · L^L)`.
* `Papers.arxiv_2608_07124.sampleSubgraph`, `Papers.arxiv_2608_07124.randomizedRPC`: the
  randomized algorithm sampling `k` independent spanning subgraphs of a weighted directed graph.
* `Papers.arxiv_2608_07124.sampleSimpleSubgraph`,
  `Papers.arxiv_2608_07124.randomizedSimpleRPC`: the undirected counterpart.

## Main results

* `Papers.arxiv_2608_07124.optimalRemovalProb_maximizes`: `p = f / (f + L)` maximizes
  `p^f (1 - p)^L` over `p ∈ [0, 1]`.
* `Papers.arxiv_2608_07124.upper_bound`: Theorem 2 for weighted directed
  graphs, with explicit constant `c + 6` and failure probability at most `n^(-c)`.
* `Papers.arxiv_2608_07124.exists_rpc_upper_bound`: deterministic existence corollary via the
  probabilistic method.
* `Papers.arxiv_2608_07124.upper_bound_undirected`: Theorem 2 for
  undirected weighted simple graphs.
-/

public section

namespace Papers.arxiv_2608_07124

open scoped ENNReal NNReal

section OptimalProbability

/-- The optimal independent edge-removal probability `p = f / (f + L)` from Section 2. -/
@[expose] noncomputable def optimalRemovalProb (f L : ℕ) : ℝ≥0 :=
  ⟨(f : ℝ) / ((f : ℝ) + (L : ℝ)), by positivity⟩

/-- The real value of `optimalRemovalProb f L` is `f / (f + L)`. -/
@[simp] theorem coe_optimalRemovalProb (f L : ℕ) :
    (optimalRemovalProb f L : ℝ) = (f : ℝ) / ((f : ℝ) + (L : ℝ)) := rfl

/-- The optimal removal probability lies in `[0, 1]`. -/
theorem optimalRemovalProb_le_one (f L : ℕ) : optimalRemovalProb f L ≤ 1 := by
  change (f : ℝ) / ((f : ℝ) + (L : ℝ)) ≤ 1
  by_cases h : (f : ℝ) + (L : ℝ) = 0
  · simp [h]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    linarith

/-- The single-sample covering probability lower bound `q = f^f · L^L / (f + L)^(f + L)`. -/
@[expose] noncomputable def optimalSuccessProb (f L : ℕ) : ℝ :=
  ((f : ℝ) ^ f * (L : ℝ) ^ L) / ((f + L : ℝ) ^ (f + L))

/-- The core covering-value ratio `(L + f)^(L + f) / (f^f · L^L)`. -/
@[expose] noncomputable def optimalCoveringRatio (L f : ℕ) : ℝ :=
  ((L + f : ℝ) ^ (L + f)) / ((f : ℝ) ^ f * (L : ℝ) ^ L)

/-- Fraction formula for `optimalCoveringRatio L f`. -/
theorem optimalCoveringRatio_eq_div (L f : ℕ) :
    optimalCoveringRatio L f = ((L + f : ℝ) ^ (L + f)) / ((f : ℝ) ^ f * (L : ℝ) ^ L) := rfl

/-- Commuted-denominator formula `(L + f)^(L + f) / (L^L · f^f)` for `optimalCoveringRatio L f`. -/
theorem optimalCoveringRatio_eq_div_comm (L f : ℕ) :
    optimalCoveringRatio L f = ((L + f : ℝ) ^ (L + f)) / ((L : ℝ) ^ L * (f : ℝ) ^ f) := by
  rw [optimalCoveringRatio_eq_div, mul_comm ((f : ℝ) ^ f)]

/-- The single-sample probability `q` is strictly positive for positive `f, L`. -/
theorem optimalSuccessProb_pos {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L) :
    0 < optimalSuccessProb f L := by
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  unfold optimalSuccessProb
  positivity

/-- The covering-value ratio is the reciprocal of `optimalSuccessProb f L`. -/
theorem optimalCoveringRatio_eq_inv {L f : ℕ} :
    optimalCoveringRatio L f = (optimalSuccessProb f L)⁻¹ := by
  unfold optimalCoveringRatio optimalSuccessProb
  rw [inv_div, add_comm (L : ℝ) (f : ℝ), add_comm L f]

/-- The optimal covering ratio is strictly positive for positive `f, L`. -/
theorem optimalCoveringRatio_pos {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) :
    0 < optimalCoveringRatio L f := by
  rw [optimalCoveringRatio_eq_inv]
  exact inv_pos.mpr (optimalSuccessProb_pos hf hL)

/-- At `p = f / (f + L)`, the lower bound `p^f (1 - p)^L` equals `optimalSuccessProb f L`. -/
theorem optimalRemovalProb_pow_eq {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L) :
    (optimalRemovalProb f L : ℝ) ^ f * (1 - (optimalRemovalProb f L : ℝ)) ^ L =
      optimalSuccessProb f L := by
  have hsum : (f : ℝ) + (L : ℝ) ≠ 0 := by positivity
  have h1 : 1 - (f : ℝ) / ((f : ℝ) + (L : ℝ)) = (L : ℝ) / ((f : ℝ) + (L : ℝ)) := by
    field_simp
    ring
  simp only [coe_optimalRemovalProb, h1, optimalSuccessProb, div_pow]
  rw [div_mul_div_comm, ← pow_add]

/-- Section 2 optimality observation: for positive integers `f, L`, the probability
`p = f / (f + L)` maximizes `p^f (1 - p)^L` over `p ∈ [0, 1]`. -/
theorem optimalRemovalProb_maximizes {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ f * (1 - p) ^ L ≤ optimalSuccessProb f L := by
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hsum : (0 : ℝ) < (f : ℝ) + (L : ℝ) := by linarith
  have hw1 : 0 ≤ (f : ℝ) / ((f : ℝ) + (L : ℝ)) := by positivity
  have hw2 : 0 ≤ (L : ℝ) / ((f : ℝ) + (L : ℝ)) := by positivity
  have hw : (f : ℝ) / ((f : ℝ) + (L : ℝ)) + (L : ℝ) / ((f : ℝ) + (L : ℝ)) = 1 := by
    field_simp
  let a : ℝ := p * ((f : ℝ) + (L : ℝ)) / (f : ℝ)
  let b : ℝ := (1 - p) * ((f : ℝ) + (L : ℝ)) / (L : ℝ)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hb hw
  have hrhs : (f : ℝ) / ((f : ℝ) + (L : ℝ)) * a + (L : ℝ) / ((f : ℝ) + (L : ℝ)) * b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  rw [hrhs] at hamgm
  have hpow : (a ^ ((f : ℝ) / ((f : ℝ) + (L : ℝ))) * b ^ ((L : ℝ) / ((f : ℝ) + (L : ℝ)))) ^
      (f + L) ≤ (1 : ℝ) ^ (f + L) :=
    pow_le_pow_left₀ (by positivity) hamgm (f + L)
  rw [one_pow, mul_pow] at hpow
  have hpow_a : (a ^ ((f : ℝ) / ((f : ℝ) + (L : ℝ)))) ^ (f + L) = a ^ f := by
    rw [← Real.rpow_natCast _ (f + L), ← Real.rpow_mul ha, Nat.cast_add,
      div_mul_cancel₀ _ (ne_of_gt hsum), Real.rpow_natCast]
  have hpow_b : (b ^ ((L : ℝ) / ((f : ℝ) + (L : ℝ)))) ^ (f + L) = b ^ L := by
    rw [← Real.rpow_natCast _ (f + L), ← Real.rpow_mul hb, Nat.cast_add,
      div_mul_cancel₀ _ (ne_of_gt hsum), Real.rpow_natCast]
  rw [hpow_a, hpow_b] at hpow
  have hqpos : 0 < optimalSuccessProb f L := optimalSuccessProb_pos hf hL
  have hprod : a ^ f * b ^ L = p ^ f * (1 - p) ^ L / optimalSuccessProb f L := by
    dsimp [a, b, optimalSuccessProb]
    rw [div_pow, div_pow, mul_pow, mul_pow]
    have hfne : (f : ℝ) ^ f ≠ 0 := by positivity
    have hLne : (L : ℝ) ^ L ≠ 0 := by positivity
    have hsumne : ((f : ℝ) + (L : ℝ)) ^ (f + L) ≠ 0 := by positivity
    rw [pow_add] at hsumne ⊢
    field_simp
  rw [hprod, div_le_one hqpos] at hpow
  exact hpow

/-- For positive `f, L`, `optimalSuccessProb f L ≤ 1 / 4`. -/
theorem optimalSuccessProb_le_quarter {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L) :
    optimalSuccessProb f L ≤ 1 / 4 := by
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hsum : (0 : ℝ) < (f : ℝ) + (L : ℝ) := by linarith
  have h1 : (optimalRemovalProb f L : ℝ) ^ f ≤ (optimalRemovalProb f L : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (optimalRemovalProb_le_one f L) hf
  have h2 : (1 - (optimalRemovalProb f L : ℝ)) ^ L ≤ (1 - (optimalRemovalProb f L : ℝ)) ^ 1 := by
    have hp0 : 0 ≤ (optimalRemovalProb f L : ℝ) := by positivity
    have hp1 : (optimalRemovalProb f L : ℝ) ≤ 1 := optimalRemovalProb_le_one f L
    exact pow_le_pow_of_le_one (by linarith) (by linarith) hL
  rw [← optimalRemovalProb_pow_eq hf hL]
  calc
    (optimalRemovalProb f L : ℝ) ^ f * (1 - (optimalRemovalProb f L : ℝ)) ^ L
        ≤ (optimalRemovalProb f L : ℝ) ^ 1 * (1 - (optimalRemovalProb f L : ℝ)) ^ 1 := by
      apply mul_le_mul h1 h2 (by
        have hp1 : (optimalRemovalProb f L : ℝ) ≤ 1 := optimalRemovalProb_le_one f L
        exact pow_nonneg (by linarith) L) (by positivity)
    _ = (optimalRemovalProb f L : ℝ) * (1 - (optimalRemovalProb f L : ℝ)) := by simp
    _ ≤ 1 / 4 := by nlinarith [sq_nonneg ((optimalRemovalProb f L : ℝ) - 1 / 2)]

end OptimalProbability

section AbstractSampling

/-- Bernoulli PMF on `Bool` returning `true` with probability `p` and `false` with `1 - p`. -/
@[expose] noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => match b with | true => (p : ℝ≥0∞) | false => ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

/-- Mass of `bernoulliPMF p hp` on `true`. -/
@[simp] theorem bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := rfl

/-- Mass of `bernoulliPMF p hp` on `false`. -/
@[simp] theorem bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := rfl

/-- Product Bernoulli distribution removing each element of a finite set `E` independently with
probability `p`. Outcome `true` denotes removal and `false` denotes retention. -/
noncomputable def edgeRemovalPMF (E : Type*) [Fintype E] (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (E → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : E => bernoulliPMF p hp)

/-- Under independent Bernoulli(`p`) edge removals on `E`, the event that all edges in `F` are
removed and all edges in `P` survive (for disjoint `F, P`) has exact probability
`p ^ F.card * (1 - p) ^ P.card`. -/
theorem edgeRemovalPMF_cover_prob {E : Type*} [Fintype E] (p : ℝ≥0) (hp : p ≤ 1)
    {F P : Finset E} (hdisj : Disjoint F P) :
    (edgeRemovalPMF E p hp).toOuterMeasure
      {ω : E → Bool | (∀ e ∈ F, ω e = true) ∧ (∀ e ∈ P, ω e = false)} =
      (p : ℝ≥0∞) ^ F.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ P.card := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype]
  let g : E → Bool → ℝ≥0∞ := fun e b =>
    if e ∈ F then (if b = true then (p : ℝ≥0∞) else 0)
    else if e ∈ P then (if b = false then ((1 - p : ℝ≥0) : ℝ≥0∞) else 0)
    else bernoulliPMF p hp b
  have hterm : ∀ ω : E → Bool,
      ({ω : E → Bool | (∀ e ∈ F, ω e = true) ∧ (∀ e ∈ P, ω e = false)}).indicator
        (edgeRemovalPMF E p hp) ω = ∏ e : E, g e (ω e) := by
    intro ω
    by_cases hω : (∀ e ∈ F, ω e = true) ∧ (∀ e ∈ P, ω e = false)
    · rw [Set.indicator_of_mem hω]
      simp only [edgeRemovalPMF, Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [g]
      by_cases heF : e ∈ F
      · simp [heF, hω.1 e heF]
      · by_cases heP : e ∈ P
        · simp [heF, heP, hω.2 e heP]
        · simp [heF, heP]
    · rw [Set.indicator_of_notMem hω]
      symm
      rw [Finset.prod_eq_zero_iff]
      rw [not_and_or] at hω
      rcases hω with hF | hP
      · push Not at hF
        obtain ⟨e, heF, hne⟩ := hF
        refine ⟨e, Finset.mem_univ e, ?_⟩
        simp [g, heF, hne]
      · push Not at hP
        obtain ⟨e, heP, hne⟩ := hP
        have heF : e ∉ F := Finset.disjoint_right.mp hdisj heP
        refine ⟨e, Finset.mem_univ e, ?_⟩
        simp [g, heF, heP, hne]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum : ∀ e : E, ∑ b : Bool, g e b =
      if e ∈ F then (p : ℝ≥0∞)
      else if e ∈ P then ((1 - p : ℝ≥0) : ℝ≥0∞)
      else 1 := by
    intro e
    by_cases heF : e ∈ F
    · simp [g, heF]
    · by_cases heP : e ∈ P
      · simp [g, heF, heP]
      · simp only [g, heF, heP, ite_false, Fintype.sum_bool, bernoulliPMF_true,
          bernoulliPMF_false]
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
  simp_rw [hsum]
  calc
    ∏ e : E, (if e ∈ F then (p : ℝ≥0∞) else if e ∈ P then ((1 - p : ℝ≥0) : ℝ≥0∞) else 1)
        = ∏ e ∈ F ∪ P,
            (if e ∈ F then (p : ℝ≥0∞) else if e ∈ P then ((1 - p : ℝ≥0) : ℝ≥0∞) else 1) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_
          simp only [Finset.mem_union, not_or] at he
          simp [he.1, he.2]
    _ = (∏ e ∈ F,
          (if e ∈ F then (p : ℝ≥0∞) else if e ∈ P then ((1 - p : ℝ≥0) : ℝ≥0∞) else 1)) *
        (∏ e ∈ P,
          (if e ∈ F then (p : ℝ≥0∞) else if e ∈ P then ((1 - p : ℝ≥0) : ℝ≥0∞) else 1)) :=
      Finset.prod_union hdisj
    _ = (∏ _e ∈ F, (p : ℝ≥0∞)) * (∏ _e ∈ P, ((1 - p : ℝ≥0) : ℝ≥0∞)) := by
      congr 1
      · refine Finset.prod_congr rfl fun e he => by simp [he]
      · refine Finset.prod_congr rfl fun e he => ?_
        have heF : e ∉ F := Finset.disjoint_right.mp hdisj he
        simp [heF, he]
    _ = (p : ℝ≥0∞) ^ F.card * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ P.card := by
      simp [Finset.prod_const]

/-- Monotonicity of the single-sample covering probability when `|F| ≤ f` and `|P| ≤ L`. -/
theorem edgeRemovalPMF_cover_prob_ge {E : Type*} [Fintype E] {f L : ℕ} (hf : 1 ≤ f) (hL : 1 ≤ L)
    {F P : Finset E} (hdisj : Disjoint F P) (hFf : F.card ≤ f) (hPL : P.card ≤ L) :
    ENNReal.ofReal (optimalSuccessProb f L) ≤
      (edgeRemovalPMF E (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)).toOuterMeasure
        {ω : E → Bool | (∀ e ∈ F, ω e = true) ∧ (∀ e ∈ P, ω e = false)} := by
  rw [edgeRemovalPMF_cover_prob _ _ hdisj]
  have hp_le : (optimalRemovalProb f L : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr (optimalRemovalProb_le_one f L)
  have h1p_le : ((1 - optimalRemovalProb f L : ℝ≥0) : ℝ≥0∞) ≤ 1 :=
    ENNReal.coe_le_one_iff.mpr tsub_le_self
  have hpowF : (optimalRemovalProb f L : ℝ≥0∞) ^ f ≤
      (optimalRemovalProb f L : ℝ≥0∞) ^ F.card :=
    pow_le_pow_right_of_le_one' hp_le hFf
  have hpowP : ((1 - optimalRemovalProb f L : ℝ≥0) : ℝ≥0∞) ^ L ≤
      ((1 - optimalRemovalProb f L : ℝ≥0) : ℝ≥0∞) ^ P.card :=
    pow_le_pow_right_of_le_one' h1p_le hPL
  have heq : ENNReal.ofReal (optimalSuccessProb f L) =
      (optimalRemovalProb f L : ℝ≥0∞) ^ f * ((1 - optimalRemovalProb f L : ℝ≥0) : ℝ≥0∞) ^ L := by
    rw [← optimalRemovalProb_pow_eq hf hL]
    have h1 : 1 - (optimalRemovalProb f L : ℝ) = ((1 - optimalRemovalProb f L : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub (optimalRemovalProb_le_one f L), NNReal.coe_one]
    rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  rw [heq]
  exact mul_le_mul' hpowF hpowP

/-- Under `k` independent draws `Cslib.Probability.PMF.iid μ k`, the probability that none of the
`k` draws falls in an event `A` equals `(μ.toOuterMeasure Aᶜ) ^ k`. -/
theorem iid_forall_notMem_toOuterMeasure {α : Type*} (μ : PMF α) (A : Set α) :
    ∀ k : ℕ, (Cslib.Probability.PMF.iid μ k).toOuterMeasure {v : Fin k → α | ∀ i, v i ∉ A} =
      (μ.toOuterMeasure Aᶜ) ^ k
  | 0 => by
    simp only [Cslib.Probability.PMF.iid, pow_zero]
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | k + 1 => by
    classical
    have hstep : Cslib.Probability.PMF.iid μ (k + 1) =
        μ.bind (fun a => (Cslib.Probability.PMF.iid μ k).map (Fin.cons a)) := rfl
    rw [hstep, PMF.toOuterMeasure_bind_apply]
    have hinner : ∀ a : α,
        ((Cslib.Probability.PMF.iid μ k).map (Fin.cons a)).toOuterMeasure
          {v : Fin (k + 1) → α | ∀ i, v i ∉ A} =
          if a ∈ Aᶜ then (μ.toOuterMeasure Aᶜ) ^ k else 0 := by
      intro a
      rw [PMF.toOuterMeasure_map_apply]
      by_cases ha : a ∈ Aᶜ
      · simp only [ha, ite_true]
        have hpre : Fin.cons a ⁻¹' {v : Fin (k + 1) → α | ∀ i, v i ∉ A} =
            {w : Fin k → α | ∀ i, w i ∉ A} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ]
          exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
        rw [hpre, iid_forall_notMem_toOuterMeasure μ A k]
      · simp only [ha, ite_false]
        have hpre : Fin.cons a ⁻¹' {v : Fin (k + 1) → α | ∀ i, v i ∉ A} = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          exact ha (h 0)
        rw [hpre]
        simp
    simp_rw [hinner]
    have hmul : ∀ a : α,
        μ a * (if a ∈ Aᶜ then (μ.toOuterMeasure Aᶜ) ^ k else 0) =
          (Aᶜ.indicator μ a) * (μ.toOuterMeasure Aᶜ) ^ k := by
      intro a
      by_cases ha : a ∈ Aᶜ <;> simp [ha]
    simp_rw [hmul, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, pow_succ']

/-- Counting bound on edge-failure sets of size at most `f`: if `|E| ≤ n ^ 2` and `n ≥ 2`,
then `n ^ 2 * |{F : Finset E | F.card ≤ f}| ≤ n ^ (2 * f + 3)`. -/
theorem card_triples_le_pow {E : Type*} [Fintype E] {n f : ℕ}
    (hn : 2 ≤ n) (hE : Fintype.card E ≤ n ^ 2) :
    n ^ 2 * (Finset.univ.filter fun F : Finset E => F.card ≤ f).card ≤ n ^ (2 * f + 3) := by
  classical
  have hsub_le : (Finset.univ.filter fun F : Finset E => F.card ≤ f).card ≤ 2 * (n ^ 2) ^ f := by
    by_cases hm : Fintype.card E ≤ 1
    · have hcard1 : (Finset.univ.filter fun F : Finset E => F.card ≤ f).card ≤
          (Finset.univ : Finset (Finset E)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hcard2 : (Finset.univ : Finset (Finset E)).card = 2 ^ Fintype.card E := by
        rw [Finset.card_univ, Fintype.card_finset]
      have h2m : 2 ^ Fintype.card E ≤ 2 := by
        calc 2 ^ Fintype.card E ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hm
          _ = 2 := by norm_num
      have hnf : 1 ≤ (n ^ 2) ^ f := Nat.one_le_pow f (n ^ 2) (by positivity)
      omega
    · have hm2 : 2 ≤ Fintype.card E := by omega
      have hdecomp : (Finset.univ.filter fun F : Finset E => F.card ≤ f) =
          (Finset.range (f + 1)).biUnion
            (fun j => Finset.powersetCard j (Finset.univ : Finset E)) := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun h => ⟨F.card, by omega, rfl⟩, fun ⟨j, hj, hcard⟩ => by omega⟩
      have hsum_choose : (Finset.univ.filter fun F : Finset E => F.card ≤ f).card ≤
          ∑ j ∈ Finset.range (f + 1), (Fintype.card E).choose j := by
        rw [hdecomp]
        calc
          ((Finset.range (f + 1)).biUnion
              (fun j => Finset.powersetCard j (Finset.univ : Finset E))).card
              ≤ ∑ j ∈ Finset.range (f + 1),
                  (Finset.powersetCard j (Finset.univ : Finset E)).card :=
            Finset.card_biUnion_le
          _ = ∑ j ∈ Finset.range (f + 1), (Fintype.card E).choose j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_powersetCard, Finset.card_univ]
      have hchoose_le : ∀ j, (Fintype.card E).choose j ≤ (Fintype.card E) ^ j := fun j => by
        have h1 : (Fintype.card E).choose j ≤ (Fintype.card E).descFactorial j := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact Nat.div_le_self _ _
        exact h1.trans (Nat.descFactorial_le_pow (Fintype.card E) j)
      have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (Fintype.card E) ^ j ≤
          2 * (Fintype.card E) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hstep : 2 * (Fintype.card E) ^ k ≤ (Fintype.card E) ^ (k + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ hm2
          omega
      calc
        (Finset.univ.filter fun F : Finset E => F.card ≤ f).card
            ≤ ∑ j ∈ Finset.range (f + 1), (Fintype.card E).choose j := hsum_choose
        _ ≤ ∑ j ∈ Finset.range (f + 1), (Fintype.card E) ^ j :=
          Finset.sum_le_sum fun j _ => hchoose_le j
        _ ≤ 2 * (Fintype.card E) ^ f := hgeom f
        _ ≤ 2 * (n ^ 2) ^ f := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hE f)
  calc
    n ^ 2 * (Finset.univ.filter fun F : Finset E => F.card ≤ f).card
        ≤ n ^ 2 * (2 * (n ^ 2) ^ f) := Nat.mul_le_mul_left _ hsub_le
    _ = 2 * n ^ (2 * f + 2) := by
      rw [← pow_mul]
      ring
    _ ≤ n * n ^ (2 * f + 2) := Nat.mul_le_mul_right _ hn
    _ = n ^ (2 * f + 3) := by rw [← pow_succ']

/-- The number of independent random spanning subgraphs sampled by the Section 2 algorithm to
achieve high probability `1 - n ^ (-c)`:
`k = ⌈(c + 2f + 3) · ln(n) · (L + f)^(L + f) / (f^f · L^L)⌉`. -/
noncomputable def rpcSampleCount (n L f : ℕ) (c : ℝ) : ℕ :=
  Nat.ceil ((c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) * optimalCoveringRatio L f)

/-- Explicit upper bound on `rpcSampleCount`: for `L, f ≥ 1`, `n ≥ 2`, and `c > 0`,
`rpcSampleCount n L f c ≤ (c + 6) · f · ln(n) · (L + f)^(L + f) / (f^f · L^L)`. -/
theorem rpcSampleCount_le {n L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (hn : 2 ≤ n)
    {c : ℝ} (hc : 0 < c) :
    (rpcSampleCount n L f c : ℝ) ≤
      (c + 6) * (f : ℝ) * Real.log (n : ℝ) * optimalCoveringRatio L f := by
  have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hlog2 : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ := by norm_num
    have h2 : 1 - (2 : ℝ)⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    linarith
  have hlogn : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hlog2.trans (Real.log_le_log (by norm_num) h2n)
  have hqpos : 0 < optimalSuccessProb f L := optimalSuccessProb_pos hf hL
  have hqle : optimalSuccessProb f L ≤ 1 / 4 := optimalSuccessProb_le_quarter hf hL
  have hrat_pos : 0 < optimalCoveringRatio L f := optimalCoveringRatio_pos hL hf
  have h1_le : (1 : ℝ) ≤ (f : ℝ) * Real.log (n : ℝ) * optimalCoveringRatio L f := by
    rw [optimalCoveringRatio_eq_inv]
    have h4 : (4 : ℝ) ≤ (optimalSuccessProb f L)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hqpos]
      linarith
    have hprod : (1 / 4 : ℝ) ≤ (f : ℝ) * Real.log (n : ℝ) := by nlinarith
    nlinarith
  have hceil : (rpcSampleCount n L f c : ℝ) <
      (c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) * optimalCoveringRatio L f + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlin : (c + 2 * (f : ℝ) + 3) ≤ (c + 5) * (f : ℝ) := by nlinarith
  have hmul : (c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) * optimalCoveringRatio L f ≤
      (c + 5) * (f : ℝ) * Real.log (n : ℝ) * optimalCoveringRatio L f := by
    have hnonneg : 0 ≤ Real.log (n : ℝ) * optimalCoveringRatio L f := by positivity
    nlinarith
  linarith

/-- Core failure-probability upper bound for independent edge sampling: given a finite index set
`I` of cardinality at most `n ^ (2f + 3)`, where each `x ∈ I` specifies disjoint sets `F x, P x`
with `|F x| ≤ f` and `|P x| ≤ L`, sampling `k = rpcSampleCount n L f c` independent edge-removal
vectors fails to cover all `x ∈ I` with probability at most `n ^ (-c)`. -/
theorem abstract_sampling_failure_prob_le {E ι : Type*} [Fintype E]
    (I : Finset ι) (F P : ι → Finset E)
    {n L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (hI : I.card ≤ n ^ (2 * f + 3))
    (hdisj : ∀ x ∈ I, Disjoint (F x) (P x))
    (hF : ∀ x ∈ I, (F x).card ≤ f)
    (hP : ∀ x ∈ I, (P x).card ≤ L) :
    let k := rpcSampleCount n L f c
    let μ := Cslib.Probability.PMF.iid
      (edgeRemovalPMF E (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)) k
    (μ.toOuterMeasure
      (⋃ x ∈ I, {v : Fin k → E → Bool |
        ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))})).toReal ≤
      (n : ℝ) ^ (-c) := by
  intro k μ
  let base := edgeRemovalPMF E (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)
  have hqpos : 0 < optimalSuccessProb f L := optimalSuccessProb_pos hf hL
  have hqle1 : optimalSuccessProb f L ≤ 1 := by
    linarith [optimalSuccessProb_le_quarter hf hL]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsingle : ∀ x ∈ I,
      μ.toOuterMeasure {v : Fin k → E → Bool |
        ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))} ≤
        ENNReal.ofReal (Real.exp (-optimalSuccessProb f L * (k : ℝ))) := by
    intro x hx
    let A : Set (E → Bool) := {ω | (∀ e ∈ F x, ω e = true) ∧ (∀ e ∈ P x, ω e = false)}
    have hcov : ENNReal.ofReal (optimalSuccessProb f L) ≤ base.toOuterMeasure A :=
      edgeRemovalPMF_cover_prob_ge hf hL (hdisj x hx) (hF x hx) (hP x hx)
    have hcompl : base.toOuterMeasure Aᶜ ≤ ENNReal.ofReal (1 - optimalSuccessProb f L) := by
      calc
        base.toOuterMeasure Aᶜ ≤ 1 - ENNReal.ofReal (optimalSuccessProb f L) :=
          Cslib.Probability.PMF.toOuterMeasure_compl_le_one_sub base A hcov
        _ = ENNReal.ofReal (1 - optimalSuccessProb f L) := by
          rw [ENNReal.ofReal_sub 1 (le_of_lt hqpos), ENNReal.ofReal_one]
    have hiid : μ.toOuterMeasure {v : Fin k → E → Bool | ∀ i, v i ∉ A} =
        (base.toOuterMeasure Aᶜ) ^ k :=
      iid_forall_notMem_toOuterMeasure base A k
    calc
      μ.toOuterMeasure {v : Fin k → E → Bool | ∀ i, v i ∉ A}
          = (base.toOuterMeasure Aᶜ) ^ k := hiid
      _ ≤ (ENNReal.ofReal (1 - optimalSuccessProb f L)) ^ k :=
        pow_le_pow_left' hcompl k
      _ = ENNReal.ofReal ((1 - optimalSuccessProb f L) ^ k) :=
        (ENNReal.ofReal_pow (by linarith) k).symm
      _ ≤ ENNReal.ofReal (Real.exp (-optimalSuccessProb f L * (k : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (1 - optimalSuccessProb f L) ^ k ≤
            (Real.exp (-optimalSuccessProb f L)) ^ k :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) k
        rw [← Real.exp_nat_mul, mul_comm (k : ℝ)] at h1
        exact h1
  have hunion : μ.toOuterMeasure
      (⋃ x ∈ I, {v : Fin k → E → Bool |
        ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))}) ≤
      (I.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-optimalSuccessProb f L * (k : ℝ))) := by
    calc
      μ.toOuterMeasure
          (⋃ x ∈ I, {v : Fin k → E → Bool |
            ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))})
          ≤ ∑ x ∈ I, μ.toOuterMeasure {v : Fin k → E → Bool |
              ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))} :=
        MeasureTheory.measure_biUnion_finset_le I _
      _ ≤ ∑ _x ∈ I, ENNReal.ofReal (Real.exp (-optimalSuccessProb f L * (k : ℝ))) :=
        Finset.sum_le_sum hsingle
      _ = (I.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-optimalSuccessProb f L * (k : ℝ))) := by
        simp [Finset.sum_const]
  have hrhs_ne_top :
      (I.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-optimalSuccessProb f L * (k : ℝ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have htoReal : (μ.toOuterMeasure
      (⋃ x ∈ I, {v : Fin k → E → Bool |
        ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))})).toReal ≤
      (I.card : ℝ) * Real.exp (-optimalSuccessProb f L * (k : ℝ)) := by
    have h := ENNReal.toReal_mono hrhs_ne_top hunion
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
  have hk_ge : (c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) ≤ optimalSuccessProb f L * (k : ℝ) := by
    have hceil : (c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) * optimalCoveringRatio L f ≤ (k : ℝ) :=
      Nat.le_ceil _
    rw [optimalCoveringRatio_eq_inv] at hceil
    have hmul := mul_le_mul_of_nonneg_left hceil (le_of_lt hqpos)
    have hcancel : optimalSuccessProb f L *
        ((c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) * (optimalSuccessProb f L)⁻¹) =
        (c + 2 * (f : ℝ) + 3) * Real.log (n : ℝ) := by
      field_simp [ne_of_gt hqpos]
    linarith
  have hexp_le : Real.exp (-optimalSuccessProb f L * (k : ℝ)) ≤
      (n : ℝ) ^ (-(c + 2 * (f : ℝ) + 3)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    linarith
  have hI_real : (I.card : ℝ) ≤ (n : ℝ) ^ (2 * f + 3) := by exact_mod_cast hI
  calc
    (μ.toOuterMeasure
        (⋃ x ∈ I, {v : Fin k → E → Bool |
          ∀ i, ¬ ((∀ e ∈ F x, v i e = true) ∧ (∀ e ∈ P x, v i e = false))})).toReal
        ≤ (I.card : ℝ) * Real.exp (-optimalSuccessProb f L * (k : ℝ)) := htoReal
    _ ≤ (n : ℝ) ^ (2 * f + 3) * (n : ℝ) ^ (-(c + 2 * (f : ℝ) + 3)) :=
      mul_le_mul hI_real hexp_le (Real.exp_nonneg _) (by positivity)
    _ = (n : ℝ) ^ ((2 * f + 3 : ℕ) : ℝ) * (n : ℝ) ^ (-(c + 2 * (f : ℝ) + 3)) := by
      rw [Real.rpow_natCast]
    _ = (n : ℝ) ^ (((2 * f + 3 : ℕ) : ℝ) + (-(c + 2 * (f : ℝ) + 3))) :=
      (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (-c) := by
      congr 1
      push_cast
      ring

end AbstractSampling

section DirectedUpperBound

/-- The spanning subgraph of `G` obtained by removing every edge `e` with `ω e = true`. -/
@[expose] def subgraphOfRemoval {V : Type*} (G : WeightedDigraph V) (ω : V × V → Bool) :
    Digraph V where
  Adj u v := G.Adj u v ∧ ω (u, v) = false

/-- Every subgraph produced by `subgraphOfRemoval` is a spanning subgraph of `G`. -/
theorem subgraphOfRemoval_le {V : Type*} (G : WeightedDigraph V) (ω : V × V → Bool) :
    subgraphOfRemoval G ω ≤ G.toDigraph :=
  fun _ _ h => h.1

/-- Single-subgraph sampling distribution of the Section 2 randomized algorithm: remove each edge
independently with probability `f / (f + L)`. -/
noncomputable def sampleSubgraph {V : Type*} [Fintype V] (G : WeightedDigraph V) (f L : ℕ) :
    PMF (Digraph V) :=
  (edgeRemovalPMF (V × V) (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)).map
    (subgraphOfRemoval G)

/-- Convert a `k`-tuple of subgraphs into a finite family (`Finset`) of size at most `k`. -/
noncomputable def tupleToFamily {α : Type*} {k : ℕ} (H : Fin k → α) : Finset α := by
  classical
  exact Finset.image H Finset.univ

/-- The Section 2 randomized algorithm for weighted directed graphs: independently sample `k`
spanning subgraphs using `sampleSubgraph G f L` and output the resulting family. -/
noncomputable def randomizedRPC {V : Type*} [Fintype V] (G : WeightedDigraph V) (L f k : ℕ) :
    PMF (Finset (Digraph V)) :=
  (Cslib.Probability.PMF.iid (sampleSubgraph G f L) k).map tupleToFamily

/-- Every family in the support of `randomizedRPC G L f k` consists of spanning subgraphs of `G`
and has covering value at most `k`. -/
theorem randomizedRPC_support_props {V : Type*} [Fintype V] (G : WeightedDigraph V)
    (L f k : ℕ) {𝒢 : Finset (Digraph V)} (h𝒢 : 𝒢 ∈ (randomizedRPC G L f k).support) :
    (∀ H ∈ 𝒢, H ≤ G.toDigraph) ∧ 𝒢.card ≤ k := by
  classical
  simp only [randomizedRPC, PMF.mem_support_map_iff, Cslib.Probability.PMF.mem_support_iid_iff,
    sampleSubgraph] at h𝒢
  obtain ⟨H, hHsupp, rfl⟩ := h𝒢
  constructor
  · intro K hK
    simp only [tupleToFamily, Finset.mem_image, Finset.mem_univ, true_and] at hK
    obtain ⟨i, rfl⟩ := hK
    obtain ⟨ω, _, hω⟩ := hHsupp i
    rw [← hω]
    exact subgraphOfRemoval_le G ω
  · calc
      (tupleToFamily H).card ≤ (Finset.univ : Finset (Fin k)).card := by
        simpa [tupleToFamily] using Finset.card_image_le (f := H) (s := Finset.univ)
      _ = k := by simp

/-- **Theorem 2:** For positive integers `f, L`, any finite weighted directed
graph `G` on `n ≥ 2` vertices, and any high-probability exponent `c > 0`, the randomized algorithm
`randomizedRPC G L f k` with `k = rpcSampleCount n L f c` outputs a family `𝒢` of spanning
subgraphs of `G` such that:
1. the covering value satisfies
   `|𝒢| ≤ k ≤ (c + 6) · f · ln(n) · (L + f)^(L + f) / (f^f · L^L)`;
2. `𝒢` is an `(L, f)`-replacement path covering for `G` with probability at least `1 - n ^ (-c)`. -/
theorem upper_bound {V : Type*} [Fintype V] (G : WeightedDigraph V)
    {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (hn : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : 0 < c) :
    let k := rpcSampleCount (Fintype.card V) L f c
    let μ := randomizedRPC G L f k
    (k : ℝ) ≤
        (c + 6) * (f : ℝ) * Real.log (Fintype.card V : ℝ) * optimalCoveringRatio L f ∧
      (∀ 𝒢 ∈ μ.support, (∀ H ∈ 𝒢, H ≤ G.toDigraph) ∧ 𝒢.card ≤ k) ∧
      1 - (Fintype.card V : ℝ) ^ (-c) ≤ (μ.toOuterMeasure {𝒢 | IsRPC G L f 𝒢}).toReal := by
  classical
  intro k μ
  refine ⟨rpcSampleCount_le hL hf hn hc, fun 𝒢 h𝒢 => randomizedRPC_support_props G L f k h𝒢, ?_⟩
  let base := edgeRemovalPMF (V × V) (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)
  let ν := Cslib.Probability.PMF.iid base k
  let toFam : (Fin k → V × V → Bool) → Finset (Digraph V) :=
    fun v => tupleToFamily (fun i => subgraphOfRemoval G (v i))
  have hμ_eq : μ = ν.map toFam := by
    change (Cslib.Probability.PMF.iid (base.map (subgraphOfRemoval G)) k).map tupleToFamily = _
    rw [Cslib.Probability.PMF.iid_map, PMF.map_comp]
    rfl
  let smallF : Finset (Finset (V × V)) :=
    Finset.univ.filter (fun F : Finset (V × V) => F.card ≤ f)
  let allTriples : Finset (V × V × Finset (V × V)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ smallF)
  let hasRep : V × V × Finset (V × V) → Prop := fun x =>
    (∀ e ∈ x.2.2, G.Adj e.1 e.2) ∧
    ∃ p : DigraphPath (G.deleteEdges (x.2.2 : Set (V × V))).toDigraph x.1 x.2.1,
      IsShortestPath (G.deleteEdges (x.2.2 : Set (V × V))) x.1 x.2.1 p ∧ p.length ≤ L
  let I : Finset (V × V × Finset (V × V)) := allTriples.filter hasRep
  let chosenEdges : (V × V × Finset (V × V)) → Finset (V × V) := fun x =>
    if h : hasRep x then (pathEdges h.2.choose).toFinset else ∅
  have hdisj : ∀ x ∈ I, Disjoint x.2.2 (chosenEdges x) := by
    intro x hx
    have hrep : hasRep x := (Finset.mem_filter.mp hx).2
    simp only [chosenEdges, hrep, dite_true, Finset.disjoint_left]
    intro e heF heP
    rw [List.mem_toFinset] at heP
    have hadj := adj_of_mem_pathEdges heP
    exact hadj.2 heF
  have hFcard : ∀ x ∈ I, x.2.2.card ≤ f := by
    intro x hx
    have hmem : x ∈ allTriples := (Finset.mem_filter.mp hx).1
    exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2).2
  have hPcard : ∀ x ∈ I, (chosenEdges x).card ≤ L := by
    intro x hx
    have hrep : hasRep x := (Finset.mem_filter.mp hx).2
    simp only [chosenEdges, hrep, dite_true]
    calc
      (pathEdges hrep.2.choose).toFinset.card ≤ (pathEdges hrep.2.choose).length :=
        List.toFinset_card_le _
      _ = hrep.2.choose.length := length_pathEdges _
      _ ≤ L := hrep.2.choose_spec.2
  have hIcard : I.card ≤ (Fintype.card V) ^ (2 * f + 3) := by
    calc
      I.card ≤ allTriples.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card V * (Fintype.card V * smallF.card) := by
        simp [allTriples, Finset.card_product]
      _ = (Fintype.card V) ^ 2 * smallF.card := by ring
      _ ≤ (Fintype.card V) ^ (2 * f + 3) :=
        card_triples_le_pow hn (by simp [pow_two])
  let bad : Set (Fin k → V × V → Bool) :=
    ⋃ x ∈ I, {v : Fin k → V × V → Bool |
      ∀ i, ¬ ((∀ e ∈ x.2.2, v i e = true) ∧ (∀ e ∈ chosenEdges x, v i e = false))}
  have hgood_subset : badᶜ ⊆ toFam ⁻¹' {𝒢 | IsRPC G L f 𝒢} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [isRPC_iff_forall_exists_avoiding]
    refine ⟨?_, ?_⟩
    · intro H hH
      simp only [toFam, tupleToFamily, Finset.mem_image, Finset.mem_univ, true_and] at hH
      obtain ⟨i, rfl⟩ := hH
      exact subgraphOfRemoval_le G (v i)
    · intro F hFE hFf s t hst
      let x : V × V × Finset (V × V) := (s, t, F)
      have hxI : x ∈ I := by
        refine Finset.mem_filter.mpr ⟨?_, hFE, hst⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFf⟩⟩⟩
      have hnotbad : ¬ (∀ i, ¬ ((∀ e ∈ F, v i e = true) ∧
          (∀ e ∈ chosenEdges x, v i e = false))) := by
        intro hall
        exact hv (Set.mem_biUnion hxI hall)
      push Not at hnotbad
      obtain ⟨i, hFtrue, hPfalse⟩ := hnotbad
      have hrep : hasRep x := ⟨hFE, hst⟩
      refine ⟨subgraphOfRemoval G (v i), ?_, ?_, hrep.2.choose, hrep.2.choose_spec.1,
        hrep.2.choose_spec.2, ?_⟩
      · simp only [toFam, tupleToFamily, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, rfl⟩
      · intro e heF hadj
        have hfalse : v i e = false := hadj.2
        have htrue : v i e = true := hFtrue e heF
        simp [htrue] at hfalse
      · intro e heP
        have hadjG : G.Adj e.1 e.2 := (adj_of_mem_pathEdges heP).1
        have heC : e ∈ chosenEdges x := by
          simp only [chosenEdges, hrep, dite_true, List.mem_toFinset]
          exact heP
        exact ⟨hadjG, hPfalse e heC⟩
  have hfail : (ν.toOuterMeasure bad).toReal ≤ (Fintype.card V : ℝ) ^ (-c) :=
    abstract_sampling_failure_prob_le I (fun x => x.2.2) chosenEdges hL hf hn hc
      hIcard hdisj hFcard hPcard
  have hcomp : (ν.toOuterMeasure badᶜ).toReal ≤
      (μ.toOuterMeasure {𝒢 | IsRPC G L f 𝒢}).toReal := by
    rw [hμ_eq, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top ν _)
      (ν.toOuterMeasure.mono hgood_subset)
  have hsum1 : (ν.toOuterMeasure bad).toReal + (ν.toOuterMeasure badᶜ).toReal = 1 :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν bad
  linarith

/-- Deterministic existence corollary of Theorem 2: every finite weighted
directed graph `G` on `n ≥ 2` vertices admits an `(L, f)`-replacement path covering of covering
value at most `7 · f · ln(n) · (L + f)^(L + f) / (f^f · L^L)`. -/
theorem exists_rpc_upper_bound {V : Type*} [Fintype V] (G : WeightedDigraph V)
    {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (hn : 2 ≤ Fintype.card V) :
    ∃ 𝒢 : Finset (Digraph V), IsRPC G L f 𝒢 ∧
      (𝒢.card : ℝ) ≤
        7 * (f : ℝ) * Real.log (Fintype.card V : ℝ) * optimalCoveringRatio L f := by
  have hup := upper_bound G hL hf hn (c := 1) one_pos
  obtain ⟨hk, hsupp, hprob⟩ := hup
  have hpos : 0 < ((randomizedRPC G L f (rpcSampleCount (Fintype.card V) L f 1)).toOuterMeasure
      {𝒢 | IsRPC G L f 𝒢}).toReal := by
    have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hinv : (Fintype.card V : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  obtain ⟨𝒢, h𝒢rpc, h𝒢supp⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
  refine ⟨𝒢, h𝒢rpc, ?_⟩
  have hcard : (𝒢.card : ℝ) ≤ (rpcSampleCount (Fintype.card V) L f 1 : ℝ) := by
    exact_mod_cast (hsupp 𝒢 h𝒢supp).2
  linarith

/-- Single-path sampling remark (Section 1, p. 4): for any fixed hop-short replacement path `p`
avoiding `F` (`|F| ≤ f`, `p.length ≤ L`), a single draw of `sampleSubgraph G f L` covers `p`
while avoiding `F` with probability at least `q = f^f · L^L / (f + L)^(f + L)`. -/
theorem single_sample_cover_prob_ge {V : Type*} [Fintype V] (G : WeightedDigraph V)
    {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f)
    {F : Finset (V × V)} (hFf : F.card ≤ f)
    {s t : V} (p : DigraphPath (G.deleteEdges (F : Set (V × V))).toDigraph s t)
    (hplen : p.length ≤ L) :
    optimalSuccessProb f L ≤
      ((sampleSubgraph G f L).toOuterMeasure
        {H : Digraph V | (∀ e ∈ F, ¬ H.Adj e.1 e.2) ∧
          ∀ e ∈ pathEdges p, H.Adj e.1 e.2}).toReal := by
  classical
  let P : Finset (V × V) := (pathEdges p).toFinset
  have hdisj : Disjoint F P := by
    rw [Finset.disjoint_left]
    intro e heF heP
    rw [List.mem_toFinset] at heP
    exact (adj_of_mem_pathEdges heP).2 heF
  have hPL : P.card ≤ L :=
    (List.toFinset_card_le _).trans (by rw [length_pathEdges]; exact hplen)
  have hsub : {ω : V × V → Bool | (∀ e ∈ F, ω e = true) ∧ (∀ e ∈ P, ω e = false)} ⊆
      subgraphOfRemoval G ⁻¹'
        {H : Digraph V | (∀ e ∈ F, ¬ H.Adj e.1 e.2) ∧ ∀ e ∈ pathEdges p, H.Adj e.1 e.2} := by
    rintro ω ⟨hF, hP⟩
    refine ⟨fun e heF hadj => ?_, fun e heP => ?_⟩
    · have h1 : ω e = true := hF e heF
      have h2 : ω e = false := hadj.2
      simp [h1] at h2
    · exact ⟨(adj_of_mem_pathEdges heP).1, hP e (List.mem_toFinset.mpr heP)⟩
  let base := edgeRemovalPMF (V × V) (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)
  have hle : ENNReal.ofReal (optimalSuccessProb f L) ≤
      (sampleSubgraph G f L).toOuterMeasure
        {H : Digraph V | (∀ e ∈ F, ¬ H.Adj e.1 e.2) ∧ ∀ e ∈ pathEdges p, H.Adj e.1 e.2} := by
    rw [sampleSubgraph, PMF.toOuterMeasure_map_apply]
    exact (edgeRemovalPMF_cover_prob_ge hf hL hdisj hFf hPL).trans
      (base.toOuterMeasure.mono hsub)
  have h := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle
  rwa [ENNReal.toReal_ofReal (le_of_lt (optimalSuccessProb_pos hf hL))] at h

end DirectedUpperBound

section UndirectedUpperBound

/-- Spanning undirected subgraph of `G` obtained by removing each edge `e` with `ω e = true`. -/
@[expose] def simpleSubgraphOfRemoval {V : Type*} (G : WeightedSimpleGraph V)
    (ω : Sym2 V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ω s(u, v) = false
  symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- Every subgraph produced by `simpleSubgraphOfRemoval` is a spanning subgraph of `G`. -/
theorem simpleSubgraphOfRemoval_le {V : Type*} (G : WeightedSimpleGraph V) (ω : Sym2 V → Bool) :
    simpleSubgraphOfRemoval G ω ≤ G.toSimpleGraph :=
  fun _ _ h => h.1

/-- Single-subgraph sampling distribution for undirected weighted simple graphs. -/
noncomputable def sampleSimpleSubgraph {V : Type*} [Fintype V] (G : WeightedSimpleGraph V)
    (f L : ℕ) : PMF (SimpleGraph V) :=
  let _ : Fintype (Sym2 V) := Fintype.ofFinite (Sym2 V)
  (edgeRemovalPMF (Sym2 V) (optimalRemovalProb f L) (optimalRemovalProb_le_one f L)).map
    (simpleSubgraphOfRemoval G)

/-- Randomized RPC algorithm for undirected weighted simple graphs. -/
noncomputable def randomizedSimpleRPC {V : Type*} [Fintype V] (G : WeightedSimpleGraph V)
    (L f k : ℕ) : PMF (Finset (SimpleGraph V)) :=
  (Cslib.Probability.PMF.iid (sampleSimpleSubgraph G f L) k).map tupleToFamily

/-- **Theorem 2 (`\label{thm:upper}`, undirected graphs):** For positive integers `f, L`, any
finite undirected weighted simple graph `G` on `n ≥ 2` vertices, and any `c > 0`, sampling
`k = rpcSampleCount n L f c` independent subgraphs via `randomizedSimpleRPC G L f k` produces an
undirected `(L, f)`-RPC with probability at least `1 - n ^ (-c)` and covering value at most
`(c + 6) · f · ln(n) · (L + f)^(L + f) / (f^f · L^L)`. -/
theorem upper_bound_undirected {V : Type*} [Fintype V] (G : WeightedSimpleGraph V)
    {L f : ℕ} (hL : 1 ≤ L) (hf : 1 ≤ f) (hn : 2 ≤ Fintype.card V)
    {c : ℝ} (hc : 0 < c) :
    let k := rpcSampleCount (Fintype.card V) L f c
    let μ := randomizedSimpleRPC G L f k
    (k : ℝ) ≤
        (c + 6) * (f : ℝ) * Real.log (Fintype.card V : ℝ) * optimalCoveringRatio L f ∧
      (∀ 𝒢 ∈ μ.support, (∀ H ∈ 𝒢, H ≤ G.toSimpleGraph) ∧ 𝒢.card ≤ k) ∧
      1 - (Fintype.card V : ℝ) ^ (-c) ≤
        (μ.toOuterMeasure {𝒢 | IsSimpleRPC G L f 𝒢}).toReal := by
  classical
  intro k μ
  let instSym : Fintype (Sym2 V) := Fintype.ofFinite (Sym2 V)
  have hsupp : ∀ 𝒢 ∈ μ.support, (∀ H ∈ 𝒢, H ≤ G.toSimpleGraph) ∧ 𝒢.card ≤ k := by
    intro 𝒢 h𝒢
    simp only [μ, randomizedSimpleRPC, PMF.mem_support_map_iff,
      Cslib.Probability.PMF.mem_support_iid_iff, sampleSimpleSubgraph] at h𝒢
    obtain ⟨H, hHsupp, rfl⟩ := h𝒢
    refine ⟨?_, ?_⟩
    · intro K hK
      simp only [tupleToFamily, Finset.mem_image, Finset.mem_univ, true_and] at hK
      obtain ⟨i, rfl⟩ := hK
      obtain ⟨ω, _, hω⟩ := hHsupp i
      rw [← hω]
      exact simpleSubgraphOfRemoval_le G ω
    · calc
        (tupleToFamily H).card ≤ (Finset.univ : Finset (Fin k)).card := by
          simpa [tupleToFamily] using Finset.card_image_le (f := H) (s := Finset.univ)
        _ = k := by simp
  refine ⟨rpcSampleCount_le hL hf hn hc, hsupp, ?_⟩
  let base := @edgeRemovalPMF (Sym2 V) instSym (optimalRemovalProb f L)
    (optimalRemovalProb_le_one f L)
  let ν := Cslib.Probability.PMF.iid base k
  let toFam : (Fin k → Sym2 V → Bool) → Finset (SimpleGraph V) :=
    fun v => tupleToFamily (fun i => simpleSubgraphOfRemoval G (v i))
  have hμ_eq : μ = ν.map toFam := by
    change (Cslib.Probability.PMF.iid (base.map (simpleSubgraphOfRemoval G)) k).map
      tupleToFamily = _
    rw [Cslib.Probability.PMF.iid_map, PMF.map_comp]
    rfl
  let smallF : Finset (Finset (Sym2 V)) :=
    Finset.univ.filter (fun F : Finset (Sym2 V) => F.card ≤ f)
  let allTriples : Finset (V × V × Finset (Sym2 V)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ smallF)
  let hasRep : V × V × Finset (Sym2 V) → Prop := fun x =>
    (∀ e ∈ x.2.2, e ∈ G.edgeSet) ∧
    ∃ p : (G.deleteEdges (x.2.2 : Set (Sym2 V))).toSimpleGraph.Walk x.1 x.2.1,
      IsSimpleShortestPath (G.deleteEdges (x.2.2 : Set (Sym2 V))) x.1 x.2.1 p ∧ p.length ≤ L
  let I : Finset (V × V × Finset (Sym2 V)) := allTriples.filter hasRep
  let chosenEdges : (V × V × Finset (Sym2 V)) → Finset (Sym2 V) := fun x =>
    if h : hasRep x then h.2.choose.edges.toFinset else ∅
  have hdisj : ∀ x ∈ I, Disjoint x.2.2 (chosenEdges x) := by
    intro x hx
    have hrep : hasRep x := (Finset.mem_filter.mp hx).2
    simp only [chosenEdges, hrep, dite_true, Finset.disjoint_left]
    intro e heF heP
    rw [List.mem_toFinset] at heP
    have hadj := SimpleGraph.Walk.edges_subset_edgeSet hrep.2.choose heP
    induction e using Sym2.ind with
    | _ u v =>
      have : (G.deleteEdges (x.2.2 : Set (Sym2 V))).Adj u v := hadj
      exact (WeightedSimpleGraph.deleteEdges_adj G _ u v).mp this |>.2 heF
  have hFcard : ∀ x ∈ I, x.2.2.card ≤ f := by
    intro x hx
    have hmem : x ∈ allTriples := (Finset.mem_filter.mp hx).1
    exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2).2
  have hPcard : ∀ x ∈ I, (chosenEdges x).card ≤ L := by
    intro x hx
    have hrep : hasRep x := (Finset.mem_filter.mp hx).2
    simp only [chosenEdges, hrep, dite_true]
    calc
      hrep.2.choose.edges.toFinset.card ≤ hrep.2.choose.edges.length :=
        List.toFinset_card_le _
      _ = hrep.2.choose.length := SimpleGraph.Walk.length_edges _
      _ ≤ L := hrep.2.choose_spec.2
  have hSym2Card : @Fintype.card (Sym2 V) instSym ≤ (Fintype.card V) ^ 2 := by
    have hcard_eq : @Fintype.card (Sym2 V) instSym = (Fintype.card V + 1).choose 2 := by
      have h1 : @Fintype.card (Sym2 V) instSym = @Fintype.card (Sym2 V) Sym2.instFintype :=
        @Fintype.card_congr _ _ instSym Sym2.instFintype (Equiv.refl _)
      rw [h1]
      exact Sym2.card (α := V)
    have hchoose : (Fintype.card V + 1).choose 2 =
        Fintype.card V * (Fintype.card V + 1) / 2 := by
      rw [Nat.choose_two_right]
      simp [mul_comm]
    rw [hcard_eq, hchoose]
    have hle : Fintype.card V * (Fintype.card V + 1) ≤ 2 * (Fintype.card V) ^ 2 := by
      nlinarith
    omega
  have hIcard : I.card ≤ (Fintype.card V) ^ (2 * f + 3) := by
    calc
      I.card ≤ allTriples.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card V * (Fintype.card V * smallF.card) := by
        simp [allTriples, Finset.card_product]
      _ = (Fintype.card V) ^ 2 * smallF.card := by ring
      _ ≤ (Fintype.card V) ^ (2 * f + 3) := by
        have h := @card_triples_le_pow (Sym2 V) instSym (Fintype.card V) f hn hSym2Card
        have hsmall : smallF.card =
            (@Finset.univ (Finset (Sym2 V)) (@Finset.fintype (Sym2 V) instSym) |>.filter
              (fun F : Finset (Sym2 V) => F.card ≤ f)).card := by
          congr 1
        rw [hsmall]
        exact h
  let bad : Set (Fin k → Sym2 V → Bool) :=
    ⋃ x ∈ I, {v : Fin k → Sym2 V → Bool |
      ∀ i, ¬ ((∀ e ∈ x.2.2, v i e = true) ∧ (∀ e ∈ chosenEdges x, v i e = false))}
  have hgood_subset : badᶜ ⊆ toFam ⁻¹' {𝒢 | IsSimpleRPC G L f 𝒢} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [isSimpleRPC_iff_forall_exists_avoiding]
    refine ⟨?_, ?_⟩
    · intro H hH
      simp only [toFam, tupleToFamily, Finset.mem_image, Finset.mem_univ, true_and] at hH
      obtain ⟨i, rfl⟩ := hH
      exact simpleSubgraphOfRemoval_le G (v i)
    · intro F hFE hFf s t hst
      let x : V × V × Finset (Sym2 V) := (s, t, F)
      have hxI : x ∈ I := by
        refine Finset.mem_filter.mpr ⟨?_, hFE, hst⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFf⟩⟩⟩
      have hnotbad : ¬ (∀ i, ¬ ((∀ e ∈ F, v i e = true) ∧
          (∀ e ∈ chosenEdges x, v i e = false))) := fun hall => hv (Set.mem_biUnion hxI hall)
      push Not at hnotbad
      obtain ⟨i, hFtrue, hPfalse⟩ := hnotbad
      have hrep : hasRep x := ⟨hFE, hst⟩
      refine ⟨simpleSubgraphOfRemoval G (v i), ?_, ?_, hrep.2.choose, hrep.2.choose_spec.1,
        hrep.2.choose_spec.2, ?_⟩
      · simp only [toFam, tupleToFamily, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, rfl⟩
      · intro e heF heH
        induction e using Sym2.ind with
        | _ a b =>
          have h1 : v i s(a, b) = true := hFtrue s(a, b) heF
          have h2 : v i s(a, b) = false := heH.2
          simp [h1] at h2
      · intro e heP
        have hadj := SimpleGraph.Walk.edges_subset_edgeSet hrep.2.choose heP
        have heC : e ∈ chosenEdges x := by
          simp only [chosenEdges, hrep, dite_true, List.mem_toFinset]
          exact heP
        induction e using Sym2.ind with
        | _ a b =>
          exact ⟨((WeightedSimpleGraph.deleteEdges_adj G _ a b).mp hadj).1, hPfalse s(a, b) heC⟩
  have hfail : (ν.toOuterMeasure bad).toReal ≤ (Fintype.card V : ℝ) ^ (-c) :=
    @abstract_sampling_failure_prob_le (Sym2 V) _ instSym I (fun x => x.2.2) chosenEdges
      (Fintype.card V) L f hL hf hn c hc hIcard hdisj hFcard hPcard
  have hcomp : (ν.toOuterMeasure badᶜ).toReal ≤
      (μ.toOuterMeasure {𝒢 | IsSimpleRPC G L f 𝒢}).toReal := by
    rw [hμ_eq, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top ν _)
      (ν.toOuterMeasure.mono hgood_subset)
  have hsum1 : (ν.toOuterMeasure bad).toReal + (ν.toOuterMeasure badᶜ).toReal = 1 :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν bad
  linarith

end UndirectedUpperBound

end Papers.arxiv_2608_07124
