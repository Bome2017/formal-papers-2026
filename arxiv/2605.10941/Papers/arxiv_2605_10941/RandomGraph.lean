module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2605_10941.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density Properties of Random Graphs (Section 3)

This module formalizes Section 3 (`sec-RandomGraph.tex`) of de Rezende, Engström, Ghannane,
Janett, and Riazanov, *Average-Case Hardness of Binary-Encoded Clique in Proof and Communication
Complexity* (`arXiv:2605.10941`).

## Main definitions

* `Papers.arxiv_2605_10941.IsAlmostComplete` (`def:neighbor-dense`): literal one-sided
  `s`-almost-completeness of a `k`-block graph.
* `Papers.arxiv_2605_10941.IsSymAlmostComplete`: the sharp symmetric repair of
  `def:neighbor-dense` bounding non-neighbors in both coordinate halves (`X` and `Y`), required by
  Sections 4 and 6.
* `Papers.arxiv_2605_10941.HasBoundedCommonNeighbors` (`def:common-neighbor`):
  `(α, β, R)`-bounded common neighborhoods.

## Main results

* `Papers.arxiv_2605_10941.kPartiteErdosRenyi_prob_not_symAlmostComplete_le` and
  `Papers.arxiv_2605_10941.lemma_probability_concentrates` (`lemma:probability-concentrates`):
  random `k`-partite graphs `G ~ G(2^(2h), p, k)` are a.a.s. symmetrically
  `max(2√n(1-p), 9e² log(kn))`-almost-complete (with explicit failure probability `≤ 2 / n^(3/2)`).
* `Papers.arxiv_2605_10941.not_lemma_neighbor_concentrates_delta_zero`: compiling counterexample
  showing that literal `lemma:neigbor-concentrates` fails at the boundary `δ = 0` (e.g., `k = 2`,
  `p = 1/n`, where the probability of `(p, β, 1)`-bounded common neighbors tends to `0`).
* `Papers.arxiv_2605_10941.kPartiteErdosRenyi_prob_not_boundedCommonNeighbors_le` and
  `Papers.arxiv_2605_10941.lemma_neighbor_concentrates` (`lemma:neigbor-concentrates`, repaired
  to `0 < δ < 1`): random `k`-partite graphs `G ~ G(2^b, p, k)` a.a.s. have `(p, β, n^δ)`-bounded
  common neighborhoods.
* `Papers.arxiv_2605_10941.erdosRenyi_prob_hasClique_le`: first-moment upper bound on the
  probability that `G(V, p)` contains a `k`-clique, establishing a.a.s. unsatisfiability in the
  dense regimes of Section 1.
-/

public section

namespace Papers.arxiv_2605_10941

open Finset Filter Topology Cslib.Probability

/-! ### Definitions 3.1 and 3.3 -/

section DensityDefs

/-- Literal Definition 3.1 (`def:neighbor-dense`, `sec-RandomGraph.tex:9-13`): a graph `G` over
`k` blocks of size `n = 2 ^ (2 * h)` is `s`-almost-complete if for every `i ≠ j` and
`x_i, y_i, x_j : Fin h → Bool`, at most `s` choices of `y_j : Fin h → Bool` are non-adjacent to
`(i, (x_i, y_i))`. -/
def IsAlmostComplete {k h : ℕ} (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))) (s : ℝ) : Prop :=
  by
    classical
    exact ∀ (i j : Fin k), i ≠ j → ∀ (x_i y_i x_j : Fin h → Bool),
      ((Finset.univ.filter fun y_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s

/-- Symmetric `s`-almost-completeness (sharp repair of `def:neighbor-dense`): bounds non-neighbors
both when fixing `(x_i, y_i, x_j)` and varying `y_j`, and when fixing `(x_i, y_i, y_j)` and
varying `x_j`. -/
def IsSymAlmostComplete {k h : ℕ}
    (G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))) (s : ℝ) : Prop :=
  by
    classical
    exact IsAlmostComplete G s ∧
      ∀ (i j : Fin k), i ≠ j → ∀ (x_i y_i y_j : Fin h → Bool),
        ((Finset.univ.filter fun x_j : Fin h → Bool ↦
          ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s

/-- Extract the right-slice non-neighbor bound from `IsAlmostComplete`. -/
theorem IsAlmostComplete.card_nonAdj_right_le {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hG : IsAlmostComplete G s) {i j : Fin k} (hij : i ≠ j)
    (x_i y_i x_j : Fin h → Bool)
    [DecidablePred fun y_j : Fin h → Bool ↦
      ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)] :
    ((Finset.univ.filter fun y_j : Fin h → Bool ↦
      ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s := by
  classical
  convert hG i j hij x_i y_i x_j

/-- Construct `IsAlmostComplete` from any decidable filter bound. -/
theorem isAlmostComplete_of_card_le {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hbound : ∀ (i j : Fin k), i ≠ j → ∀ (x_i y_i x_j : Fin h → Bool),
      ∀ [DecidablePred fun y_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)],
      ((Finset.univ.filter fun y_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s) :
    IsAlmostComplete G s := by
  classical
  intro i j hij x_i y_i x_j
  exact hbound i j hij x_i y_i x_j

/-- Symmetric `s`-almost-completeness implies literal `s`-almost-completeness. -/
theorem IsSymAlmostComplete.toIsAlmostComplete {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ} (hG : IsSymAlmostComplete G s) :
    IsAlmostComplete G s := hG.1

/-- Extract the left-slice non-neighbor bound from `IsSymAlmostComplete`. -/
theorem IsSymAlmostComplete.card_nonAdj_left_le {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hG : IsSymAlmostComplete G s) {i j : Fin k} (hij : i ≠ j)
    (x_i y_i y_j : Fin h → Bool)
    [DecidablePred fun x_j : Fin h → Bool ↦
      ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)] :
    ((Finset.univ.filter fun x_j : Fin h → Bool ↦
      ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s := by
  classical
  convert hG.2 i j hij x_i y_i y_j

/-- Construct `IsSymAlmostComplete` from any decidable filter bounds in both directions. -/
theorem isSymAlmostComplete_of_card_le {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hright : ∀ (i j : Fin k), i ≠ j → ∀ (x_i y_i x_j : Fin h → Bool),
      ∀ [DecidablePred fun y_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)],
      ((Finset.univ.filter fun y_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s)
    (hleft : ∀ (i j : Fin k), i ≠ j → ∀ (x_i y_i y_j : Fin h → Bool),
      ∀ [DecidablePred fun x_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)],
      ((Finset.univ.filter fun x_j : Fin h → Bool ↦
        ¬ G.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card : ℝ) ≤ s) :
    IsSymAlmostComplete G s := by
  classical
  exact ⟨fun i j hij x_i y_i x_j ↦ hright i j hij x_i y_i x_j,
         fun i j hij x_i y_i y_j ↦ hleft i j hij x_i y_i y_j⟩

/-- `IsSymAlmostComplete` is monotone in `s`. -/
theorem IsSymAlmostComplete.mono {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s s' : ℝ}
    (hG : IsSymAlmostComplete G s) (hs : s ≤ s') : IsSymAlmostComplete G s' := by
  classical
  exact ⟨fun i j hij x_i y_i x_j ↦ (hG.1 i j hij x_i y_i x_j).trans hs,
         fun i j hij x_i y_i y_j ↦ (hG.2 i j hij x_i y_i y_j).trans hs⟩

/-- Definition 3.3 (`def:common-neighbor`, `sec-RandomGraph.tex:60-64`): a graph `G` over `k`
blocks of size `n = 2 ^ b` has `(α, β, R)`-bounded common neighborhoods if every `S ⊆ V(G)` of
size at most `R` and every block `i ∉ B(S)` satisfies
`|(commonNeighborhood G S i).card - α ^ |S| * n| ≤ β * α ^ |S| * n`. -/
def HasBoundedCommonNeighbors {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (α β R : ℝ) : Prop :=
  ∀ (S : Finset (Fin k × (Fin b → Bool))), (S.card : ℝ) ≤ R →
    ∀ (i : Fin k), i ∉ blockOfSet S →
      |((commonNeighborhood G S i).card : ℝ) - α ^ S.card * (2 ^ b : ℝ)| ≤
        β * (α ^ S.card * (2 ^ b : ℝ))

/-- Lower bound extracted from `HasBoundedCommonNeighbors`. -/
theorem HasBoundedCommonNeighbors.card_ge {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} {α β R : ℝ}
    (hG : HasBoundedCommonNeighbors G α β R)
    {S : Finset (Fin k × (Fin b → Bool))} (hS : (S.card : ℝ) ≤ R)
    {i : Fin k} (hi : i ∉ blockOfSet S) :
    (1 - β) * (α ^ S.card * (2 ^ b : ℝ)) ≤ ((commonNeighborhood G S i).card : ℝ) := by
  have h := (abs_sub_le_iff.1 (hG S hS i hi)).2
  linarith

/-- Upper bound extracted from `HasBoundedCommonNeighbors`. -/
theorem HasBoundedCommonNeighbors.card_le {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} {α β R : ℝ}
    (hG : HasBoundedCommonNeighbors G α β R)
    {S : Finset (Fin k × (Fin b → Bool))} (hS : (S.card : ℝ) ≤ R)
    {i : Fin k} (hi : i ∉ blockOfSet S) :
    ((commonNeighborhood G S i).card : ℝ) ≤ (1 + β) * (α ^ S.card * (2 ^ b : ℝ)) := by
  have h := (abs_sub_le_iff.1 (hG S hS i hi)).1
  linarith

/-- Monotonicity of `HasBoundedCommonNeighbors` in `R` (smaller `R` is weaker). -/
theorem HasBoundedCommonNeighbors.mono_R {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} {α β R R' : ℝ}
    (hG : HasBoundedCommonNeighbors G α β R) (hR : R' ≤ R) :
    HasBoundedCommonNeighbors G α β R' :=
  fun S hS i hi ↦ hG S (hS.trans hR) i hi

end DensityDefs

/-! ### Helper Inequalities for Binomial & Exponential Tails -/

section HelperBounds

/-- For every `t : ℕ` with `1 ≤ t` and `m : ℕ`, `(m.choose t : ℝ) ≤ (e * m / t) ^ t`. -/
private theorem choose_le_exp_mul_div_pow (m t : ℕ) (ht : 1 ≤ t) :
    (m.choose t : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (t : ℝ)) ^ t := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have h1 : (m.choose t : ℝ) * (t.factorial : ℝ) ≤ (m : ℝ) ^ t := by
    have hnat : m.choose t * t.factorial ≤ m ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m t
    exact_mod_cast hnat
  have h2 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp (t : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) by positivity) (t + 1)
    have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.2 (Nat.lt_succ_self t)
    have hterm := Finset.single_le_sum (f := fun j ↦ (t : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) hmem
    exact hterm.trans hsum
  have hexp : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h2
  have h3 : (m.choose t : ℝ) ≤ (m : ℝ) ^ t / (t.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).2 h1
  calc (m.choose t : ℝ) ≤ (m : ℝ) ^ t / (t.factorial : ℝ) := h3
    _ = ((m : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by
        rw [div_pow]; field_simp [ne_of_gt htpos]
    _ ≤ ((m : ℝ) / (t : ℝ)) ^ t * (Real.exp 1) ^ t := by gcongr
    _ = (Real.exp 1 * (m : ℝ) / (t : ℝ)) ^ t := by
        rw [← mul_pow]; congr 1; ring

/-- For `x < 1`, `exp (-x / (1 - x)) ≤ 1 - x`. -/
private theorem exp_neg_div_one_sub_le {x : ℝ} (hx1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hpos : 0 < 1 - x := sub_pos.2 hx1
  have h1 : 1 + x / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    linarith [Real.add_one_le_exp (x / (1 - x))]
  have h2 : 1 + x / (1 - x) = (1 - x)⁻¹ := by
    field_simp [ne_of_gt hpos]; ring
  rw [h2] at h1
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (inv_pos.2 hpos) h1
  simpa using hinv

/-- `Real.exp (16 / 15 : ℝ) ≤ 3`. -/
private theorem exp_sixteen_div_fifteen_le_three : Real.exp (16 / 15 : ℝ) ≤ 3 := by
  have hsplit : (16 / 15 : ℝ) = 1 + 1 / 15 := by norm_num
  rw [hsplit, Real.exp_add]
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
    have hlow : (14 / 15 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 15 : ℝ))
      linarith
    rw [Real.exp_neg] at hlow
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 14 / 15) hlow
    simpa [inv_inv] using hinv
  have hpos1 : (0 : ℝ) ≤ Real.exp 1 := by positivity
  nlinarith

/-- For `t : ℕ`, `p : unitInterval`, and `ι` finite, if `ω` is sampled from i.i.d. `bernoulliPMF p`
on `ι`, the probability that at least `t` coordinates are `false` is at most
`(Fintype.card ι).choose t * (1 - p) ^ t`. -/
private theorem pi_bernoulli_false_count_ge_le {ι : Type*} [Fintype ι]
    (p : unitInterval) (t : ℕ) :
    ((Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliPMF p).toOuterMeasure
      {ω | t ≤ (Finset.univ.filter fun a : ι ↦ ω a = false).card}).toReal ≤
      ((Fintype.card ι).choose t : ℝ) * (1 - (p : ℝ)) ^ t := by
  classical
  let μ := Cslib.Probability.PMF.pi fun _ : ι ↦ bernoulliPMF p
  let sub : Set (ι → Bool) := {ω | t ≤ (Finset.univ.filter fun a : ι ↦ ω a = false).card}
  have hcov : sub ⊆ ⋃ S ∈ Finset.powersetCard t (Finset.univ : Finset ι),
      {ω : ι → Bool | ∀ a ∈ S, ω a = false} := by
    intro ω hω
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hω
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩, fun a ha ↦ ?_⟩
    exact (Finset.mem_filter.1 (hSsub ha)).2
  have hmon := μ.toOuterMeasure.mono hcov
  have hunion : μ.toOuterMeasure
      (⋃ S ∈ Finset.powersetCard t (Finset.univ : Finset ι),
        {ω : ι → Bool | ∀ a ∈ S, ω a = false}) ≤
      ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset ι),
        μ.toOuterMeasure {ω : ι → Bool | ∀ a ∈ S, ω a = false} :=
    MeasureTheory.measure_biUnion_finset_le _ _
  have hterm : ∀ S ∈ Finset.powersetCard t (Finset.univ : Finset ι),
      μ.toOuterMeasure {ω : ι → Bool | ∀ a ∈ S, ω a = false} =
        (ENNReal.ofReal (1 - (p : ℝ))) ^ t := by
    intro S hS
    have hScard : S.card = t := (Finset.mem_powersetCard.1 hS).2
    have hset : {ω : ι → Bool | ∀ a ∈ S, ω a = false} =
        {ω : ι → Bool | ∀ a : ι, ω a ∈ if a ∈ S then ({false} : Set Bool) else Set.univ} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h a; split_ifs with ha
        · exact h a ha
        · trivial
      · intro h a ha
        simpa [ha] using h a
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
    have hprod : (∏ a : ι, (bernoulliPMF p).toOuterMeasure
        (if a ∈ S then ({false} : Set Bool) else Set.univ)) =
        ∏ a ∈ S, (bernoulliPMF p).toOuterMeasure ({false} : Set Bool) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun a ha ↦ by simp [ha]
      · intro a _ ha
        simp only [ha, ↓reduceIte]
        rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_bool]
        simp only [Set.indicator_univ, bernoulliPMF_true, bernoulliPMF_false]
        rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 p.2.2)]
        simp
    rw [hprod]
    have hsingle : (bernoulliPMF p).toOuterMeasure ({false} : Set Bool) =
        ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [PMF.toOuterMeasure_apply_singleton, bernoulliPMF_false]
    simp [hsingle, hScard]
  have hle_enn : μ.toOuterMeasure sub ≤
      ENNReal.ofReal (((Fintype.card ι).choose t : ℝ) * (1 - (p : ℝ)) ^ t) := by
    calc μ.toOuterMeasure sub
        ≤ ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset ι),
            μ.toOuterMeasure {ω : ι → Bool | ∀ a ∈ S, ω a = false} := hmon.trans hunion
      _ = ∑ _S ∈ Finset.powersetCard t (Finset.univ : Finset ι),
            (ENNReal.ofReal (1 - (p : ℝ))) ^ t := Finset.sum_congr rfl hterm
      _ = ((Finset.powersetCard t (Finset.univ : Finset ι)).card : ENNReal) *
            (ENNReal.ofReal (1 - (p : ℝ))) ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((Fintype.card ι).choose t : ℝ) * (1 - (p : ℝ)) ^ t) := by
            rw [Finset.card_powersetCard, Finset.card_univ, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast, ENNReal.ofReal_pow (sub_nonneg.2 p.2.2)]
  calc (μ.toOuterMeasure sub).toReal
      ≤ (ENNReal.ofReal (((Fintype.card ι).choose t : ℝ) * (1 - (p : ℝ)) ^ t)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = ((Fintype.card ι).choose t : ℝ) * (1 - (p : ℝ)) ^ t :=
        ENNReal.toReal_ofReal (by have := p.2.2; positivity)

end HelperBounds

/-! ### Lemma 3.2 (`lemma:probability-concentrates`) -/

section LemmaProbabilityConcentrates

/-- Single-slice non-edge tail probability for `m = 2 ^ h` independent edges with survival
probability `p`. -/
private theorem single_slice_nonedge_tail {k h : ℕ} (hk : 2 ≤ k) (hh : 1 ≤ h)
    (p : unitInterval) :
    let n : ℝ := (2 ^ (2 * h) : ℝ)
    let m : ℝ := (2 ^ h : ℝ)
    let s : ℝ := max (2 * m * (1 - (p : ℝ))) (9 * Real.exp 2 * Real.log ((k : ℝ) * n))
    ((Cslib.Probability.PMF.pi fun _ : Fin h → Bool ↦ bernoulliPMF p).toOuterMeasure
      {ω | s < ((Finset.univ.filter fun u : Fin h → Bool ↦ ω u = false).card : ℝ)}).toReal ≤
      1 / ((k : ℝ) * n) ^ 3 := by
  intro n m s
  let μ := Cslib.Probability.PMF.pi fun _ : Fin h → Bool ↦ bernoulliPMF p
  have hcard : Fintype.card (Fin h → Bool) = 2 ^ h := by simp
  have hm_pos : 0 < m := by positivity
  have hn_pos : 0 < n := by positivity
  have hkn_ge : (8 : ℝ) ≤ (k : ℝ) * n := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hn4 : (4 : ℝ) ≤ n := by
      dsimp only [n]
      have h4 : (4 : ℕ) ≤ 2 ^ (2 * h) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h4
    nlinarith
  have hlog_pos : 0 < Real.log ((k : ℝ) * n) := Real.log_pos (by linarith)
  have hkn_pos : 0 < (k : ℝ) * n := by linarith
  by_cases hp : (p : ℝ) ≤ 1 - 9 * Real.log ((k : ℝ) * n) / m
  · -- Case 1: Chernoff upper bound with `δ = 1`.
    have hmean_ge : 9 * Real.log ((k : ℝ) * n) ≤ m * (1 - (p : ℝ)) := by
      have h1 : 9 * Real.log ((k : ℝ) * n) / m ≤ 1 - (p : ℝ) := by linarith
      have h2 := (div_le_iff₀ hm_pos).1 h1
      linarith
    have hmean_eq : (∑ _u : Fin h → Bool, ∑ b : Bool,
        (bernoulliPMF p b).toReal * if !b then (1 : ℝ) else 0) = m * (1 - (p : ℝ)) := by
      simp [m, p.2.2]; ring
    have hsub : {ω : (Fin h → Bool) → Bool |
        s < ((Finset.univ.filter fun u ↦ ω u = false).card : ℝ)} ⊆
        {ω : (Fin h → Bool) → Bool |
          (1 + 1) * (m * (1 - (p : ℝ))) ≤
            ∑ u : Fin h → Bool, if !(ω u) then (1 : ℝ) else 0} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hs1 : 2 * m * (1 - (p : ℝ)) ≤ s := le_max_left _ _
      have hsum : (∑ u : Fin h → Bool, if !(ω u) then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun u ↦ ω u = false).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        cases ω u <;> simp
      rw [hsum]
      linarith
    have hch := chernoff_upper (fun _ : Fin h → Bool ↦ bernoulliPMF p)
      (fun _ b ↦ !b) (δ := 1) (by norm_num) (by norm_num)
    dsimp only at hch
    rw [hmean_eq] at hch
    have hmon := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    refine (hmon.trans hch).trans ?_
    have hexp_le : Real.exp (-(m * (1 - (p : ℝ)) * 1 ^ 2 / 3)) ≤
        Real.exp (-(3 * Real.log ((k : ℝ) * n))) := by
      apply Real.exp_le_exp.2
      linarith
    refine hexp_le.trans ?_
    rw [Real.exp_neg, show (3 : ℝ) * Real.log ((k : ℝ) * n) =
        Real.log (((k : ℝ) * n) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hkn_pos 3), one_div]
  · -- Case 2: Naive union bound over `t`-element subsets.
    push Not at hp
    have h1mp : 1 - (p : ℝ) < 9 * Real.log ((k : ℝ) * n) / m := by linarith
    let t : ℕ := Nat.ceil (9 * Real.exp 2 * Real.log ((k : ℝ) * n))
    have ht_ge : 9 * Real.exp 2 * Real.log ((k : ℝ) * n) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_pos : 1 ≤ t := by
      have h0 : (0 : ℝ) < 9 * Real.exp 2 * Real.log ((k : ℝ) * n) := by positivity
      have : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le h0 ht_ge
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hsub : {ω : (Fin h → Bool) → Bool |
        s < ((Finset.univ.filter fun u ↦ ω u = false).card : ℝ)} ⊆
        {ω : (Fin h → Bool) → Bool |
          t ≤ (Finset.univ.filter fun u ↦ ω u = false).card} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hs2 : 9 * Real.exp 2 * Real.log ((k : ℝ) * n) ≤ s := le_max_right _ _
      exact Nat.ceil_le.2 (le_of_lt (lt_of_le_of_lt hs2 hω))
    have hmon := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    have hbin := pi_bernoulli_false_count_ge_le (ι := Fin h → Bool) p t
    rw [hcard] at hbin
    refine (hmon.trans hbin).trans ?_
    have hch_bd := choose_le_exp_mul_div_pow (2 ^ h) t ht_pos
    have h1mp_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
    have hpow_le : (1 - (p : ℝ)) ^ t ≤ (9 * Real.log ((k : ℝ) * n) / m) ^ t :=
      pow_le_pow_left₀ h1mp_nn (le_of_lt h1mp) t
    have hstep1 : (((2 ^ h).choose t : ℝ) * (1 - (p : ℝ)) ^ t) ≤
        (Real.exp 1 * m / (t : ℝ)) ^ t * (9 * Real.log ((k : ℝ) * n) / m) ^ t := by
      have hcast : ((2 ^ h : ℕ) : ℝ) = m := by simp [m]
      rw [hcast] at hch_bd
      exact mul_le_mul hch_bd hpow_le (by positivity) (by positivity)
    refine hstep1.trans ?_
    rw [← mul_pow]
    have hbase : Real.exp 1 * m / (t : ℝ) * (9 * Real.log ((k : ℝ) * n) / m) ≤
        Real.exp (-1) := by
      have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
      have hcancel : Real.exp 1 * m / (t : ℝ) * (9 * Real.log ((k : ℝ) * n) / m) =
          9 * Real.exp 1 * Real.log ((k : ℝ) * n) / (t : ℝ) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt ht_pos_r]
      rw [hcancel, div_le_iff₀ ht_pos_r]
      have hmul : Real.exp (-1) * (9 * Real.exp 2 * Real.log ((k : ℝ) * n)) =
          9 * Real.exp 1 * Real.log ((k : ℝ) * n) := by
        have h1 : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        calc Real.exp (-1) * (9 * Real.exp 2 * Real.log ((k : ℝ) * n))
            = 9 * (Real.exp (-1) * Real.exp 2) * Real.log ((k : ℝ) * n) := by ring
          _ = 9 * Real.exp 1 * Real.log ((k : ℝ) * n) := by rw [h1]
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left ht_ge (by positivity)
    have hpow2 : (Real.exp 1 * m / (t : ℝ) * (9 * Real.log ((k : ℝ) * n) / m)) ^ t ≤
        (Real.exp (-1)) ^ t :=
      pow_le_pow_left₀ (by positivity) hbase t
    refine hpow2.trans ?_
    rw [← Real.exp_nat_mul, mul_neg_one]
    have ht3 : 3 * Real.log ((k : ℝ) * n) ≤ (t : ℝ) := by
      have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      nlinarith
    have hexp3 : Real.exp (-(t : ℝ)) ≤ Real.exp (-(3 * Real.log ((k : ℝ) * n))) :=
      Real.exp_le_exp.2 (by linarith)
    refine hexp3.trans ?_
    rw [Real.exp_neg, show (3 : ℝ) * Real.log ((k : ℝ) * n) =
        Real.log (((k : ℝ) * n) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hkn_pos 3), one_div]

/-- Non-asymptotic failure probability bound for Lemma 3.2 (`lemma:probability-concentrates`):
for every `k : ℕ`, `1 ≤ h`, and `p : unitInterval`, a random `k`-partite graph
`G ~ G(2^(2h), p, k)` fails to be symmetrically `max(2√n(1-p), 9e² log(kn))`-almost-complete with
probability at most `2 / n^(3/2) = 2 / (2^h)^3`. -/
theorem kPartiteErdosRenyi_prob_not_symAlmostComplete_le (k h : ℕ) (hh : 1 ≤ h)
    (p : unitInterval) :
    let n : ℝ := (2 ^ (2 * h) : ℝ)
    let m : ℝ := (2 ^ h : ℝ)
    let s : ℝ := max (2 * m * (1 - (p : ℝ))) (9 * Real.exp 2 * Real.log ((k : ℝ) * n))
    ((kPartiteErdosRenyiPMF k (2 * h) p).toOuterMeasure
      {G | ¬ IsSymAlmostComplete G s}).toReal ≤ 2 / m ^ 3 := by
  classical
  intro n m s
  by_cases hk : k < 2
  · have hvac : ∀ G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)), IsSymAlmostComplete G s := by
      intro G
      refine ⟨fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
              fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩
    have hemp : {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool)) | ¬ IsSymAlmostComplete G s} =
        ∅ := by
      ext G; simp [hvac G]
    rw [hemp]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  push Not at hk
  let V := Fin k × (Fin (2 * h) → Bool)
  let μ := edgeCoinsPMF V p
  -- Index all bad slice events by direction, block pair, and fixed half-coordinates.
  let Idx := Bool × Fin k × Fin k × (Fin h → Bool) × (Fin h → Bool) × (Fin h → Bool)
  let badSlice : Idx → Set (EdgeSlot V → Bool) := fun q ↦
    match q with
    | (false, i, j, x_i, y_i, x_j) =>
      if hij : i ≠ j then
        {ω | s < ((Finset.univ.filter fun y_j : Fin h → Bool ↦
          ω (mkEdgeSlot (show mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j y_j from
            fun heq ↦ hij (congrArg Prod.fst heq))) = false).card : ℝ)}
      else ∅
    | (true, i, j, x_i, y_i, y_j) =>
      if hij : i ≠ j then
        {ω | s < ((Finset.univ.filter fun x_j : Fin h → Bool ↦
          ω (mkEdgeSlot (show mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j y_j from
            fun heq ↦ hij (congrArg Prod.fst heq))) = false).card : ℝ)}
      else ∅
  have hpre : (fun ω : EdgeSlot V → Bool ↦ graphOfEdgeCoins ω ⊓ completeKPartite k (2 * h)) ⁻¹'
      {G | ¬ IsSymAlmostComplete G s} ⊆ ⋃ q : Idx, badSlice q := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsSymAlmostComplete, IsAlmostComplete,
      not_and_or, not_forall, not_le] at hω
    rw [Set.mem_iUnion]
    rcases hω with ⟨i, j, hij, x_i, y_i, x_j, hlt⟩ | ⟨i, j, hij, x_i, y_i, y_j, hlt⟩
    · refine ⟨(false, i, j, x_i, y_i, x_j), ?_⟩
      dsimp only [badSlice]
      rw [dite_eq_left hij]
      simp only [Set.mem_ofPred_eq]
      have hfeq : (Finset.univ.filter fun y_j : Fin h → Bool ↦
            ω (mkEdgeSlot (show mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j y_j from
              fun heq ↦ hij (congrArg Prod.fst heq))) = false) =
          (Finset.univ.filter fun y_j : Fin h → Bool ↦
            ¬ (graphOfEdgeCoins ω ⊓ completeKPartite k (2 * h)).Adj
              (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) := by
        refine Finset.filter_congr fun y_j _ ↦ ?_
        have hne : mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j y_j :=
          fun heq ↦ hij (congrArg Prod.fst heq)
        have hadj : (graphOfEdgeCoins ω ⊓ completeKPartite k (2 * h)).Adj
            (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j) ↔
            ω (mkEdgeSlot hne) = true := by
          rw [SimpleGraph.inf_adj, graphOfEdgeCoins_adj_iff ω hne]
          simp [hij]
        rw [hadj, Bool.not_eq_true]
      rw [hfeq]
      convert hlt
    · refine ⟨(true, i, j, x_i, y_i, y_j), ?_⟩
      dsimp only [badSlice]
      rw [dite_eq_left hij]
      simp only [Set.mem_ofPred_eq]
      have hfeq : (Finset.univ.filter fun x_j : Fin h → Bool ↦
            ω (mkEdgeSlot (show mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j y_j from
              fun heq ↦ hij (congrArg Prod.fst heq))) = false) =
          (Finset.univ.filter fun x_j : Fin h → Bool ↦
            ¬ (graphOfEdgeCoins ω ⊓ completeKPartite k (2 * h)).Adj
              (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) := by
        refine Finset.filter_congr fun x_j _ ↦ ?_
        have hne : mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j y_j :=
          fun heq ↦ hij (congrArg Prod.fst heq)
        have hadj : (graphOfEdgeCoins ω ⊓ completeKPartite k (2 * h)).Adj
            (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j) ↔
            ω (mkEdgeSlot hne) = true := by
          rw [SimpleGraph.inf_adj, graphOfEdgeCoins_adj_iff ω hne]
          simp [hij]
        rw [hadj, Bool.not_eq_true]
      rw [hfeq]
      convert hlt
  have hsingle : ∀ q : Idx, (μ.toOuterMeasure (badSlice q)).toReal ≤ 1 / ((k : ℝ) * n) ^ 3 := by
    intro q
    rcases q with ⟨dir, i, j, x_i, y_i, z_j⟩
    cases dir
    · by_cases hij : i ≠ j
      · let emb : (Fin h → Bool) → EdgeSlot V := fun y_j ↦
          mkEdgeSlot (show mkHalfVertex i x_i y_i ≠ mkHalfVertex j z_j y_j from
            fun heq ↦ hij (congrArg Prod.fst heq))
        have hemb : Function.Injective emb := by
          intro y₁ y₂ heq
          have hsym : s(mkHalfVertex i x_i y_i, mkHalfVertex j z_j y₁) =
              s(mkHalfVertex i x_i y_i, mkHalfVertex j z_j y₂) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · have hpair : (splitHalfEquiv h).symm (z_j, y₁) = (splitHalfEquiv h).symm (z_j, y₂) :=
              congrArg Prod.snd h2
            exact congrArg Prod.snd ((splitHalfEquiv h).symm.injective hpair)
          · exact absurd (congrArg Prod.fst h1) hij
        have hmap : μ.map (fun ω y_j ↦ ω (emb y_j)) =
            Cslib.Probability.PMF.pi fun _ : Fin h → Bool ↦ bernoulliPMF p :=
          edgeCoinsPMF_map_comp_injective p hemb
        have hbad : badSlice (false, i, j, x_i, y_i, z_j) =
            (fun ω y_j ↦ ω (emb y_j)) ⁻¹'
              {w | s < ((Finset.univ.filter fun u : Fin h → Bool ↦ w u = false).card : ℝ)} := by
          ext ω; simp [badSlice, hij, emb]
        rw [hbad, ← PMF.toOuterMeasure_map_apply, hmap]
        exact single_slice_nonedge_tail hk hh p
      · simp only [badSlice, hij, ↓reduceDIte, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
    · by_cases hij : i ≠ j
      · let emb : (Fin h → Bool) → EdgeSlot V := fun x_j ↦
          mkEdgeSlot (show mkHalfVertex i x_i y_i ≠ mkHalfVertex j x_j z_j from
            fun heq ↦ hij (congrArg Prod.fst heq))
        have hemb : Function.Injective emb := by
          intro x₁ x₂ heq
          have hsym : s(mkHalfVertex i x_i y_i, mkHalfVertex j x₁ z_j) =
              s(mkHalfVertex i x_i y_i, mkHalfVertex j x₂ z_j) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · have hpair : (splitHalfEquiv h).symm (x₁, z_j) = (splitHalfEquiv h).symm (x₂, z_j) :=
              congrArg Prod.snd h2
            exact congrArg Prod.fst ((splitHalfEquiv h).symm.injective hpair)
          · exact absurd (congrArg Prod.fst h1) hij
        have hmap : μ.map (fun ω x_j ↦ ω (emb x_j)) =
            Cslib.Probability.PMF.pi fun _ : Fin h → Bool ↦ bernoulliPMF p :=
          edgeCoinsPMF_map_comp_injective p hemb
        have hbad : badSlice (true, i, j, x_i, y_i, z_j) =
            (fun ω x_j ↦ ω (emb x_j)) ⁻¹'
              {w | s < ((Finset.univ.filter fun u : Fin h → Bool ↦ w u = false).card : ℝ)} := by
          ext ω; simp [badSlice, hij, emb]
        rw [hbad, ← PMF.toOuterMeasure_map_apply, hmap]
        exact single_slice_nonedge_tail hk hh p
      · simp only [badSlice, hij, ↓reduceDIte, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
  rw [kPartiteErdosRenyiPMF_eq_map, PMF.toOuterMeasure_map_apply]
  have hunion : μ.toOuterMeasure (⋃ q : Idx, badSlice q) ≤
      ∑ q : Idx, μ.toOuterMeasure (badSlice q) := by
    have h1 := MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure)
      (Finset.univ : Finset Idx) badSlice
    simpa only [Finset.mem_univ, Set.iUnion_true] using h1
  have hle_real : (μ.toOuterMeasure
      ((fun ω ↦ graphOfEdgeCoins ω ⊓ completeKPartite k (2 * h)) ⁻¹'
        {G | ¬ IsSymAlmostComplete G s})).toReal ≤
      ∑ q : Idx, (μ.toOuterMeasure (badSlice q)).toReal := by
    have hfin : ∑ q : Idx, μ.toOuterMeasure (badSlice q) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun q _ ↦ PMF.toOuterMeasure_ne_top μ (badSlice q)
    calc (μ.toOuterMeasure _).toReal
        ≤ (μ.toOuterMeasure (⋃ q : Idx, badSlice q)).toReal :=
          ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hpre)
      _ ≤ (∑ q : Idx, μ.toOuterMeasure (badSlice q)).toReal :=
          ENNReal.toReal_mono hfin hunion
      _ = ∑ q : Idx, (μ.toOuterMeasure (badSlice q)).toReal :=
          ENNReal.toReal_sum fun q _ ↦ PMF.toOuterMeasure_ne_top μ (badSlice q)
  refine hle_real.trans ?_
  have hsum_le : (∑ q : Idx, (μ.toOuterMeasure (badSlice q)).toReal) ≤
      (Fintype.card Idx : ℝ) * (1 / ((k : ℝ) * n) ^ 3) := by
    calc ∑ q : Idx, (μ.toOuterMeasure (badSlice q)).toReal
        ≤ ∑ _q : Idx, (1 / ((k : ℝ) * n) ^ 3) := Finset.sum_le_sum fun q _ ↦ hsingle q
      _ = (Fintype.card Idx : ℝ) * (1 / ((k : ℝ) * n) ^ 3) := by simp
  refine hsum_le.trans ?_
  have hcardIdx : (Fintype.card Idx : ℝ) = 2 * (k : ℝ) ^ 2 * m ^ 3 := by
    have hnat : Fintype.card Idx = 2 * k ^ 2 * (2 ^ h) ^ 3 := by
      simp [Idx]; ring
    dsimp only [m]
    exact_mod_cast hnat
  have hn_eq : n = m ^ 2 := by
    simp only [n, m, ← pow_mul, mul_comm 2 h]
  rw [hcardIdx, hn_eq]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hmpos : (0 : ℝ) < m := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hsimp : 2 * (k : ℝ) ^ 2 * m ^ 3 * (1 / ((k : ℝ) * m ^ 2) ^ 3) =
      2 / ((k : ℝ) * m ^ 3) := by
    field_simp [ne_of_gt hkpos, ne_of_gt hmpos]
  rw [hsimp]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [pow_pos hmpos 3])

/-- **Lemma 3.2 (`lemma:probability-concentrates`, `sec-RandomGraph.tex:16-19`)**:
For any sequences `k : ℕ → ℕ` and `p : ℕ → unitInterval`, a random `k`-partite graph
`G ~ G(2^(2h), p h, k h)` is asymptotically almost surely (as `h → ∞`) symmetrically
`max(2√n(1-p), 9e² log(kn))`-almost-complete. -/
theorem lemma_probability_concentrates (k : ℕ → ℕ) (p : ℕ → unitInterval) :
    Tendsto (fun h : ℕ ↦
      let n : ℝ := (2 ^ (2 * h) : ℝ)
      let m : ℝ := (2 ^ h : ℝ)
      let s : ℝ := max (2 * m * (1 - (p h : ℝ))) (9 * Real.exp 2 * Real.log ((k h : ℝ) * n))
      ((kPartiteErdosRenyiPMF (k h) (2 * h) (p h)).toOuterMeasure
        {G | IsSymAlmostComplete G s}).toReal) atTop (nhds 1) := by
  have hlim : Tendsto (fun h : ℕ ↦ (1 : ℝ) - 2 / ((2 ^ h : ℝ) ^ 3)) atTop (nhds 1) := by
    have h0 : Tendsto (fun h : ℕ ↦ (2 : ℝ) / ((2 ^ h : ℝ) ^ 3)) atTop (nhds 0) := by
      have hpow : Tendsto (fun h : ℕ ↦ ((8 : ℝ) ^ h)) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have heq : (fun h : ℕ ↦ (2 : ℝ) / ((2 ^ h : ℝ) ^ 3)) =
          fun h : ℕ ↦ 2 / (8 : ℝ) ^ h := by
        funext h; congr 1
        rw [← pow_mul, mul_comm h 3, pow_mul]; norm_num
      rw [heq]
      exact tendsto_const_nhds.div_atTop hpow
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with h hh
    dsimp only
    set n : ℝ := (2 ^ (2 * h) : ℝ)
    set m : ℝ := (2 ^ h : ℝ)
    set s : ℝ := max (2 * m * (1 - (p h : ℝ))) (9 * Real.exp 2 * Real.log ((k h : ℝ) * n))
    set μ := kPartiteErdosRenyiPMF (k h) (2 * h) (p h)
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {G | IsSymAlmostComplete G s}
    change (μ.toOuterMeasure {G | IsSymAlmostComplete G s}).toReal +
      (μ.toOuterMeasure {G | ¬ IsSymAlmostComplete G s}).toReal = 1 at hcompl
    have hbd := kPartiteErdosRenyi_prob_not_symAlmostComplete_le (k h) h hh (p h)
    linarith
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

end LemmaProbabilityConcentrates

/-! ### Counterexample to Literal Lemma 3.4 at `δ = 0` and Repaired Lemma 3.4 (`0 < δ < 1`) -/

section LemmaNeighborConcentrates

/-- **Counterexample to literal Lemma 3.4 (`lemma:neigbor-concentrates`,
`sec-RandomGraph.tex:68-71`) at `δ = 0`**: when `δ = 0`, `k = 2`, `p(n) = 1/n ≥ 1 - n^0 = 0`, and
`β(n) = √(18 log(2n) / n)`, the probability that `G ~ G(n, 1/n, 2)` has
`(p, β, n^0)`-bounded common neighborhoods tends to `0` (not `1`) as `n = 2^b → ∞`. -/
theorem not_lemma_neighbor_concentrates_delta_zero :
    let p : ℕ → unitInterval := fun b ↦ ⟨1 / (2 ^ b : ℝ), by positivity, by
      have : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact div_le_one_of_le₀ this (by positivity)⟩
    let β : ℕ → ℝ := fun b ↦ Real.sqrt (18 * Real.log (2 * (2 ^ b : ℝ)) / (2 ^ b : ℝ))
    Tendsto (fun b : ℕ ↦
      ((kPartiteErdosRenyiPMF 2 b (p b)).toOuterMeasure
        {G | HasBoundedCommonNeighbors G (p b : ℝ) (β b) 1}).toReal) atTop (nhds 0) := by
  classical
  intro p β
  -- For `b ≥ 10`, `β b < 1`, so `(1 - β b) * p b * 2^b = 1 - β b > 0`, forcing every vertex
  -- in block 0 to have at least 1 neighbor in block 1.
  have hbound : ∀ b : ℕ, 10 ≤ b →
      ((kPartiteErdosRenyiPMF 2 b (p b)).toOuterMeasure
        {G | HasBoundedCommonNeighbors G (p b : ℝ) (β b) 1}).toReal ≤
        (1 - Real.exp (-2)) ^ (2 ^ b) := by
    intro b hb
    let n : ℕ := 2 ^ b
    have hn_ge : 1024 ≤ n := by
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    -- Show `18 * log (2 * n) < n` so `β b < 1`.
    have hβ_lt : β b < 1 := by
      have hlog : Real.log (2 * (n : ℝ)) ≤ (b + 1 : ℝ) := by
        have h2n : 2 * (n : ℝ) = (2 : ℝ) ^ (b + 1) := by
          dsimp only [n]; push_cast; ring
        rw [h2n, Real.log_pow, Nat.cast_add, Nat.cast_one]
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
            _ = 1 := Real.log_exp 1
        nlinarith [show (0 : ℝ) ≤ (b : ℝ) + 1 by positivity]
      have hlin : 18 * ((b : ℝ) + 1) < (n : ℝ) := by
        have hnat_all : ∀ m : ℕ, 10 ≤ m → 18 * (m + 1) < 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have hm10 : 18 < 2 ^ m := by
              calc 18 < 2 ^ 10 := by norm_num
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
            calc 18 * (m + 1 + 1) = 18 * (m + 1) + 18 := by ring
              _ < 2 ^ m + 2 ^ m := Nat.add_lt_add ih hm10
              _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
        exact_mod_cast hnat_all b hb
      have hfrac : 18 * Real.log (2 * (n : ℝ)) / (n : ℝ) < 1 :=
        (div_lt_one hnr_pos).2 (by nlinarith)
      have hsq : Real.sqrt (18 * Real.log (2 * (n : ℝ)) / (n : ℝ)) < 1 :=
        (Real.sqrt_lt' (by norm_num)).2 (by simpa using hfrac)
      simpa [β, n] using hsq
    -- Every `G` with `(p b, β b, 1)`-bounded common neighborhoods has every `u` in block 0
    -- adjacent to some `v` in block 1.
    let V := Fin 2 × (Fin b → Bool)
    let μ := edgeCoinsPMF V (p b)
    let emb : (Fin b → Bool) × (Fin b → Bool) → EdgeSlot V := fun uv ↦
      mkEdgeSlot (show ((0 : Fin 2), uv.1) ≠ ((1 : Fin 2), uv.2) from
        fun h ↦ by cases congrArg Prod.fst h)
    have hemb : Function.Injective emb := by
      intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
      have hsym : s(((0 : Fin 2), u₁), ((1 : Fin 2), v₁)) =
          s(((0 : Fin 2), u₂), ((1 : Fin 2), v₂)) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp only [Prod.mk.injEq] at h1 h2
        exact Prod.ext h1.2 h2.2
      · cases congrArg Prod.fst h1
    rw [kPartiteErdosRenyiPMF_eq_map, PMF.toOuterMeasure_map_apply]
    have hsub : (fun ω ↦ graphOfEdgeCoins ω ⊓ completeKPartite 2 b) ⁻¹'
        {G | HasBoundedCommonNeighbors G (p b : ℝ) (β b) 1} ⊆
        (fun ω u v ↦ ω (emb (u, v))) ⁻¹'
          {M : (Fin b → Bool) → (Fin b → Bool) → Bool |
            ∀ u : Fin b → Bool, ∃ v : Fin b → Bool, M u v = true} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
      intro u
      have hge := hω.card_ge (S := {((0 : Fin 2), u)}) (by simp) (i := (1 : Fin 2)) (by
        simp)
      have hpos : (0 : ℝ) < ((commonNeighborhood (graphOfEdgeCoins ω ⊓ completeKPartite 2 b)
          {((0 : Fin 2), u)} 1).card : ℝ) := by
        have hp_mul : ((p b : ℝ) ^ 1 * (2 ^ b : ℝ)) = 1 := by
          simp only [p, pow_one, one_div]
          exact inv_mul_cancel₀ (by positivity)
        simp only [Finset.card_singleton] at hge
        rw [hp_mul] at hge
        linarith
      have hne : (commonNeighborhood (graphOfEdgeCoins ω ⊓ completeKPartite 2 b)
          {((0 : Fin 2), u)} 1).Nonempty := Finset.card_pos.1 (by exact_mod_cast hpos)
      obtain ⟨v, hv⟩ := hne
      rw [mem_commonNeighborhood] at hv
      have hadj := hv ((0 : Fin 2), u) (Finset.mem_singleton_self _)
      refine ⟨v, ?_⟩
      exact (graphOfEdgeCoins_adj_iff ω _).1 hadj.1
    have hmap : μ.map (fun ω u v ↦ ω (emb (u, v))) =
        Cslib.Probability.PMF.pi fun _ : Fin b → Bool ↦
          Cslib.Probability.PMF.pi fun _ : Fin b → Bool ↦ bernoulliPMF (p b) := by
      have h1 : μ.map (fun ω uv ↦ ω (emb uv)) =
          Cslib.Probability.PMF.pi fun _ : (Fin b → Bool) × (Fin b → Bool) ↦ bernoulliPMF (p b) :=
        edgeCoinsPMF_map_comp_injective (p b) hemb
      have h2 := Cslib.Probability.PMF.pi_map_curry
        (fun _ : (Fin b → Bool) × (Fin b → Bool) ↦ bernoulliPMF (p b))
      rw [← h1, PMF.map_comp] at h2
      exact h2
    have hmon := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    rw [← PMF.toOuterMeasure_map_apply, hmap] at hmon
    refine hmon.trans ?_
    have hset_eq : {M : (Fin b → Bool) → (Fin b → Bool) → Bool |
        ∀ u : Fin b → Bool, ∃ v : Fin b → Bool, M u v = true} =
        {M : (Fin b → Bool) → (Fin b → Bool) → Bool |
          ∀ u : Fin b → Bool, M u ∈ {row : (Fin b → Bool) → Bool | ∃ v, row v = true}} := rfl
    rw [hset_eq, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
    -- Each row has prob `1 - (1 - 1/n)^n ≤ 1 - exp(-2)`.
    let rowPMF := Cslib.Probability.PMF.pi fun _ : Fin b → Bool ↦ bernoulliPMF (p b)
    have hrow : (rowPMF.toOuterMeasure {row | ∃ v, row v = true}).toReal ≤ 1 - Real.exp (-2) := by
      have hcompl_eq : {row : (Fin b → Bool) → Bool | ∃ v, row v = true}ᶜ =
          {row : (Fin b → Bool) → Bool | ∀ v, row v ∈ ({false} : Set Bool)} := by
        ext row
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_exists]
        constructor
        · intro h v; cases hv : row v
          · rfl
          · exact absurd hv (h v)
        · intro h v hv; rw [h v] at hv; cases hv
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl rowPMF
        {row | ∃ v, row v = true}
      rw [hcompl_eq] at hadd
      have hzero : (rowPMF.toOuterMeasure {row | ∀ v, row v ∈ ({false} : Set Bool)}).toReal =
          (1 - 1 / (n : ℝ)) ^ n := by
        rw [Cslib.Probability.PMF.toOuterMeasure_pi_forall]
        simp only [PMF.toOuterMeasure_apply_singleton, bernoulliPMF_false, Finset.prod_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (sub_nonneg.2 (p b).2.2),
          ENNReal.toReal_ofReal (by have := (p b).2.2; positivity)]
        simp [p, n]
      have hlow : Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ n := by
        have hx1 : 1 / (n : ℝ) ≤ 1 / 2 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          exact one_div_le_one_div_of_le (by norm_num) this
        have h1 := exp_neg_div_one_sub_le (x := 1 / (n : ℝ)) (by linarith)
        have h2 : Real.exp (-(2 / (n : ℝ))) ≤ 1 - 1 / (n : ℝ) := by
          refine le_trans (Real.exp_le_exp.2 ?_) h1
          have hden : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by linarith
          have hdiv : 1 / (n : ℝ) / (1 - 1 / (n : ℝ)) ≤ 1 / (n : ℝ) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
          have hhalf : 1 / (n : ℝ) / (1 / 2) = 2 / (n : ℝ) := by ring
          linarith
        have h3 := pow_le_pow_left₀ (by positivity) h2 n
        rw [← Real.exp_nat_mul] at h3
        have hmul : (n : ℝ) * -(2 / (n : ℝ)) = -2 := by
          field_simp [ne_of_gt hnr_pos]
        simpa [hmul] using h3
      linarith
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hrow (2 ^ b)
  have hupper_lim : Tendsto (fun b : ℕ ↦ (1 - Real.exp (-2)) ^ (2 ^ b)) atTop (nhds 0) := by
    have hlt1 : 1 - Real.exp (-2) < 1 := by
      have : 0 < Real.exp (-2) := Real.exp_pos _
      linarith
    have hnn : 0 ≤ 1 - Real.exp (-2) := by
      have : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith
    have hpow : Tendsto (fun m : ℕ ↦ (1 - Real.exp (-2)) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1
    have h2b : Tendsto (fun b : ℕ ↦ 2 ^ b) atTop atTop :=
      Filter.tendsto_atTop_mono (fun b ↦ Nat.lt_two_pow_self.le) tendsto_id
    exact hpow.comp h2b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 10] with b hb
    exact hbound b hb

/-- Single-subset common-neighborhood deviation tail for fixed `S` and `i ∉ B(S)`. -/
private theorem single_set_commonNeighborhood_tail {k b : ℕ}
    {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk : 1 ≤ k)
    (hnd : (16 : ℝ) ≤ (2 ^ b : ℝ) ^ δ)
    (p : unitInterval) (hp : 1 - (2 ^ b : ℝ) ^ (-δ) ≤ (p : ℝ))
    (hβ : Real.sqrt (18 * Real.log ((k : ℝ) * (2 ^ b : ℝ)) / (2 ^ b : ℝ) ^ (1 - δ)) ≤ β)
    (S : Finset (Fin k × (Fin b → Bool)))
    (hSle : (S.card : ℝ) ≤ (2 ^ b : ℝ) ^ δ)
    (i : Fin k) (hi : i ∉ blockOfSet S) :
    let n : ℝ := (2 ^ b : ℝ)
    ((kPartiteErdosRenyiPMF k b p).toOuterMeasure
      {G | β * ((p : ℝ) ^ S.card * n) <
        |((commonNeighborhood G S i).card : ℝ) - (p : ℝ) ^ S.card * n|}).toReal ≤
      2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) := by
  classical
  intro n
  have hn_pos : 0 < n := by positivity
  have hnd_pos : 0 < n ^ δ := by linarith
  -- Step 1: Lower bound `p ^ |S| ≥ 1 / 3`.
  have hpS_ge : (1 / 3 : ℝ) ≤ (p : ℝ) ^ S.card := by
    have hx_le : n ^ (-δ) ≤ 1 / 16 := by
      rw [Real.rpow_neg hn_pos.le]
      exact (inv_le_comm₀ hnd_pos (by norm_num)).2 (by linarith)
    have h1 := exp_neg_div_one_sub_le (x := n ^ (-δ)) (by linarith)
    have hbase : Real.exp (-(16 / 15 * n ^ (-δ))) ≤ (p : ℝ) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (h1.trans hp)
      have hden : (15 / 16 : ℝ) ≤ 1 - n ^ (-δ) := by linarith
      have hdiv : n ^ (-δ) / (1 - n ^ (-δ)) ≤ n ^ (-δ) / (15 / 16) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase S.card
    rw [← Real.exp_nat_mul] at hpow
    refine le_trans ?_ hpow
    have hprod : (S.card : ℝ) * (16 / 15 * n ^ (-δ)) ≤ 16 / 15 := by
      calc (S.card : ℝ) * (16 / 15 * n ^ (-δ))
          ≤ n ^ δ * (16 / 15 * n ^ (-δ)) := by gcongr
        _ = 16 / 15 * (n ^ δ * n ^ (-δ)) := by ring
        _ = 16 / 15 := by rw [← Real.rpow_add hn_pos]; simp
    have hexp_ge : Real.exp (-(16 / 15 : ℝ)) ≤ Real.exp ((S.card : ℝ) * -(16 / 15 * n ^ (-δ))) :=
      Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ hexp_ge
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) exp_sixteen_div_fifteen_le_three
  -- Step 2: If `β ≥ 2`, the deviation event is empty (`card ∈ [0, n]` and `3 * p^|S| * n ≥ n`).
  by_cases hβ2 : 2 ≤ β
  · have hemp : {G : SimpleGraph (Fin k × (Fin b → Bool)) |
        β * ((p : ℝ) ^ S.card * n) <
          |((commonNeighborhood G S i).card : ℝ) - (p : ℝ) ^ S.card * n|} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hcard_le : ((commonNeighborhood G S i).card : ℝ) ≤ n := by
        have h1 : (commonNeighborhood G S i).card ≤ Fintype.card (Fin b → Bool) :=
          Finset.card_le_univ _
        simpa [n] using (Nat.cast_le (α := ℝ)).2 h1
      have hcard_nn : (0 : ℝ) ≤ ((commonNeighborhood G S i).card : ℝ) := by positivity
      have h3 : n ≤ 3 * ((p : ℝ) ^ S.card * n) := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  -- Step 3: `0 ≤ β < 2`. Push forward `edgeCoinsPMF` to independent per-vertex `S`-edge vectors!
  push Not at hβ2
  have hβ_nn : 0 ≤ β := (Real.sqrt_nonneg _).trans hβ
  let V := Fin k × (Fin b → Bool)
  let μ := edgeCoinsPMF V p
  let emb : (Fin b → Bool) × {w // w ∈ S} → EdgeSlot V := fun uw ↦
    mkEdgeSlot (show uw.2.1 ≠ (i, uw.1) from fun heq ↦ hi (by
      rw [mem_blockOfSet_iff]
      exact ⟨uw.2.1, uw.2.2, congrArg Prod.fst heq⟩))
  have hemb : Function.Injective emb := by
    intro ⟨u₁, ⟨w₁, hw₁⟩⟩ ⟨u₂, ⟨w₂, hw₂⟩⟩ heq
    have hsym : s(w₁, (i, u₁)) = s(w₂, (i, u₂)) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (congrArg Prod.snd h2) (Subtype.ext h1)
    · exfalso
      apply hi
      rw [mem_blockOfSet_iff]
      exact ⟨w₁, hw₁, congrArg Prod.fst h1⟩
  rw [kPartiteErdosRenyiPMF_eq_map, PMF.toOuterMeasure_map_apply]
  let score : (Fin b → Bool) → ({w // w ∈ S} → Bool) → ℝ :=
    fun _ row ↦ if ∀ w, row w = true then 1 else 0
  have hcard_eq : ∀ ω : EdgeSlot V → Bool,
      ((commonNeighborhood (graphOfEdgeCoins ω ⊓ completeKPartite k b) S i).card : ℝ) =
        ∑ u : Fin b → Bool, score u (fun w ↦ ω (emb (u, w))) := by
    intro ω
    have hsum1 : ((commonNeighborhood (graphOfEdgeCoins ω ⊓ completeKPartite k b) S i).card : ℝ) =
        ∑ u : Fin b → Bool,
          if u ∈ commonNeighborhood (graphOfEdgeCoins ω ⊓ completeKPartite k b) S i then
            (1 : ℝ) else 0 := by
      simp
    rw [hsum1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [score]
    have hiff : u ∈ commonNeighborhood (graphOfEdgeCoins ω ⊓ completeKPartite k b) S i ↔
        ∀ w : {w // w ∈ S}, ω (emb (u, w)) = true := by
      rw [mem_commonNeighborhood]
      constructor
      · intro h ⟨w, hw⟩
        exact (graphOfEdgeCoins_adj_iff ω _).1 (h w hw).1
      · intro h w hw
        have hne : w ≠ (i, u) := fun heq ↦ hi (Finset.mem_image.2 ⟨w, hw, congrArg Prod.fst heq⟩)
        have hblk : w.1 ≠ i := fun heq ↦ hi (Finset.mem_image.2 ⟨w, hw, heq⟩)
        exact ⟨(graphOfEdgeCoins_adj_iff ω hne).2 (h ⟨w, hw⟩), hblk⟩
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let rowPMF : PMF ({w // w ∈ S} → Bool) :=
    Cslib.Probability.PMF.pi fun _ : {w // w ∈ S} ↦ bernoulliPMF p
  have hmap : μ.map (fun ω u w ↦ ω (emb (u, w))) =
      Cslib.Probability.PMF.pi fun _ : Fin b → Bool ↦ rowPMF := by
    have h1 : μ.map (fun ω uw ↦ ω (emb uw)) =
        Cslib.Probability.PMF.pi fun _ : (Fin b → Bool) × {w // w ∈ S} ↦ bernoulliPMF p :=
      edgeCoinsPMF_map_comp_injective p hemb
    have h2 := Cslib.Probability.PMF.pi_map_curry
      (fun _ : (Fin b → Bool) × {w // w ∈ S} ↦ bernoulliPMF p)
    rw [← h1, PMF.map_comp] at h2
    exact h2
  have hpre_eq : (fun ω ↦ graphOfEdgeCoins ω ⊓ completeKPartite k b) ⁻¹'
      {G | β * ((p : ℝ) ^ S.card * n) <
        |((commonNeighborhood G S i).card : ℝ) - (p : ℝ) ^ S.card * n|} ⊆
      (fun ω u w ↦ ω (emb (u, w))) ⁻¹'
        {M | β * ((p : ℝ) ^ S.card * n) ≤
          |∑ u : Fin b → Bool, score u (M u) - (p : ℝ) ^ S.card * n|} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    rw [← hcard_eq ω]
    exact le_of_lt hω
  have hmon := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hpre_eq)
  rw [← PMF.toOuterMeasure_map_apply, hmap] at hmon
  refine hmon.trans ?_
  -- Compute exact mean `∑ u, ∑ row, (rowPMF row).toReal * score u row = p^|S| * n`.
  have hrow_mean : ∑ row : {w // w ∈ S} → Bool, (rowPMF row).toReal *
      (if ∀ w, row w = true then (1 : ℝ) else 0) = (p : ℝ) ^ S.card := by
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · have htrue : (if ∀ _ : {w // w ∈ S}, true = true then (1 : ℝ) else 0) = 1 := by simp
      rw [htrue, mul_one]
      dsimp only [rowPMF]
      simp only [Cslib.Probability.PMF.pi_apply, bernoulliPMF_true, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe]
      rw [← ENNReal.ofReal_pow p.2.1, ENNReal.toReal_ofReal (by positivity)]
    · intro row _ hne
      have hnot : ¬ ∀ w, row w = true := fun hall ↦ hne (funext hall)
      simp only [hnot, ↓reduceIte, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hmean : (∑ u : Fin b → Bool, ∑ row : {w // w ∈ S} → Bool,
      (rowPMF row).toReal * score u row) = (p : ℝ) ^ S.card * n := by
    have hterm : ∀ u : Fin b → Bool,
        (∑ row : {w // w ∈ S} → Bool, (rowPMF row).toReal * score u row) = (p : ℝ) ^ S.card :=
      fun _ ↦ hrow_mean
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, n]
    push_cast
    ring
  have hscore_bd : ∀ (u : Fin b → Bool) (row : {w // w ∈ S} → Bool),
      row ∈ rowPMF.support → score u row ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ row _
    dsimp only [score]
    split_ifs <;> norm_num
  -- Split `|X - mean| ≥ β * mean` into upper and lower tails!
  set mean : ℝ := (p : ℝ) ^ S.card * n
  have hunion := Cslib.Probability.PMF.toOuterMeasure_abs_sub_ge_toReal_le
    (Cslib.Probability.PMF.pi fun _ : Fin b → Bool ↦ rowPMF)
    (fun M ↦ ∑ u : Fin b → Bool, score u (M u)) mean (β * mean)
  simp only [show mean + β * mean = (1 + β) * mean by ring,
    show mean - β * mean = (1 - β) * mean by ring] at hunion
  have hupper := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin b → Bool ↦ rowPMF) score hscore_bd (μ := mean) (le_of_eq hmean) hβ_nn
  have hlower := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (fun _ : Fin b → Bool ↦ rowPMF) score hscore_bd (μ := mean) (le_of_eq hmean.symm) hβ_nn
  -- Compare both exponents with `3 / 2 * n^δ * log(kn)`.
  have hlog_nn : 0 ≤ Real.log ((k : ℝ) * n) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : (1 : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast (Nat.one_le_two_pow (n := b))
    nlinarith
  have hβsq : 18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ) ≤ β ^ 2 := by
    have harg_nn : 0 ≤ 18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ) := by positivity
    calc 18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ)
        = (Real.sqrt (18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ))) ^ 2 :=
          (Real.sq_sqrt harg_nn).symm
      _ ≤ β ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hβ 2
  have hpow_mul : n ^ (1 - δ) * n ^ δ = n := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hβsq_n : 18 * n ^ δ * Real.log ((k : ℝ) * n) ≤ β ^ 2 * n := by
    have h1 := mul_le_mul_of_nonneg_right hβsq (show 0 ≤ n by positivity)
    have h2 : 18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ) * n =
        18 * n ^ δ * Real.log ((k : ℝ) * n) := by
      have hpos1 : 0 < n ^ (1 - δ) := Real.rpow_pos_of_pos hn_pos _
      calc 18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ) * n
          = 18 * Real.log ((k : ℝ) * n) / n ^ (1 - δ) * (n ^ (1 - δ) * n ^ δ) := by
            rw [hpow_mul]
        _ = 18 * n ^ δ * Real.log ((k : ℝ) * n) := by field_simp [ne_of_gt hpos1]
    linarith
  have hmean_ge : n / 3 ≤ mean := by
    dsimp only [mean]; linarith [mul_le_mul_of_nonneg_right hpS_ge hn_pos.le]
  have hexp_u : Real.exp (-(β ^ 2 * mean / (2 + β))) ≤
      Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) := by
    apply Real.exp_le_exp.2
    have h1 : β ^ 2 * (n / 3) / 4 ≤ β ^ 2 * mean / (2 + β) := by
      calc β ^ 2 * (n / 3) / 4
          ≤ β ^ 2 * mean / 4 := by gcongr
        _ ≤ β ^ 2 * mean / (2 + β) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    linarith
  have hexp_l : Real.exp (-(β ^ 2 * mean / 2)) ≤
      Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) := by
    apply Real.exp_le_exp.2
    have h1 : β ^ 2 * (n / 3) / 2 ≤ β ^ 2 * mean / 2 := by gcongr
    have hnn : 0 ≤ n ^ δ * Real.log ((k : ℝ) * n) := by positivity
    linarith
  linarith

/-- Non-asymptotic failure probability bound for repaired Lemma 3.4
(`lemma:neigbor-concentrates`, `0 < δ < 1`): whenever `16 ≤ (2 ^ b) ^ δ` and `1 ≤ k`, the
probability that `G ~ G(2^b, p, k)` fails to have `(p, β, (2^b)^δ)`-bounded common neighborhoods
is at most `2 / (2 ^ b) ^ 6`. -/
theorem kPartiteErdosRenyi_prob_not_boundedCommonNeighbors_le {k b : ℕ}
    {δ β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk : 1 ≤ k)
    (hnd : (16 : ℝ) ≤ (2 ^ b : ℝ) ^ δ)
    (p : unitInterval) (hp : 1 - (2 ^ b : ℝ) ^ (-δ) ≤ (p : ℝ))
    (hβ : Real.sqrt (18 * Real.log ((k : ℝ) * (2 ^ b : ℝ)) / (2 ^ b : ℝ) ^ (1 - δ)) ≤ β) :
    ((kPartiteErdosRenyiPMF k b p).toOuterMeasure
      {G | ¬ HasBoundedCommonNeighbors G (p : ℝ) β ((2 ^ b : ℝ) ^ δ)}).toReal ≤
      2 / (2 ^ b : ℝ) ^ 6 := by
  classical
  let n : ℝ := (2 ^ b : ℝ)
  let V := Fin k × (Fin b → Bool)
  let μ := kPartiteErdosRenyiPMF k b p
  let Rnat : ℕ := Nat.floor (n ^ δ)
  have hn_pos : 0 < n := by positivity
  have hn_ge_16 : (16 : ℝ) ≤ n := by
    have hle : n ^ δ ≤ n := by
      have hn1 : (1 : ℝ) ≤ n := by
        dsimp only [n]
        exact_mod_cast (Nat.one_le_two_pow (n := b))
      calc n ^ δ ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hδ1.le
        _ = n := Real.rpow_one n
    linarith
  -- Index bad pairs `(S, i)` with `1 ≤ S.card ≤ Rnat` and `i ∉ blockOfSet S`.
  let validPairs : Finset (Finset V × Fin k) :=
    (Finset.univ.filter fun p : Finset V × Fin k ↦
      1 ≤ p.1.card ∧ p.1.card ≤ Rnat ∧ p.2 ∉ blockOfSet p.1)
  let badEv : Finset V × Fin k → Set (SimpleGraph V) := fun q ↦
    {G : SimpleGraph V | β * ((p : ℝ) ^ q.1.card * n) <
      |((commonNeighborhood G q.1 q.2).card : ℝ) - (p : ℝ) ^ q.1.card * n|}
  have hcov : {G : SimpleGraph V | ¬ HasBoundedCommonNeighbors G (p : ℝ) β (n ^ δ)} ⊆
      ⋃ q ∈ validPairs, badEv q := by
    intro G hG
    simp only [Set.mem_ofPred_eq, HasBoundedCommonNeighbors, not_forall, not_le] at hG
    obtain ⟨S, hSle, i, hi, hdev⟩ := hG
    have hSpos : 1 ≤ S.card := by
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.1 (by omega)
      subst hSe
      simp only [commonNeighborhood_empty, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Finset.card_empty, pow_zero, one_mul] at hdev
      push_cast at hdev
      rw [sub_self, abs_zero] at hdev
      have hβnn : 0 ≤ β := (Real.sqrt_nonneg _).trans hβ
      have : (0 : ℝ) ≤ β * (2 ^ b : ℝ) := by positivity
      linarith
    have hSfloor : S.card ≤ Rnat := Nat.le_floor hSle
    rw [Set.mem_iUnion₂]
    exact ⟨(S, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hSpos, hSfloor, hi⟩, hdev⟩
  have hunion : μ.toOuterMeasure (⋃ q ∈ validPairs, badEv q) ≤
      ∑ q ∈ validPairs, μ.toOuterMeasure (badEv q) :=
    MeasureTheory.measure_biUnion_finset_le _ _
  have hfin : ∑ q ∈ validPairs, μ.toOuterMeasure (badEv q) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _
  have hle1 : (μ.toOuterMeasure
      {G | ¬ HasBoundedCommonNeighbors G (p : ℝ) β (n ^ δ)}).toReal ≤
      ∑ q ∈ validPairs, (μ.toOuterMeasure (badEv q)).toReal := by
    calc (μ.toOuterMeasure _).toReal
        ≤ (μ.toOuterMeasure (⋃ q ∈ validPairs, badEv q)).toReal :=
          ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hcov)
      _ ≤ (∑ q ∈ validPairs, μ.toOuterMeasure (badEv q)).toReal :=
          ENNReal.toReal_mono hfin hunion
      _ = ∑ q ∈ validPairs, (μ.toOuterMeasure (badEv q)).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _
  refine hle1.trans ?_
  have hterm : ∀ q ∈ validPairs,
      (μ.toOuterMeasure (badEv q)).toReal ≤
        2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) := by
    intro q hq
    obtain ⟨_, _, hle, hi⟩ := Finset.mem_filter.1 hq
    have hSle : (q.1.card : ℝ) ≤ n ^ δ :=
      (Nat.cast_le.2 hle).trans (Nat.floor_le (by positivity))
    exact single_set_commonNeighborhood_tail hδ0 hδ1 hk hnd p hp hβ q.1 hSle q.2 hi
  have hsum_le : (∑ q ∈ validPairs, (μ.toOuterMeasure (badEv q)).toReal) ≤
      (validPairs.card : ℝ) * (2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n)))) := by
    calc ∑ q ∈ validPairs, (μ.toOuterMeasure (badEv q)).toReal
        ≤ ∑ _q ∈ validPairs, (2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n)))) :=
          Finset.sum_le_sum hterm
      _ = _ := by simp
  refine hsum_le.trans ?_
  -- Count `validPairs.card ≤ k * Rnat * (k * 2^b) ^ Rnat`.
  have hcard_pairs : (validPairs.card : ℝ) ≤ (k : ℝ) * n ^ δ * ((k : ℝ) * n) ^ Rnat := by
    have hsub_vp : validPairs ⊆
        (Finset.Icc 1 Rnat).biUnion (fun j ↦ Finset.powersetCard j (Finset.univ : Finset V)) ×ˢ
          (Finset.univ : Finset (Fin k)) := by
      intro ⟨S, i⟩ hq
      obtain ⟨_, hpos, hle, _⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2
        ⟨S.card, Finset.mem_Icc.2 ⟨hpos, hle⟩,
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩,
        Finset.mem_univ _⟩
    have hcard_nat : validPairs.card ≤ k * (Rnat * (k * 2 ^ b) ^ Rnat) := by
      have h1 := Finset.card_le_card hsub_vp
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ((Finset.Icc 1 Rnat).biUnion fun j ↦
          Finset.powersetCard j (Finset.univ : Finset V)).card ≤
          Rnat * (k * 2 ^ b) ^ Rnat := by
        calc ((Finset.Icc 1 Rnat).biUnion _).card
            ≤ ∑ j ∈ Finset.Icc 1 Rnat, (Finset.powersetCard j (Finset.univ : Finset V)).card :=
              Finset.card_biUnion_le
          _ = ∑ j ∈ Finset.Icc 1 Rnat, (k * 2 ^ b).choose j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.card_powersetCard, Finset.card_univ]
              simp [V]
          _ ≤ ∑ _j ∈ Finset.Icc 1 Rnat, (k * 2 ^ b) ^ Rnat := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ Rnat := (Finset.mem_Icc.1 hj).2
              have hkn1 : 1 ≤ k * 2 ^ b :=
                Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
              calc (k * 2 ^ b).choose j
                  ≤ (k * 2 ^ b) ^ j := by
                    have := Nat.descFactorial_le_pow (k * 2 ^ b) j
                    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
                    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)) this
                _ ≤ (k * 2 ^ b) ^ Rnat := Nat.pow_le_pow_right hkn1 hjle
          _ = Rnat * (k * 2 ^ b) ^ Rnat := by simp [Nat.card_Icc]
      calc validPairs.card ≤ _ * k := h1
        _ = k * _ := mul_comm _ _
        _ ≤ k * (Rnat * (k * 2 ^ b) ^ Rnat) := Nat.mul_le_mul_left k h2
    have hcast : (validPairs.card : ℝ) ≤ (k : ℝ) * (Rnat : ℝ) * ((k : ℝ) * n) ^ Rnat := by
      have := (Nat.cast_le (α := ℝ)).2 hcard_nat
      push_cast at this
      linarith
    have hRle : (Rnat : ℝ) ≤ n ^ δ := Nat.floor_le (by positivity)
    calc (validPairs.card : ℝ)
        ≤ (k : ℝ) * (Rnat : ℝ) * ((k : ℝ) * n) ^ Rnat := hcast
      _ ≤ (k : ℝ) * n ^ δ * ((k : ℝ) * n) ^ Rnat := by gcongr
  have hkn_ge1 : (1 : ℝ) ≤ (k : ℝ) * n := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hkn_pos : 0 < (k : ℝ) * n := by linarith
  have hpow_kn : ((k : ℝ) * n) ^ Rnat ≤ Real.exp (n ^ δ * Real.log ((k : ℝ) * n)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hkn_pos, mul_comm (Real.log _)]
    apply Real.exp_le_exp.2
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) * n) := Real.log_nonneg hkn_ge1
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlog_nn
  have hcomb : (validPairs.card : ℝ) * (2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n)))) ≤
      2 * (k : ℝ) * n ^ δ * Real.exp (-(1 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) := by
    have h1 : (validPairs.card : ℝ) ≤ (k : ℝ) * n ^ δ * Real.exp (n ^ δ * Real.log ((k : ℝ) * n)) :=
      hcard_pairs.trans (mul_le_mul_of_nonneg_left hpow_kn (by positivity))
    calc (validPairs.card : ℝ) * (2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n))))
        ≤ ((k : ℝ) * n ^ δ * Real.exp (n ^ δ * Real.log ((k : ℝ) * n))) *
            (2 * Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n)))) := by gcongr
      _ = 2 * (k : ℝ) * n ^ δ *
            (Real.exp (n ^ δ * Real.log ((k : ℝ) * n)) *
              Real.exp (-(3 / 2 * n ^ δ * Real.log ((k : ℝ) * n)))) := by ring
      _ = 2 * (k : ℝ) * n ^ δ * Real.exp (-(1 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) := by
            rw [← Real.exp_add]; congr 2; ring
  refine hcomb.trans ?_
  -- Since `n^δ ≥ 16`, `(1/2) n^δ ≥ 8`, so `exp(- (1/2) n^δ log(kn)) ≤ (kn)^(-8)`.
  have hexp8 : Real.exp (-(1 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) ≤ 1 / ((k : ℝ) * n) ^ 8 := by
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) * n) := Real.log_nonneg hkn_ge1
    have hle : Real.exp (-(1 / 2 * n ^ δ * Real.log ((k : ℝ) * n))) ≤
        Real.exp (-(8 * Real.log ((k : ℝ) * n))) :=
      Real.exp_le_exp.2 (by nlinarith)
    refine hle.trans ?_
    rw [Real.exp_neg, show (8 : ℝ) * Real.log ((k : ℝ) * n) =
        Real.log (((k : ℝ) * n) ^ (8 : ℕ)) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hkn_pos 8), one_div]
  have hnd_le_n : n ^ δ ≤ n := by
    calc n ^ δ ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ1.le
      _ = n := Real.rpow_one n
  calc 2 * (k : ℝ) * n ^ δ * Real.exp (-(1 / 2 * n ^ δ * Real.log ((k : ℝ) * n)))
      ≤ 2 * (k : ℝ) * n * (1 / ((k : ℝ) * n) ^ 8) := by
        have h1 : 2 * (k : ℝ) * n ^ δ ≤ 2 * (k : ℝ) * n := by gcongr
        exact mul_le_mul h1 hexp8 (by positivity) (by positivity)
    _ = 2 / ((k : ℝ) ^ 7 * n ^ 7) := by
        field_simp [ne_of_gt (show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk), ne_of_gt hn_pos]
    _ ≤ 2 / n ^ 6 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast hk)
        have hn1 : (1 : ℝ) ≤ n := by linarith
        have hden : n ^ 6 ≤ (k : ℝ) ^ 7 * n ^ 7 := by
          have : n ^ 6 ≤ n ^ 7 := by nlinarith [pow_pos hn_pos 6]
          nlinarith [pow_pos hn_pos 7]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

/-- **Repaired Lemma 3.4 (`lemma:neigbor-concentrates`, `sec-RandomGraph.tex:68-71`, for
`0 < δ < 1`)**: for any `0 < δ < 1`, `k : ℕ → ℕ` with `1 ≤ k b`, `p : ℕ → unitInterval` with
`1 - (2^b)^(-δ) ≤ p b`, and `β : ℕ → ℝ` with `√(18 log(k b * 2^b) / (2^b)^(1-δ)) ≤ β b`, a random
`k`-partite graph `G ~ G(2^b, p b, k b)` asymptotically almost surely has
`(p b, β b, (2^b)^δ)`-bounded common neighborhoods. -/
theorem lemma_neighbor_concentrates {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ → ℕ) (hk : ∀ b, 1 ≤ k b)
    (p : ℕ → unitInterval) (hp : ∀ b, 1 - (2 ^ b : ℝ) ^ (-δ) ≤ (p b : ℝ))
    (β : ℕ → ℝ)
    (hβ : ∀ b, Real.sqrt (18 * Real.log ((k b : ℝ) * (2 ^ b : ℝ)) / (2 ^ b : ℝ) ^ (1 - δ)) ≤ β b) :
    Tendsto (fun b : ℕ ↦
      ((kPartiteErdosRenyiPMF (k b) b (p b)).toOuterMeasure
        {G | HasBoundedCommonNeighbors G (p b : ℝ) (β b) ((2 ^ b : ℝ) ^ δ)}).toReal)
      atTop (nhds 1) := by
  have hlim : Tendsto (fun b : ℕ ↦ (1 : ℝ) - 2 / (2 ^ b : ℝ) ^ 6) atTop (nhds 1) := by
    have h0 : Tendsto (fun b : ℕ ↦ (2 : ℝ) / (2 ^ b : ℝ) ^ 6) atTop (nhds 0) := by
      have hpow : Tendsto (fun b : ℕ ↦ ((64 : ℝ) ^ b)) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have heq : (fun b : ℕ ↦ (2 : ℝ) / (2 ^ b : ℝ) ^ 6) =
          fun b : ℕ ↦ 2 / (64 : ℝ) ^ b := by
        funext b; congr 1
        rw [← pow_mul, mul_comm b 6, pow_mul]; norm_num
      rw [heq]
      exact tendsto_const_nhds.div_atTop hpow
    simpa using tendsto_const_nhds.sub h0
  have hev_nd : ∀ᶠ b : ℕ in atTop, (16 : ℝ) ≤ (2 ^ b : ℝ) ^ δ := by
    have ht1 : Tendsto (fun b : ℕ ↦ (2 ^ b : ℝ)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have ht2 : Tendsto (fun b : ℕ ↦ (2 ^ b : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ0).comp ht1
    exact ht2.eventually_ge_atTop 16
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_nd] with b hnd
    set μ := kPartiteErdosRenyiPMF (k b) b (p b)
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {G | HasBoundedCommonNeighbors G (p b : ℝ) (β b) ((2 ^ b : ℝ) ^ δ)}
    change (μ.toOuterMeasure
        {G | HasBoundedCommonNeighbors G (p b : ℝ) (β b) ((2 ^ b : ℝ) ^ δ)}).toReal +
      (μ.toOuterMeasure
        {G | ¬ HasBoundedCommonNeighbors G (p b : ℝ) (β b) ((2 ^ b : ℝ) ^ δ)}).toReal =
        1 at hcompl
    have hbd := kPartiteErdosRenyi_prob_not_boundedCommonNeighbors_le hδ0 hδ1 (hk b) hnd (p b)
      (hp b) (hβ b)
    linarith
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

end LemmaNeighborConcentrates

/-! ### First-Moment Bound on Cliques (Unsatisfiability of `BClique(G, k)`) -/

section CliqueFirstMoment

/-- First-moment upper bound: the probability that `G ~ G(V, p)` contains a `k`-clique is at most
`(Fintype.card V).choose k * p ^ (k.choose 2)`. -/
theorem erdosRenyi_prob_hasClique_le {V : Type*} [Fintype V]
    (k : ℕ) (p : unitInterval) :
    ((erdosRenyiPMF V p).toOuterMeasure
      {G | ∃ S : Finset V, S.card = k ∧ G.IsClique (S : Set V)}).toReal ≤
      ((Fintype.card V).choose k : ℝ) * (p : ℝ) ^ (k.choose 2) := by
  classical
  let μ := edgeCoinsPMF V p
  rw [erdosRenyiPMF_eq_map, PMF.toOuterMeasure_map_apply]
  let subSets := Finset.powersetCard k (Finset.univ : Finset V)
  have hcov : graphOfEdgeCoins ⁻¹' {G | ∃ S : Finset V, S.card = k ∧ G.IsClique (S : Set V)} ⊆
      ⋃ S ∈ subSets, {ω : EdgeSlot V → Bool |
        ∀ e : EdgeSlot V, (∀ v ∈ e.1, v ∈ S) → ω e = true} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    obtain ⟨S, hScard, hcl⟩ := hω
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hScard⟩, fun ⟨e, he⟩ heS ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h ↦ he (by simp [h])
      have hu : u ∈ S := heS u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := heS v (Sym2.mem_mk_right u v)
      exact (graphOfEdgeCoins_adj_iff ω huv).1 (hcl hu hv huv)
  have hterm : ∀ S ∈ subSets,
      μ.toOuterMeasure {ω : EdgeSlot V → Bool |
        ∀ e : EdgeSlot V, (∀ v ∈ e.1, v ∈ S) → ω e = true} =
      (ENNReal.ofReal (p : ℝ)) ^ (k.choose 2) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.1 hS).2
    let E_S : Finset (EdgeSlot V) := Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ S
    have hE_card : E_S.card = k.choose 2 := by
      have hbij : E_S.card = (Finset.powersetCard 2 S).card := by
        refine Finset.card_bij (fun e _ ↦ e.1.toFinset) ?_ ?_ ?_
        · intro ⟨e, he⟩ hemem
          have heS := (Finset.mem_filter.1 hemem).2
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := fun h ↦ he (by simp [h])
            rw [Finset.mem_powersetCard]
            refine ⟨fun w hw ↦ heS w (Sym2.mem_toFinset.1 hw), ?_⟩
            rw [Sym2.toFinset_mk_eq]
            exact Finset.card_pair huv
        · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ hfeq
          apply Subtype.ext
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ =>
            induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hfeq
              rw [Sym2.eq_iff]
              have hmem1 : u₁ ∈ ({u₂, v₂} : Finset V) := by rw [← hfeq]; simp
              have hmem2 : v₁ ∈ ({u₂, v₂} : Finset V) := by rw [← hfeq]; simp
              have hmem3 : u₂ ∈ ({u₁, v₁} : Finset V) := by rw [hfeq]; simp
              have hmem4 : v₂ ∈ ({u₁, v₁} : Finset V) := by rw [hfeq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3 hmem4
              rcases hmem1 with rfl | rfl
              · rcases hmem2 with rfl | rfl
                · rcases hmem4 with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
              · rcases hmem2 with rfl | rfl
                · exact Or.inr ⟨rfl, rfl⟩
                · rcases hmem3 with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
        · intro P hP
          rw [Finset.mem_powersetCard] at hP
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hP.2
          refine ⟨mkEdgeSlot huv, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩, ?_⟩
          · rw [mkEdgeSlot_val, Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact hP.1 (by simp)
            · exact hP.1 (by simp)
          · simp [Sym2.toFinset_mk_eq]
      rw [hbij, Finset.card_powersetCard, hScard]
    have hset : {ω : EdgeSlot V → Bool | ∀ e : EdgeSlot V, (∀ v ∈ e.1, v ∈ S) → ω e = true} =
        {ω : EdgeSlot V → Bool | ∀ e ∈ E_S, ω e = true} := by
      ext ω
      simp [E_S]
    rw [hset, edgeCoinsPMF_toOuterMeasure_forall_true, hE_card]
  have hunion := MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure) subSets
    (fun S ↦ {ω : EdgeSlot V → Bool | ∀ e : EdgeSlot V, (∀ v ∈ e.1, v ∈ S) → ω e = true})
  have hle_enn : μ.toOuterMeasure
      (graphOfEdgeCoins ⁻¹' {G | ∃ S : Finset V, S.card = k ∧ G.IsClique (S : Set V)}) ≤
      ENNReal.ofReal (((Fintype.card V).choose k : ℝ) * (p : ℝ) ^ (k.choose 2)) := by
    calc μ.toOuterMeasure _
        ≤ ∑ S ∈ subSets, _ := (μ.toOuterMeasure.mono hcov).trans hunion
      _ = ∑ _S ∈ subSets, (ENNReal.ofReal (p : ℝ)) ^ (k.choose 2) := Finset.sum_congr rfl hterm
      _ = (subSets.card : ENNReal) * (ENNReal.ofReal (p : ℝ)) ^ (k.choose 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((Fintype.card V).choose k : ℝ) * (p : ℝ) ^ (k.choose 2)) := by
            rw [Finset.card_powersetCard, Finset.card_univ, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast, ENNReal.ofReal_pow p.2.1]
  calc (μ.toOuterMeasure _).toReal
      ≤ (ENNReal.ofReal (((Fintype.card V).choose k : ℝ) * (p : ℝ) ^ (k.choose 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = ((Fintype.card V).choose k : ℝ) * (p : ℝ) ^ (k.choose 2) :=
        ENNReal.toReal_ofReal (by have := p.2.1; positivity)

/-- Corollary for `bCliqueCNF G`: `G ~ G(k * 2^b, p)` makes `bCliqueCNF G` satisfiable with
probability at most `((k * 2^b).choose k) * p ^ (k.choose 2)`. -/
theorem erdosRenyi_prob_bCliqueCNF_sat_le (k b : ℕ) (p : unitInterval) :
    ((erdosRenyiPMF (Fin k × (Fin b → Bool)) p).toOuterMeasure
      {G | (bCliqueCNF G).Satisfiable}).toReal ≤
      ((k * 2 ^ b).choose k : ℝ) * (p : ℝ) ^ (k.choose 2) := by
  classical
  have hsub : {G : SimpleGraph (Fin k × (Fin b → Bool)) | (bCliqueCNF G).Satisfiable} ⊆
      {G | ∃ S : Finset (Fin k × (Fin b → Bool)), S.card = k ∧ G.IsClique (S : Set _)} := by
    intro G hG
    obtain ⟨f, hf⟩ := (bCliqueCNF_satisfiable_iff G).1 hG
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact G.loopless.irrefl (f i) (hij ▸ hf i j hne)
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv huv
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      exact hf i j (fun h ↦ huv (congrArg f h))
  have hmon := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    ((erdosRenyiPMF (Fin k × (Fin b → Bool)) p).toOuterMeasure.mono hsub)
  have hbd := erdosRenyi_prob_hasClique_le (V := Fin k × (Fin b → Bool)) k p
  have hcard : Fintype.card (Fin k × (Fin b → Bool)) = k * 2 ^ b := by simp
  rw [hcard] at hbd
  exact hmon.trans hbd

end CliqueFirstMoment

end Papers.arxiv_2605_10941
