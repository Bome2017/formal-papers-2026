module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Belova, Yuriy Dementiev, Danil
   Sagunov, "Learning Augmented Exact Exponential Algorithms", arXiv:2606.18807,
   https://arxiv.org/abs/2606.18807. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Learning-Augmented Exact Exponential Algorithms

This module defines the mathematical objects of Tatiana Belova, Yuriy Dementiev, and Danil
Sagunov, *"Learning Augmented Exact Exponential Algorithms"* (`arXiv:2606.18807`), Section 1 and
Section 2, inside `namespace Papers.arxiv_2606_18807`.

## Main definitions

* `Papers.arxiv_2606_18807.shannonBinEntropy`: base-2 Shannon binary entropy
  `H(p) = Real.binEntropy p / Real.log 2`, built directly on Mathlib's canonical `Real.binEntropy`.
* `Papers.arxiv_2606_18807.SubsetProblem`: implicit set system `(n, feasible)` for the
  $\Phi$-`Subset` and $\Phi$-`Extension` problems (`main.tex:348-356`).
* `Papers.arxiv_2606_18807.ExtensionSolver`: sound and complete solver for $\Phi$-`Extension`
  together with its runtime cost function bounded by `c ^ k * poly(n)`.
* `Papers.arxiv_2606_18807.feedbackVertexSetProblem`: instantiation of Example 1
  (`main.tex:357-366`), Feedback Vertex Set on a finite simple graph (`SimpleGraph.IsAcyclic`).
* `Papers.arxiv_2606_18807.NoisyPredictor`: element-wise binary predictor for a fixed feasible
  solution `target` with per-element accuracy at least `1/2 + ε`, together with pairwise and
  mutual independence predicates (`main.tex:367-370`, `601-604`).
* `Papers.arxiv_2606_18807.IsSetInclusionFamily`: `(n, k, t)`-set-inclusion family
  (`main.tex:766-773`).
* `Papers.arxiv_2606_18807.mlsGamma` and `Papers.arxiv_2606_18807.mlsGammaRepaired`: the
  threshold parameter `γ(c)` of Algorithm 1 (`main.tex:957-962`) and its repaired variant for
  Claim 1.

## Main results

* Semantic API for `shannonBinEntropy` (endpoints, symmetry, range `[0, 1]`, monotonicity, and
  `2 ^ shannonBinEntropy p = Real.exp (Real.binEntropy p)`).
* `Papers.arxiv_2606_18807.feedbackVertexSet_extension_iff`: characterization of
  $\Phi$-`Extension` for Feedback Vertex Set (Example 1, `main.tex:357-366`).
* Non-degenerate witnesses for `feedbackVertexSetProblem` (on `K₃`) and `IsSetInclusionFamily`.
-/

public section

open scoped symmDiff
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_18807

/-! ### 1. Base-2 Shannon Binary Entropy -/

section ShannonEntropy

/-- Base-2 Shannon binary entropy `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)`, defined from
Mathlib's natural-logarithm `Real.binEntropy` via division by `Real.log 2`. -/
noncomputable def shannonBinEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Quotient characterization `shannonBinEntropy p = Real.binEntropy p / Real.log 2`. -/
theorem shannonBinEntropy_eq_div (p : ℝ) :
    shannonBinEntropy p = Real.binEntropy p / Real.log 2 := by
  rfl

/-- Identity `2 ^ H(p) = exp (Real.binEntropy p)` relating base-2 and natural binary entropy. -/
theorem rpow_two_shannonBinEntropy (p : ℝ) :
    (2 : ℝ) ^ shannonBinEntropy p = Real.exp (Real.binEntropy p) := by
  rw [shannonBinEntropy, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [mul_div_cancel₀ _ hlog]

/-- Explicit formula `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)`. -/
theorem shannonBinEntropy_eq_logb (p : ℝ) :
    shannonBinEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [shannonBinEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, Real.logb]
  ring

@[simp]
theorem shannonBinEntropy_zero : shannonBinEntropy 0 = 0 := by
  simp [shannonBinEntropy]

@[simp]
theorem shannonBinEntropy_one : shannonBinEntropy 1 = 0 := by
  simp [shannonBinEntropy]

theorem shannonBinEntropy_half : shannonBinEntropy (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [shannonBinEntropy, one_div, Real.binEntropy_two_inv, div_self hlog]

/-- Symmetry `H(1 - p) = H(p)`. -/
theorem shannonBinEntropy_one_sub (p : ℝ) :
    shannonBinEntropy (1 - p) = shannonBinEntropy p := by
  simp [shannonBinEntropy, Real.binEntropy_one_sub]

/-- Nonnegativity of `shannonBinEntropy` on `[0, 1]`. -/
theorem shannonBinEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ shannonBinEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_nonneg (by norm_num))

/-- Positivity of `shannonBinEntropy` on `(0, 1)`. -/
theorem shannonBinEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < shannonBinEntropy p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))

/-- Upper bound `H(p) ≤ 1` for all `p : ℝ`. -/
theorem shannonBinEntropy_le_one (p : ℝ) : shannonBinEntropy p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [shannonBinEntropy, div_le_one hlog]
  exact Real.binEntropy_le_log_two

/-- `shannonBinEntropy` is strictly increasing on `[0, 1/2]`. -/
theorem shannonBinEntropy_strictMonoOn :
    StrictMonoOn shannonBinEntropy (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [shannonBinEntropy, shannonBinEntropy, div_lt_div_iff_of_pos_right hlog]
  rw [one_div] at ha hb
  exact Real.binEntropy_strictMonoOn ha hb hab

/-- `shannonBinEntropy` is monotone on `[0, 1/2]`. -/
theorem shannonBinEntropy_monoOn : MonotoneOn shannonBinEntropy (Set.Icc 0 (1 / 2)) :=
  shannonBinEntropy_strictMonoOn.monotoneOn

/-- Continuity of `shannonBinEntropy`. -/
@[fun_prop]
theorem shannonBinEntropy_continuous : Continuous shannonBinEntropy :=
  Real.binEntropy_continuous.div_const _

end ShannonEntropy

/-! ### 2. Implicit Set Systems: $\Phi$-Subset and $\Phi$-Extension -/

section SubsetProblems

/-- An instance of an implicit set system $\Phi$-`Subset` problem on universe `Fin n`,
characterized by its family of feasible subsets `feasible : Finset (Fin n) → Prop`
(`main.tex:348-356`). -/
@[ext]
structure SubsetProblem (n : ℕ) where
  /-- Membership predicate defining the feasible family $\mathcal{F}_I \subseteq 2^{[n]}$. -/
  feasible : Finset (Fin n) → Prop
  /-- Decidability of feasibility checking (oracle access). -/
  [decFeasible : DecidablePred feasible]

/-- Scoped decidability instance for `SubsetProblem.feasible`. -/
scoped instance instDecidablePredSubsetProblemFeasible {n : ℕ} (Φ : SubsetProblem n) :
    DecidablePred Φ.feasible :=
  Φ.decFeasible

/-- The $\Phi$-`Subset` search condition: a subset `S` is a feasible solution to `Φ`. -/
def SubsetProblem.IsSolution {n : ℕ} (Φ : SubsetProblem n) (S : Finset (Fin n)) : Prop :=
  Φ.feasible S

/-- The $\Phi$-`Extension` decision condition (`main.tex:355`): given a partial set `X` and
integer budget `k`, does there exist `Y ⊆ [n] \ X` with `|Y| ≤ k` and `X ∪ Y ∈ ℱ_I`? -/
def SubsetProblem.HasExtension {n : ℕ} (Φ : SubsetProblem n) (X : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Disjoint X Y ∧ Y.card ≤ k ∧ Φ.feasible (X ∪ Y)

/-- Semantic characterization of `SubsetProblem.HasExtension`. -/
theorem SubsetProblem.hasExtension_iff {n : ℕ} (Φ : SubsetProblem n) (X : Finset (Fin n)) (k : ℕ) :
    Φ.HasExtension X k ↔ ∃ Y : Finset (Fin n), Disjoint X Y ∧ Y.card ≤ k ∧ Φ.feasible (X ∪ Y) := by
  rfl

/-- Exact-size $\Phi$-`Extension` condition (`main.tex:990`): does there exist `Y ⊆ [n] \ X`
with `|Y| = k` and `X ∪ Y ∈ ℱ_I`? -/
def SubsetProblem.HasExactExtension {n : ℕ} (Φ : SubsetProblem n) (X : Finset (Fin n))
    (k : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Disjoint X Y ∧ Y.card = k ∧ Φ.feasible (X ∪ Y)

/-- Every exact extension is an at-most-`k` extension. -/
theorem SubsetProblem.HasExactExtension.hasExtension {n : ℕ} {Φ : SubsetProblem n}
    {X : Finset (Fin n)} {k : ℕ} (h : Φ.HasExactExtension X k) :
    Φ.HasExtension X k :=
  let ⟨Y, hdisj, hcard, hfeas⟩ := h
  ⟨Y, hdisj, hcard.le, hfeas⟩

/-- A sound and complete solver for $\Phi$-`Extension` running in time at most `c ^ k * polyCost`
(`main.tex:393-395`, `778-780`, `990`). -/
structure ExtensionSolver {n : ℕ} (Φ : SubsetProblem n) (c : ℝ) (polyCost : ℝ) where
  /-- Given a partial set `X` and budget `k`, returns an extension `Y` if one exists. -/
  run : Finset (Fin n) → ℕ → Option (Finset (Fin n))
  /-- Soundness: whenever `run X k = some Y`, `Y` is disjoint from `X`, has size at most `k`,
  and `X ∪ Y` is feasible. -/
  sound : ∀ X k Y, run X k = some Y → Disjoint X Y ∧ Y.card ≤ k ∧ Φ.feasible (X ∪ Y)
  /-- Completeness for extensions of size at most `k`: whenever such an extension exists,
  `run X k` returns `some Y`. -/
  complete : ∀ X k, Φ.HasExtension X k → (run X k).isSome
  /-- Runtime cost of calling `run X k`. -/
  cost : Finset (Fin n) → ℕ → ℝ
  /-- Nonnegativity of cost. -/
  cost_nonneg : ∀ X k, 0 ≤ cost X k
  /-- Parameterized runtime bound `cost X k ≤ c ^ k * polyCost`. -/
  cost_le : ∀ X k, cost X k ≤ c ^ k * polyCost

/-- If `S` is a feasible solution with `X ⊆ S` and `S.card - X.card ≤ k`, then any
`ExtensionSolver` succeeds on `(X, k)` and produces a feasible solution `X ∪ Y`. -/
theorem ExtensionSolver.succeeds_of_subset {n : ℕ} {Φ : SubsetProblem n} {c polyCost : ℝ}
    (B : ExtensionSolver Φ c polyCost) {S X : Finset (Fin n)} {k : ℕ}
    (hS : Φ.feasible S) (hXS : X ⊆ S) (hcard : S.card - X.card ≤ k) :
    ∃ Y, B.run X k = some Y ∧ Φ.feasible (X ∪ Y) := by
  have hext : Φ.HasExtension X k := by
    refine ⟨S \ X, disjoint_sdiff_self_right, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hXS]
      exact hcard
    · rwa [Finset.union_sdiff_of_subset hXS]
  have hsome := B.complete X k hext
  rcases Option.isSome_iff_exists.mp hsome with ⟨Y, hY⟩
  exact ⟨Y, hY, (B.sound X k Y hY).2.2⟩

/-! ### 3. Example 1: Feedback Vertex Set (`main.tex:357-366`) -/

/-- Feedback Vertex Set as a `SubsetProblem` on a simple graph `G` over `Fin n` with budget `k`
(`main.tex:357-366`): feasible solutions are vertex sets `S` of size at most `k` whose removal
leaves an acyclic induced subgraph `G - S`. -/
noncomputable def feedbackVertexSetProblem {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    SubsetProblem n :=
  { feasible := fun S ↦ S.card ≤ k ∧ (G.induce {v : Fin n | v ∉ S}).IsAcyclic
    decFeasible := Classical.decPred _ }

/-- Feasibility characterization for `feedbackVertexSetProblem`. -/
theorem feedbackVertexSetProblem_feasible_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) :
    (feedbackVertexSetProblem G k).feasible S ↔
      S.card ≤ k ∧ (G.induce {v : Fin n | v ∉ S}).IsAcyclic := by
  rfl

/-- Characterization of $\Phi$-`Extension` for Feedback Vertex Set (Example 1,
`main.tex:362-366`): a partial set `X` admits an extension of size at most `r` if and only if
there exists `Y ⊆ V(G) \ X` with `|Y| ≤ r`, `|X ∪ Y| ≤ k`, and `G - (X ∪ Y)` acyclic. -/
theorem feedbackVertexSet_extension_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k r : ℕ)
    (X : Finset (Fin n)) :
    (feedbackVertexSetProblem G k).HasExtension X r ↔
      ∃ Y : Finset (Fin n), Disjoint X Y ∧ Y.card ≤ r ∧
        (X ∪ Y).card ≤ k ∧ (G.induce {v : Fin n | v ∉ X ∪ Y}).IsAcyclic := by
  rfl

/-- Non-degenerate witness for Example 1 (`feedbackVertexSetProblem`): on the triangle `K₃`
(`⊤ : SimpleGraph (Fin 3)`) with budget `k = 1`, `{0}` is a feasible feedback vertex set whereas
`∅` is not. -/
theorem feedbackVertexSet_triangle_witness :
    (feedbackVertexSetProblem (⊤ : SimpleGraph (Fin 3)) 1).IsSolution ({0} : Finset (Fin 3)) ∧
      ¬ (feedbackVertexSetProblem (⊤ : SimpleGraph (Fin 3)) 1).IsSolution (∅ : Finset (Fin 3)) := by
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hcard : c.support.tail.length ≤ Fintype.card {x : Fin 3 | x ∉ ({0} : Finset (Fin 3))} :=
      hnodup.length_le_card
    have htail : c.support.tail.length = c.length := by
      simp [SimpleGraph.Walk.length_support]
    have hsub : Fintype.card {x : Fin 3 | x ∉ ({0} : Finset (Fin 3))} = 2 := by decide
    omega
  · intro ⟨_, hacyc⟩
    let v0 : {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))} := ⟨0, by simp⟩
    let v1 : {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))} := ⟨1, by simp⟩
    let v2 : {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))} := ⟨2, by simp⟩
    have h01 : ((⊤ : SimpleGraph (Fin 3)).induce {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))}).Adj
        v0 v1 := by
      change (0 : Fin 3) ≠ 1
      decide
    have h12 : ((⊤ : SimpleGraph (Fin 3)).induce {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))}).Adj
        v1 v2 := by
      change (1 : Fin 3) ≠ 2
      decide
    have h20 : ((⊤ : SimpleGraph (Fin 3)).induce {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))}).Adj
        v2 v0 := by
      change (2 : Fin 3) ≠ 0
      decide
    let w : ((⊤ : SimpleGraph (Fin 3)).induce {x : Fin 3 | x ∉ (∅ : Finset (Fin 3))}).Walk
        v0 v0 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
    have hcyc : w.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
      · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
          and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
          exact absurd (congrArg (Sym2.map Subtype.val) h) (by decide)
      · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> exact absurd (congrArg Subtype.val h) (by decide)
    exact hacyc w hcyc

end SubsetProblems

/-! ### 4. Noisy Predictor Model (`main.tex:367-370`, `601-604`) -/

section Predictor

/-- A noisy element-wise binary predictor for a fixed target solution `target : Finset (Fin n)`
on a probability space `(Ω, μ)` (`main.tex:367-370`, `601-604`). For each element `i : Fin n`,
`predict i ω : Bool` predicts whether `i ∈ target` and is correct with probability at least
`1/2 + ε`. -/
structure NoisyPredictor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (target : Finset (Fin n)) (ε : ℝ) where
  /-- Binary prediction `predict i ω` of whether `i ∈ target`. -/
  predict : Fin n → Ω → Bool
  /-- Measurability of each coordinate prediction. -/
  measurable_predict : ∀ i, Measurable (predict i)
  /-- Accuracy advantage `0 < ε`. -/
  eps_pos : 0 < ε
  /-- Upper bound `ε ≤ 1/2`. -/
  eps_le_half : ε ≤ 1 / 2
  /-- Per-element correctness probability is at least `1/2 + ε`. -/
  accuracy : ∀ i, 1 / 2 + ε ≤ μ.real {ω | predict i ω = decide (i ∈ target)}

/-- Indicator random variable `correctInd i ω ∈ {0, 1}` recording whether the predictor is
correct on element `i`. -/
def NoisyPredictor.correctInd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (i : Fin n) (ω : Ω) : ℝ :=
  if P.predict i ω = decide (i ∈ target) then 1 else 0

/-- Pointwise evaluation of `correctInd`. -/
theorem NoisyPredictor.correctInd_eq_ite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (i : Fin n) (ω : Ω) :
    P.correctInd i ω = if P.predict i ω = decide (i ∈ target) then 1 else 0 := by
  rfl

/-- Measurability of each correctness indicator `P.correctInd i`. -/
@[fun_prop]
theorem NoisyPredictor.measurable_correctInd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (i : Fin n) :
    Measurable (P.correctInd i) := by
  have hcomp : P.correctInd i =
      (fun b : Bool ↦ if b = decide (i ∈ target) then (1 : ℝ) else 0) ∘ P.predict i := by
    ext ω; rfl
  rw [hcomp]
  exact (measurable_of_finite _).comp (P.measurable_predict i)

/-- Every correctness indicator takes values in `{0, 1}`. -/
theorem NoisyPredictor.correctInd_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (i : Fin n) (ω : Ω) :
    P.correctInd i ω = 0 ∨ P.correctInd i ω = 1 := by
  rw [NoisyPredictor.correctInd_eq_ite]
  split_ifs <;> simp

/-- Upper bound `μ.real {ω | P.correctInd i ω = 0} ≤ 1/2 - ε` on each coordinate error event. -/
theorem NoisyPredictor.prob_correctInd_eq_zero_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (i : Fin n) :
    μ.real {ω | P.correctInd i ω = 0} ≤ 1 / 2 - ε := by
  have hset : {ω | P.correctInd i ω = 0} = ({ω | P.predict i ω = decide (i ∈ target)})ᶜ := by
    ext ω
    simp only [NoisyPredictor.correctInd_eq_ite, Set.mem_ofPred_eq, Set.mem_compl_iff]
    split_ifs with h <;> simp [h]
  have hms : MeasurableSet {ω | P.predict i ω = decide (i ∈ target)} :=
    P.measurable_predict i (measurableSet_singleton _)
  rw [hset, probReal_compl_eq_one_sub hms]
  linarith [P.accuracy i]

/-- The predicted subset `\widetilde{S}^*(\omega) = \{i \in [n] : \hat{y}_i(\omega) = 1\}`
(`main.tex:603`, `\mathcal{U}_1` in `main.tex:792`). -/
def NoisyPredictor.predictedSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ P.predict i ω = true

/-- The complement `\mathcal{U}_0(\omega) = \{i \in [n] : \hat{y}_i(\omega) = 0\}`
(`main.tex:792`). -/
def NoisyPredictor.predictedZeroSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ P.predict i ω = false

/-- Pairwise independence of element-wise prediction coordinates (`main.tex:370`, `673`). -/
def NoisyPredictor.IsPairwiseIndep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) : Prop :=
  Pairwise fun i j ↦ IndepFun (P.predict i) (P.predict j) μ

/-- Membership in `P.predictedSet ω`. -/
theorem NoisyPredictor.mem_predictedSet_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) (i : Fin n) :
    i ∈ P.predictedSet ω ↔ P.predict i ω = true := by
  simp [NoisyPredictor.predictedSet]

/-- `P.predictedZeroSet ω` is the complement of `P.predictedSet ω`. -/
theorem NoisyPredictor.predictedZeroSet_eq_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    P.predictedZeroSet ω = (P.predictedSet ω)ᶜ := by
  ext i
  simp only [NoisyPredictor.predictedZeroSet, NoisyPredictor.predictedSet, Finset.mem_compl,
    Finset.mem_filter, Finset.mem_univ, true_and]
  cases P.predict i ω <;> simp

/-- Construct `NoisyPredictor.IsPairwiseIndep` from pairwise coordinate independence. -/
theorem NoisyPredictor.IsPairwiseIndep.of_pairwise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    {P : NoisyPredictor μ n target ε}
    (h : Pairwise fun i j ↦ IndepFun (P.predict i) (P.predict j) μ) : P.IsPairwiseIndep :=
  h

/-- Extract coordinate independence from `NoisyPredictor.IsPairwiseIndep`. -/
theorem NoisyPredictor.IsPairwiseIndep.indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    {P : NoisyPredictor μ n target ε} (h : P.IsPairwiseIndep) {i j : Fin n} (hij : i ≠ j) :
    IndepFun (P.predict i) (P.predict j) μ :=
  h hij

/-- Mutual independence of element-wise prediction coordinates (`main.tex:374`, `674`). -/
def NoisyPredictor.IsMutuallyIndep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) : Prop :=
  iIndepFun P.predict μ

/-- Construct `NoisyPredictor.IsMutuallyIndep` from `iIndepFun P.predict μ`. -/
theorem NoisyPredictor.IsMutuallyIndep.of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    {P : NoisyPredictor μ n target ε} (h : iIndepFun P.predict μ) : P.IsMutuallyIndep :=
  h

/-- Helper lemma: if `x ∈ l` and `(f x).isSome`, then `(l.findSome? f).isSome`. -/
theorem list_findSome?_isSome_of_mem {α β : Type*} {l : List α} {f : α → Option β}
    {x : α} (hx : x ∈ l) (hfx : (f x).isSome) : (l.findSome? f).isSome := by
  rw [Option.isSome_iff_ne_none] at hfx ⊢
  intro hnone
  exact hfx (List.findSome?_eq_none_iff.mp hnone x hx)

/-- Extract `iIndepFun` from `NoisyPredictor.IsMutuallyIndep`. -/
theorem NoisyPredictor.IsMutuallyIndep.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    {P : NoisyPredictor μ n target ε} (h : P.IsMutuallyIndep) :
    iIndepFun P.predict μ :=
  h

/-- Mutual independence implies pairwise independence. -/
theorem NoisyPredictor.IsMutuallyIndep.isPairwiseIndep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    {P : NoisyPredictor μ n target ε} (h : P.IsMutuallyIndep) : P.IsPairwiseIndep :=
  fun _ _ hij ↦ h.indepFun hij

/-- The predicted sets `U₀` and `U₁` partition `Fin n`. -/
theorem NoisyPredictor.predictedZeroSet_disjoint_predictedSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    Disjoint (P.predictedZeroSet ω) (P.predictedSet ω) := by
  rw [Finset.disjoint_left]
  intro i h0 h1
  simp only [NoisyPredictor.predictedZeroSet, NoisyPredictor.predictedSet,
    Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- `U₀ ∪ U₁ = Finset.univ`. -/
theorem NoisyPredictor.predictedZeroSet_union_predictedSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    P.predictedZeroSet ω ∪ P.predictedSet ω = Finset.univ := by
  ext i
  simp only [NoisyPredictor.predictedZeroSet, NoisyPredictor.predictedSet, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  cases P.predict i ω <;> simp

/-- Cardinality sum `|U₀| + |U₁| = n`. -/
theorem NoisyPredictor.card_predictedZeroSet_add_card_predictedSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    (P.predictedZeroSet ω).card + (P.predictedSet ω).card = n := by
  rw [← Finset.card_union_of_disjoint (P.predictedZeroSet_disjoint_predictedSet ω),
    P.predictedZeroSet_union_predictedSet, Finset.card_univ, Fintype.card_fin]

/-- The number of correct predictions equals `n - |target △ predictedSet ω|`. -/
theorem NoisyPredictor.sum_correctInd_add_card_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    (∑ i : Fin n, P.correctInd i ω) + ((target ∆ P.predictedSet ω).card : ℝ) = n := by
  have hfilter :
      (∑ i : Fin n, P.correctInd i ω) =
        ((Finset.univ.filter fun i : Fin n ↦ P.predict i ω = decide (i ∈ target)).card : ℝ) := by
    simp [NoisyPredictor.correctInd, Finset.sum_boole]
  rw [hfilter]
  have hsymm :
      target ∆ P.predictedSet ω =
        Finset.univ.filter fun i : Fin n ↦ ¬ (P.predict i ω = decide (i ∈ target)) := by
    ext i
    simp only [Finset.mem_symmDiff, NoisyPredictor.predictedSet, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hi : i ∈ target <;> cases hp : P.predict i ω <;> simp [hi]
  rw [hsymm]
  exact_mod_cast (by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ P.predict i ω = decide (i ∈ target)))

/-- Sum of correctness indicators restricted to `target` equals `|predictedSet ω ∩ target|`. -/
theorem NoisyPredictor.sum_correctInd_target {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    (∑ i ∈ target, P.correctInd i ω) = ((P.predictedSet ω ∩ target).card : ℝ) := by
  have h1 :
      ∑ i ∈ target, P.correctInd i ω =
        ∑ i ∈ target, if P.predict i ω = true then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [NoisyPredictor.correctInd, hi]
  rw [h1, Finset.sum_boole]
  congr 1
  congr 1
  ext i
  simp [NoisyPredictor.predictedSet, and_comm]

/-- Sum of correctness indicators restricted to `targetᶜ` equals
`|predictedZeroSet ω \ target|`. -/
theorem NoisyPredictor.sum_correctInd_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {target : Finset (Fin n)} {ε : ℝ}
    (P : NoisyPredictor μ n target ε) (ω : Ω) :
    (∑ i ∈ targetᶜ, P.correctInd i ω) = ((P.predictedZeroSet ω \ target).card : ℝ) := by
  have h1 :
      ∑ i ∈ targetᶜ, P.correctInd i ω =
        ∑ i ∈ targetᶜ, if P.predict i ω = false then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : i ∉ target := Finset.mem_compl.mp hi
    simp [NoisyPredictor.correctInd, hni]
  rw [h1, Finset.sum_boole]
  congr 1
  congr 1
  ext i
  simp [NoisyPredictor.predictedZeroSet, and_comm]

end Predictor

/-! ### 5. Set-Inclusion Families and MLS Threshold Parameter -/

section SetInclusionAndGamma

/-- An `(n, k, t)`-set-inclusion family (`main.tex:766-773`): a family `S` of `t`-element subsets
of `Fin n` such that every `k`-element subset of `Fin n` contains at least one member of `S`. -/
structure IsSetInclusionFamily (n k t : ℕ) (S : Finset (Finset (Fin n))) : Prop where
  /-- Every member of `S` has cardinality `t`. -/
  card_eq : ∀ X ∈ S, X.card = t
  /-- Every `k`-element subset of `Fin n` contains some member of `S`. -/
  exists_subset : ∀ T : Finset (Fin n), T.card = k → ∃ X ∈ S, X ⊆ T

/-- Non-degenerate witness for `IsSetInclusionFamily`: the `2`-element family
`{{0, 1}, {2, 3}}` is a `(4, 3, 2)`-set-inclusion family (every 3-subset of `Fin 4` contains
either `{0, 1}` or `{2, 3}`). -/
theorem isSetInclusionFamily_four_three_two_witness :
    IsSetInclusionFamily 4 3 2 ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
  refine ⟨?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl <;> decide
  · intro T hT
    by_cases h01 : ({0, 1} : Finset (Fin 4)) ⊆ T
    · exact ⟨{0, 1}, by simp, h01⟩
    · refine ⟨{2, 3}, by simp, ?_⟩
      have hnot : (0 : Fin 4) ∉ T ∨ (1 : Fin 4) ∉ T := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at h01
        tauto
      have hcard_compl : Tᶜ.card = 1 := by
        have hsum := Finset.card_add_card_compl T
        rw [Fintype.card_fin] at hsum
        omega
      rcases Finset.card_eq_one.mp hcard_compl with ⟨a, ha⟩
      have hT_eq : T = ({a} : Finset (Fin 4))ᶜ := by
        rw [← ha, compl_compl]
      have ha01 : a = 0 ∨ a = 1 := by
        rcases hnot with h0 | h1
        · left
          have : (0 : Fin 4) ∈ Tᶜ := Finset.mem_compl.mpr h0
          rw [ha, Finset.mem_singleton] at this
          exact this.symm
        · right
          have : (1 : Fin 4) ∈ Tᶜ := Finset.mem_compl.mpr h1
          rw [ha, Finset.mem_singleton] at this
          exact this.symm
      rw [hT_eq]
      rcases ha01 with rfl | rfl <;> decide

/-- Threshold parameter `γ(c)` defined in Algorithm 1 (`main.tex:957-962`):
`γ(c) = (1 - 1/c) / (20 ln(c / (c - 1)))` if `c ≤ 4/3`, and `γ(c) = 1/20 = 0.05` if `c > 4/3`. -/
noncomputable def mlsGamma (c : ℝ) : ℝ :=
  if c ≤ 4 / 3 then (1 - 1 / c) / (20 * Real.log (c / (c - 1))) else 1 / 20

/-- Branch formula for `mlsGamma c` when `c ≤ 4/3`. -/
theorem mlsGamma_of_le {c : ℝ} (hc : c ≤ 4 / 3) :
    mlsGamma c = (1 - 1 / c) / (20 * Real.log (c / (c - 1))) := by
  simp [mlsGamma, hc]

/-- Branch formula for `mlsGamma c` when `4/3 < c`. -/
theorem mlsGamma_of_gt {c : ℝ} (hc : 4 / 3 < c) : mlsGamma c = 1 / 20 := by
  simp [mlsGamma, not_le.mpr hc]

/-- Repaired threshold parameter `γ'(c)` replacing `0.05` by `0.02 = 1/50` for `c > 4/3`,
so that the literal Claim 1 inequality `2 ^ H(γ'(c)) < 1 + (1 - 1/c) / 2` holds for all
`c > 1` (see `Papers/arxiv_2606_18807/README.md` `## Formalization Notes`). -/
noncomputable def mlsGammaRepaired (c : ℝ) : ℝ :=
  if c ≤ 4 / 3 then (1 - 1 / c) / (20 * Real.log (c / (c - 1))) else 1 / 50

/-- Branch formula for `mlsGammaRepaired c` when `c ≤ 4/3`. -/
theorem mlsGammaRepaired_of_le {c : ℝ} (hc : c ≤ 4 / 3) :
    mlsGammaRepaired c = (1 - 1 / c) / (20 * Real.log (c / (c - 1))) := by
  simp [mlsGammaRepaired, hc]

/-- Branch formula for `mlsGammaRepaired c` when `4/3 < c`. -/
theorem mlsGammaRepaired_of_gt {c : ℝ} (hc : 4 / 3 < c) : mlsGammaRepaired c = 1 / 50 := by
  simp [mlsGammaRepaired, not_le.mpr hc]

/-- Positivity of `mlsGamma c` for every `c > 1`. -/
theorem mlsGamma_pos {c : ℝ} (hc : 1 < c) : 0 < mlsGamma c := by
  unfold mlsGamma
  split_ifs with h
  · have h1 : 0 < 1 - 1 / c := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hc
    have h2 : 1 < c / (c - 1) := by
      rw [one_lt_div (by linarith)]
      linarith
    have h3 : 0 < Real.log (c / (c - 1)) := Real.log_pos h2
    positivity
  · norm_num

/-- Upper bound `mlsGamma c ≤ 1/20` for every `c > 1`. -/
theorem mlsGamma_le_one_div_twenty {c : ℝ} (hc : 1 < c) : mlsGamma c ≤ 1 / 20 := by
  unfold mlsGamma
  split_ifs with h
  · have h1 : 0 < 1 - 1 / c := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hc
    have hrho : 4 ≤ c / (c - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hlog4 : 1 < Real.log (c / (c - 1)) := by
      have he : Real.exp 1 < 4 := by
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he
        _ ≤ Real.log (c / (c - 1)) := Real.log_le_log (by norm_num) hrho
    have hnum : 1 - 1 / c ≤ 1 := by
      have : 0 < 1 / c := by positivity
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · exact le_rfl

/-- Positivity of `mlsGammaRepaired c` for every `c > 1`. -/
theorem mlsGammaRepaired_pos {c : ℝ} (hc : 1 < c) : 0 < mlsGammaRepaired c := by
  unfold mlsGammaRepaired
  split_ifs with h
  · simpa [mlsGamma, h] using mlsGamma_pos hc
  · norm_num

/-- Upper bound `mlsGammaRepaired c ≤ 1/50` for every `c > 1`. -/
theorem mlsGammaRepaired_le_one_div_fifty {c : ℝ} (hc : 1 < c) :
    mlsGammaRepaired c ≤ 1 / 50 := by
  unfold mlsGammaRepaired
  split_ifs with h
  · have h1 : 1 - 1 / c ≤ 1 / 4 := by
      have : 3 / 4 ≤ 1 / c := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      linarith
    have hrho : 4 ≤ c / (c - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hlog : 1 < Real.log (c / (c - 1)) := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 4 := Real.log_lt_log (Real.exp_pos 1) he
        _ ≤ Real.log (c / (c - 1)) := Real.log_le_log (by norm_num) hrho
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · exact le_rfl

end SetInclusionAndGamma

end Papers.arxiv_2606_18807
