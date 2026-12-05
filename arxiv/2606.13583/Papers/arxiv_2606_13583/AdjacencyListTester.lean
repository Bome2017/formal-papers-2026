module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13583.AdjacencyListModel
public import Papers.arxiv_2606_13583.EdgeSampler
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_13583.Analysis
import Papers.arxiv_2606_13583.RandomWalkAlgorithm

/-!
# Adjacency-List Bipartiteness Tester (`thm:main_informal`)

This module combines `AdjacencyListModel`, `EdgeSampler`, and `Analysis` (`thm:main`) to prove
Theorem 1.3 (`thm:main_informal`, with Remark 1.4's `O_\varepsilon(\sqrt{n} \log n)` query bound)
of Fei and Rubinfeld, *"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`),
unconditionally under standard Lean axioms.

## Main definitions

- `adjListApproxRound`, `adjListApproxBipTest`, `adjListBipTester`: the two-repetition
  approximate simulation of `BipTest(G, 4t, \varepsilon')` in the adjacency-list model.

## Main results

- `thm_main_informal` (`thm:main_informal`): for every `\varepsilon \in (0, 1)`, there is a
  one-sided-error `\varepsilon`-tester for bipartiteness on `n`-vertex simple graphs without
  isolated vertices performing `O_\varepsilon(\sqrt{n})` random walks of length
  `O_\varepsilon(\log n)` and `O_\varepsilon(\sqrt{n} \log n)` total oracle queries.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib Cslib.WeightedCut Cslib.Probability.PMF

private theorem pmf_bind_toReal_adj {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) : (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b))]
  exact sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

/-! ### Full Adjacency-List Tester and Theorem 1.3 (`thm:main_informal`) -/

section MainInformalTheorem

/-- One approximate round of `BipTest` in the adjacency-list model: sample a starting vertex via
`sampleNearUniformVertex` and run `adjListBipTestIter`. -/
noncomputable def adjListApproxRound (n : ℕ) (hn : 0 < n) (η : ℝ) (m k : ℕ) :
    ProbOracleComp (adjListSpec n) Bool := do
  let v ← sampleNearUniformVertex n hn η
  adjListBipTestIter n m k v

/-- One approximate simulation of `BipTest(G, m, ε')` using `L` starts and `k` walks per start. -/
noncomputable def adjListApproxBipTest (n : ℕ) (hn : 0 < n) (η : ℝ) (m L k : ℕ) :
    ProbOracleComp (adjListSpec n) Bool := do
  let res ← repeatProg (adjListApproxRound n hn η m k) L
  pure (decide (∀ a : Fin L, res a = true))

/-- Full two-repetition one-sided-error `\varepsilon`-tester for bipartiteness in the
adjacency-list model (Section 2.2 proof of `thm:main_informal`). -/
noncomputable def adjListBipTester (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    ProbOracleComp (adjListSpec n) Bool :=
  let ε₁ := ε / 2
  let ε' := ε₁ ^ 4 / 9
  let η := ε' / 80
  let t := ⌈(200 : ℝ) * ε₁⁻¹ ^ 8 * Real.logb 2 n⌉₊
  let L := bipTestNumStarts ε'
  let k := bipTestNumWalks n ε'
  do
    let b₁ ← adjListApproxBipTest n hn η (4 * t) L k
    let b₂ ← adjListApproxBipTest n hn η (4 * t) L k
    pure (b₁ && b₂)

private theorem abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (L : ℕ) : |a ^ L - b ^ L| ≤ (L : ℝ) * |a - b| := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hrew : a ^ (L + 1) - b ^ (L + 1) = a * (a ^ L - b ^ L) + (a - b) * b ^ L := by
      rw [pow_succ', pow_succ']; ring
    rw [hrew]
    have haL : |a * (a ^ L - b ^ L)| ≤ |a ^ L - b ^ L| := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact mul_le_of_le_one_left (abs_nonneg _) ha1
    have hbL : |(a - b) * b ^ L| ≤ |a - b| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 L)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hb0 hb1)
    have htri := abs_add_le (a * (a ^ L - b ^ L)) ((a - b) * b ^ L)
    push_cast
    linarith

private theorem abs_sum_pmf_diff_mul_le {α : Type*} [Fintype α] (p q : PMF α)
    {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    |∑ a : α, ((p a).toReal - (q a).toReal) * f a| ≤ dist p q := by
  have hsum_p : ∑ a : α, (p a).toReal = 1 := by
    have h := p.tsum_coe; rw [tsum_fintype] at h
    have h1 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
  have hsum_q : ∑ a : α, (q a).toReal = 1 := by
    have h := q.tsum_coe; rw [tsum_fintype] at h
    have h1 := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
  have hshift : ∑ a : α, ((p a).toReal - (q a).toReal) * f a =
      ∑ a : α, ((p a).toReal - (q a).toReal) * (f a - 1 / 2) := by
    have h0 : ∑ a : α, ((p a).toReal - (q a).toReal) * (1 / 2 : ℝ) = 0 := by
      rw [← sum_mul, sum_sub_distrib, hsum_p, hsum_q, sub_self, zero_mul]
    have hsub : ∑ a : α, ((p a).toReal - (q a).toReal) * (f a - 1 / 2) =
        (∑ a : α, ((p a).toReal - (q a).toReal) * f a) -
        ∑ a : α, ((p a).toReal - (q a).toReal) * (1 / 2 : ℝ) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
    linarith
  rw [hshift, Cslib.Probability.PMF.dist_eq]
  calc |∑ a : α, ((p a).toReal - (q a).toReal) * (f a - 1 / 2)|
      ≤ ∑ a : α, |((p a).toReal - (q a).toReal) * (f a - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, |(p a).toReal - (q a).toReal| * (1 / 2 : ℝ) := by
        refine sum_le_sum fun a _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [hf0 a, hf1 a]
    _ = (1 / 2 : ℝ) * ∑ a : α, |(p a).toReal - (q a).toReal| := by rw [← sum_mul, mul_comm]
    _ = (∑ a : α, |(p a).toReal - (q a).toReal|) / 2 := by ring

/-- **Theorem 1.3** (`thm:main_informal`, with Remark 1.4): for any `\varepsilon \in (0, 1)`, there
exist constants `C_w, C_l, C_q` depending only on `\varepsilon` such that for every `n \ge 2`,
`adjListBipTester n _ \varepsilon` is a one-sided-error `\varepsilon`-tester for bipartiteness on
`n`-vertex simple graphs without isolated vertices (under any valid adversarial adjacency-list
oracle), performing `numWalks ≤ C_w ⌈√n⌉₊` random walks of length `walkLen ≤ C_l ⌈log₂ n⌉₊` and
at most `C_q ⌈√n log₂ n⌉₊` total oracle queries. -/
theorem thm_main_informal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (C_w C_l C_q : ℕ), ∀ (n : ℕ) (hn : 2 ≤ n),
      let hn0 : 0 < n := by omega
      let ε₁ := ε / 2
      let ε' := ε₁ ^ 4 / 9
      let t := ⌈(200 : ℝ) * ε₁⁻¹ ^ 8 * Real.logb 2 n⌉₊
      let numWalks := 2 * bipTestNumStarts ε' * bipTestNumWalks n ε'
      let walkLen := 4 * t
      numWalks ≤ C_w * ⌈Real.sqrt n⌉₊ ∧
      walkLen ≤ C_l * ⌈Real.logb 2 n⌉₊ ∧
      (adjListBipTester n hn0 ε).IsQueryBounded (C_q * ⌈Real.sqrt n * Real.logb 2 n⌉₊) ∧
      IsAdjListBipTester (adjListBipTester n hn0 ε) ε ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v : Fin n, 0 < G.degree v) →
        ∀ O : (q : AdjListQuery n) → adjListSpec n q,
          IsValidAdjListOracle G O → G.IsBipartite →
          (evalAdjList O (adjListBipTester n hn0 ε) true).toReal = 1 := by
  let ε₁ := ε / 2
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 := by simp only [ε₁]; linarith
  let ε' := ε₁ ^ 4 / 9
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 := by
    have : ε₁ ^ 4 < 1 := pow_lt_one₀ hε₁0.le hε₁1 (by norm_num)
    simp only [ε']; linarith
  let η := ε' / 80
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by simp only [η]; linarith
  let L := bipTestNumStarts ε'
  let C_k := ⌈(1000 : ℝ) * ε'⁻¹⌉₊ + 1
  let C_w := 2 * L * C_k
  let C_l := 4 * (⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 1)
  let C_samp := 6 * ⌈(64 : ℝ) * Real.log (1 / η) / η⌉₊
  let C_q := 2 * L * (2 * C_samp + 8 * C_l * C_k)
  refine ⟨C_w, C_l, C_q, fun n hn ↦ ?_⟩
  intro hn0
  dsimp only
  set t := ⌈(200 : ℝ) * ε₁⁻¹ ^ 8 * Real.logb 2 n⌉₊
  set k := bipTestNumWalks n ε'
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hk_le : k ≤ C_k * ⌈Real.sqrt n⌉₊ := by
    have h1 : (k : ℝ) < (1000 : ℝ) * ε'⁻¹ * Real.sqrt n + 1 := by
      simp only [k, bipTestNumWalks_eq]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (1000 : ℝ) * ε'⁻¹ ≤ (⌈(1000 : ℝ) * ε'⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : Real.sqrt n ≤ (⌈Real.sqrt n⌉₊ : ℝ) := Nat.le_ceil _
    have hreal : (k : ℝ) ≤ ((⌈(1000 : ℝ) * ε'⁻¹⌉₊ + 1 : ℕ) : ℝ) * (⌈Real.sqrt n⌉₊ : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hreal
  have hwalks_le : 2 * L * k ≤ C_w * ⌈Real.sqrt n⌉₊ := by
    calc 2 * L * k ≤ 2 * L * (C_k * ⌈Real.sqrt n⌉₊) := by gcongr
      _ = C_w * ⌈Real.sqrt n⌉₊ := by ring
  have hlen_le : 4 * t ≤ C_l * ⌈Real.logb 2 n⌉₊ := by
    have h1 : (t : ℝ) < (200 : ℝ) * ε₁⁻¹ ^ 8 * Real.logb 2 n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (200 : ℝ) * ε₁⁻¹ ^ 8 ≤ (⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : Real.logb 2 n ≤ (⌈Real.logb 2 n⌉₊ : ℝ) := Nat.le_ceil _
    have ht_le : t ≤ (⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 1) * ⌈Real.logb 2 n⌉₊ := by
      have hreal : (t : ℝ) ≤ ((⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 1 : ℕ) : ℝ) * (⌈Real.logb 2 n⌉₊ : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hreal
    calc 4 * t ≤ 4 * ((⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 1) * ⌈Real.logb 2 n⌉₊) := by gcongr
      _ = C_l * ⌈Real.logb 2 n⌉₊ := by ring
  have hq_bound : (adjListBipTester n hn0 ε).IsQueryBounded
      (C_q * ⌈Real.sqrt n * Real.logb 2 n⌉₊) := by
    have hround_q : (adjListApproxRound n hn0 η (4 * t) k).IsQueryBounded
        (C_samp * ⌈Real.sqrt n⌉₊ + 2 * (4 * t) * k) :=
      (sampleNearUniformVertex_queryBounded n hn0 hη0 hη1).bind fun v ↦
        adjListBipTestIter_queryBounded n (4 * t) k v
    have happrox_q : (adjListApproxBipTest n hn0 η (4 * t) L k).IsQueryBounded
        (L * (C_samp * ⌈Real.sqrt n⌉₊ + 2 * (4 * t) * k)) :=
      ((repeatProg_queryBounded hround_q L).bind fun _ ↦ .pure _ 0).mono (by omega)
    have htest_q : (adjListBipTester n hn0 ε).IsQueryBounded
        (2 * L * (C_samp * ⌈Real.sqrt n⌉₊ + 2 * (4 * t) * k)) := by
      unfold adjListBipTester
      exact (happrox_q.bind (m := L * (C_samp * ⌈Real.sqrt n⌉₊ + 2 * (4 * t) * k))
        fun _ ↦ (happrox_q.bind (m := 0) fun _ ↦ .pure _ 0).mono (by omega)).mono
        (by ring_nf; omega)
    refine htest_q.mono ?_
    have hsq_ceil : ⌈Real.sqrt n⌉₊ ≤ 2 * ⌈Real.sqrt n * Real.logb 2 n⌉₊ := by
      have h1 : (⌈Real.sqrt n⌉₊ : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : Real.sqrt n ≤ Real.sqrt n * Real.logb 2 n := by nlinarith
      have h3 : Real.sqrt n * Real.logb 2 n ≤ (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hreal : (⌈Real.sqrt n⌉₊ : ℝ) ≤ 2 * (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) := by linarith
      exact_mod_cast hreal
    have hprod_ceil : ⌈Real.logb 2 n⌉₊ * ⌈Real.sqrt n⌉₊ ≤
        4 * ⌈Real.sqrt n * Real.logb 2 n⌉₊ := by
      have h1 : (⌈Real.logb 2 n⌉₊ : ℝ) ≤ 2 * Real.logb 2 n := by
        linarith [Nat.ceil_lt_add_one (a := Real.logb 2 n) (by linarith)]
      have h2 : (⌈Real.sqrt n⌉₊ : ℝ) ≤ 2 * Real.sqrt n := by
        linarith [Nat.ceil_lt_add_one (a := Real.sqrt n) (by positivity)]
      have h3 : Real.sqrt n * Real.logb 2 n ≤ (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hreal : (⌈Real.logb 2 n⌉₊ : ℝ) * (⌈Real.sqrt n⌉₊ : ℝ) ≤
          4 * (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) := by
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith
      exact_mod_cast hreal
    have hterm2 : 2 * (4 * t) * k ≤ 8 * C_l * C_k * ⌈Real.sqrt n * Real.logb 2 n⌉₊ := by
      calc 2 * (4 * t) * k
          ≤ 2 * (C_l * ⌈Real.logb 2 n⌉₊) * (C_k * ⌈Real.sqrt n⌉₊) := by gcongr
        _ = 2 * C_l * C_k * (⌈Real.logb 2 n⌉₊ * ⌈Real.sqrt n⌉₊) := by ring
        _ ≤ 2 * C_l * C_k * (4 * ⌈Real.sqrt n * Real.logb 2 n⌉₊) := by gcongr
        _ = 8 * C_l * C_k * ⌈Real.sqrt n * Real.logb 2 n⌉₊ := by ring
    calc 2 * L * (C_samp * ⌈Real.sqrt n⌉₊ + 2 * (4 * t) * k)
        ≤ 2 * L * (C_samp * (2 * ⌈Real.sqrt n * Real.logb 2 n⌉₊) +
            8 * C_l * C_k * ⌈Real.sqrt n * Real.logb 2 n⌉₊) := by gcongr
      _ = C_q * ⌈Real.sqrt n * Real.logb 2 n⌉₊ := by ring
  have hcorrect : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 0 < G.degree v) →
      ∀ O : (q : AdjListQuery n) → adjListSpec n q,
        IsValidAdjListOracle G O →
        (G.IsBipartite → (evalAdjList O (adjListBipTester n hn0 ε) true).toReal = 1) ∧
        (IsFarFromBipartite G ε →
          (2 / 3 : ℝ) ≤ (evalAdjList O (adjListBipTester n hn0 ε) false).toReal) := by
    intro G _ hnoiso O hO
    have hE_card : 0 < G.edgeFinset.card := by
      have hsum : n ≤ ∑ v : Fin n, G.degree v := by
        calc n = ∑ _v : Fin n, 1 := by simp
          _ ≤ ∑ v : Fin n, G.degree v := sum_le_sum fun v _ ↦ hnoiso v
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum; omega
    have hEdbl : 0 < totalDoubledWeight (simpleGraphAdj G) := by
      rw [totalDoubledWeight_simpleGraphAdj]; omega
    have hA : IsMultigraph (simpleGraphAdj G) := isMultigraph_simpleGraphAdj G
    have hbool_add : ∀ p : PMF Bool, (p true).toReal + (p false).toReal = 1 := fun p ↦ by
      have h := p.tsum_coe; rw [tsum_fintype, Fintype.sum_bool] at h
      have h1 := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
    have htester_true : (evalAdjList O (adjListBipTester n hn0 ε) true).toReal =
        ((evalAdjList O (adjListApproxBipTest n hn0 η (4 * t) L k) true).toReal) ^ 2 := by
      unfold adjListBipTester
      simp only [evalAdjList_bind, evalAdjList_pure]
      set q := evalAdjList O (adjListApproxBipTest n hn0 η (4 * t) L k)
      rw [pmf_bind_toReal_adj, Fintype.sum_bool]
      have hf : (q.bind (fun b₂ ↦ PMF.pure (false && b₂)) true).toReal = 0 := by
        rw [pmf_bind_toReal_adj, Fintype.sum_bool]; simp [PMF.pure_apply]
      have ht : (q.bind (fun b₂ ↦ PMF.pure (true && b₂)) true).toReal = (q true).toReal := by
        rw [pmf_bind_toReal_adj, Fintype.sum_bool]; simp [PMF.pure_apply]
      rw [hf, ht, mul_zero, add_zero, sq]
    have happrox_true : (evalAdjList O (adjListApproxBipTest n hn0 η (4 * t) L k) true).toReal =
        ((evalAdjList O (adjListApproxRound n hn0 η (4 * t) k) true).toReal) ^ L := by
      unfold adjListApproxBipTest
      rw [evalAdjList_bind, evalAdjList_repeatProg]
      set p := evalAdjList O (adjListApproxRound n hn0 η (4 * t) k)
      rw [pmf_bind_toReal_adj]
      have hsingle : ∀ r : Fin L → Bool,
          (evalAdjList O (pure (decide (∀ a : Fin L, r a = true))) true).toReal =
          if r = fun _ ↦ true then 1 else 0 := by
        intro r
        rw [evalAdjList_pure, PMF.pure_apply]
        by_cases hr : r = fun _ ↦ true
        · subst hr; simp
        · have hnot : ¬(∀ a : Fin L, r a = true) := fun hall ↦ hr (funext hall)
          simp [hr, hnot]
      simp_rw [hsingle]
      rw [sum_eq_single (fun _ : Fin L ↦ true) (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [iid_apply]
    have hround_true : (evalAdjList O (adjListApproxRound n hn0 η (4 * t) k) true).toReal =
        ∑ v : Fin n, (evalAdjList O (sampleNearUniformVertex n hn0 η) v).toReal *
          (bipTestIter (simpleGraphAdj G) (4 * t) k v true).toReal := by
      unfold adjListApproxRound
      rw [evalAdjList_bind, pmf_bind_toReal_adj]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [evalAdjList_bipTestIter hO (4 * t) k v]
    constructor
    · intro hbip
      have hbipM : IsBipartiteMultigraph (simpleGraphAdj G) :=
        (isBipartiteMultigraph_simpleGraphAdj_iff G).mpr hbip
      have hall1 : ∀ v : Fin n, (bipTestIter (simpleGraphAdj G) (4 * t) k v true).toReal = 1 :=
        fun v ↦ bipTestIter_accept_of_bipartite hA hbipM
          (by rw [rowDeg_simpleGraphAdj]; exact hnoiso v) (4 * t) k
      have hsum_v :
          ∑ v : Fin n, (evalAdjList O (sampleNearUniformVertex n hn0 η) v).toReal = 1 := by
        have h := (evalAdjList O (sampleNearUniformVertex n hn0 η)).tsum_coe
        rw [tsum_fintype] at h
        have h1 := congrArg ENNReal.toReal h
        rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
      rw [htester_true, happrox_true, hround_true]
      simp_rw [hall1, mul_one, hsum_v, one_pow]
    · intro hfar
      have hmc : maxCutVal (simpleGraphAdj G) ≤ 1 - ε :=
        (far_from_bipartite_iff_maxCutVal_le G hE_card ε).mp hfar
      have hexact_rej :
          (2 / 3 : ℝ) < (bipTest (simpleGraphAdj G) hEdbl (4 * t) ε' false).toReal := by
        by_contra hle
        push Not at hle
        have hmain := thm_main hA hEdbl (by simpa using hn) hε₁0 hε₁1
        rw [Fintype.card_fin] at hmain
        have hgt : 1 - ε₁ ≤ maxCutVal (simpleGraphAdj G) := hmain hle
        simp only [ε₁] at hgt
        linarith
      have hexact_acc : (bipTest (simpleGraphAdj G) hEdbl (4 * t) ε' true).toReal < 1 / 3 := by
        linarith [bipTest_toReal_false_add_true (simpleGraphAdj G) hEdbl (4 * t) ε']
      have hdist_v : dist (evalAdjList O (sampleNearUniformVertex n hn0 η))
          (stationaryDist (simpleGraphAdj G) hEdbl) ≤ 2 * η :=
        sampleNearUniformVertex_dist_le hn hnoiso hO hη0 hη1
      have hround_diff :
          |(evalAdjList O (adjListApproxRound n hn0 η (4 * t) k) true).toReal -
            (bipTestOneRound (simpleGraphAdj G) hEdbl (4 * t) k true).toReal| ≤ 2 * η := by
        have hmu_round : (bipTestOneRound (simpleGraphAdj G) hEdbl (4 * t) k true).toReal =
            ∑ v : Fin n, (stationaryDist (simpleGraphAdj G) hEdbl v).toReal *
              (bipTestIter (simpleGraphAdj G) (4 * t) k v true).toReal := by
          rw [bipTestOneRound_eq_bind, pmf_bind_toReal_adj]
        rw [hround_true, hmu_round, ← sum_sub_distrib]
        have hrew : ∑ v : Fin n,
            ((evalAdjList O (sampleNearUniformVertex n hn0 η) v).toReal *
              (bipTestIter (simpleGraphAdj G) (4 * t) k v true).toReal -
            (stationaryDist (simpleGraphAdj G) hEdbl v).toReal *
              (bipTestIter (simpleGraphAdj G) (4 * t) k v true).toReal) =
            ∑ v : Fin n,
              ((evalAdjList O (sampleNearUniformVertex n hn0 η) v).toReal -
                (stationaryDist (simpleGraphAdj G) hEdbl v).toReal) *
              (bipTestIter (simpleGraphAdj G) (4 * t) k v true).toReal :=
          sum_congr rfl fun v _ ↦ by ring
        rw [hrew]
        refine (abs_sum_pmf_diff_mul_le _ _ (fun _ ↦ ENNReal.toReal_nonneg) fun v ↦ ?_).trans
          hdist_v
        linarith [hbool_add (bipTestIter (simpleGraphAdj G) (4 * t) k v),
          ENNReal.toReal_nonneg (a := bipTestIter (simpleGraphAdj G) (4 * t) k v false)]
      have happrox_diff :
          |(evalAdjList O (adjListApproxBipTest n hn0 η (4 * t) L k) true).toReal -
            (bipTest (simpleGraphAdj G) hEdbl (4 * t) ε' true).toReal| ≤ 1 / 5 := by
        have hbip_true : (bipTest (simpleGraphAdj G) hEdbl (4 * t) ε' true).toReal =
            ((bipTestOneRound (simpleGraphAdj G) hEdbl (4 * t) k true).toReal) ^ L := by
          simpa [L, k, Fintype.card_fin] using
            bipTest_toReal_true (simpleGraphAdj G) hEdbl (4 * t) ε'
        rw [happrox_true, hbip_true]
        have hle1 : ∀ p : PMF Bool, (p true).toReal ≤ 1 := fun p ↦ by
          linarith [hbool_add p, ENNReal.toReal_nonneg (a := p false)]
        have hpow_diff := abs_pow_sub_pow_le ENNReal.toReal_nonneg
          (hle1 (evalAdjList O (adjListApproxRound n hn0 η (4 * t) k)))
          ENNReal.toReal_nonneg
          (hle1 (bipTestOneRound (simpleGraphAdj G) hEdbl (4 * t) k)) L
        have hL_lt : (L : ℝ) < 4 / ε' + 1 := by
          simp only [L, bipTestNumStarts_eq]
          exact Nat.ceil_lt_add_one (by positivity)
        have hL_prod : (L : ℝ) * (2 * η) ≤ 1 / 5 := by
          have h2η : 2 * η = ε' / 40 := by simp only [η]; ring
          rw [h2η]
          have h1 : (L : ℝ) * (ε' / 40) ≤ (4 / ε' + 1) * (ε' / 40) :=
            mul_le_mul_of_nonneg_right hL_lt.le (by positivity)
          have h2 : (4 / ε' + 1) * (ε' / 40) = 1 / 10 + ε' / 40 := by
            field_simp [hε'0.ne']; ring
          linarith
        exact hpow_diff.trans ((mul_le_mul_of_nonneg_left hround_diff (Nat.cast_nonneg L)).trans
          hL_prod)
      have happrox_acc : (evalAdjList O (adjListApproxBipTest n hn0 η (4 * t) L k) true).toReal ≤
          8 / 15 := by
        have := (abs_le.mp happrox_diff).2
        linarith
      have htester_acc : (evalAdjList O (adjListBipTester n hn0 ε) true).toReal ≤ 1 / 3 := by
        rw [htester_true]
        have hsq : ((evalAdjList O (adjListApproxBipTest n hn0 η (4 * t) L k) true).toReal) ^ 2 ≤
            (8 / 15 : ℝ) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg happrox_acc 2
        linarith [show (8 / 15 : ℝ) ^ 2 ≤ 1 / 3 by norm_num]
      linarith [hbool_add (evalAdjList O (adjListBipTester n hn0 ε))]
  refine ⟨hwalks_le, hlen_le, hq_bound, ?_, ?_⟩
  · rw [isAdjListBipTester_iff]
    intro G _ hnoiso O hO
    exact ⟨fun h ↦ by linarith [(hcorrect G hnoiso O hO).1 h], (hcorrect G hnoiso O hO).2⟩
  · intro G _ hnoiso O hO hbip
    exact (hcorrect G hnoiso O hO).1 hbip

end MainInformalTheorem

end Papers.arxiv_2606_13583
