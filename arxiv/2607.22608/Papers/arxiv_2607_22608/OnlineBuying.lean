module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushan Li, "Learnable Predictions Need Not
   Be Actionable: Proper Repair Dimension for Online Buying", arXiv:2607.22608,
   https://arxiv.org/abs/2607.22608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Defs.Unbundled
public import Papers.arxiv_2607_22608.LittlestoneGap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Learnable Predictions Need Not Be Actionable (Section 4 of `arXiv:2607.22608`)

This module formalizes Section 4 (`sec:buying-gap`) together with the shared monotone online buying
problem abstraction from Definition 5.1 of Yushan Li, *Learnable Predictions Need Not Be
Actionable: Proper Repair Dimension for Online Buying* (`arXiv:2607.22608`).

## Main definitions

* `Papers.arxiv_2607_22608.MonotoneBuyingProblem`: a monotone online buying problem
  `P = (A, c, R, Serve)` with finite resource set `A`, positive costs `c : A → ℝ_{>0}`, and
  upward-closed service families `Serve(r) ⊆ 2^A` (Definition 5.1).
* `Papers.arxiv_2607_22608.inducedBuyingProblem`: the unit-cost online buying instance induced
  by a finite binary concept class `H` (Definition 4.1).
* `Papers.arxiv_2607_22608.ProperActionableAlgorithm`: deterministic proper actionable algorithms
  maintaining a monotone bought set and a bought live hypothesis (Definition 4.2).
* `Papers.arxiv_2607_22608.inducedTerminalBenchmark`: the terminal benchmark `uOPT` for the
  induced instance.
* `Papers.arxiv_2607_22608.optimalBuyingCost`: the optimal deterministic worst-case proper
  actionable buying cost over realizable labeled sequences.

## Main results

* `Papers.arxiv_2607_22608.proper_actionable_buying_cost_eq`: Theorem 4.3 (`thm:buying-gap`),
  showing `uOPT = 1` on every realizable sequence and `optimalBuyingCost H = 1 + PRD(H)`.
* `Papers.arxiv_2607_22608.learnable_predictions_need_not_be_actionable`: Corollary 4.4
  (`cor:learnable-not-actionable`), showing that `U_{2^d}` has `uOPT = 1`, `Ldim(U_{2^d}) = d`,
  and optimal deterministic proper actionable cost `2^d`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_22608

open Cslib.MachineLearning.OnlineLearning.MistakeBound
  (consistent consistent_nil littlestoneDim)

universe u v w

/-! ### Monotone online buying problems (Definition 5.1) -/

/-- **Definition 5.1 (Monotone online buying problem)**: A tuple `P = (A, c, R, Serve)` where `A`
is a finite resource set, `c : A → ℝ` assigns strictly positive costs, `R` is the request universe,
and every service family `Serve(r) ⊆ 2^A` is upward closed (`IsUpperSet`). -/
@[ext]
structure MonotoneBuyingProblem (A : Type u) (R : Type v) [Fintype A] where
  /-- Positive cost `c(a) > 0` of each resource `a ∈ A`. -/
  cost : A → ℝ
  /-- Every resource has strictly positive cost. -/
  cost_pos : ∀ a : A, 0 < cost a
  /-- Service family `Serve(r) ⊆ 2^A` for each request `r ∈ R`. -/
  serve : R → Set (Finset A)
  /-- Upward closure: every superset of a serving set also serves `r`. -/
  serve_upper : ∀ r : R, IsUpperSet (serve r)

namespace MonotoneBuyingProblem

variable {A : Type u} {R : Type v} [Fintype A]

/-- Total additive cost `cost(S) = ∑_{a ∈ S} c(a)` of a resource set `S ⊆ A`. -/
def setCost (P : MonotoneBuyingProblem A R) (S : Finset A) : ℝ :=
  ∑ a ∈ S, P.cost a

/-- The empty resource set has cost `0`. -/
@[simp]
theorem setCost_empty (P : MonotoneBuyingProblem A R) : P.setCost ∅ = 0 := by
  simp [setCost]

/-- The cost of a singleton resource set `{a}` is `c(a)`. -/
@[simp]
theorem setCost_singleton (P : MonotoneBuyingProblem A R) (a : A) :
    P.setCost {a} = P.cost a := by
  simp [setCost]

/-- Inserting a fresh resource `a ∉ S` adds `P.cost a` to `P.setCost S`. -/
theorem setCost_insert [DecidableEq A] (P : MonotoneBuyingProblem A R) {a : A} {S : Finset A}
    (ha : a ∉ S) : P.setCost (insert a S) = P.cost a + P.setCost S :=
  Finset.sum_insert ha

/-- Cost of a set written as `∑ a ∈ S, P.cost a`. -/
theorem setCost_eq_sum (P : MonotoneBuyingProblem A R) (S : Finset A) :
    P.setCost S = ∑ a ∈ S, P.cost a := by
  rfl

/-- Every resource set has nonnegative cost. -/
theorem setCost_nonneg (P : MonotoneBuyingProblem A R) (S : Finset A) :
    0 ≤ P.setCost S :=
  Finset.sum_nonneg fun a _ => (P.cost_pos a).le

/-- Resource-set cost is monotone under set inclusion. -/
@[gcongr]
theorem setCost_mono (P : MonotoneBuyingProblem A R) {S T : Finset A} (hST : S ⊆ T) :
    P.setCost S ≤ P.setCost T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun a _ _ => (P.cost_pos a).le

/-- Subadditivity of resource-set cost under binary union. -/
theorem setCost_union_le [DecidableEq A] (P : MonotoneBuyingProblem A R) (S T : Finset A) :
    P.setCost (S ∪ T) ≤ P.setCost S + P.setCost T := by
  have h1 : P.setCost (S ∪ T) + P.setCost (S ∩ T) = P.setCost S + P.setCost T := by
    simpa [setCost] using Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := P.cost)
  have h2 : 0 ≤ P.setCost (S ∩ T) := P.setCost_nonneg (S ∩ T)
  linarith

/-- Subadditivity of resource-set cost over finite indexed unions. -/
theorem setCost_biUnion_le {ι : Type*} [DecidableEq A] (P : MonotoneBuyingProblem A R)
    (s : Finset ι) (f : ι → Finset A) :
    P.setCost (s.biUnion f) ≤ ∑ i ∈ s, P.setCost (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 := P.setCost_union_le (f i) (s.biUnion f)
    linarith

/-- Upward closure of `serve`: if `S ⊆ T` and `S` serves `r`, then `T` serves `r`. -/
theorem serve_mono (P : MonotoneBuyingProblem A R) {r : R} {S T : Finset A}
    (hST : S ⊆ T) (hS : S ∈ P.serve r) : T ∈ P.serve r :=
  P.serve_upper r hST hS

end MonotoneBuyingProblem

/-! ### Induced proper actionable buying instance (Definition 4.1) -/

variable {X : Type u}

/-- **Definition 4.1 (Induced proper actionable buying instance)**: Given a finite binary concept
class `H`, the unit-cost monotone online buying instance has resource set `A_H = {a_h : h ∈ H}`
(represented by the subtype `{h // h ∈ H}`), unit costs `c(a_h) = 1`, request universe `X × Bool`,
and service family `Serve(x, b) = {S ⊆ A_H | ∃ a_h ∈ S, h(x) = b}`. -/
def inducedBuyingProblem (H : Finset (X → Bool)) :
    MonotoneBuyingProblem {h // h ∈ H} (X × Bool) where
  cost _ := 1
  cost_pos _ := zero_lt_one
  serve p := {S : Finset {h // h ∈ H} | ∃ a ∈ S, a.1 p.1 = p.2}
  serve_upper p S T hST := by
    rintro ⟨a, haS, hap⟩
    exact ⟨a, hST haS, hap⟩

/-- In the induced unit-cost instance, `cost(S) = |S|`. -/
theorem setCost_inducedBuyingProblem (H : Finset (X → Bool)) (S : Finset {h // h ∈ H}) :
    (inducedBuyingProblem H).setCost S = (S.card : ℝ) := by
  simp [MonotoneBuyingProblem.setCost, inducedBuyingProblem]

/-- A singleton `{a_h}` serves `(x, b)` in the induced instance iff `h x = b`. -/
theorem singleton_mem_serve_induced_iff (H : Finset (X → Bool)) (a : {h // h ∈ H})
    (p : X × Bool) :
    ({a} : Finset {h // h ∈ H}) ∈ (inducedBuyingProblem H).serve p ↔ a.1 p.1 = p.2 := by
  simp [inducedBuyingProblem]

/-! ### Proper actionable algorithms (Definition 4.2) -/

/-- **Definition 4.2 (Proper actionable algorithm)**: A deterministic proper actionable algorithm
for the induced instance of `H` maintains a monotone bought set `A_t ⊆ A_H` and a live hypothesis
`h_t ∈ V_t` whose singleton resource `a_{h_t}` lies in `A_t` at every realizable prefix. -/
@[ext]
structure ProperActionableAlgorithm (H : Finset (X → Bool)) where
  /-- Monotone bought resource set `A_t ⊆ A_H` after observing prefix `hist`. -/
  bought : List (X × Bool) → Finset {h // h ∈ H}
  /-- Live hypothesis `h_t ∈ V_t` after observing prefix `hist`. -/
  liveHyp : List (X × Bool) → (X → Bool)
  /-- Monotonicity: appending a labeled example preserves all previously bought resources. -/
  bought_mono : ∀ (hist : List (X × Bool)) (p : X × Bool),
    (consistent H (hist ++ [p])).Nonempty → bought hist ⊆ bought (hist ++ [p])
  /-- Properness: on every realizable prefix, `liveHyp hist` lies in the current version space. -/
  liveHyp_mem : ∀ hist : List (X × Bool),
    (consistent H hist).Nonempty → liveHyp hist ∈ consistent H hist
  /-- Actionability: on every realizable prefix, the resource for `liveHyp hist` is bought. -/
  liveHyp_bought : ∀ (hist : List (X × Bool)) (hne : (consistent H hist).Nonempty),
    ⟨liveHyp hist, consistent_subset H hist (liveHyp_mem hist hne)⟩ ∈ bought hist

namespace ProperActionableAlgorithm

variable {H : Finset (X → Bool)}

/-- The underlying deterministic `ProperRepairStrategy` of a proper actionable algorithm. -/
def toStrategy (alg : ProperActionableAlgorithm H) : ProperRepairStrategy H where
  choose := alg.liveHyp
  mem_consistent := alg.liveHyp_mem

/-- The online buying cost `|A_T|` of `alg` on a labeled sequence `S`. -/
def buyingCost (alg : ProperActionableAlgorithm H) (S : List (X × Bool)) : ℕ :=
  (alg.bought S).card

/-- The real-valued monotone union cost of `alg` equals `buyingCost`. -/
theorem setCost_bought_eq_buyingCost (alg : ProperActionableAlgorithm H) (S : List (X × Bool)) :
    (inducedBuyingProblem H).setCost (alg.bought S) = (alg.buyingCost S : ℝ) :=
  setCost_inducedBuyingProblem H (alg.bought S)

/-- Monotonicity of `bought` along prefixes of a realizable sequence `S`. -/
theorem bought_take_subset (alg : ProperActionableAlgorithm H) {S : List (X × Bool)}
    (hS : (consistent H S).Nonempty) {t : ℕ} (ht : t ≤ S.length) :
    alg.bought (S.take t) ⊆ alg.bought S := by
  have hgen : ∀ k ≤ S.length, alg.bought (S.take k) ⊆ alg.bought (S.take S.length) := by
    intro k hk
    -- Induct downwards on `S.length - k`.
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d generalizing k with
    | zero =>
      simp only [Nat.add_zero] at hd
      rw [hd]
    | succ d ih =>
      have hklt : k < S.length := by omega
      have htake_succ : S.take (k + 1) = S.take k ++ [S[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]
        rfl
      have hne_succ : (consistent H (S.take k ++ [S[k]])).Nonempty := by
        rw [← htake_succ]
        exact consistent_take_nonempty hS (k + 1)
      have hstep : alg.bought (S.take k) ⊆ alg.bought (S.take (k + 1)) := by
        rw [htake_succ]
        exact alg.bought_mono (S.take k) S[k] hne_succ
      exact hstep.trans (ih (k + 1) (by omega))
  simpa [List.take_length] using hgen t ht

/-- Actionability implies that at every step `t < S.length`, the bought set after step `t + 1`
serves the labeled request `S[t]`. -/
theorem bought_serves (alg : ProperActionableAlgorithm H) {S : List (X × Bool)}
    (hS : (consistent H S).Nonempty) {t : ℕ} (ht : t < S.length) :
    alg.bought (S.take (t + 1)) ∈ (inducedBuyingProblem H).serve S[t] := by
  have hne : (consistent H (S.take (t + 1))).Nonempty := consistent_take_nonempty hS (t + 1)
  refine ⟨⟨alg.liveHyp (S.take (t + 1)),
      consistent_subset H _ (alg.liveHyp_mem _ hne)⟩,
    alg.liveHyp_bought _ hne, ?_⟩
  have hmem := (Finset.mem_filter.mp (alg.liveHyp_mem _ hne)).2 S[t]
  refine hmem ?_
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  exact List.mem_append_right _ (by simp)

end ProperActionableAlgorithm

/-- Worst-case proper actionable buying cost of `alg` over all realizable sequences, in `ℕ∞`. -/
noncomputable def worstCaseBuyingCost {H : Finset (X → Bool)}
    (alg : ProperActionableAlgorithm H) : ℕ∞ :=
  ⨆ (S : List (X × Bool)) (_ : (consistent H S).Nonempty), (alg.buyingCost S : ℕ∞)

/-- Optimal deterministic worst-case proper actionable buying cost of `H`, in `ℕ∞`. -/
noncomputable def optimalBuyingCost (H : Finset (X → Bool)) : ℕ∞ :=
  ⨅ alg : ProperActionableAlgorithm H, worstCaseBuyingCost alg

/-- Upper bound criterion for `worstCaseBuyingCost`. -/
theorem worstCaseBuyingCost_le_iff {H : Finset (X → Bool)} {alg : ProperActionableAlgorithm H}
    {m : ℕ∞} :
    worstCaseBuyingCost alg ≤ m ↔
      ∀ S : List (X × Bool), (consistent H S).Nonempty → (alg.buyingCost S : ℕ∞) ≤ m := by
  simp [worstCaseBuyingCost]

/-- Every realizable sequence bounds `worstCaseBuyingCost` from below. -/
theorem buyingCost_le_worstCaseBuyingCost {H : Finset (X → Bool)}
    {alg : ProperActionableAlgorithm H} {S : List (X × Bool)} (hS : (consistent H S).Nonempty) :
    (alg.buyingCost S : ℕ∞) ≤ worstCaseBuyingCost alg :=
  le_iSup₂ (f := fun S (_ : (consistent H S).Nonempty) => (alg.buyingCost S : ℕ∞)) S hS

/-! ### Terminal benchmark `uOPT` and Theorem 4.3 (`thm:buying-gap`) -/

/-- The terminal benchmark `uOPT = min_{h ∈ V_T} cost({a_h})` for the induced instance (with `⊤`
when the terminal version space is empty). -/
noncomputable def inducedTerminalBenchmark (H : Finset (X → Bool)) (S : List (X × Bool)) : EReal :=
  if hne : (consistent H S).Nonempty then
    (((consistent H S).attach.image fun h =>
      (inducedBuyingProblem H).setCost {⟨h.1, consistent_subset H S h.2⟩}).min'
        (by
          obtain ⟨h, hh⟩ := hne
          exact ⟨_, Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_attach _ _, rfl⟩⟩) : ℝ)
  else ⊤

/-- When the terminal version space is empty, `inducedTerminalBenchmark H S = ⊤`. -/
theorem inducedTerminalBenchmark_eq_top {H : Finset (X → Bool)} {S : List (X × Bool)}
    (hempty : ¬ (consistent H S).Nonempty) :
    inducedTerminalBenchmark H S = ⊤ := by
  rw [inducedTerminalBenchmark, dite_eq_right hempty]

/-- Part 1 of Theorem 4.3: on every realizable labeled sequence `S`, the terminal benchmark
satisfies `uOPT = 1`. -/
theorem inducedTerminalBenchmark_eq_one {H : Finset (X → Bool)} {S : List (X × Bool)}
    (hS : (consistent H S).Nonempty) :
    inducedTerminalBenchmark H S = (1 : EReal) := by
  classical
  rw [inducedTerminalBenchmark, dite_eq_left hS]
  set vals : Finset ℝ :=
    (consistent H S).attach.image fun h =>
      (inducedBuyingProblem H).setCost {⟨h.1, consistent_subset H S h.2⟩}
  have hvals_ne : vals.Nonempty := by
    obtain ⟨h, hh⟩ := hS
    exact ⟨_, Finset.mem_image.mpr ⟨⟨h, hh⟩, Finset.mem_attach _ _, rfl⟩⟩
  have himg : vals = {(1 : ℝ)} := by
    ext r
    simp only [vals, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      setCost_inducedBuyingProblem, Finset.card_singleton, Nat.cast_one, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, hr⟩ => hr.symm, fun hr => let ⟨h, hh⟩ := hS; ⟨h, hh, hr.symm⟩⟩
  have hmin : vals.min' hvals_ne = (1 : ℝ) :=
    Finset.mem_singleton.mp (himg ▸ Finset.min'_mem vals hvals_ne)
  change (vals.min' hvals_ne : EReal) = (1 : EReal)
  rw [hmin]
  rfl

/-- Companion offline-service check: for every nonempty realizable sequence `S`, there exists a
singleton resource set of cost `1` serving every request in `S`, and every set serving all requests
in `S` has cost at least `1`. -/
theorem induced_offline_serving_cost_eq_one {H : Finset (X → Bool)} {S : List (X × Bool)}
    (hS : (consistent H S).Nonempty) (hne : S ≠ []) :
    (∃ A : Finset {h // h ∈ H},
        (∀ p ∈ S, A ∈ (inducedBuyingProblem H).serve p) ∧
          (inducedBuyingProblem H).setCost A = 1) ∧
      (∀ A : Finset {h // h ∈ H},
        (∀ p ∈ S, A ∈ (inducedBuyingProblem H).serve p) →
          1 ≤ (inducedBuyingProblem H).setCost A) := by
  constructor
  · obtain ⟨h, hh⟩ := hS
    refine ⟨{⟨h, consistent_subset H S hh⟩}, fun p hp => ?_, ?_⟩
    · exact (singleton_mem_serve_induced_iff H ⟨h, consistent_subset H S hh⟩ p).mpr
        ((Finset.mem_filter.mp hh).2 p hp)
    · simp [inducedBuyingProblem]
  · intro A hA
    cases S with
    | nil => exact absurd rfl hne
    | cons p rest =>
      obtain ⟨a, haA, _⟩ := hA p List.mem_cons_self
      rw [setCost_inducedBuyingProblem]
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, haA⟩
      exact_mod_cast hpos

/-- For any strategy `σ`, the number of distinct hypotheses visited along `S` is at most
`1 + repairCountFrom σ hist S`. -/
theorem card_visitedHypothesesFrom_le {H : Finset (X → Bool)} (σ : ProperRepairStrategy H)
    (hist S : List (X × Bool)) :
    (visitedHypothesesFrom σ hist S).card ≤ 1 + repairCountFrom σ hist S := by
  classical
  induction S generalizing hist with
  | nil =>
    have hset : visitedHypothesesFrom σ hist [] = {σ.choose hist} := by
      ext g
      simp only [mem_visitedHypothesesFrom, List.length_nil, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun ⟨_, ht, hg⟩ => by subst ht; simpa using hg.symm,
        fun hg => ⟨0, rfl, by simpa using hg.symm⟩⟩
    rw [hset, Finset.card_singleton, repairCountFrom_nil]
  | cons p S ih =>
    rw [visitedHypothesesFrom_cons]
    have hih := ih (hist ++ [p])
    by_cases heq : σ.choose (hist ++ [p]) = σ.choose hist
    · have hmem : σ.choose hist ∈ visitedHypothesesFrom σ (hist ++ [p]) S :=
        (mem_visitedHypothesesFrom σ (hist ++ [p]) S).mpr ⟨0, Nat.zero_le _, by simpa using heq⟩
      rw [Finset.insert_eq_of_mem hmem, repairCountFrom_cons_of_eq σ hist p S heq]
      exact hih
    · rw [repairCountFrom_cons_of_ne σ hist p S heq]
      have hcard := Finset.card_insert_le (σ.choose hist) (visitedHypothesesFrom σ (hist ++ [p]) S)
      omega

/-- The Bellman proper actionable algorithm: runs `bellmanStrategy H` and buys every activated
live hypothesis along the prefix. -/
noncomputable def bellmanActionableAlgorithm (H : Finset (X → Bool)) :
    ProperActionableAlgorithm H where
  bought hist :=
    if hne : (consistent H hist).Nonempty then
      by
        classical
        exact (Finset.range (hist.length + 1)).attach.image fun t =>
          ⟨(bellmanStrategy H).choose (hist.take t.1),
            consistent_subset H (hist.take t.1)
              ((bellmanStrategy H).mem_consistent (hist.take t.1)
                (consistent_take_nonempty hne t.1))⟩
    else ∅
  liveHyp := (bellmanStrategy H).choose
  bought_mono hist p hne := by
    classical
    have hne_hist : (consistent H hist).Nonempty := consistent_nonempty_of_append hne
    rw [dite_eq_left hne_hist, dite_eq_left hne]
    intro a ha
    obtain ⟨⟨t, ht⟩, _, rfl⟩ := Finset.mem_image.mp ha
    have ht_le : t ≤ hist.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have ht' : t ∈ Finset.range ((hist ++ [p]).length + 1) := by
      simp only [Finset.mem_range, List.length_append, List.length_singleton]
      omega
    refine Finset.mem_image.mpr ⟨⟨t, ht'⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    simp only [List.take_append_of_le_length ht_le]
  liveHyp_mem := (bellmanStrategy H).mem_consistent
  liveHyp_bought hist hne := by
    classical
    rw [dite_eq_left hne]
    have hlen : hist.length ∈ Finset.range (hist.length + 1) := Finset.mem_range.mpr (by omega)
    refine Finset.mem_image.mpr ⟨⟨hist.length, hlen⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    simp

/-- Upper bound of Theorem 4.3: on every realizable sequence `S`, `bellmanActionableAlgorithm H`
pays at most `1 + PRD(H)`. -/
theorem buyingCost_bellmanActionableAlgorithm_le {H : Finset (X → Bool)} {S : List (X × Bool)}
    (hS : (consistent H S).Nonempty) :
    (bellmanActionableAlgorithm H).buyingCost S ≤ 1 + prd H := by
  classical
  have hsub :
      ((bellmanActionableAlgorithm H).bought S).image Subtype.val ⊆
        visitedHypotheses (bellmanStrategy H) S := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    simp only [bellmanActionableAlgorithm, dite_eq_left hS, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists] at ha
    obtain ⟨t, ht, hEq⟩ := ha
    rw [visitedHypotheses_eq_from]
    exact (mem_visitedHypothesesFrom (bellmanStrategy H) [] S).mpr
      ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), by simp [← hEq]⟩
  have hcard_eq :
      (((bellmanActionableAlgorithm H).bought S).image Subtype.val).card =
        (bellmanActionableAlgorithm H).buyingCost S :=
    Finset.card_image_of_injective _ Subtype.val_injective
  calc (bellmanActionableAlgorithm H).buyingCost S
      = (((bellmanActionableAlgorithm H).bought S).image Subtype.val).card := hcard_eq.symm
    _ ≤ (visitedHypotheses (bellmanStrategy H) S).card := Finset.card_le_card hsub
    _ ≤ 1 + repairCount (bellmanStrategy H) S := by
        rw [visitedHypotheses_eq_from, repairCount_eq_repairCountFrom]
        exact card_visitedHypothesesFrom_le (bellmanStrategy H) [] S
    _ ≤ 1 + prd H := Nat.add_le_add_left (repairCount_bellmanStrategy_le hS) 1

/-- Lower bound of Theorem 4.3: every deterministic proper actionable algorithm pays at least
`1 + PRD(H)` on some realizable labeled sequence. -/
theorem exists_realizable_buyingCost_ge {H : Finset (X → Bool)} (hH : H.Nonempty)
    (alg : ProperActionableAlgorithm H) :
    ∃ S : List (X × Bool), (consistent H S).Nonempty ∧ 1 + prd H ≤ alg.buyingCost S := by
  classical
  obtain ⟨S, hS, hge⟩ := exists_realizable_visitedHypotheses_ge hH alg.toStrategy
  refine ⟨S, hS, ?_⟩
  have hsub :
      visitedHypotheses alg.toStrategy S ⊆ (alg.bought S).image Subtype.val := by
    intro g hg
    rw [visitedHypotheses_eq_from] at hg
    obtain ⟨t, ht, rfl⟩ := (mem_visitedHypothesesFrom alg.toStrategy [] S).mp hg
    have hne_t : (consistent H (S.take t)).Nonempty := consistent_take_nonempty hS t
    have hmem_t :
        ⟨alg.liveHyp (S.take t), consistent_subset H _ (alg.liveHyp_mem _ hne_t)⟩ ∈
          alg.bought (S.take t) :=
      alg.liveHyp_bought _ hne_t
    have hmem_S := alg.bought_take_subset hS ht hmem_t
    exact Finset.mem_image.mpr ⟨_, hmem_S, by simp [ProperActionableAlgorithm.toStrategy]⟩
  calc 1 + prd H
      ≤ (visitedHypotheses alg.toStrategy S).card := hge
    _ ≤ ((alg.bought S).image Subtype.val).card := Finset.card_le_card hsub
    _ ≤ (alg.bought S).card := Finset.card_image_le

/-- **Theorem 4.3 (Proper actionable buying cost equals `1 + PRD`, `thm:buying-gap`)**: For every
nonempty finite binary concept class `H`:
1. on every realizable labeled sequence `S`, the terminal benchmark satisfies `uOPT = 1`;
2. the optimal deterministic worst-case proper actionable buying cost over realizable labeled
   sequences is exactly `1 + PRD(H)`. -/
theorem proper_actionable_buying_cost_eq {H : Finset (X → Bool)} (hH : H.Nonempty) :
    (∀ S : List (X × Bool), (consistent H S).Nonempty → inducedTerminalBenchmark H S = 1) ∧
      optimalBuyingCost H = ((1 + prd H : ℕ) : ℕ∞) := by
  refine ⟨fun _ hS => inducedTerminalBenchmark_eq_one hS, ?_⟩
  apply le_antisymm
  · refine (iInf_le _ (bellmanActionableAlgorithm H)).trans ?_
    exact worstCaseBuyingCost_le_iff.mpr fun _ hS => by
      exact_mod_cast buyingCost_bellmanActionableAlgorithm_le hS
  · refine le_iInf fun alg => ?_
    obtain ⟨S, hS, hge⟩ := exists_realizable_buyingCost_ge hH alg
    exact le_trans (by exact_mod_cast hge) (buyingCost_le_worstCaseBuyingCost hS)

/-- **Corollary 4.4 (Learnable predictions need not be actionable,
`cor:learnable-not-actionable`)**: For the universal coordinate class `U_{2^d}` (`d : ℕ`), the
induced proper actionable buying instance satisfies `uOPT = 1` on every realizable sequence,
`Ldim(U_{2^d}) = d` (equivalently `littlestoneDim U_{2^d} = d`), and optimal deterministic proper
actionable buying cost `2^d`. -/
theorem learnable_predictions_need_not_be_actionable (d : ℕ) :
    (∀ S : List (Finset (Fin (2 ^ d)) × Bool),
        (consistent (universalClass (2 ^ d)) S).Nonempty →
          inducedTerminalBenchmark (universalClass (2 ^ d)) S = 1) ∧
      recursiveLdim (universalClass (2 ^ d)) = d ∧
      littlestoneDim (universalClass (2 ^ d) : Set (Finset (Fin (2 ^ d)) → Bool)) = (d : ℕ∞) ∧
      optimalBuyingCost (universalClass (2 ^ d)) = ((2 ^ d : ℕ) : ℕ∞) := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨huopt, hcost⟩ := proper_actionable_buying_cost_eq (universalClass_nonempty hpos)
  obtain ⟨hldim, hprd⟩ := exponential_gap d
  refine ⟨huopt, hldim, littlestoneDim_universalClass_pow d, ?_⟩
  rw [hcost, hprd]
  have hadd : 1 + (2 ^ d - 1) = 2 ^ d := by omega
  rw [hadd]

end Papers.arxiv_2607_22608
