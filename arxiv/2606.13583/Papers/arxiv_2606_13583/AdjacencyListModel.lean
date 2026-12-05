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

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.IID
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2606_13583.Defs
public import Papers.arxiv_2606_13583.RandomWalkAlgorithm
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_13583.BasicLemmas

/-!
# Adjacency-List Oracle Model and Random-Walk Subroutines

This module formalizes Definitions 1.1–1.2 (`def:property_tester`), the equivalence between
`\varepsilon`-farness from bipartiteness and `\mathrm{val}_{\mathrm{MC}}(G) \le 1 - \varepsilon`,
and the adjacency-list random-walk oracle subroutines used by `BipTest` in Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`).

## Main definitions

- `AdjListQuery`, `adjListSpec`, `IsValidAdjListOracle`, `evalAdjList`: Definition 1.1
  (adjacency-list oracle with degree queries and adversarial-order local neighbor queries).
- `IsFarFromBipartite`, `IsAdjListBipTester`: Definition 1.2 (`def:property_tester`).
- `sampleBinom`, `adjListWalkStep`, `adjListWalk`, `adjListLazyWalk`, `repeatProg`,
  `adjListBipTestIter`: oracle implementations of `BipTest`'s random walks.

## Main results

- `far_from_bipartite_iff_maxCutVal_le`: a nonempty simple graph `G` is `\varepsilon`-far from
  bipartiteness iff `\mathrm{val}_{\mathrm{MC}}(G) \le 1 - \varepsilon`.
- `adjListBipTestIter_queryBounded` & `evalAdjList_bipTestIter`: query bound and exact
  distribution agreement with `bipTestIter`.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib Cslib.WeightedCut Cslib.Probability.PMF

/-! ### Definitions 1.1–1.2: Adjacency-List Oracle and Property Testing -/

section AdjacencyListModel

/-- Query type for the adjacency-list model (Definition 1.1):
- `Sum.inl v`: degree query asking for `\deg_G(v)`.
- `Sum.inr (v, i)`: local neighbor query asking for the `i`-th neighbor of `v` (`1 ≤ i ≤ deg(v)`),
  or `none` (`⊥`) otherwise. -/
abbrev AdjListQuery (n : ℕ) : Type :=
  Fin n ⊕ (Fin n × ℤ)

/-- Response specification for the adjacency-list oracle. -/
abbrev adjListSpec (n : ℕ) : AdjListQuery n → Type
  | Sum.inl _ => ℕ
  | Sum.inr _ => Option (Fin n)

/-- A deterministic adjacency-list oracle `O` is valid for a simple graph `G` on `Fin n` if degree
queries return `G.degree v`, out-of-range neighbor queries return `none`, and in-range neighbor
queries `1 ≤ i ≤ G.degree v` enumerate `G.neighborSet v` in some arbitrary (possibly adversarial)
order (Definition 1.1). -/
structure IsValidAdjListOracle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : (q : AdjListQuery n) → adjListSpec n q) : Prop where
  deg_eq : ∀ v : Fin n, O (Sum.inl v) = G.degree v
  nbr_out_of_range : ∀ (v : Fin n) (i : ℤ), ¬(1 ≤ i ∧ i ≤ G.degree v) → O (Sum.inr (v, i)) = none
  nbr_bijection : ∀ v : Fin n,
    ∃ e : Fin (G.degree v) ≃ G.neighborSet v,
      ∀ j : Fin (G.degree v), O (Sum.inr (v, (j.val : ℤ) + 1)) = some (e j).val

/-- Output distribution of a randomized adjacency-list oracle program run against oracle `O`. -/
noncomputable def evalAdjList {n : ℕ} {α : Type}
    (O : (q : AdjListQuery n) → adjListSpec n q)
    (prog : ProbOracleComp (adjListSpec n) α) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (O q))) prog

theorem evalAdjList_pure {n : ℕ} {α : Type} (O : (q : AdjListQuery n) → adjListSpec n q)
    (a : α) : evalAdjList O (pure a) = PMF.pure a := by
  rfl

theorem evalAdjList_bind {n : ℕ} {α β : Type} (O : (q : AdjListQuery n) → adjListSpec n q)
    (prog : ProbOracleComp (adjListSpec n) α)
    (next : α → ProbOracleComp (adjListSpec n) β) :
    evalAdjList O (prog >>= next) = (evalAdjList O prog).bind fun a ↦ evalAdjList O (next a) :=
  OracleComp.evalWith_bind _ prog next

theorem evalAdjList_query {n : ℕ} (O : (q : AdjListQuery n) → adjListSpec n q)
    (q : AdjListQuery n) :
    evalAdjList O (ProbOracleComp.query q) = PMF.pure (O q) := by
  unfold evalAdjList ProbOracleComp.query
  rw [OracleComp.evalWith_query]

theorem evalAdjList_sample {n : ℕ} {α : Type} (O : (q : AdjListQuery n) → adjListSpec n q)
    (prog : ProbComp α) :
    evalAdjList O (ProbOracleComp.sample prog) = ProbComp.eval prog := by
  unfold evalAdjList
  rw [ProbOracleComp.sample_eq_liftLeft, OracleComp.evalWith_sumHandler_liftLeft,
    ProbComp.eval_eq_evalWith]

/-- A simple graph `G` on `Fin n` is `\varepsilon`-far from bipartiteness if every bipartite simple
graph `G'` on `Fin n` differs from `G` in at least `\varepsilon |E(G)|` edges
(Definition 1.2, `def:property_tester`). -/
def IsFarFromBipartite {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) : Prop :=
  ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj], G'.IsBipartite →
    ε * (G.edgeFinset.card : ℝ) ≤ ((symmDiff G.edgeFinset G'.edgeFinset).card : ℝ)

theorem isFarFromBipartite_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ) :
    IsFarFromBipartite G ε ↔
      ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj], G'.IsBipartite →
        ε * (G.edgeFinset.card : ℝ) ≤ ((symmDiff G.edgeFinset G'.edgeFinset).card : ℝ) := by
  rfl

/-- **Definition 1.2** (`def:property_tester`) specialized to bipartiteness on `n`-vertex simple
graphs without isolated vertices in the adjacency-list model. -/
def IsAdjListBipTester {n : ℕ} (prog : ProbOracleComp (adjListSpec n) Bool) (ε : ℝ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v : Fin n, 0 < G.degree v) →
    ∀ O : (q : AdjListQuery n) → adjListSpec n q,
      IsValidAdjListOracle G O →
      (G.IsBipartite → (2 / 3 : ℝ) ≤ (evalAdjList O prog true).toReal) ∧
      (IsFarFromBipartite G ε → (2 / 3 : ℝ) ≤ (evalAdjList O prog false).toReal)

theorem isAdjListBipTester_iff {n : ℕ} (prog : ProbOracleComp (adjListSpec n) Bool) (ε : ℝ) :
    IsAdjListBipTester prog ε ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ v : Fin n, 0 < G.degree v) →
        ∀ O : (q : AdjListQuery n) → adjListSpec n q,
          IsValidAdjListOracle G O →
          (G.IsBipartite → (2 / 3 : ℝ) ≤ (evalAdjList O prog true).toReal) ∧
          (IsFarFromBipartite G ε → (2 / 3 : ℝ) ≤ (evalAdjList O prog false).toReal) := by
  rfl

/-! ### Exact Equivalence Between `IsFarFromBipartite` and `maxCutVal ≤ 1 - ε` -/

theorem rowDeg_simpleGraphAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    rowDeg (simpleGraphAdj G) v = G.degree v := by
  simp only [rowDeg, simpleGraphAdj_apply, SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborSet]

theorem totalDoubledWeight_simpleGraphAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    totalDoubledWeight (simpleGraphAdj G) = 2 * G.edgeFinset.card := by
  have h1 : totalDoubledWeight (simpleGraphAdj G) = ∑ v : Fin n, G.degree v := by
    simp only [totalDoubledWeight]
    exact sum_congr rfl fun v _ ↦ rowDeg_simpleGraphAdj G v
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges]

private def cutSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Bool) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ f u ≠ f v
  symm := ⟨fun _ _ h ↦ ⟨G.symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private instance instDecidableRelCutSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Bool) : DecidableRel (cutSubgraph G f).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ f u ≠ f v))

private theorem cutSubgraph_isBipartite {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Bool) :
    (cutSubgraph G f).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v ↦ if f v then (0 : Fin 2) else 1) fun {u v} h ↦ by
    have hne : f u ≠ f v := h.2
    cases hu : f u <;> cases hv : f v <;> simp_all⟩

private theorem cutSubgraph_edgeFinset_subset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → Bool) :
    (cutSubgraph G f).edgeFinset ⊆ G.edgeFinset := by
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  induction e using Sym2.ind with
  | _ u v => exact he.1

private theorem two_mul_cutWeight_simpleGraphAdj_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → Bool) :
    2 * cutWeight (simpleGraphAdj G) (Finset.univ.filter fun u ↦ f u = true) =
      2 * (cutSubgraph G f).edgeFinset.card := by
  rw [← totalDoubledWeight_simpleGraphAdj (cutSubgraph G f)]
  set C := Finset.univ.filter fun u : Fin n ↦ f u = true
  have hcomp : Finset.univ \ C = Finset.univ.filter fun u : Fin n ↦ f u = false := by
    ext u; simp [C]
  have htot : totalDoubledWeight (simpleGraphAdj (cutSubgraph G f)) =
      ∑ u : Fin n, ∑ v : Fin n, if f u ≠ f v then simpleGraphAdj G u v else 0 := by
    simp only [totalDoubledWeight, rowDeg, simpleGraphAdj_apply]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    change (if G.Adj u v ∧ f u ≠ f v then 1 else 0) = _
    by_cases h1 : f u ≠ f v <;> by_cases h2 : G.Adj u v <;> simp [h1, h2]
  rw [htot, two_mul, cutWeight]
  have hsplit : ∀ u : Fin n, (∑ v : Fin n, if f u ≠ f v then simpleGraphAdj G u v else 0) =
      if f u = true then ∑ v ∈ Finset.univ \ C, simpleGraphAdj G u v
      else ∑ v ∈ C, simpleGraphAdj G u v := by
    intro u
    cases hfu : f u
    · simp only [ne_eq, Bool.false_eq_true, ↓reduceIte]
      rw [← sum_filter]
      exact sum_congr (by ext v; cases f v <;> simp [C]) fun _ _ ↦ rfl
    · simp only [ne_eq, ↓reduceIte, hcomp]
      rw [← sum_filter]
      exact sum_congr (by ext v; cases f v <;> simp) fun _ _ ↦ rfl
  simp_rw [hsplit]
  rw [← Finset.sum_sdiff (subset_univ C), add_comm]
  have h1 : ∑ u ∈ C, (if f u = true then ∑ v ∈ Finset.univ \ C, simpleGraphAdj G u v
      else ∑ v ∈ C, simpleGraphAdj G u v) =
      ∑ u ∈ C, ∑ v ∈ Finset.univ \ C, simpleGraphAdj G u v :=
    sum_congr rfl fun u hu ↦ by
      have hfu : f u = true := (mem_filter.mp hu).2
      simp [hfu]
  have h2 : ∑ u ∈ Finset.univ \ C, (if f u = true then ∑ v ∈ Finset.univ \ C, simpleGraphAdj G u v
      else ∑ v ∈ C, simpleGraphAdj G u v) =
      ∑ u ∈ Finset.univ \ C, ∑ v ∈ C, simpleGraphAdj G u v :=
    sum_congr rfl fun u hu ↦ by
      rw [hcomp] at hu
      have hfu : f u = false := (mem_filter.mp hu).2
      simp [hfu]
  rw [h1, h2]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦
    (isMultigraph_simpleGraphAdj G).1 v u

/-- **Section 1.1 Equivalence** (`main.tex` line 199): a nonempty simple graph `G` is
`\varepsilon`-far from bipartiteness if and only if `\mathrm{val}_{\mathrm{MC}}(G) \le 1 -
\varepsilon`. -/
theorem far_from_bipartite_iff_maxCutVal_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) (ε : ℝ) :
    IsFarFromBipartite G ε ↔ maxCutVal (simpleGraphAdj G) ≤ 1 - ε := by
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hE
  have hcut_diff : ∀ f : Fin n → Bool,
      ((G.edgeFinset \ (cutSubgraph G f).edgeFinset).card : ℝ) =
      (1 - cutFrac (simpleGraphAdj G) f) * (G.edgeFinset.card : ℝ) := by
    intro f
    have hsub := cutSubgraph_edgeFinset_subset G f
    have hcard_le : (cutSubgraph G f).edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card hsub
    have hcw : (2 * ((cutWeight (simpleGraphAdj G)
        (Finset.univ.filter fun u ↦ f u = true) : ℕ) : ℝ)) =
        2 * ((cutSubgraph G f).edgeFinset.card : ℝ) := by
      exact_mod_cast two_mul_cutWeight_simpleGraphAdj_eq G f
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hcard_le,
      cutFrac_eq_cutWeight_div (isMultigraph_simpleGraphAdj G) f, hcw,
      totalDoubledWeight_simpleGraphAdj]
    push_cast
    field_simp [hEpos.ne']
  constructor
  · intro hfar
    obtain ⟨f, hf⟩ := exists_cutFrac_eq_maxCutVal (simpleGraphAdj G)
    have h1 := hfar (cutSubgraph G f) (cutSubgraph_isBipartite G f)
    have hsymm : symmDiff G.edgeFinset (cutSubgraph G f).edgeFinset =
        G.edgeFinset \ (cutSubgraph G f).edgeFinset := by
      rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr (cutSubgraph_edgeFinset_subset G f)]
      exact Finset.union_empty _
    rw [hsymm, hcut_diff f, hf] at h1
    nlinarith
  · intro hmc G' _ hbip
    obtain ⟨col⟩ := hbip
    let f : Fin n → Bool := fun v ↦ decide (col v = 0)
    have hsub_sdiff : G.edgeFinset \ (cutSubgraph G f).edgeFinset ⊆
        symmDiff G.edgeFinset G'.edgeFinset := by
      intro e he
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
      rw [symmDiff_def]
      refine Finset.mem_union.mpr (Or.inl ?_)
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      refine ⟨he.1, fun hG' ↦ he.2 ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨he.1, ?_⟩
        have hcol_ne : col u ≠ col v := col.valid hG'
        have hu : col u = 0 ∨ col u = 1 := by generalize col u = x; fin_cases x <;> simp
        have hv : col v = 0 ∨ col v = 1 := by generalize col v = x; fin_cases x <;> simp
        rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
        · exact absurd (hu0.trans hv0.symm) hcol_ne
        · simp [f, hu0, hv1]
        · simp [f, hu1, hv0]
        · exact absurd (hu1.trans hv1.symm) hcol_ne
    have hcard_le : ((G.edgeFinset \ (cutSubgraph G f).edgeFinset).card : ℝ) ≤
        ((symmDiff G.edgeFinset G'.edgeFinset).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_sdiff
    rw [hcut_diff f] at hcard_le
    have hf_le : cutFrac (simpleGraphAdj G) f ≤ 1 - ε :=
      (cutFrac_le_maxCutVal (simpleGraphAdj G) f).trans hmc
    nlinarith

end AdjacencyListModel

/-! ### Oracle Random-Walk Subroutines and Query Bounds -/

section OracleSubroutines

private theorem pmf_map_toReal_adj {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top p a
    · exact ENNReal.zero_ne_top)]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private theorem pmf_bind_toReal_adj {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β) (b : β) :
    (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b))]
  exact sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private theorem pmf_ofReal_eq_adj {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (PMF.apply_ne_top q a)).mp (h a)

/-- Closed `ProbComp` sampler for `\mathrm{Bin}(m, 1/2)` using `m` independent fair coins. -/
def sampleBinom : (m : ℕ) → ProbComp (Fin (m + 1))
  | 0 => pure ⟨0, Nat.succ_pos 0⟩
  | m + 1 => do
      let b ← ProbComp.unifFin 1
      let k ← sampleBinom m
      pure ⟨k.val + b.val, by omega⟩

private theorem eval_sampleBinom (m : ℕ) : ProbComp.eval (sampleBinom m) = binomPMF m := by
  induction m with
  | zero =>
    refine pmf_ofReal_eq_adj fun k ↦ ?_
    have hk : k = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
    subst hk
    simp [sampleBinom, binomPMF_toReal, binomProb_eq]
  | succ m ih =>
    refine pmf_ofReal_eq_adj fun k ↦ ?_
    simp only [sampleBinom, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure, ih]
    rw [pmf_bind_toReal_adj, Fin.sum_univ_two]
    have hu : ∀ b : Fin 2, (uniformOfFintype (Fin 2) b).toReal = 1 / 2 := fun b ↦ by
      rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
      norm_num
    rw [hu 0, hu 1, pmf_bind_toReal_adj, pmf_bind_toReal_adj, binomPMF_toReal]
    have h0 : ∑ a : Fin (m + 1), (binomPMF m a).toReal *
        (PMF.pure (⟨a.val + (0 : Fin 2).val, by omega⟩ : Fin (m + 2)) k).toReal =
        if k.val ≤ m then binomProb m k.val else 0 := by
      by_cases hkm : k.val ≤ m
      · rw [ite_eq_left hkm, sum_eq_single (⟨k.val, by omega⟩ : Fin (m + 1))]
        · simp [binomPMF_toReal]
        · intro a _ ha
          have hne : k ≠ ⟨a.val, by omega⟩ := fun h ↦
            ha (Fin.ext (congrArg Fin.val h).symm)
          simp [PMF.pure_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hkm]
        refine sum_eq_zero fun a _ ↦ ?_
        have hne : k ≠ ⟨a.val, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [PMF.pure_apply, hne]
    have h1 : ∑ a : Fin (m + 1), (binomPMF m a).toReal *
        (PMF.pure (⟨a.val + (1 : Fin 2).val, by omega⟩ : Fin (m + 2)) k).toReal =
        if 0 < k.val then binomProb m (k.val - 1) else 0 := by
      by_cases hk0 : 0 < k.val
      · rw [ite_eq_left hk0, sum_eq_single (⟨k.val - 1, by omega⟩ : Fin (m + 1))]
        · have heq : k = ⟨(⟨k.val - 1, by omega⟩ : Fin (m + 1)).val + (1 : Fin 2).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [binomPMF_toReal, PMF.pure_apply, ite_eq_left heq, ENNReal.toReal_one, mul_one]
        · intro a _ ha
          have hne : k ≠ ⟨a.val + 1, by omega⟩ := fun h ↦ by
            apply ha; apply Fin.ext; dsimp
            have := congrArg Fin.val h; dsimp at this; omega
          simp [PMF.pure_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hk0]
        refine sum_eq_zero fun a _ ↦ ?_
        have hne : k ≠ ⟨a.val + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [PMF.pure_apply, hne]
    rw [h0, h1]
    rcases k with ⟨j, hj⟩
    dsimp only
    by_cases hj0 : j = 0
    · subst hj0
      simp [binomProb_eq, pow_succ]
    · by_cases hjm : j = m + 1
      · subst hjm
        simp [binomProb_eq, pow_succ]
      · have hle : j ≤ m := by omega
        have hpos : 0 < j := by omega
        simp only [hle, hpos, ↓reduceIte, binomProb_eq, pow_succ]
        have hpas : Nat.choose (m + 1) j = Nat.choose m (j - 1) + Nat.choose m j := by
          cases j with
          | zero => omega
          | succ j' => exact Nat.choose_succ_succ m j'
        rw [hpas, Nat.cast_add]
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2]
        ring

/-- One simple-random-walk step from `v` using at most 2 adjacency-list oracle queries. -/
def adjListWalkStep (n : ℕ) (v : Fin n) : ProbOracleComp (adjListSpec n) (Fin n) := do
  let d : ℕ ← ProbOracleComp.query (Sum.inl v)
  if 0 < d then
    let j ← ProbOracleComp.sample (ProbComp.unifFin (d - 1))
    let mv : Option (Fin n) ← ProbOracleComp.query (Sum.inr (v, (j.val : ℤ) + 1))
    pure (mv.getD v)
  else
    pure v

private theorem adjListWalkStep_queryBounded (n : ℕ) (v : Fin n) :
    (adjListWalkStep n v).IsQueryBounded 2 := by
  unfold adjListWalkStep
  refine ((ProbOracleComp.IsQueryBounded.query (Sum.inl v)).bind (m := 1) fun d ↦ ?_).mono
    (by omega)
  by_cases hd : 0 < d
  · rw [ite_eq_left hd]
    refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 1) fun j ↦ ?_).mono (by omega)
    exact ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ ↦ .pure _ 0).mono (by omega)
  · rw [ite_eq_right hd]
    exact .pure v 1

private theorem evalAdjList_walkStep {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O) (v : Fin n) :
    evalAdjList O (adjListWalkStep n v) = simpleWalkStep (simpleGraphAdj G) v := by
  unfold adjListWalkStep
  rw [evalAdjList_bind, evalAdjList_query, PMF.pure_bind, hO.deg_eq v]
  by_cases hd : 0 < G.degree v
  · rw [ite_eq_left hd, evalAdjList_bind, evalAdjList_sample, ProbComp.eval_unifFin]
    obtain ⟨e, he⟩ := hO.nbr_bijection v
    have hdeg_eq : G.degree v - 1 + 1 = G.degree v := Nat.sub_add_cancel hd
    refine pmf_ofReal_eq_adj fun u ↦ ?_
    have hrow : rowDeg (simpleGraphAdj G) v = G.degree v := rowDeg_simpleGraphAdj G v
    rw [simpleWalkStep_toReal_of_pos (by omega : 0 < rowDeg (simpleGraphAdj G) v), hrow,
      pmf_bind_toReal_adj]
    have hterm : ∀ j : Fin (G.degree v - 1 + 1),
        (evalAdjList O (ProbOracleComp.query (Sum.inr (v, (j.val : ℤ) + 1)) >>=
          fun mv ↦ pure (mv.getD v)) u).toReal =
        if u = (e (Fin.cast hdeg_eq j)).val then 1 else 0 := by
      intro j
      rw [evalAdjList_bind, evalAdjList_query, PMF.pure_bind, evalAdjList_pure]
      have hj := he (Fin.cast hdeg_eq j)
      simp only [Fin.val_cast] at hj
      rw [hj, Option.getD_some, PMF.pure_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    have hu_prob : ∀ j : Fin (G.degree v - 1 + 1),
        (uniformOfFintype (Fin (G.degree v - 1 + 1)) j).toReal = (G.degree v : ℝ)⁻¹ := by
      intro j
      rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, hdeg_eq]
    simp_rw [hu_prob]
    rw [simpleGraphAdj_apply]
    by_cases hadj : G.Adj v u
    · simp only [hadj, ↓reduceIte, Nat.cast_one, one_div]
      let u_mem : G.neighborSet v := ⟨u, hadj⟩
      let j₀ : Fin (G.degree v - 1 + 1) := Fin.cast hdeg_eq.symm (e.symm u_mem)
      rw [sum_eq_single j₀]
      · have hcast : Fin.cast hdeg_eq j₀ = e.symm u_mem := by ext; rfl
        rw [hcast, Equiv.apply_symm_apply]
        simp [u_mem]
      · intro j _ hne
        have hne_val : u ≠ (e (Fin.cast hdeg_eq j)).val := by
          intro heq
          apply hne
          have heq_sub : u_mem = e (Fin.cast hdeg_eq j) := Subtype.ext heq
          have h1 : e.symm u_mem = Fin.cast hdeg_eq j := e.symm_apply_eq.mpr heq_sub
          ext; exact (congrArg Fin.val h1).symm
        simp [hne_val]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · simp only [hadj, ↓reduceIte, Nat.cast_zero, zero_div]
      refine sum_eq_zero fun j _ ↦ ?_
      have hne : u ≠ (e (Fin.cast hdeg_eq j)).val := fun heq ↦ hadj (heq ▸ (e _).property)
      simp [hne]
  · rw [ite_eq_right hd, evalAdjList_pure]
    have hrow0 : rowDeg (simpleGraphAdj G) v = 0 := by rw [rowDeg_simpleGraphAdj]; omega
    exact (simpleWalkStep_of_eq_zero hrow0).symm

/-- An `r`-step simple random walk from `v` in the adjacency-list model. -/
def adjListWalk (n : ℕ) : ℕ → Fin n → ProbOracleComp (adjListSpec n) (Fin n)
  | 0, v => pure v
  | r + 1, v => do
      let w ← adjListWalk n r v
      adjListWalkStep n w

private theorem adjListWalk_queryBounded (n r : ℕ) (v : Fin n) :
    (adjListWalk n r v).IsQueryBounded (2 * r) := by
  induction r with
  | zero => exact .pure v 0
  | succ r ih =>
    exact (ih.bind fun w ↦ adjListWalkStep_queryBounded n w).mono (by omega)

private theorem evalAdjList_walk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O) (r : ℕ)
    (v : Fin n) : evalAdjList O (adjListWalk n r v) = simpleWalkDist (simpleGraphAdj G) v r := by
  induction r with
  | zero =>
    rw [simpleWalkDist_zero]
    exact evalAdjList_pure O v
  | succ r ih =>
    simp only [adjListWalk, evalAdjList_bind, ih, simpleWalkDist_succ]
    congr 1; funext w
    exact evalAdjList_walkStep hO w

/-- One length-`m` lazy random walk from `v` returning `(endpoint, nonLazyStepCount)`. -/
def adjListLazyWalk (n m : ℕ) (v : Fin n) :
    ProbOracleComp (adjListSpec n) (Fin n × Fin (m + 1)) := do
  let ℓ ← ProbOracleComp.sample (sampleBinom m)
  let u ← adjListWalk n ℓ.val v
  pure (u, ℓ)

private theorem adjListLazyWalk_queryBounded (n m : ℕ) (v : Fin n) :
    (adjListLazyWalk n m v).IsQueryBounded (2 * m) := by
  unfold adjListLazyWalk
  refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 2 * m) fun ℓ ↦ ?_).mono (by omega)
  refine ((adjListWalk_queryBounded n ℓ.val v).bind (m := 0) fun _ ↦ .pure _ 0).mono ?_
  have := ℓ.isLt; omega

private theorem evalAdjList_lazyWalk {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O)
    (m : ℕ) (v : Fin n) :
    evalAdjList O (adjListLazyWalk n m v) = lazyWalkWithLength (simpleGraphAdj G) v m := by
  unfold adjListLazyWalk
  rw [lazyWalkWithLength_eq_bind, evalAdjList_bind, evalAdjList_sample, eval_sampleBinom]
  congr 1; funext ℓ
  rw [evalAdjList_bind, evalAdjList_walk hO ℓ.val v]
  rfl

/-- Execute `k` independent runs of `prog`, collecting their outputs as `Fin k → α`. -/
def repeatProg {n : ℕ} {α : Type} (prog : ProbOracleComp (adjListSpec n) α) :
    (k : ℕ) → ProbOracleComp (adjListSpec n) (Fin k → α)
  | 0 => pure Fin.elim0
  | k + 1 => do
      let x ← prog
      let xs ← repeatProg prog k
      pure (Fin.cons x xs)

theorem repeatProg_queryBounded {n Q : ℕ} {α : Type}
    {prog : ProbOracleComp (adjListSpec n) α} (hprog : prog.IsQueryBounded Q) (k : ℕ) :
    (repeatProg prog k).IsQueryBounded (k * Q) := by
  induction k with
  | zero => exact (OracleComp.IsCostBounded.pure Fin.elim0 0).mono (by omega)
  | succ k ih =>
    refine (hprog.bind (m := k * Q) fun _ ↦
      (ih.bind (m := 0) fun _ ↦ .pure _ 0).mono (by omega)).mono ?_
    ring_nf; omega

theorem evalAdjList_repeatProg {n : ℕ} {α : Type} [Finite α]
    (O : (q : AdjListQuery n) → adjListSpec n q) (prog : ProbOracleComp (adjListSpec n) α)
    (k : ℕ) : evalAdjList O (repeatProg prog k) = iid (evalAdjList O prog) k := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  induction k with
  | zero =>
    refine pmf_ofReal_eq_adj fun f ↦ ?_
    have hf : f = Fin.elim0 := Subsingleton.elim _ _
    subst hf
    simp [repeatProg, evalAdjList_pure, iid_apply]
  | succ k ih =>
    refine pmf_ofReal_eq_adj fun f ↦ ?_
    simp only [repeatProg, evalAdjList_bind, ih, evalAdjList_pure]
    rw [pmf_bind_toReal_adj, iid_apply, ENNReal.toReal_prod, Fin.prod_univ_succ]
    have hinner : ∀ x : α,
        ((iid (evalAdjList O prog) k).bind (fun xs ↦ PMF.pure (Fin.cons x xs)) f).toReal =
        if f 0 = x then (iid (evalAdjList O prog) k (Fin.tail f)).toReal else 0 := by
      intro x
      rw [pmf_bind_toReal_adj]
      by_cases hx : f 0 = x
      · rw [ite_eq_left hx, sum_eq_single (Fin.tail f)]
        · have heq : Fin.cons x (Fin.tail f) = f := by
            funext i; refine Fin.cases ?_ ?_ i
            · simpa using hx.symm
            · intro j; rfl
          simp [heq]
        · intro xs _ hne
          have hne' : f ≠ Fin.cons x xs := fun h ↦ hne (by
            funext j; have := congrFun h j.succ; simpa [Fin.tail] using this.symm)
          simp [PMF.pure_apply, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hx]
        refine sum_eq_zero fun xs _ ↦ ?_
        have hne : f ≠ Fin.cons x xs := fun h ↦ hx (by simpa using congrFun h 0)
        simp [PMF.pure_apply, hne]
    simp_rw [hinner]
    rw [sum_eq_single (f 0) (fun x _ hx ↦ by simp [hx.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, iid_apply, ENNReal.toReal_prod, Fin.tail]

/-- Inner loop of `BipTest` in the adjacency-list model: run `k` lazy walks of length `m` from `v`
and return `true` iff no parity clash occurs. -/
noncomputable def adjListBipTestIter (n m k : ℕ) (v : Fin n) :
    ProbOracleComp (adjListSpec n) Bool := do
  let walks ← repeatProg (adjListLazyWalk n m v) k
  pure (noParityClashBool walks)

theorem adjListBipTestIter_queryBounded (n m k : ℕ) (v : Fin n) :
    (adjListBipTestIter n m k v).IsQueryBounded (2 * m * k) := by
  unfold adjListBipTestIter
  refine ((repeatProg_queryBounded (adjListLazyWalk_queryBounded n m v) k).bind (m := 0)
    fun _ ↦ .pure _ 0).mono ?_
  ring_nf; omega

theorem evalAdjList_bipTestIter {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {O : (q : AdjListQuery n) → adjListSpec n q} (hO : IsValidAdjListOracle G O)
    (m k : ℕ) (v : Fin n) :
    evalAdjList O (adjListBipTestIter n m k v) = bipTestIter (simpleGraphAdj G) m k v := by
  unfold adjListBipTestIter
  rw [bipTestIter_eq_map, evalAdjList_bind, evalAdjList_repeatProg, evalAdjList_lazyWalk hO m v]
  rfl

end OracleSubroutines

end Papers.arxiv_2606_13583
