module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuofeng Huang, Chengjie Yu, "Weighted
   discrete tori and weighted trigonometric sums", arXiv:2604.23302v1,
   https://arxiv.org/abs/2604.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2604_23302.WeightedGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Generalized Walks, Automorphisms, and Weighted Quotient Graphs
Walk representations of $n$-step transition probabilities, weighted graph automorphisms, and
weighted quotient graphs from Section 2 of Huang and Yu, *Weighted discrete tori and weighted
trigonometric sums* (`arXiv:2604.23302v1`), with repaired quotient identities and counterexamples.
## Main declarations
- **Walks**: `GenWalk`, `GenWalk.toFun`, `genWalkEquivSeq`, `genWalkWeight`,
  `genWalkWeight_eq_prod`, `instFintypeGenWalk`, `instFintypeGenWalkSeq`,
  `transitionProb_eq_sum_genWalk`, `transitionProb_eq_sum_genWalk_prod`,
  `transitionProb_eq_sum_genWalkSeq`, `walkWeight`, `walkWeight_eq_prod`,
  `walkWeight_eq_prod_transitionProbOne`, `instFintypeWalkOfLength`,
  `transitionProb_eq_sum_walk_of_isNormalized`, `transitionProb_eq_sum_walk_prod_of_isNormalized`,
  `transitionProb_eq_sum_walk_weight_prod_of_isNormalized`.
- **Automorphisms**: `WeightedGraphAut`, `WeightedGraphAut.toGraphIso`, `weightedDeg_smul`,
  `transitionProbOne_smul`, `transitionProb_smul`, `heatKernel_smul`.
- **Quotients & errata**: `QuotientVertex`, `quotMk`, `quotientWeightedGraph`,
  `instLocallyFiniteQuotientWeightedGraph`, `quotient_weightedDeg_eq`,
  `quotient_laplacian_pullback`, `quotient_realLaplacian_pullback`, `quotient_transitionProb_eq`,
  `quotient_heatKernel_eq`, `quotient_transitionProb_zero_iff_free`, `finiteQuotientWeightedGraph`,
  `counterexample_prop22_part1_free`, `counterexample_prop22_normalized_nonfree`,
  `counterexample_remark21_zero_nonfree`.
## Source correspondence & errata
Corresponds to Section 2 of `weighted-discrete-tori-2026-0425.tex` (`arXiv:2604.23302v1`,
lines 364–515): Corollary 2.1, Lemma 2.2, Definition 2.2, Proposition 2.2, and Remark 2.1.
Errata: (1) line 386's $w \circ (\varphi \times \varphi) = w \circ (\varphi \times \varphi)$ is
formalized as $w(\varphi(x), \varphi(y)) = w(x, y)$; (2) Proposition 2.2 omits freeness and
no-within-orbit-edge hypotheses, disproved on $K_2$ and $K_{1,2}$ and repaired for all $n \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2604_23302

universe u

/-! ### Generalized Walks and Walk Representations of Transition Probabilities -/

section GeneralizedWalks

variable {V : Type u}

/-- A generalized $n$-step walk from $x$ to $y$ in a weighted simple graph $G$, where each step
either traverses an edge of $G$ or stays at the current vertex. -/
inductive GenWalk (G : WeightedSimpleGraph V) : ℕ → V → V → Type u
  | nil (x : V) : GenWalk G 0 x x
  | cons {n : ℕ} {x y z : V} (h : G.graph.Adj x y ∨ x = y) (w : GenWalk G n y z) :
      GenWalk G (n + 1) x z

namespace GenWalk

/-- Sequence of $n + 1$ vertices visited by a generalized $n$-step walk. -/
def toFun {G : WeightedSimpleGraph V} : ∀ {n : ℕ} {x y : V}, GenWalk G n x y → Fin (n + 1) → V
  | 0, x, _, .nil _ => fun _ ↦ x
  | _ + 1, x, _, .cons _ w => Fin.cons (α := fun _ ↦ V) x w.toFun
@[simp, grind =] lemma toFun_zero {G : WeightedSimpleGraph V} :
    ∀ {n : ℕ} {x y : V} (w : GenWalk G n x y), w.toFun 0 = x
  | 0, _, _, .nil _ => rfl | _ + 1, _, _, .cons _ _ => rfl
@[simp, grind =] lemma toFun_last {G : WeightedSimpleGraph V} :
    ∀ {n : ℕ} {x y : V} (w : GenWalk G n x y), w.toFun ⟨n, Nat.lt_succ_self n⟩ = y
  | 0, _, _, .nil _ => rfl
  | n + 1, x, _, .cons _ w => by
    change Fin.cons (α := fun _ ↦ V) x w.toFun (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ = _
    rw [Fin.cons_succ, w.toFun_last]
lemma toFun_step {G : WeightedSimpleGraph V} :
    ∀ {n : ℕ} {x y : V} (w : GenWalk G n x y) (i : Fin n),
      G.graph.Adj (w.toFun i.castSucc) (w.toFun i.succ) ∨ w.toFun i.castSucc = w.toFun i.succ
  | 0, _, _, .nil _, i => Fin.elim0 i
  | n + 1, x, _, .cons h w, i => by
    cases i using Fin.cases with
    | zero => simpa [GenWalk.toFun] using h | succ j => simpa [GenWalk.toFun] using w.toFun_step j

end GenWalk

/-- Construct a generalized $n$-step walk from a vertex sequence satisfying endpoint and step
conditions. -/
def genWalkOfSeq (G : WeightedSimpleGraph V) :
    ∀ (n : ℕ) (x y : V) (ω : Fin (n + 1) → V), ω 0 = x → ω ⟨n, Nat.lt_succ_self n⟩ = y →
      (∀ i : Fin n, G.graph.Adj (ω i.castSucc) (ω i.succ) ∨ ω i.castSucc = ω i.succ) →
      GenWalk G n x y
  | 0, x, y, ω, h0, hn, _ => by have hxy : x = y := h0.symm.trans hn; subst hxy; exact .nil x
  | n + 1, x, y, ω, h0, hn, hstep =>
    .cons (by have h := hstep 0; rwa [Fin.castSucc_zero, h0] at h)
      (genWalkOfSeq G n (ω (0 : Fin (n + 1)).succ) y (fun j ↦ ω j.succ) rfl hn
        (fun j ↦ by have h := hstep j.succ; rwa [Fin.castSucc_succ] at h))
lemma genWalkOfSeq_toFun (G : WeightedSimpleGraph V) :
    ∀ {n : ℕ} {x y : V} (w : GenWalk G n x y) (h0 : w.toFun 0 = x)
      (hn : w.toFun ⟨n, Nat.lt_succ_self n⟩ = y)
      (hstep : ∀ i : Fin n, G.graph.Adj (w.toFun i.castSucc) (w.toFun i.succ) ∨
        w.toFun i.castSucc = w.toFun i.succ), genWalkOfSeq G n x y w.toFun h0 hn hstep = w
  | 0, x, _, .nil _, _, _, _ => rfl
  | n + 1, x, z, .cons (y := y) h w, h0, hn, hstep => by
    rw [genWalkOfSeq]
    have hsub : ∀ (u : V) (_ : u = y) (ω' : Fin (n + 1) → V) (_ : ω' = w.toFun)
        (hs0 : G.graph.Adj x u ∨ x = u) (h0' : ω' 0 = u) (hn' : ω' ⟨n, Nat.lt_succ_self n⟩ = z)
        (hs' : ∀ j : Fin n, G.graph.Adj (ω' j.castSucc) (ω' j.succ) ∨
          ω' j.castSucc = ω' j.succ),
        GenWalk.cons hs0 (genWalkOfSeq G n u z ω' h0' hn' hs') = GenWalk.cons h w := by
      rintro u rfl ω' rfl hs0 h0' hn' hs'; rw [genWalkOfSeq_toFun G w h0' hn' hs']
    exact hsub _ (by simp) _ (by ext j; simp) _ rfl _ _
lemma toFun_genWalkOfSeq (G : WeightedSimpleGraph V) :
    ∀ (n : ℕ) (x y : V) (ω : Fin (n + 1) → V) (h0 : ω 0 = x) (hn : ω ⟨n, Nat.lt_succ_self n⟩ = y)
      (hstep : ∀ i : Fin n, G.graph.Adj (ω i.castSucc) (ω i.succ) ∨
        ω i.castSucc = ω i.succ), (genWalkOfSeq G n x y ω h0 hn hstep).toFun = ω
  | 0, x, y, ω, h0, hn, _ => by
    have hxy : x = y := h0.symm.trans hn; subst hxy
    ext i; rw [Fin.fin_one_eq_zero i]; exact h0.symm
  | n + 1, x, y, ω, h0, hn, hstep => by
    rw [genWalkOfSeq, GenWalk.toFun]; ext i
    cases i using Fin.cases with
    | zero => exact h0.symm
    | succ j => simpa using congrFun (toFun_genWalkOfSeq G n (ω (0 : Fin (n + 1)).succ) y
        (fun k ↦ ω k.succ) rfl hn (fun k ↦ by simpa using hstep k.succ)) j

/-- Equivalence between generalized $n$-step walks from $x$ to $y$ and sequences
$\omega : \mathrm{Fin}(n + 1) \to V$ with $\omega(0) = x$, $\omega(n) = y$, and adjacent or
equal consecutive vertices. -/
def genWalkEquivSeq (G : WeightedSimpleGraph V) (n : ℕ) (x y : V) :
    GenWalk G n x y ≃ {ω : Fin (n + 1) → V // ω 0 = x ∧ ω ⟨n, Nat.lt_succ_self n⟩ = y ∧
      ∀ i : Fin n, G.graph.Adj (ω i.castSucc) (ω i.succ) ∨ ω i.castSucc = ω i.succ} :=
  ⟨fun w ↦ ⟨w.toFun, w.toFun_zero, w.toFun_last, w.toFun_step⟩,
   fun ω ↦ genWalkOfSeq G n x y ω.1 ω.2.1 ω.2.2.1 ω.2.2.2,
   fun w ↦ genWalkOfSeq_toFun G w w.toFun_zero w.toFun_last w.toFun_step,
   fun ω ↦ Subtype.ext (toFun_genWalkOfSeq G n x y ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)⟩

/-- Product of one-step transition probabilities along a generalized walk. -/
noncomputable def genWalkWeight (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] :
    ∀ {n : ℕ} {x y : V}, GenWalk G n x y → ℝ
  | 0, _, _, .nil _ => 1
  | _ + 1, x, _, .cons (y := y) _ w => transitionProbOne G x y * genWalkWeight G w
@[simp, grind =] lemma genWalkWeight_nil (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (x : V) : genWalkWeight G (GenWalk.nil x) = 1 := rfl
@[simp, grind =] lemma genWalkWeight_cons (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    {n : ℕ} {x y z : V} (h : G.graph.Adj x y ∨ x = y) (w : GenWalk G n y z) :
    genWalkWeight G (GenWalk.cons h w) = transitionProbOne G x y * genWalkWeight G w := rfl

/-- Product-of-steps formula for `genWalkWeight`:
$w(\omega) = \prod_{i=0}^{n-1} p_1(\omega_i, \omega_{i+1})$. -/
theorem genWalkWeight_eq_prod (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] :
    ∀ {n : ℕ} {x y : V} (ω : GenWalk G n x y),
      genWalkWeight G ω = ∏ i : Fin n, transitionProbOne G (ω.toFun i.castSucc) (ω.toFun i.succ)
  | 0, _, _, .nil _ => by simp
  | n + 1, _, _, .cons _ w => by
    rw [genWalkWeight_cons, genWalkWeight_eq_prod G w, Fin.prod_univ_succ]; congr 1
    simp [GenWalk.toFun]
lemma mem_insert_neighborFinset_iff (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    [DecidableEq V] {x y : V} :
    y ∈ insert x (G.graph.neighborFinset x) ↔ G.graph.Adj x y ∨ x = y := by
  rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, eq_comm, or_comm]

/-- Decomposition of generalized walks of length $n + 1$ by their first step. -/
def genWalkSuccEquiv (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    [DecidableEq V] (n : ℕ) (x z : V) :
    GenWalk G (n + 1) x z ≃
      Σ y : {y : V // y ∈ insert x (G.graph.neighborFinset x)}, GenWalk G n y.1 z :=
  ⟨fun | .cons (y := y) h w => ⟨⟨y, (mem_insert_neighborFinset_iff G).mpr h⟩, w⟩,
   fun | ⟨⟨_, hy⟩, w⟩ => .cons ((mem_insert_neighborFinset_iff G).mp hy) w,
   fun | .cons _ _ => rfl, fun | ⟨⟨_, _⟩, _⟩ => rfl⟩

/-- Finiteness of generalized $n$-step walks between two vertices in a locally finite graph. -/
noncomputable instance instFintypeGenWalk (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] :
    ∀ (n : ℕ) (x y : V), Fintype (GenWalk G n x y)
  | 0, x, y => by
    classical
    by_cases h : x = y
    · subst h; have : Subsingleton (GenWalk G 0 x x) := ⟨fun a b ↦ by cases a; cases b; rfl⟩
      exact Fintype.ofSubsingleton (GenWalk.nil x)
    · have : IsEmpty (GenWalk G 0 x y) := ⟨fun w ↦ by cases w; exact h rfl⟩
      exact Fintype.ofIsEmpty
  | n + 1, x, y => by
    classical
    have : ∀ u : V, Fintype (GenWalk G n u y) := fun u ↦ instFintypeGenWalk G n u y
    exact Fintype.ofEquiv _ (genWalkSuccEquiv G n x y).symm

/-- Finiteness of the sequence subtype equivalent to `GenWalk G n x y`. -/
noncomputable instance instFintypeGenWalkSeq (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (n : ℕ) (x y : V) :
    Fintype {ω : Fin (n + 1) → V // ω 0 = x ∧ ω ⟨n, Nat.lt_succ_self n⟩ = y ∧
      ∀ i : Fin n, G.graph.Adj (ω i.castSucc) (ω i.succ) ∨ ω i.castSucc = ω i.succ} :=
  Fintype.ofEquiv (GenWalk G n x y) (genWalkEquivSeq G n x y)

/-- Generalized walk representation of the $n$-step transition probability:
$p_n(x, y) = \sum_{\omega \in \widetilde{\Omega}_n(x, y)} w(\omega)$. -/
theorem transitionProb_eq_sum_genWalk (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (n : ℕ) (x y : V) : transitionProb G n x y = ∑ ω : GenWalk G n x y, genWalkWeight G ω := by
  classical
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy
      rw [transitionProb_zero_self, Finset.sum_eq_single (GenWalk.nil x)
        (fun ω _ hne ↦ False.elim (hne (by cases ω; rfl)))
        (fun h ↦ False.elim (h (Finset.mem_univ _))), genWalkWeight_nil]
    · rw [transitionProb_zero_of_ne G hxy]
      exact (@Finset.sum_eq_zero _ _ _ _ _ fun ω _ ↦ by cases ω; exact False.elim (hxy rfl)).symm
  | succ n ih =>
    have heq : (∑ ω : GenWalk G (n + 1) x y, genWalkWeight G ω) =
        ∑ p : Σ u : {u : V // u ∈ insert x (G.graph.neighborFinset x)}, GenWalk G n u.1 y,
          transitionProbOne G x p.1.1 * genWalkWeight G p.2 :=
      Fintype.sum_equiv (genWalkSuccEquiv G n x y) _ _ fun ω ↦ by cases ω; rfl
    rw [heq, Fintype.sum_sigma]
    have hsum : (∑ u : {u : V // u ∈ insert x (G.graph.neighborFinset x)},
        ∑ w : GenWalk G n u.1 y, transitionProbOne G x u.1 * genWalkWeight G w) =
        ∑ u ∈ insert x (G.graph.neighborFinset x),
          transitionProbOne G x u * transitionProb G n u y := by
      rw [← Finset.sum_coe_sort (insert x (G.graph.neighborFinset x))]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, ih u.1 y]
    rw [hsum]
    have htsum : (∑ u ∈ insert x (G.graph.neighborFinset x),
        transitionProbOne G x u * transitionProb G n u y) =
        ∑' u : V, transitionProbOne G x u * transitionProb G n u y := by
      symm; refine tsum_eq_sum fun u hu ↦ ?_
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hu
      rw [transitionProbOne_of_ne G (Ne.symm hu.1), G.weight_of_not_adj hu.2, zero_div, zero_mul]
    rw [htsum, Nat.add_comm n 1, transitionProb_add]
    exact tsum_congr fun u ↦ by rw [transitionProb_one]

/-- Product-of-steps generalized walk representation of $p_n(x, y)$. -/
theorem transitionProb_eq_sum_genWalk_prod (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (n : ℕ) (x y : V) :
    transitionProb G n x y =
      ∑ ω : GenWalk G n x y,
        ∏ i : Fin n, transitionProbOne G (ω.toFun i.castSucc) (ω.toFun i.succ) := by
  rw [transitionProb_eq_sum_genWalk]; exact Finset.sum_congr rfl fun ω _ ↦ genWalkWeight_eq_prod G ω

/-- Sequence-indexed generalized walk representation of $p_n(x, y)$. -/
theorem transitionProb_eq_sum_genWalkSeq (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (n : ℕ) (x y : V) :
    transitionProb G n x y =
      ∑ ω : {ω : Fin (n + 1) → V // ω 0 = x ∧ ω ⟨n, Nat.lt_succ_self n⟩ = y ∧
          ∀ i : Fin n, G.graph.Adj (ω i.castSucc) (ω i.succ) ∨ ω i.castSucc = ω i.succ},
        ∏ i : Fin n, transitionProbOne G (ω.1 i.castSucc) (ω.1 i.succ) := by
  rw [transitionProb_eq_sum_genWalk_prod]
  exact Fintype.sum_equiv (genWalkEquivSeq G n x y) _ _ fun _ ↦ rfl

/-- Weight of a simple graph walk $p$, defined as the product of $w_{uv} / m_u$ over its steps. -/
noncomputable def walkWeight (G : WeightedSimpleGraph V) : ∀ {x y : V}, G.graph.Walk x y → ℝ
  | _, _, .nil => 1
  | x, _, .cons (v := y) _ p => (G.weight x y / G.vertexMeasure x) * walkWeight G p
@[simp, grind =] lemma walkWeight_nil (G : WeightedSimpleGraph V) (x : V) :
    walkWeight G (SimpleGraph.Walk.nil : G.graph.Walk x x) = 1 := rfl
@[simp, grind =] lemma walkWeight_cons (G : WeightedSimpleGraph V) {x y z : V}
    (h : G.graph.Adj x y) (p : G.graph.Walk y z) :
    walkWeight G (SimpleGraph.Walk.cons h p) =
      (G.weight x y / G.vertexMeasure x) * walkWeight G p := rfl
lemma walkWeight_cons_eq_transitionProbOne (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    {x y z : V} (h : G.graph.Adj x y) (p : G.graph.Walk y z) :
    walkWeight G (SimpleGraph.Walk.cons h p) = transitionProbOne G x y * walkWeight G p := by
  rw [walkWeight_cons, transitionProbOne_of_ne G h.ne]

/-- Product-of-steps formula for `walkWeight` in terms of edge weights and vertex measures. -/
theorem walkWeight_eq_prod (G : WeightedSimpleGraph V) :
    ∀ {x y : V} (p : G.graph.Walk x y),
      walkWeight G p = ∏ i : Fin p.length,
        G.weight (p.getVert i.val) (p.getVert (i.val + 1)) / G.vertexMeasure (p.getVert i.val)
  | _, _, .nil => by rw [walkWeight_nil, SimpleGraph.Walk.length_nil, Fin.prod_univ_zero]
  | x, _, .cons (v := y) h p => by
    rw [walkWeight_cons, walkWeight_eq_prod G p, SimpleGraph.Walk.length_cons, Fin.prod_univ_succ]
    simp [SimpleGraph.Walk.getVert_cons_succ]

/-- Product-of-steps formula for `walkWeight` in terms of one-step transition probabilities. -/
theorem walkWeight_eq_prod_transitionProbOne (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    {x y : V} (p : G.graph.Walk x y) :
    walkWeight G p =
      ∏ i : Fin p.length, transitionProbOne G (p.getVert i.val) (p.getVert (i.val + 1)) := by
  rw [walkWeight_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    (transitionProbOne_of_ne G (p.adj_getVert_succ i.isLt).ne).symm

/-- Finiteness of simple graph walks of length $n$ between two vertices. -/
noncomputable instance instFintypeWalkOfLength (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (x y : V) (n : ℕ) : Fintype {p : G.graph.Walk x y // p.length = n} := by
  classical
  exact SimpleGraph.fintypeSubtypeWalkLength G.graph x y n
private def walkSuccEquiv (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] (n : ℕ) (x z : V) :
    {p : G.graph.Walk x z // p.length = n + 1} ≃
      Σ y : G.graph.neighborFinset x, {q : G.graph.Walk y.1 z // q.length = n} where
  toFun
    | ⟨.cons (v := y) h q, hp⟩ =>
      ⟨⟨y, (G.graph.mem_neighborFinset x y).mpr h⟩, ⟨q, Nat.succ.inj hp⟩⟩
  invFun
    | ⟨⟨_, hy⟩, ⟨q, hq⟩⟩ =>
      ⟨.cons ((G.graph.mem_neighborFinset x _).mp hy) q, congrArg Nat.succ hq⟩
  left_inv | ⟨.cons _ _, _⟩ => rfl
  right_inv | ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- Walk representation of the $n$-step transition probability on a normalized weighted graph:
$p_n(x, y) = \sum_{p \in \Omega_n(x, y)} w(p)$. -/
theorem transitionProb_eq_sum_walk_of_isNormalized (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (hG : IsNormalized G) (n : ℕ) (x y : V) :
    transitionProb G n x y = ∑ p : {p : G.graph.Walk x y // p.length = n}, walkWeight G p.1 := by
  classical
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; rw [transitionProb_zero_self]
      have hsingle : ∀ p ∈ (Finset.univ : Finset {p : G.graph.Walk x x // p.length = 0}),
          p ≠ ⟨.nil, rfl⟩ → walkWeight G p.1 = 0 := by
        rintro ⟨p, hp⟩ _ hne
        cases p with | nil => exact False.elim (hne rfl) | cons _ _ => simp at hp
      rw [Finset.sum_eq_single ⟨.nil, rfl⟩ hsingle
        (fun h ↦ False.elim (h (Finset.mem_univ _))), walkWeight_nil]
    · rw [transitionProb_zero_of_ne G hxy]
      have : IsEmpty {p : G.graph.Walk x y // p.length = 0} :=
        ⟨fun ⟨p, hp⟩ ↦ hxy (SimpleGraph.Walk.eq_of_length_eq_zero hp)⟩; simp
  | succ n ih =>
    have heq : (∑ p : {p : G.graph.Walk x y // p.length = n + 1}, walkWeight G p.1) =
        ∑ q : Σ u : G.graph.neighborFinset x, {r : G.graph.Walk u.1 y // r.length = n},
          transitionProbOne G x q.1.1 * walkWeight G q.2.1 := by
      refine Fintype.sum_equiv (walkSuccEquiv G n x y) _ _ fun ⟨p, hp⟩ ↦ ?_
      cases p with
      | nil => simp at hp
      | cons h r => exact walkWeight_cons_eq_transitionProbOne G h r
    rw [heq, Fintype.sum_sigma]
    have hsum : (∑ u : G.graph.neighborFinset x,
        ∑ r : {r : G.graph.Walk u.1 y // r.length = n},
          transitionProbOne G x u.1 * walkWeight G r.1) =
        ∑ u ∈ G.graph.neighborFinset x, transitionProbOne G x u * transitionProb G n u y := by
      rw [← Finset.sum_coe_sort (G.graph.neighborFinset x)]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, ih u.1 y]
    rw [hsum]
    have htsum : (∑ u ∈ G.graph.neighborFinset x,
        transitionProbOne G x u * transitionProb G n u y) =
        ∑' u : V, transitionProbOne G x u * transitionProb G n u y := by
      symm; refine tsum_eq_sum fun u hu ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hu
      by_cases hxu : x = u
      · subst hxu; rw [transitionProbOne_self, hG x, sub_self, zero_mul]
      · rw [transitionProbOne_of_ne G hxu, G.weight_of_not_adj hu, zero_div, zero_mul]
    rw [htsum, Nat.add_comm n 1, transitionProb_add]
    exact tsum_congr fun u ↦ by rw [transitionProb_one]

/-- Product-of-steps walk representation of $p_n(x, y)$ on a normalized graph. -/
theorem transitionProb_eq_sum_walk_prod_of_isNormalized (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (hG : IsNormalized G) (n : ℕ) (x y : V) :
    transitionProb G n x y =
      ∑ p : {p : G.graph.Walk x y // p.length = n},
        ∏ i : Fin n, transitionProbOne G (p.1.getVert i.val) (p.1.getVert (i.val + 1)) := by
  rw [transitionProb_eq_sum_walk_of_isNormalized G hG n x y]
  exact Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ by
    rw [walkWeight_eq_prod_transitionProbOne]; subst hp; rfl

/-- Product-of-steps walk representation of $p_n(x, y)$ in terms of edge weights and measures. -/
theorem transitionProb_eq_sum_walk_weight_prod_of_isNormalized (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (hG : IsNormalized G) (n : ℕ) (x y : V) :
    transitionProb G n x y =
      ∑ p : {p : G.graph.Walk x y // p.length = n},
        ∏ i : Fin n,
          G.weight (p.1.getVert i.val) (p.1.getVert (i.val + 1)) /
            G.vertexMeasure (p.1.getVert i.val) := by
  rw [transitionProb_eq_sum_walk_of_isNormalized G hG n x y]
  exact Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ by rw [walkWeight_eq_prod]; subst hp; rfl

end GeneralizedWalks

/-! ### Automorphism Group of a Weighted Graph and Invariance -/

section Automorphisms

/-- An automorphism of a weighted simple graph $(G, m, w)$ is a bijection of vertices preserving
both the vertex measure $m$ and the edge weight $w$. -/
@[ext]
structure WeightedGraphAut {V : Type*} (G : WeightedSimpleGraph V) where
  /-- The underlying bijection on vertices. -/
  toPerm : Equiv.Perm V
  /-- Preservation of the vertex measure. -/
  map_vertexMeasure : ∀ x, G.vertexMeasure (toPerm x) = G.vertexMeasure x
  /-- Preservation of the extended edge weights. -/
  map_weight : ∀ x y, G.weight (toPerm x) (toPerm y) = G.weight x y

namespace WeightedGraphAut

variable {V : Type*} {G : WeightedSimpleGraph V}

lemma ext_apply {g₁ g₂ : WeightedGraphAut G} (h : ∀ x, g₁.toPerm x = g₂.toPerm x) :
    g₁ = g₂ := WeightedGraphAut.ext (Equiv.ext h)
lemma toPerm_injective : Function.Injective (WeightedGraphAut.toPerm (G := G)) :=
  fun _ _ h ↦ WeightedGraphAut.ext h

/-- The underlying graph isomorphism $G \simeq_g G$ induced by a weighted graph automorphism. -/
def toGraphIso (g : WeightedGraphAut G) : G.graph ≃g G.graph where
  toEquiv := g.toPerm
  map_rel_iff' := fun {x y} ↦ by rw [← G.weight_pos_iff, ← G.weight_pos_iff, g.map_weight]
lemma coe_toGraphIso (g : WeightedGraphAut G) : ⇑g.toGraphIso = ⇑g.toPerm := rfl
instance instGroup : Group (WeightedGraphAut G) where
  one := ⟨1, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul g h := ⟨g.toPerm * h.toPerm,
    fun x ↦ by rw [Equiv.Perm.mul_apply, g.map_vertexMeasure, h.map_vertexMeasure],
    fun x y ↦ by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, g.map_weight, h.map_weight]⟩
  inv g := ⟨g.toPerm⁻¹,
    fun x ↦ by have h := g.map_vertexMeasure (g.toPerm.symm x); simpa using h.symm,
    fun x y ↦ by have h := g.map_weight (g.toPerm.symm x) (g.toPerm.symm y); simpa using h.symm⟩
  mul_assoc _ _ _ := WeightedGraphAut.ext (mul_assoc _ _ _)
  one_mul _ := WeightedGraphAut.ext (one_mul _)
  mul_one _ := WeightedGraphAut.ext (mul_one _)
  inv_mul_cancel _ := WeightedGraphAut.ext (inv_mul_cancel _)
instance instMulAction : MulAction (WeightedGraphAut G) V where
  smul g x := g.toPerm x; one_smul _ := rfl; mul_smul _ _ _ := rfl
@[grind =] lemma smul_def (g : WeightedGraphAut G) (x : V) : g • x = g.toPerm x := rfl
@[simp, grind =] lemma vertexMeasure_smul (g : WeightedGraphAut G) (x : V) :
    G.vertexMeasure (g • x) = G.vertexMeasure x := g.map_vertexMeasure x
@[simp, grind =] lemma weight_smul (g : WeightedGraphAut G) (x y : V) :
    G.weight (g • x) (g • y) = G.weight x y := g.map_weight x y
@[simp, grind =] lemma adj_smul_iff (g : WeightedGraphAut G) (x y : V) :
    G.graph.Adj (g • x) (g • y) ↔ G.graph.Adj x y := g.toGraphIso.map_rel_iff
lemma subgroup_smul_def (Γ : Subgroup (WeightedGraphAut G)) (g : Γ) (x : V) :
    g • x = (g : WeightedGraphAut G).toPerm x := rfl
lemma vertexMeasure_subgroup_smul (Γ : Subgroup (WeightedGraphAut G)) (g : Γ) (x : V) :
    G.vertexMeasure (g • x) = G.vertexMeasure x := (g : WeightedGraphAut G).map_vertexMeasure x
lemma weight_subgroup_smul (Γ : Subgroup (WeightedGraphAut G)) (g : Γ) (x y : V) :
    G.weight (g • x) (g • y) = G.weight x y := (g : WeightedGraphAut G).map_weight x y
lemma adj_subgroup_smul_iff (Γ : Subgroup (WeightedGraphAut G)) (g : Γ) (x y : V) :
    G.graph.Adj (g • x) (g • y) ↔ G.graph.Adj x y := (g : WeightedGraphAut G).toGraphIso.map_rel_iff

end WeightedGraphAut

section Invariance

variable {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]

/-- Invariance of weighted vertex degree under weighted graph automorphisms:
$\mathrm{Deg}(g \cdot x) = \mathrm{Deg}(x)$. -/
theorem weightedDeg_smul (g : WeightedGraphAut G) (x : V) :
    weightedDeg G (g • x) = weightedDeg G x := by
  rw [weightedDeg_eq_tsum, weightedDeg_eq_tsum, g.vertexMeasure_smul]; congr 1
  rw [← Equiv.tsum_eq g.toPerm (fun y ↦ G.weight (g • x) y)]
  exact tsum_congr fun y ↦ g.weight_smul x y

/-- Invariance of one-step transition probabilities under weighted graph automorphisms:
$p_1(g \cdot x, g \cdot y) = p_1(x, y)$. -/
theorem transitionProbOne_smul (g : WeightedGraphAut G) (x y : V) :
    transitionProbOne G (g • x) (g • y) = transitionProbOne G x y := by
  by_cases hxy : x = y
  · subst hxy; rw [transitionProbOne_self, transitionProbOne_self, weightedDeg_smul]
  · have hne : g • x ≠ g • y := fun h ↦ hxy (g.toPerm.injective h)
    rw [transitionProbOne_of_ne G hne, transitionProbOne_of_ne G hxy,
      g.weight_smul, g.vertexMeasure_smul]

/-- Invariance of $n$-step transition probabilities under weighted graph automorphisms:
$p_n(g \cdot x, g \cdot y) = p_n(x, y)$. -/
theorem transitionProb_smul (g : WeightedGraphAut G) (n : ℕ) (x y : V) :
    transitionProb G n (g • x) (g • y) = transitionProb G n x y := by
  induction n generalizing x y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; rw [transitionProb_zero_self, transitionProb_zero_self]
    · have hne : g • x ≠ g • y := fun h ↦ hxy (g.toPerm.injective h)
      rw [transitionProb_zero_of_ne G hne, transitionProb_zero_of_ne G hxy]
  | succ n ih =>
    rw [transitionProb_succ, transitionProb_succ, ← Equiv.tsum_eq g.toPerm
      (fun z ↦ transitionProb G n (g • x) z * transitionProbOne G z (g • y))]
    refine tsum_congr fun z ↦ ?_
    change transitionProb G n (g • x) (g • z) * transitionProbOne G (g • z) (g • y) =
      transitionProb G n x z * transitionProbOne G z y
    rw [ih x z, transitionProbOne_smul]

/-- Invariance of the discrete-time heat kernel under weighted graph automorphisms:
$q_n(g \cdot x, g \cdot y) = q_n(x, y)$. -/
theorem heatKernel_smul (g : WeightedGraphAut G) (n : ℕ) (x y : V) :
    heatKernel G n (g • x) (g • y) = heatKernel G n x y := by
  rw [heatKernel_eq_transitionProb_div, heatKernel_eq_transitionProb_div,
    transitionProb_smul, g.vertexMeasure_smul]

end Invariance

end Automorphisms

/-! ### Weighted Quotient Graphs and Repaired Quotient Identities -/

section QuotientGraph

/-- Vertex type $V(G) / \Gamma$ of the quotient of a weighted graph $G$ by a subgroup
$\Gamma \le \mathrm{Aut}(G, m, w)$. -/
abbrev QuotientVertex {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) : Type _ := MulAction.orbitRel.Quotient Γ V

/-- Canonical quotient projection $V(G) \to V(G) / \Gamma$. -/
def quotMk {V : Type*} (G : WeightedSimpleGraph V) (Γ : Subgroup (WeightedGraphAut G)) (x : V) :
    QuotientVertex G Γ := Quotient.mk (MulAction.orbitRel Γ V) x
lemma quotMk_def {V : Type*} (G : WeightedSimpleGraph V) (Γ : Subgroup (WeightedGraphAut G))
    (x : V) : quotMk G Γ x = Quotient.mk (MulAction.orbitRel Γ V) x := rfl
@[simp, grind =] lemma quotMk_smul {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (g : Γ) (x : V) : quotMk G Γ (g • x) = quotMk G Γ x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
@[simp, grind =] lemma quotMk_out {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (u : QuotientVertex G Γ) :
    quotMk G Γ u.out = u := Quotient.out_eq u
lemma quotMk_eq_iff {V : Type*} (G : WeightedSimpleGraph V) (Γ : Subgroup (WeightedGraphAut G))
    (x y : V) : quotMk G Γ x = quotMk G Γ y ↔ ∃ g : Γ, g • y = x :=
  Quotient.eq (r := MulAction.orbitRel Γ V)

/-- Orbit-sum edge weight $\sum_{g \in \Gamma} w_G(x, g \cdot y)$ on pairs of quotient vertices. -/
noncomputable def quotientPairWeight {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (u v : QuotientVertex G Γ) : ℝ :=
  Quotient.liftOn₂ u v (fun x y ↦ ∑' g : Γ, G.weight x (g • y)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    obtain ⟨g₁, rfl⟩ := MulAction.orbitRel_apply.mp hx
    obtain ⟨g₂, rfl⟩ := MulAction.orbitRel_apply.mp hy
    let e : Γ ≃ Γ := ⟨fun g ↦ g₁⁻¹ * g * g₂, fun g ↦ g₁ * g * g₂⁻¹,
      fun g ↦ by group, fun g ↦ by group⟩
    have hcongr : ∀ g : Γ, G.weight (g₁ • x₂) (g • (g₂ • y₂)) = G.weight x₂ (e g • y₂) :=
      fun g ↦ by
        have hw := WeightedGraphAut.weight_subgroup_smul Γ g₁⁻¹ (g₁ • x₂) (g • (g₂ • y₂))
        rw [inv_smul_smul, smul_smul, smul_smul, mul_assoc] at hw; exact hw.symm
    rw [tsum_congr hcongr]; exact Equiv.tsum_eq e (fun g ↦ G.weight x₂ (g • y₂))
lemma quotientPairWeight_mk {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (x y : V) :
    quotientPairWeight G Γ (quotMk G Γ x) (quotMk G Γ y) = ∑' g : Γ, G.weight x (g • y) := rfl
lemma quotientPairWeight_symm {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (u v : QuotientVertex G Γ) :
    quotientPairWeight G Γ u v = quotientPairWeight G Γ v u := by
  induction u using Quotient.inductionOn with | h x =>
  induction v using Quotient.inductionOn with | h y =>
  change (∑' g : Γ, G.weight x (g • y)) = ∑' g : Γ, G.weight y (g • x)
  rw [← Equiv.tsum_eq (Equiv.inv Γ) (fun g ↦ G.weight y (g • x))]
  refine tsum_congr fun g ↦ ?_; change G.weight x (g • y) = G.weight y (g⁻¹ • x)
  have hw := WeightedGraphAut.weight_subgroup_smul Γ g⁻¹ (g • y) x
  rw [inv_smul_smul] at hw; rw [G.weight_symm x (g • y), hw]

/-- Underlying simple graph of the quotient $G / \Gamma$. -/
def quotientSimpleGraph {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) : SimpleGraph (QuotientVertex G Γ) where
  Adj u v := u ≠ v ∧ ∃ x y, quotMk G Γ x = u ∧ quotMk G Γ y = v ∧ G.graph.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hadj⟩ ↦ ⟨hne.symm, y, x, hy, hx, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
lemma quotientSimpleGraph_adj_mk {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (x y : V) :
    (quotientSimpleGraph G Γ).Adj (quotMk G Γ x) (quotMk G Γ y) ↔
      quotMk G Γ x ≠ quotMk G Γ y ∧ ∃ g : Γ, G.graph.Adj x (g • y) := by
  constructor
  · rintro ⟨hne, x', y', hx', hy', hadj⟩
    obtain ⟨g₁, rfl⟩ := (quotMk_eq_iff G Γ x' x).mp hx'
    obtain ⟨g₂, rfl⟩ := (quotMk_eq_iff G Γ y' y).mp hy'
    have hadj' := (WeightedGraphAut.adj_subgroup_smul_iff Γ g₁⁻¹ (g₁ • x) (g₂ • y)).mpr hadj
    rw [inv_smul_smul, smul_smul] at hadj'; exact ⟨hne, g₁⁻¹ * g₂, hadj'⟩
  · rintro ⟨hne, g, hadj⟩; exact ⟨hne, x, g • y, rfl, quotMk_smul G Γ g y, hadj⟩

/-- Induced vertex measure on $V(G) / \Gamma$. -/
def quotientVertexMeasure {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) : QuotientVertex G Γ → ℝ :=
  Quotient.lift G.vertexMeasure fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hxy
    exact WeightedGraphAut.vertexMeasure_subgroup_smul Γ g y
lemma quotientVertexMeasure_pos {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) (u : QuotientVertex G Γ) :
    0 < quotientVertexMeasure G Γ u := by
  induction u using Quotient.inductionOn with | h x => exact G.vertexMeasure_pos x
private lemma smul_injective_of_free {V : Type*} {G : WeightedSimpleGraph V}
    {Γ : Subgroup (WeightedGraphAut G)} (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (y : V) :
    Function.Injective (fun g : Γ ↦ g • y) := by
  intro g₁ g₂ h; dsimp only at h
  have h1 : (g₂⁻¹ * g₁) • y = y := by rw [mul_smul, h, inv_smul_smul]
  exact (eq_of_inv_mul_eq_one (hfree (g₂⁻¹ * g₁) y h1)).symm

/-- Summability of edge weights along a free group orbit in a locally finite graph. -/
lemma summable_weight_orbit_of_free {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (x y : V) :
    Summable (fun g : Γ ↦ G.weight x (g • y)) := by
  refine summable_of_hasFiniteSupport (((G.graph.neighborFinset x).finite_toSet.preimage
    (smul_injective_of_free hfree y).injOn).subset fun g hg ↦ ?_)
  rw [Set.mem_preimage, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
  by_contra hadj; exact hg (G.weight_of_not_adj hadj)

/-- Construct a weighted quotient graph on $V(G)/\Gamma$ from orbit-sum summability. -/
noncomputable def mkQuotientWeightedGraph {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G))
    (hsummable : ∀ x y : V, Summable (fun g : Γ ↦ G.weight x (g • y))) :
    WeightedSimpleGraph (QuotientVertex G Γ) where
  graph := quotientSimpleGraph G Γ; vertexMeasure := quotientVertexMeasure G Γ
  vertexMeasure_pos := quotientVertexMeasure_pos G Γ
  edgeWeight := fun ⟨e, _⟩ ↦ Sym2.lift ⟨quotientPairWeight G Γ, quotientPairWeight_symm G Γ⟩ e
  edgeWeight_pos := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    induction u using Quotient.inductionOn with | h x =>
    induction v using Quotient.inductionOn with | h y =>
    obtain ⟨_, g₀, hadj⟩ := (quotientSimpleGraph_adj_mk G Γ x y).mp he
    exact (hsummable x y).tsum_pos (fun g ↦ G.weight_nonneg x (g • y)) g₀
      ((G.weight_pos_iff x (g₀ • y)).mpr hadj)
private lemma mkQuotientWeightedGraph_weight_of_ne {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G))
    (hsummable : ∀ x y : V, Summable (fun g : Γ ↦ G.weight x (g • y))) {x y : V}
    (hne : quotMk G Γ x ≠ quotMk G Γ y) :
    (mkQuotientWeightedGraph G Γ hsummable).weight (quotMk G Γ x) (quotMk G Γ y) =
      ∑' g : Γ, G.weight x (g • y) := by
  by_cases hadj : (mkQuotientWeightedGraph G Γ hsummable).graph.Adj (quotMk G Γ x) (quotMk G Γ y)
  · rw [WeightedSimpleGraph.weight_of_adj _ hadj]; exact quotientPairWeight_mk G Γ x y
  · rw [WeightedSimpleGraph.weight_of_not_adj _ hadj]
    symm; refine (tsum_eq_sum (s := (∅ : Finset Γ)) fun g _ ↦ ?_).trans Finset.sum_empty
    by_contra hw
    exact hadj ((quotientSimpleGraph_adj_mk G Γ x y).mpr ⟨hne, g,
      (G.weight_pos_iff x (g • y)).mp (lt_of_le_of_ne (G.weight_nonneg x (g • y)) (Ne.symm hw))⟩)

/-- Finiteness of neighbor sets in the quotient simple graph of a locally finite graph. -/
lemma finite_neighborSet_quotientSimpleGraph {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G)) (u : QuotientVertex G Γ) :
    Finite ((quotientSimpleGraph G Γ).neighborSet u) := by
  induction u using Quotient.inductionOn with | h x =>
  refine ((G.graph.neighborFinset x).finite_toSet.image (quotMk G Γ)).subset fun v hv ↦ ?_
  rw [SimpleGraph.mem_neighborSet] at hv
  induction v using Quotient.inductionOn with | h y =>
  obtain ⟨_, g, hadj⟩ := (quotientSimpleGraph_adj_mk G Γ x y).mp hv
  exact ⟨g • y, (G.graph.mem_neighborFinset x (g • y)).mpr hadj, quotMk_smul G Γ g y⟩

/-- Local finiteness of `mkQuotientWeightedGraph` whenever $G$ is locally finite. -/
noncomputable instance instLocallyFiniteMkQuotientWeightedGraph {V : Type*}
    (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (Γ : Subgroup (WeightedGraphAut G))
    (hsummable : ∀ x y : V, Summable (fun g : Γ ↦ G.weight x (g • y))) :
    (mkQuotientWeightedGraph G Γ hsummable).graph.LocallyFinite := by
  classical
  intro u
  exact @Fintype.ofFinite _ (finite_neighborSet_quotientSimpleGraph G Γ u)

/-- Weighted quotient graph $Q = G / \Gamma$ for a locally finite weighted graph $G$ and a
subgroup $\Gamma \le \mathrm{Aut}(G, m, w)$ acting freely on $V(G)$. -/
noncomputable def quotientWeightedGraph {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) :
    WeightedSimpleGraph (QuotientVertex G Γ) :=
  mkQuotientWeightedGraph G Γ (summable_weight_orbit_of_free G Γ hfree)
@[simp, grind =] lemma quotientWeightedGraph_vertexMeasure {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (x : V) :
    (quotientWeightedGraph G Γ hfree).vertexMeasure (quotMk G Γ x) = G.vertexMeasure x := rfl
lemma quotientWeightedGraph_adj_iff {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (u v : QuotientVertex G Γ) :
    (quotientWeightedGraph G Γ hfree).graph.Adj u v ↔
      u ≠ v ∧ ∃ x y, quotMk G Γ x = u ∧ quotMk G Γ y = v ∧ G.graph.Adj x y := Iff.rfl
lemma quotientWeightedGraph_adj_mk_iff {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (x y : V) :
    (quotientWeightedGraph G Γ hfree).graph.Adj (quotMk G Γ x) (quotMk G Γ y) ↔
      quotMk G Γ x ≠ quotMk G Γ y ∧ ∃ g : Γ, G.graph.Adj x (g • y) :=
  quotientSimpleGraph_adj_mk G Γ x y
lemma quotientWeightedGraph_weight_of_ne {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) {x y : V}
    (hne : quotMk G Γ x ≠ quotMk G Γ y) :
    (quotientWeightedGraph G Γ hfree).weight (quotMk G Γ x) (quotMk G Γ y) =
      ∑' g : Γ, G.weight x (g • y) :=
  mkQuotientWeightedGraph_weight_of_ne G Γ (summable_weight_orbit_of_free G Γ hfree) hne

/-- Local finiteness of the quotient graph $Q = G / \Gamma$ whenever $G$ is locally finite. -/
noncomputable instance instLocallyFiniteQuotientWeightedGraph {V : Type*}
    (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) :
    (quotientWeightedGraph G Γ hfree).graph.LocallyFinite := by
  classical
  intro u; exact @Fintype.ofFinite _ (finite_neighborSet_quotientSimpleGraph G Γ u)
private noncomputable def prodQuotientGroupEquivVertex {V : Type*}
    (G : WeightedSimpleGraph V) (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) : QuotientVertex G Γ × Γ ≃ V where
  toFun p := p.2 • p.1.out
  invFun z := (quotMk G Γ z,
    Classical.choose ((quotMk_eq_iff G Γ z (quotMk G Γ z).out).mp (quotMk_out G Γ _).symm))
  left_inv := by
    rintro ⟨u, g⟩; have hu : quotMk G Γ (g • u.out) = u := by rw [quotMk_smul, quotMk_out]
    have hspec := Classical.choose_spec
      ((quotMk_eq_iff G Γ (g • u.out) (quotMk G Γ (g • u.out)).out).mp (quotMk_out G Γ _).symm)
    have hspec' : Classical.choose
        ((quotMk_eq_iff G Γ (g • u.out) (quotMk G Γ (g • u.out)).out).mp (quotMk_out G Γ _).symm) •
        u.out = g • u.out := (congrArg (_ • ·) (congrArg Quotient.out hu).symm).trans hspec
    exact Prod.ext hu (smul_injective_of_free hfree u.out hspec')
  right_inv z :=
    Classical.choose_spec ((quotMk_eq_iff G Γ z (quotMk G Γ z).out).mp (quotMk_out G Γ _).symm)
private lemma tsum_eq_tsum_quotient_tsum_orbit {V E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] (G : WeightedSimpleGraph V) (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (F : V → E)
    (hsupp : (Function.support F).Finite) :
    (∑' z : V, F z) = ∑' u : QuotientVertex G Γ, ∑' g : Γ, F (g • u.out) := by
  let e := prodQuotientGroupEquivVertex G Γ hfree; rw [← Equiv.tsum_eq e F]
  exact (summable_of_hasFiniteSupport (hsupp.preimage e.injective.injOn)).tsum_prod

/-- Weighted degree on the quotient graph $Q = G / \Gamma$ equals the weighted degree on $G$
whenever $\Gamma$ acts freely on $V(G)$ and no vertex is adjacent to any point in its own
$\Gamma$-orbit. -/
theorem quotient_weightedDeg_eq {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (Γ : Subgroup (WeightedGraphAut G)) (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1)
    (hno : ∀ (x : V) (g : Γ), ¬G.graph.Adj x (g • x)) (x : V) :
    weightedDeg (quotientWeightedGraph G Γ hfree) (quotMk G Γ x) = weightedDeg G x := by
  rw [weightedDeg_eq_tsum, weightedDeg_eq_tsum, quotientWeightedGraph_vertexMeasure]; congr 1
  have hsupp : (Function.support (fun z : V ↦ G.weight x z)).Finite := by
    refine (G.graph.neighborFinset x).finite_toSet.subset fun z hz ↦ ?_
    rw [Function.mem_support] at hz; rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (G.weight_pos_iff x z).mp (lt_of_le_of_ne (G.weight_nonneg x z) (Ne.symm hz))
  rw [tsum_eq_tsum_quotient_tsum_orbit G Γ hfree (fun z ↦ G.weight x z) hsupp]
  symm; refine tsum_congr fun u ↦ ?_
  by_cases hu : quotMk G Γ x = u
  · subst hu; rw [WeightedSimpleGraph.weight_self]
    refine (tsum_congr fun g ↦ ?_).trans tsum_zero
    obtain ⟨h, hh⟩ := (quotMk_eq_iff G Γ (quotMk G Γ x).out x).mp (quotMk_out G Γ _)
    rw [← hh, ← mul_smul]; exact G.weight_of_not_adj (hno x (g * h))
  · have hu' : quotMk G Γ x ≠ quotMk G Γ u.out := by rwa [quotMk_out]
    have hq : (quotientWeightedGraph G Γ hfree).weight (quotMk G Γ x) u =
        (quotientWeightedGraph G Γ hfree).weight (quotMk G Γ x) (quotMk G Γ u.out) := by
      rw [quotMk_out]
    rw [hq, quotientWeightedGraph_weight_of_ne G Γ hfree hu']

/-- Pullback identity for the complex graph Laplacian under a free quotient:
$\pi^*(\Delta_Q f) = \Delta_G(\pi^* f)$. -/
theorem quotient_laplacian_pullback {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (Γ : Subgroup (WeightedGraphAut G)) (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1)
    (f : QuotientVertex G Γ → ℂ) (x : V) :
    laplacian (quotientWeightedGraph G Γ hfree) f (quotMk G Γ x) =
      laplacian G (fun z ↦ f (quotMk G Γ z)) x := by
  rw [laplacian_eq_tsum, laplacian_eq_tsum, quotientWeightedGraph_vertexMeasure]; congr 1
  let F : V → ℂ := fun z ↦ (f (quotMk G Γ z) - f (quotMk G Γ x)) * (G.weight x z : ℂ)
  have hsupp : (Function.support F).Finite := by
    refine (G.graph.neighborFinset x).finite_toSet.subset fun z hz ↦ ?_
    rw [Function.mem_support] at hz; rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    by_contra hadj; exact hz (by simp [F, G.weight_of_not_adj hadj])
  rw [tsum_eq_tsum_quotient_tsum_orbit G Γ hfree F hsupp]
  symm; refine tsum_congr fun u ↦ ?_
  have hfactor : (∑' g : Γ, F (g • u.out)) =
      (f u - f (quotMk G Γ x)) * ∑' g : Γ, (G.weight x (g • u.out) : ℂ) := by
    rw [← tsum_mul_left]; exact tsum_congr fun g ↦ by dsimp [F]; rw [quotMk_smul, quotMk_out]
  rw [hfactor]
  by_cases hu : quotMk G Γ x = u
  · subst hu; simp
  · have hu' : quotMk G Γ x ≠ quotMk G Γ u.out := by rwa [quotMk_out]
    have hq : (quotientWeightedGraph G Γ hfree).weight (quotMk G Γ x) u =
        (quotientWeightedGraph G Γ hfree).weight (quotMk G Γ x) (quotMk G Γ u.out) := by
      rw [quotMk_out]
    rw [hq, quotientWeightedGraph_weight_of_ne G Γ hfree hu']; congr 1
    exact (Complex.ofRealCLM.map_tsum (summable_weight_orbit_of_free G Γ hfree x u.out)).symm

/-- Pullback identity for the real graph Laplacian under a free quotient:
$\pi^*(\Delta_Q f) = \Delta_G(\pi^* f)$. -/
theorem quotient_realLaplacian_pullback {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (f : QuotientVertex G Γ → ℝ) (x : V) :
    realLaplacian (quotientWeightedGraph G Γ hfree) f (quotMk G Γ x) =
      realLaplacian G (fun z ↦ f (quotMk G Γ z)) x := by
  apply Complex.ofReal_injective; rw [← laplacian_ofReal, ← laplacian_ofReal]
  exact quotient_laplacian_pullback G Γ hfree (fun u ↦ (f u : ℂ)) x
private lemma quotient_transitionProbOne_self {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (z : V) :
    transitionProbOne (quotientWeightedGraph G Γ hfree) (quotMk G Γ z) (quotMk G Γ z) =
      ∑' g : Γ, transitionProbOne G z (g • z) := by
  classical
  let Q := quotientWeightedGraph G Γ hfree
  rw [transitionProbOne_self, weightedDeg_eq_tsum, quotientWeightedGraph_vertexMeasure]
  have hsuppW : (Function.support (fun v : V ↦ G.weight z v)).Finite := by
    refine (G.graph.neighborFinset z).finite_toSet.subset fun v hv ↦ ?_
    rw [Function.mem_support] at hv; rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (G.weight_pos_iff z v).mp (lt_of_le_of_ne (G.weight_nonneg z v) (Ne.symm hv))
  have hdecomp := tsum_eq_tsum_quotient_tsum_orbit G Γ hfree (fun v ↦ G.weight z v) hsuppW
  let D : ℝ := ∑' g : Γ, G.weight z (g • (quotMk G Γ z).out)
  have hpoint : ∀ u : QuotientVertex G Γ,
      Q.weight (quotMk G Γ z) u + (if u = quotMk G Γ z then D else 0) =
        ∑' g : Γ, G.weight z (g • u.out) := by
    intro u; by_cases huz : u = quotMk G Γ z
    · subst huz; rw [Q.weight_self, zero_add, ite_eq_left rfl]
    · rw [ite_eq_right huz, add_zero]
      have hu' : quotMk G Γ z ≠ quotMk G Γ u.out := by rwa [quotMk_out, ne_comm]
      have hq : Q.weight (quotMk G Γ z) u = Q.weight (quotMk G Γ z) (quotMk G Γ u.out) := by
        rw [quotMk_out]
      rw [hq, quotientWeightedGraph_weight_of_ne G Γ hfree hu']
  have hsuppQ : (Function.support
      (fun u : QuotientVertex G Γ ↦ Q.weight (quotMk G Γ z) u)).Finite := by
    refine (Q.graph.neighborFinset (quotMk G Γ z)).finite_toSet.subset fun u hu ↦ ?_
    rw [Function.mem_support] at hu; rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (Q.weight_pos_iff (quotMk G Γ z) u).mp (lt_of_le_of_ne (Q.weight_nonneg _ _) (Ne.symm hu))
  have hsuppI : (Function.support
      (fun u : QuotientVertex G Γ ↦ if u = quotMk G Γ z then D else 0)).Finite :=
    (Set.finite_singleton (quotMk G Γ z)).subset fun u hu ↦ by
      by_contra hne; exact hu (ite_eq_right hne)
  have hsum_add : (∑' u : QuotientVertex G Γ, Q.weight (quotMk G Γ z) u) + D =
      ∑' v : V, G.weight z v := by
    rw [hdecomp, ← tsum_congr hpoint,
      (summable_of_hasFiniteSupport hsuppQ).tsum_add (summable_of_hasFiniteSupport hsuppI),
      tsum_ite_eq]
  have hD : D = ∑' g : Γ, G.weight z (g • z) := by
    obtain ⟨h, hh⟩ := (quotMk_eq_iff G Γ (quotMk G Γ z).out z).mp (quotMk_out G Γ _)
    dsimp [D]; rw [tsum_congr fun g ↦ (by rw [← hh, mul_smul] :
      G.weight z (g • (quotMk G Γ z).out) = G.weight z ((g * h) • z))]
    exact Equiv.tsum_eq (Equiv.mulRight h) (fun g ↦ G.weight z (g • z))
  rw [hD] at hsum_add
  have hpointP : ∀ g : Γ, transitionProbOne G z (g • z) =
      G.weight z (g • z) / G.vertexMeasure z +
        (if g = (1 : Γ) then 1 - weightedDeg G z else 0) := by
    intro g; by_cases hg1 : g = 1
    · subst hg1; rw [one_smul, transitionProbOne_self, G.weight_self, zero_div, zero_add,
        ite_eq_left rfl]
    · rw [ite_eq_right hg1, add_zero]
      exact transitionProbOne_of_ne G (fun h ↦ hg1 (hfree g z h.symm))
  have hsuppW1 : (Function.support
      (fun g : Γ ↦ G.weight z (g • z) / G.vertexMeasure z)).Finite := by
    refine ((G.graph.neighborFinset z).finite_toSet.preimage
      (smul_injective_of_free hfree z).injOn).subset fun g hg ↦ ?_
    rw [Function.mem_support] at hg
    rw [Set.mem_preimage, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    by_contra hadj; exact hg (by rw [G.weight_of_not_adj hadj, zero_div])
  have hsuppI1 : (Function.support
      (fun g : Γ ↦ if g = (1 : Γ) then 1 - weightedDeg G z else 0)).Finite :=
    (Set.finite_singleton (1 : Γ)).subset fun g hg ↦ by
      by_contra hne; exact hg (ite_eq_right hne)
  rw [tsum_congr hpointP,
    (summable_of_hasFiniteSupport hsuppW1).tsum_add (summable_of_hasFiniteSupport hsuppI1),
    tsum_ite_eq, tsum_div_const, weightedDeg_eq_tsum, eq_sub_of_add_eq hsum_add]
  ring
private lemma quotient_transitionProbOne_eq {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (x y : V) :
    transitionProbOne (quotientWeightedGraph G Γ hfree) (quotMk G Γ x) (quotMk G Γ y) =
      ∑' g : Γ, transitionProbOne G x (g • y) := by
  by_cases hxy : quotMk G Γ x = quotMk G Γ y
  · obtain ⟨h0, rfl⟩ := (quotMk_eq_iff G Γ x y).mp hxy
    rw [← quotMk_smul G Γ h0 y, quotient_transitionProbOne_self G Γ hfree (h0 • y),
      ← Equiv.tsum_eq (Equiv.mulRight h0) (fun g ↦ transitionProbOne G (h0 • y) (g • y))]
    exact tsum_congr fun g ↦ by dsimp; rw [mul_smul]
  · have hne_mk : ∀ g : Γ, x ≠ g • y := fun g h ↦ hxy (by rw [h, quotMk_smul])
    rw [transitionProbOne_of_ne (quotientWeightedGraph G Γ hfree) hxy,
      quotientWeightedGraph_vertexMeasure, quotientWeightedGraph_weight_of_ne G Γ hfree hxy,
      ← tsum_div_const]
    exact tsum_congr fun g ↦ (transitionProbOne_of_ne G (hne_mk g)).symm
private lemma quotient_transitionProb_succ_inner {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1) (n : ℕ) (x y : V) (u : QuotientVertex G Γ) :
    (∑' g : Γ, transitionProb G n x (g • u.out)) * (∑' k : Γ, transitionProbOne G u.out (k • y)) =
      ∑' k : Γ, ∑' g : Γ,
        transitionProb G n x (g • u.out) * transitionProbOne G (g • u.out) (k • y) := by
  have hsupp_g : (Function.support (fun g : Γ ↦ transitionProb G n x (g • u.out))).Finite :=
    (finite_support_transitionProb G n x).preimage (smul_injective_of_free hfree u.out).injOn
  have hsupp_k : (Function.support (fun k : Γ ↦ transitionProbOne G u.out (k • y))).Finite :=
    (finite_support_transitionProbOne G u.out).preimage (smul_injective_of_free hfree y).injOn
  have hsuppGK : (Function.support (fun p : Γ × Γ ↦
      transitionProb G n x (p.1 • u.out) * transitionProbOne G u.out (p.2 • y))).Finite :=
    (hsupp_g.prod hsupp_k).subset fun ⟨g, k⟩ hgk ↦
      ⟨(mul_ne_zero_iff.mp hgk).1, (mul_ne_zero_iff.mp hgk).2⟩
  rw [(summable_of_hasFiniteSupport hsupp_g).tsum_mul_tsum
    (summable_of_hasFiniteSupport hsupp_k) (summable_of_hasFiniteSupport hsuppGK)]
  let e : Γ × Γ ≃ Γ × Γ := ⟨fun p ↦ (p.1, p.1 * p.2), fun p ↦ (p.1, p.1⁻¹ * p.2),
    fun ⟨g, k⟩ ↦ by simp, fun ⟨g, k⟩ ↦ by simp⟩
  have hreidx : (∑' p : Γ × Γ,
      transitionProb G n x (p.1 • u.out) * transitionProbOne G u.out (p.2 • y)) =
      ∑' p : Γ × Γ,
        transitionProb G n x (p.1 • u.out) * transitionProbOne G (p.1 • u.out) (p.2 • y) := by
    rw [← Equiv.tsum_eq e (fun p : Γ × Γ ↦
      transitionProb G n x (p.1 • u.out) * transitionProbOne G (p.1 • u.out) (p.2 • y))]
    refine tsum_congr fun ⟨g, k⟩ ↦ ?_; dsimp [e]; congr 1; rw [mul_smul]
    exact (transitionProbOne_smul G (g : WeightedGraphAut G) u.out (k • y)).symm
  rw [hreidx]
  let H : Γ → Γ → ℝ := fun g k ↦
    transitionProb G n x (g • u.out) * transitionProbOne G (g • u.out) (k • y)
  have hsuppGK2 : (Function.support (Function.uncurry H)).Finite :=
    (hsupp_g.biUnion fun g _ ↦ ((finite_support_transitionProbOne G (g • u.out)).preimage
      (smul_injective_of_free hfree y).injOn).image (Prod.mk g)).subset fun ⟨g, k⟩ hgk ↦
      Set.mem_iUnion₂.mpr ⟨g, (mul_ne_zero_iff.mp hgk).1, ⟨k, (mul_ne_zero_iff.mp hgk).2, rfl⟩⟩
  have hsumGK2 : Summable (Function.uncurry H) := summable_of_hasFiniteSupport hsuppGK2
  exact hsumGK2.tsum_prod.trans hsumGK2.tsum_comm.symm

/-- Quotient formula for $n$-step transition probabilities under a free group action (valid for all
$n \ge 0$, including $n = 0$):
$p_n^Q([x], [y]) = \sum_{g \in \Gamma} p_n^G(x, g \cdot y)$. -/
theorem quotient_transitionProb_eq {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (Γ : Subgroup (WeightedGraphAut G)) (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1)
    (n : ℕ) (x y : V) :
    transitionProb (quotientWeightedGraph G Γ hfree) n (quotMk G Γ x) (quotMk G Γ y) =
      ∑' g : Γ, transitionProb G n x (g • y) := by
  classical
  induction n generalizing x y with
  | zero =>
    by_cases hxy : quotMk G Γ x = quotMk G Γ y
    · rw [hxy, transitionProb_zero_self]
      obtain ⟨g₀, rfl⟩ := (quotMk_eq_iff G Γ x y).mp hxy
      symm; refine (tsum_eq_single g₀ fun g hg ↦
        transitionProb_zero_of_ne G (fun h ↦ hg (smul_injective_of_free hfree y h.symm))).trans
        (transitionProb_zero_self G (g₀ • y))
    · rw [transitionProb_zero_of_ne (quotientWeightedGraph G Γ hfree) hxy]
      symm; refine (tsum_eq_sum (s := (∅ : Finset Γ)) fun g _ ↦ ?_).trans Finset.sum_empty
      exact transitionProb_zero_of_ne G (fun h ↦ hxy (by rw [h, quotMk_smul]))
  | succ n ih =>
    rw [transitionProb_succ]
    have hstep1 : (∑' u : QuotientVertex G Γ,
        transitionProb (quotientWeightedGraph G Γ hfree) n (quotMk G Γ x) u *
          transitionProbOne (quotientWeightedGraph G Γ hfree) u (quotMk G Γ y)) =
        ∑' u : QuotientVertex G Γ,
          (∑' g : Γ, transitionProb G n x (g • u.out)) *
            (∑' k : Γ, transitionProbOne G u.out (k • y)) := by
      refine tsum_congr fun u ↦ ?_
      have hu : u = quotMk G Γ u.out := (quotMk_out G Γ u).symm
      nth_rw 1 [hu]; nth_rw 2 [hu]
      rw [ih x u.out, quotient_transitionProbOne_eq G Γ hfree u.out y]
    rw [hstep1]; simp_rw [quotient_transitionProb_succ_inner G Γ hfree n x y]
    let H : QuotientVertex G Γ → Γ → ℝ := fun u k ↦
      ∑' g : Γ, transitionProb G n x (g • u.out) * transitionProbOne G (g • u.out) (k • y)
    have hsuppUK : (Function.support (Function.uncurry H)).Finite := by
      let S₁ := (finite_support_transitionProb G n x).toFinset
      let U₁ : Finset (QuotientVertex G Γ) := S₁.image (quotMk G Γ)
      let S₂ : Finset V := S₁.biUnion fun z ↦ (finite_support_transitionProbOne G z).toFinset
      refine (U₁.finite_toSet.prod
        (S₂.finite_toSet.preimage (smul_injective_of_free hfree y).injOn)).subset ?_
      rintro ⟨u, k⟩ huk; rw [Function.mem_support] at huk
      have hex : ∃ g : Γ,
          transitionProb G n x (g • u.out) * transitionProbOne G (g • u.out) (k • y) ≠ 0 := by
        by_contra hall; push Not at hall; exact huk (by simp [H, hall])
      obtain ⟨g, hg⟩ := hex; rw [mul_ne_zero_iff] at hg
      have hgz : g • u.out ∈ S₁ :=
        (finite_support_transitionProb G n x).mem_toFinset.mpr (Function.mem_support.mpr hg.1)
      refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g • u.out, hgz, ?_⟩), ?_⟩
      · dsimp; rw [quotMk_smul, quotMk_out]
      · rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨g • u.out, hgz, (finite_support_transitionProbOne G (g • u.out)).mem_toFinset.mpr
          (Function.mem_support.mpr hg.2)⟩
    rw [← (summable_of_hasFiniteSupport hsuppUK).tsum_comm]
    refine tsum_congr fun k ↦ ?_
    let F : V → ℝ := fun z ↦ transitionProb G n x z * transitionProbOne G z (k • y)
    have hsuppF : (Function.support F).Finite :=
      (finite_support_transitionProb G n x).subset fun z hz ↦ (mul_ne_zero_iff.mp hz).1
    rw [← tsum_eq_tsum_quotient_tsum_orbit G Γ hfree F hsuppF]
    exact (transitionProb_succ G n x (k • y)).symm

/-- Quotient formula for the discrete-time heat kernel under a free group action (valid for all
$n \ge 0$, including $n = 0$):
$q_n^Q([x], [y]) = \sum_{g \in \Gamma} q_n^G(x, g \cdot y)$. -/
theorem quotient_heatKernel_eq {V : Type*} (G : WeightedSimpleGraph V) [G.graph.LocallyFinite]
    (Γ : Subgroup (WeightedGraphAut G)) (hfree : ∀ (g : Γ) (x : V), g • x = x → g = 1)
    (n : ℕ) (x y : V) :
    heatKernel (quotientWeightedGraph G Γ hfree) n (quotMk G Γ x) (quotMk G Γ y) =
      ∑' g : Γ, heatKernel G n x (g • y) := by
  rw [heatKernel_eq_transitionProb_div, quotient_transitionProb_eq,
    quotientWeightedGraph_vertexMeasure, ← tsum_div_const]
  exact tsum_congr fun g ↦ by
    rw [heatKernel_eq_transitionProb_div, WeightedGraphAut.vertexMeasure_subgroup_smul]

/-- Remark 2.1 (necessity and sufficiency of freeness at $n = 0$): for any subgroup
$\Gamma \le \mathrm{Aut}(G, m, w)$ with summable orbit edge weights, the $n = 0$ quotient
transition probability formula
$p_0^Q([x], [y]) = \sum_{g \in \Gamma} p_0^G(x, g \cdot y)$ holds for all $x, y \in V(G)$
if and only if $\Gamma$ acts freely on $V(G)$. -/
theorem quotient_transitionProb_zero_iff_free {V : Type*} (G : WeightedSimpleGraph V)
    [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    (hsummable : ∀ x y : V, Summable (fun g : Γ ↦ G.weight x (g • y))) :
    (∀ x y : V,
      transitionProb (mkQuotientWeightedGraph G Γ hsummable) 0 (quotMk G Γ x) (quotMk G Γ y) =
        ∑' g : Γ, transitionProb G 0 x (g • y)) ↔
      (∀ (g : Γ) (x : V), g • x = x → g = 1) := by
  classical
  constructor
  · intro h g x hgx
    by_contra hg1
    have hxx := h x x
    rw [transitionProb_zero_self] at hxx
    by_cases hs : Summable (fun γ : Γ ↦ transitionProb G 0 x (γ • x))
    · have hle : (∑ γ ∈ ({(1 : Γ), g} : Finset Γ), transitionProb G 0 x (γ • x)) ≤
          ∑' γ : Γ, transitionProb G 0 x (γ • x) :=
        hs.sum_le_tsum ({(1 : Γ), g} : Finset Γ) fun γ _ ↦ by
          rw [transitionProb_zero]
          split_ifs <;> norm_num
      rw [Finset.sum_pair (Ne.symm hg1), one_smul, transitionProb_zero_self, hgx,
        transitionProb_zero_self, ← hxx] at hle
      norm_num at hle
    · rw [tsum_eq_zero_of_not_summable hs] at hxx
      norm_num at hxx
  · intro hfree x y
    by_cases hxy : quotMk G Γ x = quotMk G Γ y
    · rw [hxy, transitionProb_zero_self]
      obtain ⟨g₀, rfl⟩ := (quotMk_eq_iff G Γ x y).mp hxy
      symm
      refine (tsum_eq_single g₀ fun g hg ↦
        transitionProb_zero_of_ne G (fun h ↦ hg (smul_injective_of_free hfree y h.symm))).trans
        (transitionProb_zero_self G (g₀ • y))
    · rw [transitionProb_zero_of_ne (mkQuotientWeightedGraph G Γ hsummable) hxy]
      symm
      refine (tsum_eq_sum (s := (∅ : Finset Γ)) fun g _ ↦ ?_).trans Finset.sum_empty
      exact transitionProb_zero_of_ne G (fun h ↦ hxy (by rw [h, quotMk_smul]))

end QuotientGraph

/-! ### Finite-Group Naive Quotient Graphs and Source Discrepancy Counterexamples -/

section Counterexamples

/-- Naive weighted quotient graph $Q = G / \Gamma$ for a finite subgroup
$\Gamma \le \mathrm{Aut}(G, m, w)$, without requiring $\Gamma$ to act freely. -/
noncomputable def finiteQuotientWeightedGraph {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) [Finite Γ] : WeightedSimpleGraph (QuotientVertex G Γ) :=
  mkQuotientWeightedGraph G Γ (fun _ _ ↦ Summable.of_finite)

/-- Local finiteness of `finiteQuotientWeightedGraph` whenever $G$ is locally finite. -/
noncomputable instance instLocallyFiniteFiniteQuotientWeightedGraph {V : Type*}
    (G : WeightedSimpleGraph V) [G.graph.LocallyFinite] (Γ : Subgroup (WeightedGraphAut G))
    [Finite Γ] : (finiteQuotientWeightedGraph G Γ).graph.LocallyFinite := by
  classical
  intro u; exact @Fintype.ofFinite _ (finite_neighborSet_quotientSimpleGraph G Γ u)
@[simp, grind =] lemma finiteQuotientWeightedGraph_vertexMeasure {V : Type*}
    (G : WeightedSimpleGraph V) (Γ : Subgroup (WeightedGraphAut G)) [Finite Γ] (x : V) :
    (finiteQuotientWeightedGraph G Γ).vertexMeasure (quotMk G Γ x) = G.vertexMeasure x := rfl
lemma finiteQuotientWeightedGraph_adj_mk_iff {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) [Finite Γ] (x y : V) :
    (finiteQuotientWeightedGraph G Γ).graph.Adj (quotMk G Γ x) (quotMk G Γ y) ↔
      quotMk G Γ x ≠ quotMk G Γ y ∧ ∃ g : Γ, G.graph.Adj x (g • y) :=
  quotientSimpleGraph_adj_mk G Γ x y
lemma finiteQuotientWeightedGraph_weight_of_ne {V : Type*} (G : WeightedSimpleGraph V)
    (Γ : Subgroup (WeightedGraphAut G)) [Finite Γ] {x y : V}
    (hne : quotMk G Γ x ≠ quotMk G Γ y) :
    (finiteQuotientWeightedGraph G Γ).weight (quotMk G Γ x) (quotMk G Γ y) =
      ∑' g : Γ, G.weight x (g • y) :=
  mkQuotientWeightedGraph_weight_of_ne G Γ (fun _ _ ↦ Summable.of_finite) hne

/-- Complete graph $K_2$ on `Fin 2` with unit vertex measures and unit edge weights. -/
def completeTwoWeightedGraph : WeightedSimpleGraph (Fin 2) where
  graph := ⊤; vertexMeasure _ := 1; vertexMeasure_pos _ := zero_lt_one
  edgeWeight _ := 1; edgeWeight_pos _ := zero_lt_one
noncomputable instance instLocallyFiniteCompleteTwoWeightedGraph :
    completeTwoWeightedGraph.graph.LocallyFinite := by
  classical
  intro x; exact Fintype.ofFinite _

/-- The weighted graph $K_2$ with unit weights and unit vertex measures is normalized. -/
theorem completeTwo_isNormalized : IsNormalized completeTwoWeightedGraph := by
  intro x; rw [weightedDeg_eq_tsum, tsum_fintype]
  fin_cases x <;>
    simp [Fin.sum_univ_two, completeTwoWeightedGraph, WeightedSimpleGraph.weight_of_adj]

/-- The full automorphism group $\mathrm{Aut}(K_2, m, w)$ acts freely on `Fin 2`. -/
theorem completeTwo_top_free :
    ∀ (g : (⊤ : Subgroup (WeightedGraphAut completeTwoWeightedGraph))) (x : Fin 2),
      g • x = x → g = 1 := by
  intro ⟨g, _⟩ x hx
  have hinj : Function.Injective g.toPerm := g.toPerm.injective
  have hfix : ∀ y : Fin 2, g.toPerm y = y := by
    have hx' : g.toPerm x = x := hx
    intro y; fin_cases x <;> fin_cases y <;> dsimp at hx' ⊢
    · exact hx'
    · have hne := hinj.ne (by decide : (1 : Fin 2) ≠ 0); rw [hx'] at hne
      exact Fin.ext (by have := Fin.val_ne_of_ne hne; omega)
    · have hne := hinj.ne (by decide : (0 : Fin 2) ≠ 1); rw [hx'] at hne
      exact Fin.ext (by have := Fin.val_ne_of_ne hne; omega)
    · exact hx'
  exact Subtype.ext (WeightedGraphAut.ext (Equiv.ext hfix))
private def completeTwoSwap : WeightedGraphAut completeTwoWeightedGraph where
  toPerm := Equiv.swap 0 1; map_vertexMeasure _ := rfl
  map_weight x y := by
    fin_cases x <;> fin_cases y <;>
      simp [completeTwoWeightedGraph, WeightedSimpleGraph.weight_of_adj]

/-- Counterexample showing that $\mathrm{Deg}_Q([x]) = \mathrm{Deg}_G(x)$ fails even when $G$ is
normalized and $\Gamma$ acts freely, if an orbit contains adjacent vertices. -/
theorem counterexample_prop22_part1_free :
    weightedDeg (quotientWeightedGraph completeTwoWeightedGraph ⊤ completeTwo_top_free)
      (quotMk completeTwoWeightedGraph ⊤ 0) ≠ weightedDeg completeTwoWeightedGraph 0 := by
  have h01 : quotMk completeTwoWeightedGraph ⊤ 1 = quotMk completeTwoWeightedGraph ⊤ 0 :=
    quotMk_smul completeTwoWeightedGraph ⊤ ⟨completeTwoSwap, Subgroup.mem_top _⟩ 0
  have hdegQ : weightedDeg (quotientWeightedGraph completeTwoWeightedGraph ⊤ completeTwo_top_free)
      (quotMk completeTwoWeightedGraph ⊤ 0) = 0 := by
    rw [weightedDeg_eq_tsum]
    have h0 : ∀ v : QuotientVertex completeTwoWeightedGraph ⊤,
        (quotientWeightedGraph completeTwoWeightedGraph ⊤ completeTwo_top_free).weight
          (quotMk completeTwoWeightedGraph ⊤ 0) v = 0 := by
      intro v; induction v using Quotient.inductionOn with | h y =>
      fin_cases y
      · exact WeightedSimpleGraph.weight_self _ _
      · change (quotientWeightedGraph completeTwoWeightedGraph ⊤ completeTwo_top_free).weight
          (quotMk completeTwoWeightedGraph ⊤ 0) (quotMk completeTwoWeightedGraph ⊤ 1) = 0
        rw [h01, WeightedSimpleGraph.weight_self]
    rw [tsum_congr h0, tsum_zero, mul_zero]
  rw [hdegQ, completeTwo_isNormalized 0]; norm_num

/-- Underlying simple graph of the star graph $K_{1,2}$ on `Fin 3` with center `0` and leaves
`1, 2`. -/
def starTwoGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp_all⟩
instance instDecidableRelStarTwoGraphAdj : DecidableRel starTwoGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ (j = 1 ∨ j = 2)) ∨ ((i = 1 ∨ i = 2) ∧ j = 0)))

/-- Weighted star graph $K_{1,2}$ on `Fin 3` with $m_0 = 2$, $m_1 = m_2 = 1$, and unit edge
weights. -/
def starTwoWeightedGraph : WeightedSimpleGraph (Fin 3) where
  graph := starTwoGraph; vertexMeasure i := if i = 0 then 2 else 1
  vertexMeasure_pos i := by by_cases hi : i = 0 <;> simp [hi]
  edgeWeight _ := 1; edgeWeight_pos _ := zero_lt_one
noncomputable instance instLocallyFiniteStarTwoWeightedGraph :
    starTwoWeightedGraph.graph.LocallyFinite := by
  classical
  intro x; exact Fintype.ofFinite _
private lemma starTwo_not_adj_12 : ¬starTwoWeightedGraph.graph.Adj 1 2 := by
  simp [starTwoWeightedGraph, starTwoGraph]

/-- The weighted star graph $K_{1,2}$ with $m_0 = 2$, $m_1 = m_2 = 1$, and unit edge weights is
normalized. -/
theorem starTwo_isNormalized : IsNormalized starTwoWeightedGraph := by
  intro x; rw [weightedDeg_eq_tsum, tsum_fintype]
  fin_cases x <;>
    simp [Fin.sum_univ_three, starTwoWeightedGraph, starTwoGraph,
      WeightedSimpleGraph.weight_of_adj]
  norm_num

/-- The automorphism of $K_{1,2}$ swapping leaves `1` and `2` while fixing the center `0`. -/
def starTwoSwap : WeightedGraphAut starTwoWeightedGraph where
  toPerm := Equiv.swap 1 2; map_vertexMeasure x := by fin_cases x <;> rfl
  map_weight x y := by
    by_cases hadj : starTwoGraph.Adj x y
    · have hadj' : starTwoGraph.Adj (Equiv.swap 1 2 x) (Equiv.swap 1 2 y) := by
        fin_cases x <;> fin_cases y <;> simp_all [starTwoGraph, Equiv.swap_apply_def]
      rw [starTwoWeightedGraph.weight_of_adj hadj', starTwoWeightedGraph.weight_of_adj hadj]; rfl
    · have hadj' : ¬starTwoGraph.Adj (Equiv.swap 1 2 x) (Equiv.swap 1 2 y) := by
        fin_cases x <;> fin_cases y <;> simp_all [starTwoGraph, Equiv.swap_apply_def]
      rw [starTwoWeightedGraph.weight_of_not_adj hadj',
        starTwoWeightedGraph.weight_of_not_adj hadj]
private lemma starTwoSwap_mul_self : starTwoSwap * starTwoSwap = 1 := by
  ext x; fin_cases x <;> rfl

/-- Two-element automorphism subgroup $\Gamma = \{\mathrm{id}, \mathrm{swap}\,1\,2\}$ of $K_{1,2}$,
which fixes `0` and acts transitively on `{1, 2}`. -/
def starTwoGroup : Subgroup (WeightedGraphAut starTwoWeightedGraph) where
  carrier := {1, starTwoSwap}; one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul starTwoSwap)
    · exact Or.inr (mul_one starTwoSwap)
    · exact Or.inl starTwoSwap_mul_self
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left starTwoSwap_mul_self)
noncomputable instance instFintypeStarTwoGroup : Fintype starTwoGroup := by
  classical
  exact @Fintype.ofFinite _ (Finite.of_injective
    (fun g : starTwoGroup ↦ (g : WeightedGraphAut starTwoWeightedGraph).toPerm)
    fun _ _ h ↦ Subtype.ext (WeightedGraphAut.toPerm_injective h))
private lemma tsum_starTwoGroup {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (F : starTwoGroup → E) : (∑' g : starTwoGroup, F g) = F 1 + F ⟨starTwoSwap, Or.inr rfl⟩ := by
  classical
  let g₁ : starTwoGroup := 1; let g₂ : starTwoGroup := ⟨starTwoSwap, Or.inr rfl⟩
  have hne : g₁ ≠ g₂ := fun h ↦ by
    have h12 : (1 : Fin 3) = 2 :=
      congrArg (fun x : starTwoGroup ↦ (x : WeightedGraphAut starTwoWeightedGraph).toPerm 1) h
    omega
  have huniv : (Finset.univ : Finset starTwoGroup) = {g₁, g₂} := by
    ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hg with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  rw [tsum_fintype, huniv, Finset.sum_pair hne]

/-- Every $\Gamma$-orbit in $K_{1,2}$ is independent (contains no edges of $K_{1,2}$). -/
theorem starTwo_no_within_orbit_adj :
    ∀ (x : Fin 3) (g : starTwoGroup), ¬starTwoWeightedGraph.graph.Adj x (g • x) := by
  intro x ⟨g, hg⟩ h; rcases hg with rfl | rfl
  · rw [Subgroup.smul_def, one_smul] at h; exact starTwoWeightedGraph.graph.loopless.irrefl x h
  · rw [Subgroup.smul_def, WeightedGraphAut.smul_def] at h
    fin_cases x <;> dsimp at h <;>
      simp [starTwoWeightedGraph, starTwoGraph, starTwoSwap, Equiv.swap_apply_def] at h
private lemma starTwo_quotMk_ne :
    quotMk starTwoWeightedGraph starTwoGroup 0 ≠ quotMk starTwoWeightedGraph starTwoGroup 1 := by
  intro h; obtain ⟨⟨g, hg⟩, hsmul⟩ := (quotMk_eq_iff starTwoWeightedGraph starTwoGroup 0 1).mp h
  rcases hg with rfl | rfl <;> exact absurd hsmul (by decide)
private lemma starTwo_quotMk_12 :
    quotMk starTwoWeightedGraph starTwoGroup 2 = quotMk starTwoWeightedGraph starTwoGroup 1 :=
  quotMk_smul starTwoWeightedGraph starTwoGroup ⟨starTwoSwap, Or.inr rfl⟩ 1

/-- In the naive quotient $Q = K_{1,2} / \Gamma$, the edge weight between $[0]$ and $[1]$ equals
$\sum_{g \in \Gamma} w_G(0, g \cdot 1) = 2$. -/
theorem starTwo_quotient_weight_01 :
    (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup).weight
      (quotMk starTwoWeightedGraph starTwoGroup 0)
      (quotMk starTwoWeightedGraph starTwoGroup 1) = 2 := by
  rw [finiteQuotientWeightedGraph_weight_of_ne starTwoWeightedGraph starTwoGroup starTwo_quotMk_ne,
    tsum_starTwoGroup]
  have h1 : starTwoWeightedGraph.weight 0 ((1 : starTwoGroup) • (1 : Fin 3)) = 1 := by
    rw [one_smul, starTwoWeightedGraph.weight_of_adj (Or.inl ⟨rfl, Or.inl rfl⟩)]; rfl
  have h2 : starTwoWeightedGraph.weight 0
      ((⟨starTwoSwap, Or.inr rfl⟩ : starTwoGroup) • (1 : Fin 3)) = 1 := by
    rw [show (⟨starTwoSwap, Or.inr rfl⟩ : starTwoGroup) • (1 : Fin 3) = 2 from rfl,
      starTwoWeightedGraph.weight_of_adj (Or.inl ⟨rfl, Or.inr rfl⟩)]; rfl
  rw [h1, h2]; norm_num
/-- Symmetry of the quotient edge weight $w_Q([1], [0]) = w_Q([0], [1]) = 2$ on $K_{1,2}/\Gamma$.
-/
theorem starTwo_quotient_weight_10 :
    (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup).weight
      (quotMk starTwoWeightedGraph starTwoGroup 1)
      (quotMk starTwoWeightedGraph starTwoGroup 0) = 2 := by
  rw [WeightedSimpleGraph.weight_symm, starTwo_quotient_weight_01]
private lemma starTwo_quotient_sum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (F : QuotientVertex starTwoWeightedGraph starTwoGroup → E) :
    (∑' u : QuotientVertex starTwoWeightedGraph starTwoGroup, F u) =
      F (quotMk starTwoWeightedGraph starTwoGroup 0) +
        F (quotMk starTwoWeightedGraph starTwoGroup 1) := by
  classical
  have huniv : (Finset.univ : Finset (QuotientVertex starTwoWeightedGraph starTwoGroup)) =
      {quotMk starTwoWeightedGraph starTwoGroup 0,
       quotMk starTwoWeightedGraph starTwoGroup 1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction u using Quotient.inductionOn with
    | h x => fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inr starTwo_quotMk_12]
  rw [tsum_fintype, huniv, Finset.sum_pair starTwo_quotMk_ne]
private lemma starTwo_quotient_weightedDeg_1 :
    weightedDeg (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup)
      (quotMk starTwoWeightedGraph starTwoGroup 1) = 2 := by
  rw [weightedDeg_eq_tsum, starTwo_quotient_sum, WeightedSimpleGraph.weight_self, add_zero,
    starTwo_quotient_weight_10, finiteQuotientWeightedGraph_vertexMeasure]
  simp [starTwoWeightedGraph]

/-- Disproof of the unconditioned weighted degree identity on $K_{1,2} / \Gamma$:
$\mathrm{Deg}_Q([1]) = 2 \neq 1 = \mathrm{Deg}_G(1)$. -/
theorem counterexample_prop22_part1_nonfree :
    weightedDeg (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup)
      (quotMk starTwoWeightedGraph starTwoGroup 1) ≠ weightedDeg starTwoWeightedGraph 1 := by
  rw [starTwo_quotient_weightedDeg_1, starTwo_isNormalized 1]; norm_num
private def starTwoTestFun : QuotientVertex starTwoWeightedGraph starTwoGroup → ℂ :=
  Quotient.lift (fun i : Fin 3 ↦ if i = 0 then (1 : ℂ) else 0) fun a b hab ↦ by
    obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.orbitRel_apply.mp hab
    rcases hg with rfl | rfl <;> fin_cases b <;> rfl

/-- Disproof of the unconditioned Laplacian pullback identity on $K_{1,2} / \Gamma$. -/
theorem counterexample_prop22_part2_nonfree :
    ∃ f : QuotientVertex starTwoWeightedGraph starTwoGroup → ℂ, ∃ x : Fin 3,
      laplacian (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) f
        (quotMk starTwoWeightedGraph starTwoGroup x) ≠
        laplacian starTwoWeightedGraph
          (fun z ↦ f (quotMk starTwoWeightedGraph starTwoGroup z)) x := by
  refine ⟨starTwoTestFun, 1, ?_⟩
  have hm : (starTwoWeightedGraph.vertexMeasure 1 : ℂ) = 1 := by simp [starTwoWeightedGraph]
  have hQ : laplacian (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) starTwoTestFun
      (quotMk starTwoWeightedGraph starTwoGroup 1) = 2 := by
    rw [laplacian_eq_tsum, finiteQuotientWeightedGraph_vertexMeasure, starTwo_quotient_sum, hm,
      WeightedSimpleGraph.weight_self, starTwo_quotient_weight_10]
    change (1 / (1 : ℂ)) * (((1 : ℂ) - 0) * 2 + (0 - 0) * 0) = 2; norm_num
  have hG : laplacian starTwoWeightedGraph
      (fun z ↦ starTwoTestFun (quotMk starTwoWeightedGraph starTwoGroup z)) 1 = 1 := by
    rw [laplacian_eq_tsum, tsum_fintype, Fin.sum_univ_three]
    have hw10 : starTwoWeightedGraph.weight 1 0 = 1 := by
      rw [starTwoWeightedGraph.weight_of_adj (Or.inr ⟨Or.inl rfl, rfl⟩)]; rfl
    have hw12 : starTwoWeightedGraph.weight 1 2 = 0 :=
      starTwoWeightedGraph.weight_of_not_adj starTwo_not_adj_12
    rw [hm, hw10, hw12]; dsimp [starTwoTestFun, quotMk]; norm_num
  rw [hQ, hG]; norm_num

/-- Disproof of the unconditioned $n$-step transition probability quotient formula on the
normalized graph $K_{1,2} / \Gamma$ (at $n = 1 > 0$, $x = y = 1$). -/
theorem counterexample_prop22_part3_nonfree :
    ∃ x y : Fin 3, ∃ n : ℕ, 0 < n ∧
      transitionProb (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) n
        (quotMk starTwoWeightedGraph starTwoGroup x) (quotMk starTwoWeightedGraph starTwoGroup y) ≠
        ∑' g : starTwoGroup, transitionProb starTwoWeightedGraph n x (g • y) := by
  classical
  refine ⟨1, 1, 1, zero_lt_one, ?_⟩
  have hQ : transitionProb (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) 1
      (quotMk starTwoWeightedGraph starTwoGroup 1) (quotMk starTwoWeightedGraph starTwoGroup 1) =
      -1 := by
    rw [transitionProb_one, transitionProbOne_self, starTwo_quotient_weightedDeg_1]; norm_num
  have hG : (∑' g : starTwoGroup, transitionProb starTwoWeightedGraph 1 1 (g • (1 : Fin 3))) =
      0 := by
    rw [tsum_starTwoGroup, transitionProb_one, transitionProb_one, one_smul,
      transitionProbOne_self, starTwo_isNormalized 1, sub_self, zero_add,
      show (⟨starTwoSwap, Or.inr rfl⟩ : starTwoGroup) • (1 : Fin 3) = 2 from rfl,
      transitionProbOne_of_ne starTwoWeightedGraph (by decide),
      starTwoWeightedGraph.weight_of_not_adj starTwo_not_adj_12, zero_div]
  rw [hQ, hG]; norm_num

/-- Disproof of the unconditioned discrete-time heat kernel quotient formula on the normalized
graph $K_{1,2} / \Gamma$ (at $n = 1 > 0$, $x = y = 1$). -/
theorem counterexample_prop22_part4_nonfree :
    ∃ x y : Fin 3, ∃ n : ℕ, 0 < n ∧
      heatKernel (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) n
        (quotMk starTwoWeightedGraph starTwoGroup x) (quotMk starTwoWeightedGraph starTwoGroup y) ≠
        ∑' g : starTwoGroup, heatKernel starTwoWeightedGraph n x (g • y) := by
  classical
  refine ⟨1, 1, 1, zero_lt_one, ?_⟩
  have hQ : heatKernel (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) 1
      (quotMk starTwoWeightedGraph starTwoGroup 1) (quotMk starTwoWeightedGraph starTwoGroup 1) =
      -1 := by
    rw [heatKernel_eq_transitionProb_div, transitionProb_one, transitionProbOne_self,
      starTwo_quotient_weightedDeg_1, finiteQuotientWeightedGraph_vertexMeasure]
    simp [starTwoWeightedGraph]; norm_num
  have hG : (∑' g : starTwoGroup, heatKernel starTwoWeightedGraph 1 1 (g • (1 : Fin 3))) = 0 := by
    rw [tsum_starTwoGroup, heatKernel_eq_transitionProb_div, heatKernel_eq_transitionProb_div,
      transitionProb_one, transitionProb_one, one_smul, transitionProbOne_self,
      starTwo_isNormalized 1, sub_self, zero_div, zero_add,
      show (⟨starTwoSwap, Or.inr rfl⟩ : starTwoGroup) • (1 : Fin 3) = 2 from rfl,
      transitionProbOne_of_ne starTwoWeightedGraph (by decide),
      starTwoWeightedGraph.weight_of_not_adj starTwo_not_adj_12, zero_div, zero_div]
  rw [hQ, hG]; norm_num

/-- Complete counterexample on the normalized weighted star graph $K_{1,2}$ with no within-orbit
edges and non-free automorphism group $\Gamma = \{\mathrm{id}, \mathrm{swap}\,1\,2\}$, showing
that $w_Q([0], [1]) = w_Q([1], [0]) = 2$ and all four unconditioned quotient claims fail. -/
theorem counterexample_prop22_normalized_nonfree :
    IsNormalized starTwoWeightedGraph ∧
      (∀ (x : Fin 3) (g : starTwoGroup), ¬starTwoWeightedGraph.graph.Adj x (g • x)) ∧
      (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup).weight
    (quotMk starTwoWeightedGraph starTwoGroup 0) (quotMk starTwoWeightedGraph starTwoGroup 1) = 2 ∧
      (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup).weight
    (quotMk starTwoWeightedGraph starTwoGroup 1) (quotMk starTwoWeightedGraph starTwoGroup 0) = 2 ∧
      weightedDeg (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup)
        (quotMk starTwoWeightedGraph starTwoGroup 1) ≠ weightedDeg starTwoWeightedGraph 1 ∧
      (∃ f : QuotientVertex starTwoWeightedGraph starTwoGroup → ℂ, ∃ x : Fin 3,
        laplacian (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) f
          (quotMk starTwoWeightedGraph starTwoGroup x) ≠ laplacian starTwoWeightedGraph
          (fun z ↦ f (quotMk starTwoWeightedGraph starTwoGroup z)) x) ∧
      (∃ x y : Fin 3, ∃ n : ℕ, 0 < n ∧
        transitionProb (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) n
        (quotMk starTwoWeightedGraph starTwoGroup x) (quotMk starTwoWeightedGraph starTwoGroup y) ≠
          ∑' g : starTwoGroup, transitionProb starTwoWeightedGraph n x (g • y)) ∧
      (∃ x y : Fin 3, ∃ n : ℕ, 0 < n ∧
        heatKernel (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) n
        (quotMk starTwoWeightedGraph starTwoGroup x) (quotMk starTwoWeightedGraph starTwoGroup y) ≠
          ∑' g : starTwoGroup, heatKernel starTwoWeightedGraph n x (g • y)) :=
  ⟨starTwo_isNormalized, starTwo_no_within_orbit_adj, starTwo_quotient_weight_01,
    starTwo_quotient_weight_10, counterexample_prop22_part1_nonfree,
    counterexample_prop22_part2_nonfree, counterexample_prop22_part3_nonfree,
    counterexample_prop22_part4_nonfree⟩

/-- Concrete $n = 0$ counterexample illustrating Remark 2.1 on $(K_{1,2}, \Gamma)$: at the
fixed vertex $0$, $p_0^Q([0], [0]) = 1 \neq 2 = \sum_{g \in \Gamma} p_0^G(0, g \cdot 0)$. -/
theorem counterexample_remark21_zero_nonfree :
    transitionProb (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) 0
        (quotMk starTwoWeightedGraph starTwoGroup 0)
        (quotMk starTwoWeightedGraph starTwoGroup 0) ≠
      ∑' g : starTwoGroup, transitionProb starTwoWeightedGraph 0 0 (g • (0 : Fin 3)) := by
  have hQ : transitionProb (finiteQuotientWeightedGraph starTwoWeightedGraph starTwoGroup) 0
      (quotMk starTwoWeightedGraph starTwoGroup 0)
      (quotMk starTwoWeightedGraph starTwoGroup 0) = 1 :=
    transitionProb_zero_self _ _
  have hG : (∑' g : starTwoGroup, transitionProb starTwoWeightedGraph 0 0 (g • (0 : Fin 3))) =
      2 := by
    rw [tsum_starTwoGroup, one_smul, transitionProb_zero_self,
      show (⟨starTwoSwap, Or.inr rfl⟩ : starTwoGroup) • (0 : Fin 3) = 0 from rfl,
      transitionProb_zero_self]
    norm_num
  rw [hQ, hG]
  norm_num

end Counterexamples
end Papers.arxiv_2604_23302
end
