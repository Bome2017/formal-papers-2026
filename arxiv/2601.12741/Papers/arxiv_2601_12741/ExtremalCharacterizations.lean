module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2601_12741.ExtremalProblems
public import Papers.arxiv_2601_12741.LabelledVariant
public import Papers.arxiv_2601_12741.SyntaxSemantics

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Extremal Problem Equivalences, Turán's Theorem, and Labelled Quotient Algebras

This module establishes the exact equivalence between the finite-graph sequence and limiting-graph
formulations of asymptotic induced-subgraph Turán problems, characterizes the optimal constants in
the symbolic flag-algebra formulations of Turán and Ramsey multiplicity problems via `IsLeast` and
`IsGreatest`, proves Turán's theorem $T(K_2, \{K_{r+1}\}) = 1 - \frac{1}{r}$ in both formulations,
and constructs the semantic ordered commutative $\mathbb{R}$-algebra and Boolean algebra quotients
for the $\tau$-labelled variant of flag algebra under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_12741.exists_limitAvoidedBy_iff_forall_order`,
  `Papers.arxiv_2601_12741.exists_limitAvoidedBy_iff_eventually`,
  `Papers.arxiv_2601_12741.exists_limitAvoidedBy_iff_frequently`: equivalence between existence
  of an $\mathcal{F}$-free limiting graph and existence of $\mathcal{F}$-free finite graphs at all,
  eventually all, or infinitely many orders.
* `Papers.arxiv_2601_12741.turanLimit_le_sSup_turanOrderSet`,
  `Papers.arxiv_2601_12741.turanSeq_eq_turanLimit`,
  `Papers.arxiv_2601_12741.turanSeq_eq_turanLimit_of_limitAvoided`: monotonic finite-order upper
  bounds on `turanLimit` and exact equality `turanSeq H ℱ = turanLimit H ℱ`.
* `Papers.arxiv_2601_12741.isLeast_valid_turanAssertion`,
  `Papers.arxiv_2601_12741.isGreatest_valid_ramseyAssertion`: optimal-constant characterizations
  of `turanAssertion` and `ramseyAssertion`.
* `Papers.arxiv_2601_12741.natTuranGraph`,
  `Papers.arxiv_2601_12741.turanLimit_complete_two_clique`,
  `Papers.arxiv_2601_12741.turanSeq_complete_two_clique`: Turán graphs on $[n]$ and Turán's
  theorem $T(K_2, \{K_{r+1}\}) = 1 - \frac{1}{r}$.
* `Papers.arxiv_2601_12741.LabelledExprSemQuot`, `Papers.arxiv_2601_12741.LabelledAssnSemQuot`:
  semantic quotient carriers for $\mathsf{Expr}^\tau$ and $\mathsf{Assn}^\tau$ equipped with ordered
  commutative $\mathbb{R}$-algebra and Boolean algebra structures.

## Source correspondence

* `paper.tex`, lines 314–324 (,
  Turán-type problem and Turán's theorem), lines 370–374 and footnote 2
  (, limiting-graph restatement), lines 645–660
  ( and ), and line 801
  (, $\tau$-labelled algebraic and Boolean structures) in
  `arXiv:2601.12741v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter SimpleGraph Topology

/-! ### 1. Asymptotic admissibility equivalences and exact Turán limit equality -/

private lemma sum_limitingGraph_eq_one {V : Finset ℕ} {𝓗 : Finset NatGraph}
    (h𝓗 : IsCompleteGraphSet V 𝓗) (φ : LimitingGraph) :
    ∑ G' ∈ 𝓗, φ G' = 1 := by
  have hval := (valid_eq_iff _ _).mp (valid_sum_eq_one h𝓗) φ
  simpa only [Expr.eval_finsetSum, Expr.eval_graph, Expr.eval_one] using hval

private lemma limitingGraph_eq_sum_inducedDensity_mul {V : Finset ℕ} {𝓗 : Finset NatGraph}
    (h𝓗 : IsCompleteGraphSet V 𝓗) {H : NatGraph} (hH : H.order ≤ V.card) (φ : LimitingGraph) :
    φ H = ∑ G' ∈ 𝓗, inducedDensity H G' * φ G' := by
  have hval := (valid_eq_iff _ _).mp (valid_graph_decomposition h𝓗 hH) φ
  simpa only [Expr.eval_graph, Expr.eval_finsetSum, Expr.eval_smul] using hval

/-- In any complete set of graphs $\mathcal{H}$ on $[n]$, every graph $G' \in \mathcal{H}$ receiving
positive weight under an $\mathcal{F}$-avoiding limiting graph $\phi \in \Phi$ has order $n$ and
avoids $\mathcal{F}$. -/
theorem avoidedBy_of_mem_completeGraphSet_of_pos {ℱ : Finset NatGraph} {φ : LimitingGraph}
    (hφ : IsLimitAvoidedBy ℱ φ) {n : ℕ} {𝓗 : Finset NatGraph}
    (h𝓗 : IsCompleteGraphSet (natIcc n) 𝓗) {G' : NatGraph} (hG' : G' ∈ 𝓗) (hpos : 0 < φ G') :
    G'.order = n ∧ IsAvoidedBy ℱ G' := by
  have hverts : G'.verts = natIcc n := ((isCompleteGraphSet_def (natIcc n) 𝓗).mp h𝓗).1 G' hG'
  have hord : G'.order = n := by rw [NatGraph.order_def, hverts, card_natIcc]
  refine ⟨hord, (isAvoidedBy_iff ℱ G').mpr fun F hF ↦ ?_⟩
  by_cases hFn : F.order ≤ n
  · have hsum : φ F = ∑ G'' ∈ 𝓗, inducedDensity F G'' * φ G'' :=
      limitingGraph_eq_sum_inducedDensity_mul h𝓗 (by rwa [card_natIcc]) φ
    rw [(isLimitAvoidedBy_iff ℱ φ).mp hφ F hF] at hsum
    have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg fun G'' _ ↦
      mul_nonneg (inducedDensity_nonneg F G'') (φ.nonneg G'')).mp hsum.symm
    rcases mul_eq_zero.mp (hzero_all G' hG') with hd | hφG'
    · exact hd
    · exact absurd hφG' hpos.ne'
  · push Not at hFn
    exact inducedDensity_eq_zero_of_lt (hord.symm ▸ hFn)

/-- If an $\mathcal{F}$-avoiding limiting graph exists, then an $\mathcal{F}$-avoiding finite graph
exists at every vertex order $n \in \mathbb{N}$. -/
theorem exists_order_avoidedBy_of_limitAvoidedBy {ℱ : Finset NatGraph} {φ : LimitingGraph}
    (hφ : IsLimitAvoidedBy ℱ φ) (n : ℕ) :
    ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G := by
  obtain ⟨𝓗, h𝓗⟩ := exists_completeGraphSet (natIcc n)
  have hsum : ∑ G' ∈ 𝓗, φ G' = 1 := sum_limitingGraph_eq_one h𝓗 φ
  have hex_pos : ∃ G' ∈ 𝓗, 0 < φ G' := by
    by_contra hall
    push Not at hall
    have hzero : ∑ G' ∈ 𝓗, φ G' = 0 :=
      Finset.sum_eq_zero fun G' hG' ↦ le_antisymm (hall G' hG') (φ.nonneg G')
    linarith
  rcases hex_pos with ⟨G', hG', hpos⟩
  exact ⟨G', avoidedBy_of_mem_completeGraphSet_of_pos hφ h𝓗 hG' hpos⟩

private lemma exists_limitAvoidedBy_of_frequently {ℱ : Finset NatGraph}
    (hfreq : ∃ᶠ n in atTop, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G) :
    ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ := by
  obtain ⟨σ, hσ_mono, hσ⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose G hGord hGav using hσ
  have hGinc : IsIncreasingGraphSeq G := (isIncreasingGraphSeq_def G).mpr fun k ↦ by
    rw [hGord k, hGord (k + 1)]
    exact hσ_mono (Nat.lt_succ_self k)
  obtain ⟨ψ, -, hconv⟩ := exists_convergent_subseq_of_increasing hGinc
  obtain ⟨φ, hφ_lim, -⟩ := existsUnique_limitingGraph_of_convergent hconv
  refine ⟨φ, (isLimitAvoidedBy_iff ℱ φ).mpr fun F hF ↦ ?_⟩
  have hzero : (fun k : ℕ ↦ inducedDensity F ((G ∘ ψ) k)) = fun _ ↦ (0 : ℝ) :=
    funext fun k ↦ (isAvoidedBy_iff ℱ (G (ψ k))).mp (hGav (ψ k)) F hF
  exact tendsto_nhds_unique (hφ_lim F) (hzero ▸ tendsto_const_nhds)

/-- Existence of an $\mathcal{F}$-avoiding limiting graph is equivalent to existence of
$\mathcal{F}$-avoiding finite graphs of every order $n \in \mathbb{N}$. -/
theorem exists_limitAvoidedBy_iff_forall_order (ℱ : Finset NatGraph) :
    (∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) ↔
      ∀ n : ℕ, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G :=
  ⟨fun ⟨_, hφ⟩ n ↦ exists_order_avoidedBy_of_limitAvoidedBy hφ n,
    fun hall ↦ exists_limitAvoidedBy_of_frequently (Filter.Eventually.of_forall hall).frequently⟩

/-- Existence of an $\mathcal{F}$-avoiding limiting graph is equivalent to eventual existence of
$\mathcal{F}$-avoiding finite graphs for all sufficiently large orders. -/
theorem exists_limitAvoidedBy_iff_eventually (ℱ : Finset NatGraph) :
    (∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) ↔
      ∀ᶠ n in atTop, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G :=
  ⟨fun ⟨_, hφ⟩ ↦ Filter.Eventually.of_forall (exists_order_avoidedBy_of_limitAvoidedBy hφ),
    fun hev ↦ exists_limitAvoidedBy_of_frequently hev.frequently⟩

/-- Existence of an $\mathcal{F}$-avoiding limiting graph is equivalent to existence of
$\mathcal{F}$-avoiding finite graphs at infinitely many orders. -/
theorem exists_limitAvoidedBy_iff_frequently (ℱ : Finset NatGraph) :
    (∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) ↔
      ∃ᶠ n in atTop, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G :=
  ⟨fun ⟨_, hφ⟩ ↦ (Filter.Eventually.of_forall
      (exists_order_avoidedBy_of_limitAvoidedBy hφ)).frequently,
    exists_limitAvoidedBy_of_frequently⟩

private lemma bddAbove_turanOrderSet (H : NatGraph) (ℱ : Finset NatGraph) (n : ℕ) :
    BddAbove (turanOrderSet H ℱ n) :=
  ⟨1, fun _ hx ↦ by
    rcases mem_turanOrderSet.mp hx with ⟨G', -, -, rfl⟩
    exact inducedDensity_le_one H G'⟩

private lemma sSup_turanOrderSet_le_one (H : NatGraph) (ℱ : Finset NatGraph) (n : ℕ) :
    sSup (turanOrderSet H ℱ n) ≤ 1 := by
  rcases (turanOrderSet H ℱ n).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    norm_num
  · refine csSup_le hne fun x hx ↦ ?_
    rcases mem_turanOrderSet.mp hx with ⟨G', -, -, rfl⟩
    exact inducedDensity_le_one H G'

private lemma limitingGraph_le_sSup_turanOrderSet {H : NatGraph} {ℱ : Finset NatGraph}
    {φ : LimitingGraph} (hφ : IsLimitAvoidedBy ℱ φ) {n : ℕ} (hn : H.order ≤ n) :
    φ H ≤ sSup (turanOrderSet H ℱ n) := by
  obtain ⟨𝓗, h𝓗⟩ := exists_completeGraphSet (natIcc n)
  rw [limitingGraph_eq_sum_inducedDensity_mul h𝓗 (by rwa [card_natIcc]) φ]
  have hterm : ∀ G' ∈ 𝓗,
      inducedDensity H G' * φ G' ≤ sSup (turanOrderSet H ℱ n) * φ G' := fun G' hG' ↦ by
    rcases eq_or_lt_of_le (φ.nonneg G') with hzero | hpos
    · simp [← hzero]
    · obtain ⟨hord, hav⟩ := avoidedBy_of_mem_completeGraphSet_of_pos hφ h𝓗 hG' hpos
      have hle : inducedDensity H G' ≤ sSup (turanOrderSet H ℱ n) :=
        le_csSup (bddAbove_turanOrderSet H ℱ n) (mem_turanOrderSet.mpr ⟨G', hord, hav, rfl⟩)
      exact mul_le_mul_of_nonneg_right hle (φ.nonneg G')
  calc
    ∑ G' ∈ 𝓗, inducedDensity H G' * φ G'
      ≤ ∑ G' ∈ 𝓗, sSup (turanOrderSet H ℱ n) * φ G' := Finset.sum_le_sum hterm
    _ = sSup (turanOrderSet H ℱ n) * ∑ G' ∈ 𝓗, φ G' := (Finset.mul_sum _ _ _).symm
    _ = sSup (turanOrderSet H ℱ n) := by rw [sum_limitingGraph_eq_one h𝓗 φ, mul_one]

/-- For every order $n \geq v(H)$, the limiting Turán quantity `turanLimit H ℱ` is bounded above by
the finite-order maximum $\sup \{ p(H, G) : v(G) = n \text{ and } G \text{ avoids } \mathcal{F} \}$.
-/
theorem turanLimit_le_sSup_turanOrderSet {H : NatGraph} {ℱ : Finset NatGraph}
    (hAdm : ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) {n : ℕ} (hn : H.order ≤ n) :
    turanLimit H ℱ ≤ sSup (turanOrderSet H ℱ n) :=
  turanLimit_le_of_forall H hAdm fun _ hφ ↦ limitingGraph_le_sSup_turanOrderSet hφ hn

/-- Exact agreement between the finite-graph $\limsup$ formulation and the limiting-graph $\sup$
formulation of the asymptotic induced-subgraph Turán problem whenever $\mathcal{F}$-free graphs
exist for all sufficiently large orders. -/
theorem turanSeq_eq_turanLimit (H : NatGraph) {ℱ : Finset NatGraph}
    (hAdm : ∀ᶠ n in atTop, ∃ G : NatGraph, G.order = n ∧ IsAvoidedBy ℱ G) :
    turanSeq H ℱ = turanLimit H ℱ := by
  apply le_antisymm (turanSeq_le_turanLimit H ℱ hAdm)
  have hLimAdm : ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ :=
    (exists_limitAvoidedBy_iff_eventually ℱ).mpr hAdm
  rw [turanSeq_def]
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ sSup (turanOrderSet H ℱ n)) :=
    Filter.isBoundedUnder_of_eventually_le (a := 1)
      (Filter.Eventually.of_forall (sSup_turanOrderSet_le_one H ℱ))
  have hev : ∀ᶠ n in atTop, turanLimit H ℱ ≤ sSup (turanOrderSet H ℱ n) :=
    (Filter.eventually_ge_atTop H.order).mono fun _ hn ↦
      turanLimit_le_sSup_turanOrderSet hLimAdm hn
  exact Filter.le_limsup_of_frequently_le hev.frequently hbdd

/-- Exact agreement `turanSeq H ℱ = turanLimit H ℱ` assuming existence of an $\mathcal{F}$-avoiding
limiting graph. -/
theorem turanSeq_eq_turanLimit_of_limitAvoided (H : NatGraph) {ℱ : Finset NatGraph}
    (hAdm : ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) :
    turanSeq H ℱ = turanLimit H ℱ :=
  turanSeq_eq_turanLimit H ((exists_limitAvoidedBy_iff_eventually ℱ).mp hAdm)

/-! ### 2. Symbolic optimal-constant characterizations -/

/-- The limiting Turán density `turanLimit H ℱ` is the least real constant $c$ for which the
symbolic implication $(\bigwedge_{F \in \mathcal{F}} F = 0) \implies H \leq c$ is valid in flag
algebra. -/
theorem isLeast_valid_turanAssertion (H : NatGraph) {ℱ : Finset NatGraph}
    (hAdm : ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) :
    IsLeast { c : ℝ | (turanAssertion H ℱ c).Valid } (turanLimit H ℱ) := by
  refine ⟨(valid_turanAssertion_iff H ℱ _).mpr fun φ hφ ↦
      le_turanLimit_of_avoided H ((isLimitAvoidedBy_iff ℱ φ).mpr hφ),
    fun c hc ↦ turanLimit_le_of_forall H hAdm fun φ hφ ↦
      (valid_turanAssertion_iff H ℱ c).mp hc φ ((isLimitAvoidedBy_iff ℱ φ).mp hφ)⟩

/-- The finite-graph sequence Turán quantity `turanSeq H ℱ` is the least real constant $c$ for which
`turanAssertion H ℱ c` is valid in flag algebra. -/
theorem isLeast_valid_turanAssertion_turanSeq (H : NatGraph) {ℱ : Finset NatGraph}
    (hAdm : ∃ φ : LimitingGraph, IsLimitAvoidedBy ℱ φ) :
    IsLeast { c : ℝ | (turanAssertion H ℱ c).Valid } (turanSeq H ℱ) := by
  rw [turanSeq_eq_turanLimit_of_limitAvoided H hAdm]
  exact isLeast_valid_turanAssertion H hAdm

/-- The limiting Ramsey multiplicity `ramseyMultiplicityLimit s t` is the greatest real constant
$c'$ for which the symbolic inequality $K_s + I_t \geq c'$ is valid in flag algebra. -/
theorem isGreatest_valid_ramseyAssertion (s t : ℕ) :
    IsGreatest { c' : ℝ | (ramseyAssertion s t c').Valid } (ramseyMultiplicityLimit s t) :=
  ⟨(valid_ramseyAssertion_iff s t _).mpr (ramseyMultiplicityLimit_le s t),
    fun _ hc' ↦ le_ramseyMultiplicityLimit_of_forall ((valid_ramseyAssertion_iff s t _).mp hc')⟩

/-- The finite-graph sequence Ramsey multiplicity `ramseyMultiplicitySeq s t` is the greatest real
constant $c'$ for which `ramseyAssertion s t c'` is valid in flag algebra. -/
theorem isGreatest_valid_ramseyAssertion_seq (s t : ℕ) :
    IsGreatest { c' : ℝ | (ramseyAssertion s t c').Valid } (ramseyMultiplicitySeq s t) := by
  rw [ramseyMultiplicitySeq_eq_ramseyMultiplicityLimit s t]
  exact isGreatest_valid_ramseyAssertion s t

/-! ### 3. Turán's theorem $T(K_2, \{K_{r+1}\}) = 1 - \frac{1}{r}$ -/

private lemma mul_two_choose_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  simpa [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1

private lemma inducedSubgraphCount_top_two_eq_card_edgeFinset {V : Type*} [Fintype V]
    (g : SimpleGraph V) [DecidableRel g.Adj] :
    SimpleGraph.inducedSubgraphCount (⊤ : SimpleGraph (Fin 2)) g = g.edgeFinset.card := by
  classical
  rw [SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  symm
  refine Finset.card_bij (fun (e : Sym2 V) _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hadj : g.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
    have hne : u ≠ v := g.ne_of_adj hadj
    have hto : (s(u, v) : Sym2 V).toFinset = {u, v} := Sym2.toFinset_mk_eq
    rw [hto]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩, ?_⟩
    refine ⟨{
      toFun := fun i ↦ if i = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩
      invFun := fun x ↦ if x.1 = u then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := by
        rintro ⟨x, hx⟩
        rcases Finset.mem_insert.mp hx with hxu | hxv
        · subst hxu; simp
        · have hxveq : x = v := Finset.mem_singleton.mp hxv
          subst hxveq; simp [hne.symm]
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [hadj, hadj.symm] }⟩
  · intro e₁ _ e₂ _ hEq
    exact Sym2.ext fun z ↦ by simpa only [Sym2.mem_toFinset] using Finset.ext_iff.mp hEq z
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, ⟨φ⟩⟩
    have hadj : g.Adj (φ 0).1 (φ 1).1 := φ.map_rel_iff.mpr (by decide)
    have hne : (φ 0).1 ≠ (φ 1).1 := g.ne_of_adj hadj
    have hsub : ({(φ 0).1, (φ 1).1} : Finset V) ⊆ S := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (φ 0).2
      · exact Finset.mem_singleton.mp hx' ▸ (φ 1).2
    have hS_eq : ({(φ 0).1, (φ 1).1} : Finset V) = S :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hne, (Finset.mem_powersetCard.mp hSp).2])
    exact ⟨s((φ 0).1, (φ 1).1), SimpleGraph.mem_edgeFinset.mpr hadj,
      Sym2.toFinset_mk_eq.trans hS_eq⟩

/-- Edge density $p(K_2, G)$ of a finite graph $G \in \mathcal{G}$ in terms of its edge count
$|E(G)|$ and vertex order $\binom{v(G)}{2}$. -/
theorem inducedDensity_completeNatGraph_two (G : NatGraph) [DecidableRel G.graph.Adj] :
    inducedDensity (completeNatGraph 2) G =
      (G.graph.edgeFinset.card : ℝ) / (G.order.choose 2 : ℝ) := by
  have eH : (completeNatGraph 2).graph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨(finEquivNatIcc 2).symm, fun {_ _} ↦ (finEquivNatIcc 2).symm.injective.ne_iff⟩
  classical
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH SimpleGraph.Iso.refl,
    SimpleGraph.inducedSubgraphDensity_def, inducedSubgraphCount_top_two_eq_card_edgeFinset,
    Fintype.card_fin, Fintype.card_coe, ← NatGraph.order_def]

/-- A finite graph $G \in \mathcal{G}$ has zero $K_k$-density if and only if $G$ is
$k$-clique-free. -/
theorem inducedDensity_completeNatGraph_eq_zero_iff (k : ℕ) (G : NatGraph) :
    inducedDensity (completeNatGraph k) G = 0 ↔ G.graph.CliqueFree k := by
  classical
  have eH : (completeNatGraph k).graph ≃g (⊤ : SimpleGraph (Fin k)) :=
    ⟨(finEquivNatIcc k).symm, fun {_ _} ↦ (finEquivNatIcc k).symm.injective.ne_iff⟩
  by_cases hlt : G.order < k
  · refine ⟨fun _ S hS ↦ ?_, fun _ ↦ inducedDensity_eq_zero_of_lt (by simpa using hlt)⟩
    have hle : S.card ≤ G.order := by
      rw [NatGraph.order_def, ← Fintype.card_coe G.verts]
      exact S.card_le_univ
    have hc := hS.card_eq
    omega
  · push Not at hlt
    have hcardG : Fintype.card ↥G.verts = G.order := by rw [Fintype.card_coe, NatGraph.order_def]
    have hch_ne : ((G.order.choose k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hlt).ne'
    rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH SimpleGraph.Iso.refl,
      SimpleGraph.inducedSubgraphDensity_def, Fintype.card_fin, hcardG, div_eq_zero_iff]
    simp only [hch_ne, or_false, Nat.cast_eq_zero, SimpleGraph.inducedSubgraphCount_def,
      Fintype.card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · intro hnone S hS
      have hcardS : Fintype.card ↥S = k := by rw [Fintype.card_coe, hS.card_eq]
      let eqv : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq hcardS).symm
      exact hnone hS.card_eq ⟨⟨eqv, fun {i j} ↦ by
        change G.graph.Adj (eqv i).1 (eqv j).1 ↔ i ≠ j
        refine ⟨fun hadj hij ↦ G.graph.ne_of_adj hadj (congrArg (fun x ↦ (eqv x).1) hij),
          fun hij ↦ ?_⟩
        exact hS.isClique (eqv i).2 (eqv j).2 (Subtype.coe_ne_coe.mpr (eqv.injective.ne hij))⟩⟩
    · rintro hcf S - ⟨φ⟩
      refine hcf S ⟨fun u hu v hv huv ↦ ?_, ?_⟩
      · have hne_idx : φ.symm ⟨u, hu⟩ ≠ φ.symm ⟨v, hv⟩ :=
          fun hEq ↦ huv (congrArg Subtype.val (φ.symm.injective hEq))
        have hadj : (G.graph.induce (S : Set ↥G.verts)).Adj
            (φ (φ.symm ⟨u, hu⟩)) (φ (φ.symm ⟨v, hv⟩)) := φ.map_rel_iff.mpr hne_idx
        rw [φ.apply_symm_apply, φ.apply_symm_apply] at hadj
        exact hadj
      · have hc := Fintype.card_congr φ.toEquiv
        rw [Fintype.card_fin] at hc
        simpa using hc.symm

/-- Avoiding $\{K_k\}$ is equivalent to `G.graph.CliqueFree k`. -/
theorem isAvoidedBy_singleton_completeNatGraph_iff (k : ℕ) (G : NatGraph) :
    IsAvoidedBy {completeNatGraph k} G ↔ G.graph.CliqueFree k := by
  simp only [isAvoidedBy_iff, Finset.mem_singleton, forall_eq,
    inducedDensity_completeNatGraph_eq_zero_iff]

/-- The Turán graph $T(n, r)$ on standard vertex set $[n]$, transported from canonical
`SimpleGraph.turanGraph n r` along `finEquivNatIcc n`. -/
@[expose]
def natTuranGraph (n r : ℕ) : NatGraph where
  verts := natIcc n
  graph := (SimpleGraph.turanGraph n r).comap (finEquivNatIcc n).symm

@[simp]
lemma natTuranGraph_verts (n r : ℕ) : (natTuranGraph n r).verts = natIcc n := by rfl

@[simp]
lemma natTuranGraph_order (n r : ℕ) : (natTuranGraph n r).order = n := by
  simp [NatGraph.order_def]

/-- Canonical graph isomorphism between `SimpleGraph.turanGraph n r` and
`(natTuranGraph n r).graph`. -/
def turanGraphIsoNatTuranGraph (n r : ℕ) :
    SimpleGraph.turanGraph n r ≃g (natTuranGraph n r).graph where
  toEquiv := finEquivNatIcc n
  map_rel_iff' := by
    intro a b
    change (SimpleGraph.turanGraph n r).Adj
      ((finEquivNatIcc n).symm (finEquivNatIcc n a))
      ((finEquivNatIcc n).symm (finEquivNatIcc n b)) ↔ _
    simp

/-- For $r \geq 1$, the Turán graph $T(n, r)$ on $[n]$ avoids $K_{r+1}$. -/
theorem isAvoidedBy_natTuranGraph (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    IsAvoidedBy {completeNatGraph (r + 1)} (natTuranGraph n r) := by
  rw [isAvoidedBy_singleton_completeNatGraph_iff]
  intro S hS
  let e := (turanGraphIsoNatTuranGraph n r).symm
  refine SimpleGraph.turanGraph_cliqueFree (n := n) (by omega : 0 < r)
    (S.map e.toEquiv.toEmbedding) ?_
  refine ⟨fun u hu v hv huv ↦ ?_, by simp [hS.card_eq]⟩
  rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
  rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
  exact e.map_rel_iff.mpr (hS.isClique hu' hv' fun hEq ↦ huv (congrArg e hEq))

/-- Edge density of `natTuranGraph n r` expressed via `SimpleGraph.turanNumber n r`. -/
theorem inducedDensity_complete_two_natTuranGraph (n r : ℕ) :
    inducedDensity (completeNatGraph 2) (natTuranGraph n r) =
      (SimpleGraph.turanNumber n r : ℝ) / (n.choose 2 : ℝ) := by
  have eH : (completeNatGraph 2).graph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨(finEquivNatIcc 2).symm, fun {_ _} ↦ (finEquivNatIcc 2).symm.injective.ne_iff⟩
  rw [inducedDensity_def,
    SimpleGraph.inducedSubgraphDensity_congr eH (turanGraphIsoNatTuranGraph n r).symm,
    SimpleGraph.inducedSubgraphDensity_def, inducedSubgraphCount_top_two_eq_card_edgeFinset,
    Fintype.card_fin, Fintype.card_fin]

private lemma turanNumber_mul_eq {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    SimpleGraph.turanNumber (r * (m + 1)) r = (m + 1) ^ 2 * r.choose 2 := by
  rw [SimpleGraph.turanNumber_eq, Nat.mul_mod_right]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsub_zero,
    Nat.choose_zero_succ, add_zero]
  have hmul : (r * (m + 1)) ^ 2 * (r - 1) = 2 * r * ((m + 1) ^ 2 * r.choose 2) := by
    have hc := mul_two_choose_two r
    calc
      (r * (m + 1)) ^ 2 * (r - 1) = r * (m + 1) ^ 2 * (r * (r - 1)) := by ring
      _ = r * (m + 1) ^ 2 * (r.choose 2 * 2) := by rw [← hc]
      _ = 2 * r * ((m + 1) ^ 2 * r.choose 2) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega : 0 < 2 * r)]

private lemma tendsto_natCast_div_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hne]
  ring

private lemma exists_limitingGraph_turan_lower {r : ℕ} (hr : 1 ≤ r) :
    ∃ φ : LimitingGraph, IsLimitAvoidedBy {completeNatGraph (r + 1)} φ ∧
      φ (completeNatGraph 2) = 1 - 1 / (r : ℝ) := by
  let seq : ℕ → NatGraph := fun m ↦ natTuranGraph (r * (m + 1)) r
  have hinc : IsIncreasingGraphSeq seq := (isIncreasingGraphSeq_def seq).mpr fun m ↦ by
    simp only [seq, natTuranGraph_order]
    nlinarith
  obtain ⟨φ, hφ_spec⟩ := exists_limitingGraph_extending_increasing hinc
  have hav : IsLimitAvoidedBy {completeNatGraph (r + 1)} φ := by
    rw [isLimitAvoidedBy_iff]
    intro F hF
    rw [Finset.mem_singleton.mp hF]
    apply hφ_spec (completeNatGraph (r + 1)) 0
    have hzero : (fun m ↦ inducedDensity (completeNatGraph (r + 1)) (seq m)) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦ (isAvoidedBy_iff _ _).mp (isAvoidedBy_natTuranGraph _ hr) _
        (Finset.mem_singleton_self _)
    exact hzero ▸ tendsto_const_nhds
  refine ⟨φ, hav, hφ_spec (completeNatGraph 2) (1 - 1 / (r : ℝ)) ?_⟩
  have hsub : StrictMono (fun m : ℕ ↦ r * (m + 1)) := fun a b hab ↦ by nlinarith
  have hlim_ratio :
      Tendsto (fun m : ℕ ↦ ((r * (m + 1) : ℕ) : ℝ) / (((r * (m + 1) : ℕ) : ℝ) - 1))
        atTop (𝓝 1) :=
    tendsto_natCast_div_sub_one.comp hsub.tendsto_atTop
  have hlim_prod :
      Tendsto (fun m : ℕ ↦ (1 - 1 / (r : ℝ)) *
          (((r * (m + 1) : ℕ) : ℝ) / (((r * (m + 1) : ℕ) : ℝ) - 1)))
        atTop (𝓝 (1 - 1 / (r : ℝ))) := by
    simpa using hlim_ratio.const_mul (1 - 1 / (r : ℝ))
  refine hlim_prod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  dsimp only [seq]
  rw [inducedDensity_complete_two_natTuranGraph, turanNumber_mul_eq hr m]
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hn_ge : 2 ≤ r * (m + 1) := by nlinarith
  have hn_real : (2 : ℝ) ≤ ((r * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hn_ge
  have hn_sub_ne : ((r * (m + 1) : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hch_ne : (((r * (m + 1)).choose 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn_ge).ne'
  have hcr : ((r.choose 2 : ℕ) : ℝ) * 2 = (r : ℝ) * ((r : ℝ) - 1) := by
    have hc : ((r.choose 2 : ℕ) : ℝ) * 2 = (r : ℝ) * (((r - 1 : ℕ) : ℝ)) := by
      exact_mod_cast mul_two_choose_two r
    rwa [Nat.cast_sub hr, Nat.cast_one] at hc
  have hcn : (((r * (m + 1)).choose 2 : ℕ) : ℝ) * 2 =
      ((r * (m + 1) : ℕ) : ℝ) * (((r * (m + 1) : ℕ) : ℝ) - 1) := by
    have hc : (((r * (m + 1)).choose 2 : ℕ) : ℝ) * 2 =
        ((r * (m + 1) : ℕ) : ℝ) * (((r * (m + 1) - 1 : ℕ) : ℝ)) := by
      exact_mod_cast mul_two_choose_two (r * (m + 1))
    rwa [Nat.cast_sub (by omega : 1 ≤ r * (m + 1)), Nat.cast_one] at hc
  have hr_id : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by field_simp [hr_ne]
  rw [hr_id]
  have hden_ne : (r : ℝ) * (((r * (m + 1) : ℕ) : ℝ) - 1) ≠ 0 := mul_ne_zero hr_ne hn_sub_ne
  rw [show (((r : ℝ) - 1) / (r : ℝ)) *
        (((r * (m + 1) : ℕ) : ℝ) / (((r * (m + 1) : ℕ) : ℝ) - 1)) =
      (((r : ℝ) - 1) * ((r * (m + 1) : ℕ) : ℝ)) /
        ((r : ℝ) * (((r * (m + 1) : ℕ) : ℝ) - 1)) from div_mul_div_comm _ _ _ _]
  rw [div_eq_div_iff hden_ne hch_ne]
  have hpush : ((r * (m + 1) : ℕ) : ℝ) = (r : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
  have hnum : (((m + 1) ^ 2 * r.choose 2 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 * (r.choose 2 : ℝ) := by
    push_cast; ring
  rw [hnum]
  apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  calc
    (((r : ℝ) - 1) * ((r * (m + 1) : ℕ) : ℝ) * (((r * (m + 1)).choose 2 : ℕ) : ℝ)) * 2
      = ((r : ℝ) - 1) * ((r * (m + 1) : ℕ) : ℝ) *
          ((((r * (m + 1)).choose 2 : ℕ) : ℝ) * 2) := by ring
    _ = ((r : ℝ) - 1) * ((r : ℝ) * ((m : ℝ) + 1)) *
          (((r : ℝ) * ((m : ℝ) + 1)) * (((r * (m + 1) : ℕ) : ℝ) - 1)) := by rw [hcn, hpush]
    _ = ((m : ℝ) + 1) ^ 2 * ((r : ℝ) * ((r : ℝ) - 1)) *
          ((r : ℝ) * (((r * (m + 1) : ℕ) : ℝ) - 1)) := by ring
    _ = ((m : ℝ) + 1) ^ 2 * ((r.choose 2 : ℝ) * 2) *
          ((r : ℝ) * (((r * (m + 1) : ℕ) : ℝ) - 1)) := by rw [hcr]
    _ = (((m : ℝ) + 1) ^ 2 * (r.choose 2 : ℝ) *
          ((r : ℝ) * (((r * (m + 1) : ℕ) : ℝ) - 1))) * 2 := by ring

private lemma inducedDensity_complete_two_le_of_cliqueFree {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {G : NatGraph} (hord : G.order = n) (hcf : G.graph.CliqueFree (r + 1)) :
    inducedDensity (completeNatGraph 2) G ≤ (1 - 1 / (r : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
  classical
  rw [inducedDensity_completeNatGraph_two G, hord]
  have hcardG : Fintype.card ↥G.verts = n := by rw [Fintype.card_coe, ← NatGraph.order_def, hord]
  have hedge_le : G.graph.edgeFinset.card ≤ SimpleGraph.turanNumber n r := by
    simpa only [hcardG] using hcf.card_edgeFinset_le
  have hmul_nat : 2 * r * G.graph.edgeFinset.card ≤ (r - 1) * n ^ 2 :=
    (Nat.mul_le_mul_left (2 * r) hedge_le).trans SimpleGraph.mul_turanNumber_le
  have hmul_real : 2 * (r : ℝ) * (G.graph.edgeFinset.card : ℝ) ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
    have hcast : (2 : ℝ) * (r : ℝ) * (G.graph.edgeFinset.card : ℝ) ≤
        ((r - 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hmul_nat
    rwa [Nat.cast_sub hr, Nat.cast_one] at hcast
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hcn : ((n.choose 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc : ((n.choose 2 : ℕ) : ℝ) * 2 = (n : ℝ) * (((n - 1 : ℕ) : ℝ)) := by
      exact_mod_cast mul_two_choose_two n
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc
  have hr_id : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by field_simp [hr_pos.ne']
  rw [hr_id, div_mul_div_comm, div_le_div_iff₀ hch_pos (mul_pos hr_pos hn_sub_pos)]
  have hkey : (G.graph.edgeFinset.card : ℝ) * ((r : ℝ) * ((n : ℝ) - 1)) * 2 ≤
      (((r : ℝ) - 1) * (n : ℝ) * (n.choose 2 : ℝ)) * 2 := by
    calc
      (G.graph.edgeFinset.card : ℝ) * ((r : ℝ) * ((n : ℝ) - 1)) * 2
        = (2 * (r : ℝ) * (G.graph.edgeFinset.card : ℝ)) * ((n : ℝ) - 1) := by ring
      _ ≤ (((r : ℝ) - 1) * (n : ℝ) ^ 2) * ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hmul_real hn_sub_pos.le
      _ = ((r : ℝ) - 1) * (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by ring
      _ = ((r : ℝ) - 1) * (n : ℝ) * ((n.choose 2 : ℝ) * 2) := by rw [← hcn]
      _ = (((r : ℝ) - 1) * (n : ℝ) * (n.choose 2 : ℝ)) * 2 := by ring
  linarith

/-- **Turán's theorem (limiting-graph formulation)**: for every integer $r \geq 1$,
$T(K_2, \{K_{r+1}\}) = 1 - \frac{1}{r}$. -/
theorem turanLimit_complete_two_clique {r : ℕ} (hr : 1 ≤ r) :
    turanLimit (completeNatGraph 2) {completeNatGraph (r + 1)} = 1 - 1 / (r : ℝ) := by
  obtain ⟨φ₀, hφ₀_av, hφ₀_val⟩ := exists_limitingGraph_turan_lower hr
  have hAdm : ∃ φ : LimitingGraph, IsLimitAvoidedBy {completeNatGraph (r + 1)} φ := ⟨φ₀, hφ₀_av⟩
  apply le_antisymm
  · have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (r : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)))
        atTop (𝓝 (1 - 1 / (r : ℝ))) := by
      simpa using tendsto_natCast_div_sub_one.const_mul (1 - 1 / (r : ℝ))
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hle1 : turanLimit (completeNatGraph 2) {completeNatGraph (r + 1)} ≤
        sSup (turanOrderSet (completeNatGraph 2) {completeNatGraph (r + 1)} n) :=
      turanLimit_le_sSup_turanOrderSet hAdm (by simpa using hn)
    have hne : (turanOrderSet (completeNatGraph 2) {completeNatGraph (r + 1)} n).Nonempty :=
      ⟨_, mem_turanOrderSet.mpr
        ⟨natTuranGraph n r, natTuranGraph_order n r, isAvoidedBy_natTuranGraph n hr, rfl⟩⟩
    refine hle1.trans (csSup_le hne fun x hx ↦ ?_)
    rcases mem_turanOrderSet.mp hx with ⟨G, hord, hav, rfl⟩
    exact inducedDensity_complete_two_le_of_cliqueFree hr hn hord
      ((isAvoidedBy_singleton_completeNatGraph_iff (r + 1) G).mp hav)
  · rw [← hφ₀_val]
    exact le_turanLimit_of_avoided (completeNatGraph 2) hφ₀_av

/-- **Turán's theorem (finite-graph sequence formulation)**: for every integer $r \geq 1$,
$\limsup_{n \to \infty} \max \{ p(K_2, G) : v(G) = n \text{ and } p(K_{r+1}, G) = 0 \}
= 1 - \frac{1}{r}$. -/
theorem turanSeq_complete_two_clique {r : ℕ} (hr : 1 ≤ r) :
    turanSeq (completeNatGraph 2) {completeNatGraph (r + 1)} = 1 - 1 / (r : ℝ) := by
  obtain ⟨φ₀, hφ₀_av, -⟩ := exists_limitingGraph_turan_lower hr
  rw [turanSeq_eq_turanLimit_of_limitAvoided (completeNatGraph 2) ⟨φ₀, hφ₀_av⟩,
    turanLimit_complete_two_clique hr]

/-! ### 4. Labelled semantic quotient algebras -/

/-- Semantic equivalence setoid on $\tau$-labelled density expressions modulo pointwise equality on
$\Phi^\tau$. -/
@[expose]
def LabelledExpr.semSetoid (τ : GraphType) : Setoid (LabelledExpr τ) where
  r E₁ E₂ := ∀ φ : LabelledLimitingGraph τ, E₁.eval φ = E₂.eval φ
  iseqv := ⟨fun _ _ ↦ rfl, fun h φ ↦ (h φ).symm, fun h₁ h₂ φ ↦ (h₁ φ).trans (h₂ φ)⟩

/-- Semantic quotient algebra of $\tau$-labelled density expressions modulo pointwise equality on
$\Phi^\tau$. -/
@[expose]
def LabelledExprSemQuot (τ : GraphType) : Type := Quotient (LabelledExpr.semSetoid τ)

/-- Quotient projection from `LabelledExpr τ` to `LabelledExprSemQuot τ`. -/
@[expose]
def LabelledExprSemQuot.mk {τ : GraphType} (E : LabelledExpr τ) : LabelledExprSemQuot τ :=
  Quotient.mk (LabelledExpr.semSetoid τ) E

/-- Evaluation map embedding `LabelledExprSemQuot τ` into $\Phi^\tau \to \mathbb{R}$. -/
@[expose]
def LabelledExprSemQuot.eval {τ : GraphType} (x : LabelledExprSemQuot τ) :
    LabelledLimitingGraph τ → ℝ :=
  Quotient.liftOn x LabelledExpr.eval fun _ _ h ↦ funext h

lemma LabelledExprSemQuot.eval_injective (τ : GraphType) :
    Function.Injective (LabelledExprSemQuot.eval (τ := τ)) := fun x y h ↦
  Quotient.inductionOn₂ x y (fun _ _ hEq ↦ Quotient.sound fun φ ↦ congrFun hEq φ) h

/-- Additive zero element on `LabelledExprSemQuot τ`. -/
instance instZeroLabelledExprSemQuot (τ : GraphType) : Zero (LabelledExprSemQuot τ) :=
  ⟨LabelledExprSemQuot.mk LabelledExpr.zero⟩

/-- Multiplicative unit element on `LabelledExprSemQuot τ`. -/
instance instOneLabelledExprSemQuot (τ : GraphType) : One (LabelledExprSemQuot τ) :=
  ⟨LabelledExprSemQuot.mk LabelledExpr.one⟩

/-- Addition on `LabelledExprSemQuot τ`. -/
instance instAddLabelledExprSemQuot (τ : GraphType) : Add (LabelledExprSemQuot τ) where
  add x y := Quotient.liftOn₂ x y (fun E₁ E₂ : LabelledExpr τ ↦ LabelledExprSemQuot.mk (E₁.add E₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]

/-- Negation on `LabelledExprSemQuot τ`. -/
instance instNegLabelledExprSemQuot (τ : GraphType) : Neg (LabelledExprSemQuot τ) where
  neg x := Quotient.liftOn x (fun E : LabelledExpr τ ↦ LabelledExprSemQuot.mk E.neg)
    fun _ _ h ↦ Quotient.sound fun φ ↦ by simp [h φ]

/-- Subtraction on `LabelledExprSemQuot τ`. -/
instance instSubLabelledExprSemQuot (τ : GraphType) : Sub (LabelledExprSemQuot τ) where
  sub x y := Quotient.liftOn₂ x y (fun E₁ E₂ : LabelledExpr τ ↦ LabelledExprSemQuot.mk (E₁.sub E₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]

/-- Multiplication on `LabelledExprSemQuot τ`. -/
instance instMulLabelledExprSemQuot (τ : GraphType) : Mul (LabelledExprSemQuot τ) where
  mul x y := Quotient.liftOn₂ x y (fun E₁ E₂ : LabelledExpr τ ↦ LabelledExprSemQuot.mk (E₁.mul E₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]

/-- Real scalar multiplication on `LabelledExprSemQuot τ`. -/
instance instSMulRealLabelledExprSemQuot (τ : GraphType) : SMul ℝ (LabelledExprSemQuot τ) where
  smul r x := Quotient.liftOn x (fun E : LabelledExpr τ ↦ LabelledExprSemQuot.mk (.smul r E))
    fun _ _ h ↦ Quotient.sound fun φ ↦ by simp [h φ]

@[simp] private lemma labelledExprSemQuot_eval_zero {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (0 : LabelledExprSemQuot τ) φ = 0 :=
  LabelledExpr.eval_zero φ

@[simp] private lemma labelledExprSemQuot_eval_one {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (1 : LabelledExprSemQuot τ) φ = 1 :=
  LabelledExpr.eval_one φ

@[simp] private lemma labelledExprSemQuot_eval_add {τ : GraphType} (x y : LabelledExprSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (x + y) φ =
      LabelledExprSemQuot.eval x φ + LabelledExprSemQuot.eval y φ :=
  Quotient.inductionOn₂ x y fun E₁ E₂ ↦ LabelledExpr.eval_add E₁ E₂ φ

@[simp] private lemma labelledExprSemQuot_eval_neg {τ : GraphType} (x : LabelledExprSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (-x) φ = -LabelledExprSemQuot.eval x φ :=
  Quotient.inductionOn x fun E ↦ LabelledExpr.eval_neg E φ

@[simp] private lemma labelledExprSemQuot_eval_sub {τ : GraphType} (x y : LabelledExprSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (x - y) φ =
      LabelledExprSemQuot.eval x φ - LabelledExprSemQuot.eval y φ :=
  Quotient.inductionOn₂ x y fun E₁ E₂ ↦ LabelledExpr.eval_sub E₁ E₂ φ

@[simp] private lemma labelledExprSemQuot_eval_mul {τ : GraphType} (x y : LabelledExprSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (x * y) φ =
      LabelledExprSemQuot.eval x φ * LabelledExprSemQuot.eval y φ :=
  Quotient.inductionOn₂ x y fun E₁ E₂ ↦ LabelledExpr.eval_mul E₁ E₂ φ

@[simp] private lemma labelledExprSemQuot_eval_smul {τ : GraphType} (r : ℝ)
    (x : LabelledExprSemQuot τ) (φ : LabelledLimitingGraph τ) :
    LabelledExprSemQuot.eval (r • x) φ = r * LabelledExprSemQuot.eval x φ :=
  Quotient.inductionOn x fun E ↦ LabelledExpr.eval_smul r E φ

/-- Commutative ring structure on semantic equivalence classes of $\tau$-labelled density
expressions. -/
instance instCommRingLabelledExprSemQuot (τ : GraphType) : CommRing (LabelledExprSemQuot τ) where
  add_assoc _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [add_assoc]
  zero_add _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  add_zero _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  add_comm _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [add_comm]
  neg_add_cancel _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  sub_eq_add_neg _ _ :=
    LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [sub_eq_add_neg]
  mul_assoc _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_assoc]
  one_mul _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  mul_one _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  mul_comm _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_comm]
  left_distrib _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_add]
  right_distrib _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [add_mul]
  zero_mul _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  mul_zero _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- $\mathbb{R}$-module structure on `LabelledExprSemQuot τ`. -/
instance instModuleRealLabelledExprSemQuot (τ : GraphType) :
    Module ℝ (LabelledExprSemQuot τ) where
  one_smul _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  mul_smul _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp
  smul_add _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [add_mul]
  zero_smul _ := LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp

/-- Commutative $\mathbb{R}$-algebra structure on `LabelledExprSemQuot τ`. -/
instance instAlgebraRealLabelledExprSemQuot (τ : GraphType) :
    Algebra ℝ (LabelledExprSemQuot τ) :=
  Algebra.ofModule
    (fun _ _ _ ↦ LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ LabelledExprSemQuot.eval_injective τ <| funext fun _ ↦ by simp [mul_left_comm])

/-- Pointwise partial order on `LabelledExprSemQuot τ` induced by `LabelledAssn.ge`. -/
instance instPartialOrderLabelledExprSemQuot (τ : GraphType) :
    PartialOrder (LabelledExprSemQuot τ) where
  le x y := ∀ φ : LabelledLimitingGraph τ,
    LabelledExprSemQuot.eval x φ ≤ LabelledExprSemQuot.eval y φ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ φ := (h₁ φ).trans (h₂ φ)
  le_antisymm _ _ h₁ h₂ :=
    LabelledExprSemQuot.eval_injective τ <| funext fun φ ↦ le_antisymm (h₁ φ) (h₂ φ)

/-- Ordered additive commutative monoid structure on `LabelledExprSemQuot τ`. -/
instance instIsOrderedAddMonoidLabelledExprSemQuot (τ : GraphType) :
    IsOrderedAddMonoid (LabelledExprSemQuot τ) where
  add_le_add_left x y h z φ := by simp only [labelledExprSemQuot_eval_add]; linarith [h φ]

/-- Ordered commutative ring structure on `LabelledExprSemQuot τ`. -/
instance instIsOrderedRingLabelledExprSemQuot (τ : GraphType) :
    IsOrderedRing (LabelledExprSemQuot τ) :=
  have : ZeroLEOneClass (LabelledExprSemQuot τ) :=
    ⟨fun φ ↦ by
      simp only [labelledExprSemQuot_eval_zero, labelledExprSemQuot_eval_one]
      norm_num⟩
  IsOrderedRing.of_mul_nonneg fun x y hx hy φ ↦ by
    have hx' := hx φ
    have hy' := hy φ
    simp only [labelledExprSemQuot_eval_zero] at hx' hy' ⊢
    simp only [labelledExprSemQuot_eval_mul]
    exact mul_nonneg hx' hy'

/-- Ordered $\mathbb{R}$-module structure on `LabelledExprSemQuot τ`. -/
instance instIsOrderedModuleRealLabelledExprSemQuot (τ : GraphType) :
    IsOrderedModule ℝ (LabelledExprSemQuot τ) where
  smul_le_smul_of_nonneg_left r hr x y h φ := by
    simp only [labelledExprSemQuot_eval_smul]
    exact mul_le_mul_of_nonneg_left (h φ) hr
  smul_le_smul_of_nonneg_right x hx r₁ r₂ hr φ := by
    have hx' := hx φ
    simp only [labelledExprSemQuot_eval_zero] at hx'
    simp only [labelledExprSemQuot_eval_smul]
    exact mul_le_mul_of_nonneg_right hr hx'

/-- Semantic equivalence setoid on $\tau$-labelled assertions modulo pointwise equality on
$\Phi^\tau$. -/
@[expose]
noncomputable def LabelledAssn.semSetoid (τ : GraphType) : Setoid (LabelledAssn τ) where
  r A₁ A₂ := ∀ φ : LabelledLimitingGraph τ, A₁.eval φ = A₂.eval φ
  iseqv := ⟨fun _ _ ↦ rfl, fun h φ ↦ (h φ).symm, fun h₁ h₂ φ ↦ (h₁ φ).trans (h₂ φ)⟩

/-- Semantic Lindenbaum-Tarski quotient of $\tau$-labelled assertions modulo pointwise equivalence
on $\Phi^\tau$. -/
@[expose]
def LabelledAssnSemQuot (τ : GraphType) : Type := Quotient (LabelledAssn.semSetoid τ)

/-- Quotient projection from `LabelledAssn τ` to `LabelledAssnSemQuot τ`. -/
@[expose]
noncomputable def LabelledAssnSemQuot.mk {τ : GraphType} (A : LabelledAssn τ) :
    LabelledAssnSemQuot τ :=
  Quotient.mk (LabelledAssn.semSetoid τ) A

/-- Evaluation map embedding `LabelledAssnSemQuot τ` into $\Phi^\tau \to \mathbb{B}$. -/
@[expose]
noncomputable def LabelledAssnSemQuot.eval {τ : GraphType} (x : LabelledAssnSemQuot τ) :
    LabelledLimitingGraph τ → Bool :=
  Quotient.liftOn x LabelledAssn.eval fun _ _ h ↦ funext h

lemma LabelledAssnSemQuot.eval_injective (τ : GraphType) :
    Function.Injective (LabelledAssnSemQuot.eval (τ := τ)) := fun x y h ↦
  Quotient.inductionOn₂ x y (fun _ _ hEq ↦ Quotient.sound fun φ ↦ congrFun hEq φ) h

/-- Top element on `LabelledAssnSemQuot τ`. -/
noncomputable instance instTopLabelledAssnSemQuot (τ : GraphType) :
    Top (LabelledAssnSemQuot τ) :=
  ⟨LabelledAssnSemQuot.mk LabelledAssn.true⟩

/-- Bottom element on `LabelledAssnSemQuot τ`. -/
noncomputable instance instBotLabelledAssnSemQuot (τ : GraphType) :
    Bot (LabelledAssnSemQuot τ) :=
  ⟨LabelledAssnSemQuot.mk LabelledAssn.false⟩

/-- Supremum (disjunction) on `LabelledAssnSemQuot τ`. -/
noncomputable instance instSupLabelledAssnSemQuot (τ : GraphType) :
    Max (LabelledAssnSemQuot τ) where
  max x y := Quotient.liftOn₂ x y (fun A₁ A₂ : LabelledAssn τ ↦ LabelledAssnSemQuot.mk (A₁.or A₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]

/-- Infimum (conjunction) on `LabelledAssnSemQuot τ`. -/
noncomputable instance instInfLabelledAssnSemQuot (τ : GraphType) :
    Min (LabelledAssnSemQuot τ) where
  min x y := Quotient.liftOn₂ x y (fun A₁ A₂ : LabelledAssn τ ↦ LabelledAssnSemQuot.mk (A₁.and A₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound fun φ ↦ by simp [h₁ φ, h₂ φ]

/-- Complement (negation) on `LabelledAssnSemQuot τ`. -/
noncomputable instance instComplLabelledAssnSemQuot (τ : GraphType) :
    Compl (LabelledAssnSemQuot τ) where
  compl x := Quotient.liftOn x (fun A : LabelledAssn τ ↦ LabelledAssnSemQuot.mk A.not)
    fun _ _ h ↦ Quotient.sound fun φ ↦ by simp [h φ]

@[simp] private lemma labelledAssnSemQuot_eval_top {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    LabelledAssnSemQuot.eval (⊤ : LabelledAssnSemQuot τ) φ = Bool.true :=
  LabelledAssn.eval_true φ

@[simp] private lemma labelledAssnSemQuot_eval_bot {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    LabelledAssnSemQuot.eval (⊥ : LabelledAssnSemQuot τ) φ = Bool.false :=
  LabelledAssn.eval_false φ

@[simp] private lemma labelledAssnSemQuot_eval_sup {τ : GraphType} (x y : LabelledAssnSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledAssnSemQuot.eval (x ⊔ y) φ =
      (LabelledAssnSemQuot.eval x φ || LabelledAssnSemQuot.eval y φ) :=
  Quotient.inductionOn₂ x y fun A₁ A₂ ↦ LabelledAssn.eval_or A₁ A₂ φ

@[simp] private lemma labelledAssnSemQuot_eval_inf {τ : GraphType} (x y : LabelledAssnSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledAssnSemQuot.eval (x ⊓ y) φ =
      (LabelledAssnSemQuot.eval x φ && LabelledAssnSemQuot.eval y φ) :=
  Quotient.inductionOn₂ x y fun A₁ A₂ ↦ LabelledAssn.eval_and A₁ A₂ φ

@[simp] private lemma labelledAssnSemQuot_eval_compl {τ : GraphType} (x : LabelledAssnSemQuot τ)
    (φ : LabelledLimitingGraph τ) :
    LabelledAssnSemQuot.eval xᶜ φ = !LabelledAssnSemQuot.eval x φ :=
  Quotient.inductionOn x fun A ↦ LabelledAssn.eval_not A φ

/-- Boolean algebra structure on semantic equivalence classes of $\tau$-labelled assertions. -/
noncomputable instance instBooleanAlgebraLabelledAssnSemQuot (τ : GraphType) :
    BooleanAlgebra (LabelledAssnSemQuot τ) where
  sup := Max.max
  inf := Min.min
  le x y := ∀ φ : LabelledLimitingGraph τ,
    LabelledAssnSemQuot.eval x φ ≤ LabelledAssnSemQuot.eval y φ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ φ := (h₁ φ).trans (h₂ φ)
  le_antisymm _ _ h₁ h₂ :=
    LabelledAssnSemQuot.eval_injective τ <| funext fun φ ↦ le_antisymm (h₁ φ) (h₂ φ)
  le_sup_left x y φ := by
    simp only [labelledAssnSemQuot_eval_sup]
    cases x.eval φ <;> cases y.eval φ <;> decide
  le_sup_right x y φ := by
    simp only [labelledAssnSemQuot_eval_sup]
    cases x.eval φ <;> cases y.eval φ <;> decide
  sup_le x y z h₁ h₂ φ := by
    have h₁' := h₁ φ
    have h₂' := h₂ φ
    simp only [labelledAssnSemQuot_eval_sup]
    revert h₁' h₂'
    cases x.eval φ <;> cases y.eval φ <;> cases z.eval φ <;> decide
  inf_le_left x y φ := by
    simp only [labelledAssnSemQuot_eval_inf]
    cases x.eval φ <;> cases y.eval φ <;> decide
  inf_le_right x y φ := by
    simp only [labelledAssnSemQuot_eval_inf]
    cases x.eval φ <;> cases y.eval φ <;> decide
  le_inf x y z h₁ h₂ φ := by
    have h₁' := h₁ φ
    have h₂' := h₂ φ
    simp only [labelledAssnSemQuot_eval_inf]
    revert h₁' h₂'
    cases x.eval φ <;> cases y.eval φ <;> cases z.eval φ <;> decide
  le_sup_inf x y z φ := by
    simp only [labelledAssnSemQuot_eval_inf, labelledAssnSemQuot_eval_sup]
    cases x.eval φ <;> cases y.eval φ <;> cases z.eval φ <;> decide
  le_top x φ := by
    simp only [labelledAssnSemQuot_eval_top]
    cases x.eval φ <;> decide
  bot_le x φ := by
    simp only [labelledAssnSemQuot_eval_bot]
    cases x.eval φ <;> decide
  inf_compl_le_bot x φ := by
    simp only [labelledAssnSemQuot_eval_inf, labelledAssnSemQuot_eval_compl,
      labelledAssnSemQuot_eval_bot]
    cases x.eval φ <;> decide
  top_le_sup_compl x φ := by
    simp only [labelledAssnSemQuot_eval_top, labelledAssnSemQuot_eval_sup,
      labelledAssnSemQuot_eval_compl]
    cases x.eval φ <;> decide
  sdiff x y := x ⊓ yᶜ
  himp x y := y ⊔ xᶜ
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

end Papers.arxiv_2601_12741
