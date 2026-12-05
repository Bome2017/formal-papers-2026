module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anish Gupta, "Edges of the uniform random
   forest of $K_n$ are pairwise negatively correlated for every $n$", arXiv:2609.26134 (v1),
   https://arxiv.org/abs/2609.26134. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26134.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Moment Identities and Exact Disjoint-Orbit Reduction

This module establishes the combinatorial double-counting identities, uniform-forest moment
identities, and exact disjoint-orbit reduction for the uniform random forest of the complete
simple graph $K_n$ on `Fin n`, proved under standard Lean axioms:

* Double-counting identities on any finite simple graph `F`: the sum of vertex degrees equals
  $2 m(F)$, the number of ordered pairs of distinct adjacent edges equals $D(F) - 2 m(F)$, and
  the number of ordered pairs of vertex-disjoint edges equals $m(F)^2 + m(F) - D(F)$.
* Specialisation to $K_n$ (`⊤ : SimpleGraph (Fin n)`), counting its $\binom{n}{2}$ edges,
  $n(n - 1)(n - 2)$ ordered adjacent edge pairs, and $n(n - 1)(n - 2)(n - 3) / 4$ ordered
  disjoint edge pairs.
* Exact integer and expectation moment identities relating the orbit forest counts
  $N_e(n)$, $N_{\mathrm{adj}}(n)$, and $N_{\mathrm{dis}}(n)$ to the moments of $m(F)$, $c(F)$,
  and $D(F)$ over `completeForestFinset n`.
* Exact reversible reduction of the disjoint-orbit correlation inequality
  $\mathrm{(DIS}_n\mathrm{)}$ and its strict and equality forms to the sign of $\Delta(n)$
  (`disjointDelta n`), the exact polynomial gap identity for $4 \Delta(n) A(n)^2$, the
  component-moment expansion of $\Delta(n)$ in terms of $\mathbf{E}[D_n]$,
  $\mu_n = \mathbf{E}[c_n]$, $\mathbf{E}[c_n^2]$, and $R(n, \mu_n)$ (`deltaRem n (meanComp n)`),
  and the two-sided remainder bounds $0 < R(n, \mu) \le 22 / (n - 1)$ for $n \ge 4$ and
  $1 \le \mu \le 2$.
-/

public section

namespace Papers.arxiv_2609_26134

open scoped BigOperators

/-! ### Ordered edge-pair sets and double-counting on a finite simple graph -/

/-- The `Finset` of ordered pairs `(e, f)` of distinct adjacent edges in a finite simple graph
`F`. -/
noncomputable def orderedAdjPairs {V : Type*} [Fintype V]
    (F : SimpleGraph V) : Finset (Sym2 V × Sym2 V) := by
  classical exact (F.edgeFinset ×ˢ F.edgeFinset).filter fun p ↦ IsAdjacentEdgePair p.1 p.2

theorem orderedAdjPairs_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] [DecidablePred fun p : Sym2 V × Sym2 V ↦ IsAdjacentEdgePair p.1 p.2] :
    orderedAdjPairs F =
      (F.edgeFinset ×ˢ F.edgeFinset).filter fun p ↦ IsAdjacentEdgePair p.1 p.2 := by
  unfold orderedAdjPairs; convert rfl

@[simp, grind =]
theorem mem_orderedAdjPairs_iff {V : Type*} [Fintype V] {F : SimpleGraph V}
    {p : Sym2 V × Sym2 V} :
    p ∈ orderedAdjPairs F ↔
      p.1 ∈ F.edgeSet ∧ p.2 ∈ F.edgeSet ∧ IsAdjacentEdgePair p.1 p.2 := by
  classical
  rw [orderedAdjPairs_def, Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeFinset, and_assoc]

/-- The `Finset` of ordered pairs `(e, f)` of vertex-disjoint edges in a finite simple graph
`F`. -/
noncomputable def orderedDisPairs {V : Type*} [Fintype V]
    (F : SimpleGraph V) : Finset (Sym2 V × Sym2 V) := by
  classical exact (F.edgeFinset ×ˢ F.edgeFinset).filter fun p ↦ IsDisjointEdgePair p.1 p.2

theorem orderedDisPairs_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] [DecidablePred fun p : Sym2 V × Sym2 V ↦ IsDisjointEdgePair p.1 p.2] :
    orderedDisPairs F =
      (F.edgeFinset ×ˢ F.edgeFinset).filter fun p ↦ IsDisjointEdgePair p.1 p.2 := by
  unfold orderedDisPairs; convert rfl

@[simp, grind =]
theorem mem_orderedDisPairs_iff {V : Type*} [Fintype V] {F : SimpleGraph V}
    {p : Sym2 V × Sym2 V} :
    p ∈ orderedDisPairs F ↔
      p.1 ∈ F.edgeSet ∧ p.2 ∈ F.edgeSet ∧ IsDisjointEdgePair p.1 p.2 := by
  classical
  rw [orderedDisPairs_def, Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeFinset, and_assoc]

/-- Handshaking identity in `Nat.card` and `edgeCount` form on any finite simple graph. -/
theorem sum_card_neighborSet_eq_two_mul_edgeCount {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ∑ v : V, Nat.card (F.neighborSet v) = 2 * edgeCount F := by
  classical
  rw [edgeCount_eq_card_edgeFinset, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

private theorem shared_vertex_unique {V : Type*} {v v' u₁ u₂ u₁' u₂' : V} (hu₁₂' : u₁' ≠ u₂')
    (he₁ : s(v, u₁) = s(v', u₁')) (he₂ : s(v, u₂) = s(v', u₂')) :
    v = v' ∧ u₁ = u₁' ∧ u₂ = u₂' := by
  have hv : v = v' := by
    by_contra hne
    have h₁ : v = u₁' :=
      (Sym2.mem_iff.mp (he₁ ▸ Sym2.mem_mk_left v u₁)).resolve_left hne
    have h₂ : v = u₂' :=
      (Sym2.mem_iff.mp (he₂ ▸ Sym2.mem_mk_left v u₂)).resolve_left hne
    exact hu₁₂' (h₁.symm.trans h₂)
  subst hv
  refine ⟨rfl, ?_, ?_⟩
  · rcases Sym2.eq_iff.mp he₁ with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]
  · rcases Sym2.eq_iff.mp he₂ with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> [exact h; rfl]

/-- In any finite simple graph `F`, the number of ordered pairs of distinct adjacent edges plus
$2 m(F)$ equals the degree-square sum $D(F) = \sum_v \deg_F(v)^2$. -/
theorem card_orderedAdjPairs_add_two_mul_edgeCount {V : Type*} [Fintype V] (F : SimpleGraph V) :
    (orderedAdjPairs F).card + 2 * edgeCount F = degSqSum F := by
  classical
  let T : Finset (Σ _ : V, V × V) :=
    Finset.univ.sigma fun v : V ↦ F.neighborFinset v ×ˢ F.neighborFinset v
  have hT_card : T.card = degSqSum F := by
    rw [degSqSum_eq_sum_degree_sq, Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree, sq]
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (p := fun x ↦ x.2.1 ≠ x.2.2)
  have hoff : (T.filter fun x ↦ x.2.1 ≠ x.2.2).card = (orderedAdjPairs F).card := by
    refine Finset.card_bij (fun x _ ↦ (s(x.1, x.2.1), s(x.1, x.2.2)))
      (fun x hx ↦ ?_) (fun ⟨v, u₁, u₂⟩ hx₁ ⟨v', u₁', u₂'⟩ hx₂ hEq ↦ ?_) (fun ⟨e, f⟩ hp ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx
      rcases hx with ⟨⟨_, h₁, h₂⟩, hne⟩
      exact mem_orderedAdjPairs_iff.mpr ⟨F.mem_edgeSet.mpr h₁, F.mem_edgeSet.mpr h₂,
        IsAdjacentEdgePair.of_exists (F.ne_of_adj h₁) (F.ne_of_adj h₂) hne⟩
    · rcases Prod.mk.inj hEq with ⟨he₁, he₂⟩
      rcases shared_vertex_unique (Finset.mem_filter.mp hx₂).2 he₁ he₂ with ⟨rfl, rfl, rfl⟩
      rfl
    · rcases mem_orderedAdjPairs_iff.mp hp with ⟨he, hf, hadj⟩
      rcases isAdjacentEdgePair_iff.mp hadj with ⟨_, _, _, v, u₁, u₂, _, _, hu₁₂, rfl, rfl⟩
      rw [SimpleGraph.mem_edgeSet] at he hf
      refine ⟨⟨v, (u₁, u₂)⟩, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨Finset.mem_univ v, he, hf⟩, hu₁₂⟩
  have hdiag : (T.filter fun x ↦ ¬ x.2.1 ≠ x.2.2).card = 2 * edgeCount F := by
    have hbij :
        (T.filter fun x ↦ ¬ x.2.1 ≠ x.2.2).card =
          (Finset.univ.sigma fun v : V ↦ F.neighborFinset v).card := by
      refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2.1⟩)
        (fun x hx ↦ Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, (Finset.mem_product.mp (Finset.mem_sigma.mp
            (Finset.mem_filter.mp hx).1).2).1⟩)
        (fun ⟨v₁, u₁, w₁⟩ hx₁ ⟨v₂, u₂, w₂⟩ hx₂ hEq ↦ ?_)
        (fun y hy ↦ ⟨⟨y.1, (y.2, y.2)⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_sigma.mpr ⟨(Finset.mem_sigma.mp hy).1,
            Finset.mem_product.mpr ⟨(Finset.mem_sigma.mp hy).2, (Finset.mem_sigma.mp hy).2⟩⟩,
            not_not.mpr rfl⟩, rfl⟩)
      have h₁ : u₁ = w₁ := not_not.mp (Finset.mem_filter.mp hx₁).2
      have h₂ : u₂ = w₂ := not_not.mp (Finset.mem_filter.mp hx₂).2
      subst h₁ h₂; cases hEq; rfl
    rw [hbij, Finset.card_sigma, edgeCount_eq_card_edgeFinset,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun v _ ↦ SimpleGraph.card_neighborFinset_eq_degree F v
  omega

theorem two_mul_edgeCount_le_degSqSum {V : Type*} [Fintype V] (F : SimpleGraph V) :
    2 * edgeCount F ≤ degSqSum F := by
  have h := card_orderedAdjPairs_add_two_mul_edgeCount F; omega

theorem card_orderedAdjPairs {V : Type*} [Fintype V] (F : SimpleGraph V) :
    (orderedAdjPairs F).card = degSqSum F - 2 * edgeCount F := by
  have h := card_orderedAdjPairs_add_two_mul_edgeCount F; omega

/-- Every ordered pair of distinct edges of `F` is either adjacent or vertex-disjoint, yielding
`#(orderedAdjPairs F) + #(orderedDisPairs F) = m(F) (m(F) - 1)`. -/
theorem card_orderedAdjPairs_add_card_orderedDisPairs {V : Type*} [Fintype V]
    (F : SimpleGraph V) :
    (orderedAdjPairs F).card + (orderedDisPairs F).card = edgeCount F * (edgeCount F - 1) := by
  classical
  have hdisj : Disjoint (orderedAdjPairs F) (orderedDisPairs F) :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      not_isAdjacentEdgePair_and_isDisjointEdgePair p.1 p.2
        ⟨(mem_orderedAdjPairs_iff.mp hp₁).2.2, (mem_orderedDisPairs_iff.mp hp₂).2.2⟩
  have hunion : orderedAdjPairs F ∪ orderedDisPairs F = F.edgeFinset.offDiag := by
    ext p
    simp only [Finset.mem_union, mem_orderedAdjPairs_iff, mem_orderedDisPairs_iff,
      Finset.mem_offDiag, SimpleGraph.mem_edgeFinset]
    refine ⟨?_, fun ⟨he, hf, hef⟩ ↦ ?_⟩
    · rintro (⟨he, hf, hadj⟩ | ⟨he, hf, hdis⟩)
      · exact ⟨he, hf, (isAdjacentEdgePair_iff.mp hadj).2.2.1⟩
      · exact ⟨he, hf, hdis.ne⟩
    · rcases edgePair_dichotomy (mem_edgeSet_top_iff.mpr (F.not_isDiag_of_mem_edgeSet he))
        (mem_edgeSet_top_iff.mpr (F.not_isDiag_of_mem_edgeSet hf)) hef with hadj | hdis
      · exact Or.inl ⟨he, hf, hadj⟩
      · exact Or.inr ⟨he, hf, hdis⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card,
    ← edgeCount_eq_card_edgeFinset]
  rcases edgeCount F with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; zify [show m + 1 ≤ (m + 1) * (m + 1) by nlinarith]; ring

private theorem mul_pred_add_two_mul (m : ℕ) : m * (m - 1) + 2 * m = m ^ 2 + m := by
  rcases m with _ | m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]

/-- In any finite simple graph `F`, $D(F)$ plus the number of ordered pairs of vertex-disjoint
edges equals $m(F)^2 + m(F)$. -/
theorem degSqSum_add_card_orderedDisPairs {V : Type*} [Fintype V] (F : SimpleGraph V) :
    degSqSum F + (orderedDisPairs F).card = (edgeCount F) ^ 2 + edgeCount F := by
  have h₁ := card_orderedAdjPairs_add_two_mul_edgeCount F
  have h₂ := card_orderedAdjPairs_add_card_orderedDisPairs F
  have h₃ := mul_pred_add_two_mul (edgeCount F)
  omega

theorem degSqSum_le_sq_edgeCount_add {V : Type*} [Fintype V] (F : SimpleGraph V) :
    degSqSum F ≤ (edgeCount F) ^ 2 + edgeCount F := by
  have h := degSqSum_add_card_orderedDisPairs F; omega

theorem card_orderedDisPairs {V : Type*} [Fintype V] (F : SimpleGraph V) :
    (orderedDisPairs F).card = (edgeCount F) ^ 2 + edgeCount F - degSqSum F := by
  have h := degSqSum_add_card_orderedDisPairs F; omega

theorem cast_card_orderedAdjPairs {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ((orderedAdjPairs F).card : ℝ) = (degSqSum F : ℝ) - 2 * (edgeCount F : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (card_orderedAdjPairs_add_two_mul_edgeCount F)
  push_cast at h; linarith

theorem cast_card_orderedDisPairs {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ((orderedDisPairs F).card : ℝ) =
      (edgeCount F : ℝ) ^ 2 + (edgeCount F : ℝ) - (degSqSum F : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (degSqSum_add_card_orderedDisPairs F)
  push_cast at h; linarith

/-! ### Edge and edge-pair counts in the complete graph $K_n$ -/

@[simp]
theorem edgeCount_top (n : ℕ) : edgeCount (⊤ : SimpleGraph (Fin n)) = n.choose 2 := by
  classical
  rw [edgeCount_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

theorem two_mul_edgeCount_top (n : ℕ) :
    2 * edgeCount (⊤ : SimpleGraph (Fin n)) = n * (n - 1) := by
  rw [edgeCount_top, Nat.choose_two_right]
  have hpar : Even (n * (n - 1)) := by
    rcases n with _ | n <;> [simp; simpa [Nat.mul_comm] using Nat.even_mul_succ_self n]
  rcases hpar with ⟨k, hk⟩; omega

theorem degSqSum_top (n : ℕ) :
    degSqSum (⊤ : SimpleGraph (Fin n)) = n * (n - 1) ^ 2 := by
  classical
  rw [degSqSum_eq_sum_degree_sq]
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_top, Finset.card_compl,
      Finset.card_singleton, Fintype.card_fin]
  simp [hdeg]

/-- The complete graph $K_n$ has exactly $n(n - 1)(n - 2)$ ordered pairs of distinct adjacent
edges. -/
theorem card_orderedAdjPairs_top (n : ℕ) :
    (orderedAdjPairs (⊤ : SimpleGraph (Fin n))).card = n * (n - 1) * (n - 2) := by
  rw [card_orderedAdjPairs, degSqSum_top, two_mul_edgeCount_top]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 2 = n by omega]
    zify [show (n + 2) * (n + 1) ≤ (n + 2) * (n + 1) ^ 2 by nlinarith]; ring

/-- Four times the number of ordered pairs of vertex-disjoint edges in $K_n$ equals the falling
factorial $n(n - 1)(n - 2)(n - 3)$. -/
theorem four_mul_card_orderedDisPairs_top (n : ℕ) :
    4 * (orderedDisPairs (⊤ : SimpleGraph (Fin n))).card = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := degSqSum_add_card_orderedDisPairs (⊤ : SimpleGraph (Fin n))
  have h4 :
      4 * degSqSum (⊤ : SimpleGraph (Fin n)) +
          4 * (orderedDisPairs (⊤ : SimpleGraph (Fin n))).card =
        (2 * edgeCount (⊤ : SimpleGraph (Fin n))) ^ 2 +
          2 * (2 * edgeCount (⊤ : SimpleGraph (Fin n))) := by
    linear_combination 4 * h
  clear h
  rw [degSqSum_top, two_mul_edgeCount_top] at h4
  rcases n with _ | _ | _ | n
  · norm_num at h4 ⊢; omega
  · norm_num at h4 ⊢; omega
  · norm_num at h4 ⊢; omega
  · rw [show n + 3 - 1 = n + 2 by omega] at h4
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega]
    zify at h4 ⊢; linarith

theorem card_orderedDisPairs_top (n : ℕ) :
    (orderedDisPairs (⊤ : SimpleGraph (Fin n))).card =
      n * (n - 1) * (n - 2) * (n - 3) / 4 := by
  rw [← four_mul_card_orderedDisPairs_top n, Nat.mul_div_right _ (by positivity)]

/-! ### Exact integer moment identities over all forests of $K_n$ -/

theorem sum_edgeCount_add_sumComp (n : ℕ) :
    (∑ F ∈ completeForestFinset n, edgeCount F) + sumComp n = n * forestCount n := by
  rw [sumComp_def, ← Finset.sum_add_distrib]
  have hcongr := Finset.sum_congr (s₁ := completeForestFinset n) rfl fun F hF ↦
    edgeCount_add_compCount (mem_completeForestFinset_iff.mp hF)
  rw [hcongr, Finset.sum_const, ← forestCount_def, smul_eq_mul, Nat.mul_comm]

theorem sumComp_le_mul_forestCount (n : ℕ) : sumComp n ≤ n * forestCount n := by
  have h := sum_edgeCount_add_sumComp n; omega

theorem sum_edgeCount_eq_sub_sumComp (n : ℕ) :
    ∑ F ∈ completeForestFinset n, edgeCount F = n * forestCount n - sumComp n := by
  have h := sum_edgeCount_add_sumComp n; omega

/-- Double-counting single edges across all forests of $K_n$:
$\sum_F m(F) = \binom{n}{2} N_e(n)$. -/
theorem sum_edgeCount_eq_choose_mul_edgeForestCount (n : ℕ) :
    ∑ F ∈ completeForestFinset n, edgeCount F = n.choose 2 * edgeForestCount n := by
  classical
  have hF_eq : ∀ F : SimpleGraph (Fin n),
      edgeCount F =
        ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, if e ∈ F.edgeSet then 1 else 0 := fun F ↦ by
    rw [edgeCount_eq_card_edgeFinset, Finset.sum_boole, Nat.cast_id]
    congr 1; ext e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter, mem_edgeSet_top_iff]
    exact ⟨fun h ↦ ⟨F.not_isDiag_of_mem_edgeSet h, h⟩, fun h ↦ h.2⟩
  simp_rw [hF_eq]; rw [Finset.sum_comm]
  have hterm : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
      (∑ F ∈ completeForestFinset n, if e ∈ F.edgeSet then 1 else 0) =
        edgeForestCount n := fun e he ↦ by
    rw [Finset.sum_boole, Nat.cast_id, ← forestsWithEdge_def,
      forestsWithEdge_eq_edgeForestCount (SimpleGraph.mem_edgeFinset.mp he)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, smul_eq_mul]

theorem mul_edgeForestCount_eq_two_mul_sum_edgeCount (n : ℕ) :
    n * (n - 1) * edgeForestCount n = 2 * ∑ F ∈ completeForestFinset n, edgeCount F := by
  rw [sum_edgeCount_eq_choose_mul_edgeForestCount, ← Nat.mul_assoc, ← edgeCount_top,
    two_mul_edgeCount_top]

theorem mul_edgeForestCount_eq_two_mul_sub (n : ℕ) :
    n * (n - 1) * edgeForestCount n = 2 * (n * forestCount n - sumComp n) := by
  rw [mul_edgeForestCount_eq_two_mul_sum_edgeCount, sum_edgeCount_eq_sub_sumComp]

/-- Double-counting ordered pairs of distinct adjacent edges across all forests of $K_n$. -/
theorem sum_card_orderedAdjPairs_eq (n : ℕ) :
    ∑ F ∈ completeForestFinset n, (orderedAdjPairs F).card =
      n * (n - 1) * (n - 2) * adjForestCount n := by
  classical
  have hF_eq : ∀ F : SimpleGraph (Fin n),
      (orderedAdjPairs F).card =
        ∑ p ∈ orderedAdjPairs (⊤ : SimpleGraph (Fin n)),
          if p.1 ∈ F.edgeSet ∧ p.2 ∈ F.edgeSet then 1 else 0 := fun F ↦ by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext p
    simp only [mem_orderedAdjPairs_iff, Finset.mem_filter, mem_edgeSet_top_iff]
    exact ⟨fun ⟨he, hf, hadj⟩ ↦ ⟨⟨F.not_isDiag_of_mem_edgeSet he,
      F.not_isDiag_of_mem_edgeSet hf, hadj⟩, he, hf⟩,
      fun ⟨⟨_, _, hadj⟩, he, hf⟩ ↦ ⟨he, hf, hadj⟩⟩
  simp_rw [hF_eq]; rw [Finset.sum_comm]
  have hterm : ∀ p ∈ orderedAdjPairs (⊤ : SimpleGraph (Fin n)),
      (∑ F ∈ completeForestFinset n, if p.1 ∈ F.edgeSet ∧ p.2 ∈ F.edgeSet then 1 else 0) =
        adjForestCount n := fun p hp ↦ by
    rw [Finset.sum_boole, Nat.cast_id, ← forestsWithPair_def,
      (mem_orderedAdjPairs_iff.mp hp).2.2.forestsWithPair_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_orderedAdjPairs_top, smul_eq_mul]

theorem mul_adjForestCount_add_two_mul_sum_edgeCount (n : ℕ) :
    n * (n - 1) * (n - 2) * adjForestCount n +
        2 * ∑ F ∈ completeForestFinset n, edgeCount F = sumDegSq n := by
  rw [← sum_card_orderedAdjPairs_eq, Finset.mul_sum, ← Finset.sum_add_distrib, sumDegSq_def]
  exact Finset.sum_congr rfl fun F _ ↦ card_orderedAdjPairs_add_two_mul_edgeCount F

theorem two_mul_sub_le_sumDegSq (n : ℕ) :
    2 * (n * forestCount n - sumComp n) ≤ sumDegSq n := by
  have h := mul_adjForestCount_add_two_mul_sum_edgeCount n
  rw [sum_edgeCount_eq_sub_sumComp] at h; omega

theorem mul_adjForestCount_eq_sumDegSq_sub_two_mul_sum_edgeCount (n : ℕ) :
    n * (n - 1) * (n - 2) * adjForestCount n =
      sumDegSq n - 2 * ∑ F ∈ completeForestFinset n, edgeCount F := by
  have h := mul_adjForestCount_add_two_mul_sum_edgeCount n; omega

theorem mul_adjForestCount_eq_sumDegSq_sub (n : ℕ) :
    n * (n - 1) * (n - 2) * adjForestCount n =
      sumDegSq n - 2 * (n * forestCount n - sumComp n) := by
  rw [mul_adjForestCount_eq_sumDegSq_sub_two_mul_sum_edgeCount, sum_edgeCount_eq_sub_sumComp]

/-- Double-counting ordered pairs of vertex-disjoint edges across all forests of $K_n$. -/
theorem four_mul_sum_card_orderedDisPairs_eq (n : ℕ) :
    4 * ∑ F ∈ completeForestFinset n, (orderedDisPairs F).card =
      n * (n - 1) * (n - 2) * (n - 3) * disForestCount n := by
  classical
  have hF_eq : ∀ F : SimpleGraph (Fin n),
      (orderedDisPairs F).card =
        ∑ p ∈ orderedDisPairs (⊤ : SimpleGraph (Fin n)),
          if p.1 ∈ F.edgeSet ∧ p.2 ∈ F.edgeSet then 1 else 0 := fun F ↦ by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext p
    simp only [mem_orderedDisPairs_iff, Finset.mem_filter, mem_edgeSet_top_iff]
    exact ⟨fun ⟨he, hf, hdis⟩ ↦ ⟨⟨F.not_isDiag_of_mem_edgeSet he,
      F.not_isDiag_of_mem_edgeSet hf, hdis⟩, he, hf⟩,
      fun ⟨⟨_, _, hdis⟩, he, hf⟩ ↦ ⟨he, hf, hdis⟩⟩
  simp_rw [hF_eq]; rw [Finset.sum_comm]
  have hterm : ∀ p ∈ orderedDisPairs (⊤ : SimpleGraph (Fin n)),
      (∑ F ∈ completeForestFinset n, if p.1 ∈ F.edgeSet ∧ p.2 ∈ F.edgeSet then 1 else 0) =
        disForestCount n := fun p hp ↦ by
    rw [Finset.sum_boole, Nat.cast_id, ← forestsWithPair_def,
      (mem_orderedDisPairs_iff.mp hp).2.2.forestsWithPair_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← Nat.mul_assoc,
    four_mul_card_orderedDisPairs_top]

theorem mul_disForestCount_add_four_mul_sumDegSq (n : ℕ) :
    n * (n - 1) * (n - 2) * (n - 3) * disForestCount n + 4 * sumDegSq n =
      4 * ∑ F ∈ completeForestFinset n, ((edgeCount F) ^ 2 + edgeCount F) := by
  rw [← four_mul_sum_card_orderedDisPairs_eq, sumDegSq_def, ← Nat.mul_add,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Nat.add_comm, degSqSum_add_card_orderedDisPairs]

private theorem sq_sub_add_two_mul {n c : ℕ} (hc : c ≤ n) :
    (n - c) ^ 2 + 2 * n * c = n ^ 2 + c * (c - 1) + c := by
  have hfall : c * (c - 1) + c = c ^ 2 := by
    rcases c with _ | c <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
  rw [Nat.add_assoc, hfall]; zify [hc]; ring

theorem sum_sq_edgeCount_add_two_mul_sumComp (n : ℕ) :
    (∑ F ∈ completeForestFinset n, (edgeCount F) ^ 2) + 2 * n * sumComp n =
      n ^ 2 * forestCount n + sumCompFalling n + sumComp n := by
  rw [sumComp_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcongr :
      ∑ F ∈ completeForestFinset n, ((edgeCount F) ^ 2 + 2 * n * compCount F) =
        ∑ F ∈ completeForestFinset n, (n ^ 2 + compCount F * (compCount F - 1) + compCount F) :=
    Finset.sum_congr rfl fun F hF ↦ by
      have hFa := mem_completeForestFinset_iff.mp hF
      rw [edgeCount_eq_sub_compCount hFa]; exact sq_sub_add_two_mul (compCount_le hFa)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← forestCount_def, smul_eq_mul, Nat.mul_comm (forestCount n), ← sumCompFalling_def]

theorem sum_sq_edgeCount_eq (n : ℕ) :
    ∑ F ∈ completeForestFinset n, (edgeCount F) ^ 2 =
      n ^ 2 * forestCount n + sumCompFalling n + sumComp n - 2 * n * sumComp n := by
  have h := sum_sq_edgeCount_add_two_mul_sumComp n; omega

theorem sumDegSq_le_sum_sq_add_sum_edgeCount (n : ℕ) :
    sumDegSq n ≤
      (∑ F ∈ completeForestFinset n, (edgeCount F) ^ 2) +
        ∑ F ∈ completeForestFinset n, edgeCount F := by
  rw [sumDegSq_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun F _ ↦ degSqSum_le_sq_edgeCount_add F

theorem mul_disForestCount_eq (n : ℕ) :
    n * (n - 1) * (n - 2) * (n - 3) * disForestCount n =
      4 * ((n ^ 2 * forestCount n + sumCompFalling n + sumComp n - 2 * n * sumComp n) +
        (n * forestCount n - sumComp n) - sumDegSq n) := by
  have h := mul_disForestCount_add_four_mul_sumDegSq n
  rw [Finset.sum_add_distrib, sum_sq_edgeCount_eq, sum_edgeCount_eq_sub_sumComp] at h; omega

/-- Exact integer formula for $\sum_F m(F)$ in $\mathbb{Z}$ without subtraction guards. -/
theorem int_sum_edgeCount_eq (n : ℕ) :
    ((∑ F ∈ completeForestFinset n, edgeCount F : ℕ) : ℤ) =
      (n : ℤ) * (forestCount n : ℤ) - (sumComp n : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (sum_edgeCount_add_sumComp n)
  rw [Nat.cast_add, Nat.cast_mul] at h; linarith

/-- Exact integer formula for $\sum_F m(F)^2$ in $\mathbb{Z}$ matching the integer-seam
component sums. -/
theorem int_sum_sq_edgeCount_eq (n : ℕ) :
    ((∑ F ∈ completeForestFinset n, (edgeCount F) ^ 2 : ℕ) : ℤ) =
      (n : ℤ) ^ 2 * (forestCount n : ℤ) - 2 * (n : ℤ) * (sumComp n : ℤ) +
        (sumCompFalling n : ℤ) + (sumComp n : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (sum_sq_edgeCount_add_two_mul_sumComp n)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h; linarith

theorem int_mul_edgeForestCount_eq (n : ℕ) :
    ((n * (n - 1) * edgeForestCount n : ℕ) : ℤ) =
      2 * ((n : ℤ) * (forestCount n : ℤ) - (sumComp n : ℤ)) := by
  rw [mul_edgeForestCount_eq_two_mul_sum_edgeCount, Nat.cast_mul, Nat.cast_ofNat,
    int_sum_edgeCount_eq]

theorem int_mul_adjForestCount_eq (n : ℕ) :
    ((n * (n - 1) * (n - 2) * adjForestCount n : ℕ) : ℤ) =
      (sumDegSq n : ℤ) - 2 * ((n : ℤ) * (forestCount n : ℤ) - (sumComp n : ℤ)) := by
  have h := mul_adjForestCount_add_two_mul_sum_edgeCount n
  have h2 := int_sum_edgeCount_eq n
  zify at h; push_cast at h2 ⊢; linarith

theorem int_mul_disForestCount_eq (n : ℕ) :
    ((n * (n - 1) * (n - 2) * (n - 3) * disForestCount n : ℕ) : ℤ) =
      4 * (((n : ℤ) ^ 2 * (forestCount n : ℤ) - 2 * (n : ℤ) * (sumComp n : ℤ) +
            (sumCompFalling n : ℤ) + (sumComp n : ℤ)) +
          ((n : ℤ) * (forestCount n : ℤ) - (sumComp n : ℤ)) - (sumDegSq n : ℤ)) := by
  have h := mul_disForestCount_add_four_mul_sumDegSq n
  rw [Finset.sum_add_distrib] at h
  have h1 := int_sum_sq_edgeCount_eq n
  have h2 := int_sum_edgeCount_eq n
  zify at h; push_cast at h1 h2 ⊢; linarith

/-! ### Uniform forest expectation moment identities -/

theorem meanEdge_eq_div_sum_edgeCount (n : ℕ) :
    meanEdge n =
      ((∑ F ∈ completeForestFinset n, edgeCount F : ℕ) : ℝ) / (forestCount n : ℝ) := by
  rw [meanEdge_def, forestExpect_def, Nat.cast_sum]

theorem forestExpect_sq_edgeCount_eq (n : ℕ) :
    forestExpect n (fun F ↦ (edgeCount F : ℝ) ^ 2) =
      ((∑ F ∈ completeForestFinset n, (edgeCount F) ^ 2 : ℕ) : ℝ) / (forestCount n : ℝ) := by
  rw [forestExpect_def, Nat.cast_sum]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.cast_pow _ 2).symm

theorem one_le_meanComp {n : ℕ} (hn : 1 ≤ n) : 1 ≤ meanComp n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [meanComp_def, ← forestExpect_const n 1]
  exact forestExpect_mono fun F _ ↦ by exact_mod_cast Nat.succ_le_of_lt (compCount_pos F)

theorem meanComp_le (n : ℕ) : meanComp n ≤ n := by
  rw [meanComp_def, ← forestExpect_const n (n : ℝ)]
  exact forestExpect_mono fun F hF ↦
    Nat.cast_le.mpr (compCount_le (mem_completeForestFinset_iff.mp hF))

theorem meanEdge_nonneg (n : ℕ) : 0 ≤ meanEdge n :=
  meanEdge_def n ▸ forestExpect_nonneg fun _ _ ↦ Nat.cast_nonneg _

theorem forestVar_edgeCount_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < forestVar n (fun F ↦ (edgeCount F : ℝ)) := by
  classical
  let F₁ : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {refEdge01 hn}
  have hF₁_edge : F₁.edgeSet = {refEdge01 hn} := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]; ext e
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ not_isDiag_refEdge01 hn⟩⟩
  have hF₁ : F₁ ∈ completeForestFinset n := by
    rw [mem_completeForestFinset_iff]; intro u c hc
    have hlen : 3 ≤ c.edges.length := c.length_edges ▸ hc.three_le_length
    rcases h : c.edges with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
    · simp [h] at hlen
    · simp [h] at hlen
    · have hnodup : (e₁ :: e₂ :: rest).Nodup := h ▸ hc.edges_nodup
      have he₁ : e₁ = refEdge01 hn := by
        simpa [hF₁_edge] using c.edges_subset_edgeSet (by simp [h])
      have he₂ : e₂ = refEdge01 hn := by
        simpa [hF₁_edge] using c.edges_subset_edgeSet (by simp [h])
      exact (List.nodup_cons.mp hnodup).1 (by simp [he₁, he₂])
  have hm₁ : edgeCount F₁ = 1 := by rw [edgeCount_def, hF₁_edge, Set.ncard_singleton]
  have hne : (⊥ : SimpleGraph (Fin n)) ≠ F₁ := fun heq ↦ by
    simpa [hm₁] using congrArg edgeCount heq
  rw [forestVar_def, ← meanEdge_def, forestExpect_def]
  refine div_pos ?_ (Nat.cast_pos.mpr (forestCount_pos n))
  have hpair_sub : ({⊥, F₁} : Finset (SimpleGraph (Fin n))) ⊆ completeForestFinset n := by
    intro F hF; rcases Finset.mem_insert.mp hF with rfl | hF
    · exact bot_mem_completeForestFinset n
    · exact Finset.mem_singleton.mp hF ▸ hF₁
  have hle :
      (∑ F ∈ ({⊥, F₁} : Finset (SimpleGraph (Fin n))), ((edgeCount F : ℝ) - meanEdge n) ^ 2) ≤
        ∑ F ∈ completeForestFinset n, ((edgeCount F : ℝ) - meanEdge n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ sq_nonneg _
  have hpair :
      (∑ F ∈ ({⊥, F₁} : Finset (SimpleGraph (Fin n))), ((edgeCount F : ℝ) - meanEdge n) ^ 2) =
        ((0 : ℝ) - meanEdge n) ^ 2 + ((1 : ℝ) - meanEdge n) ^ 2 := by
    rw [Finset.sum_pair hne, edgeCount_bot, hm₁, Nat.cast_zero, Nat.cast_one]
  rw [hpair] at hle
  nlinarith [sq_nonneg (meanEdge n - 1 / 2)]

/-- First moment identity for single-edge inclusion in the uniform random forest of $K_n$:
$n(n - 1) N_e(n) / A(n) = 2 \mathbf{E}[m_n]$. -/
theorem moment_edge {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) =
      2 * meanEdge n := by
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hint := congrArg (Nat.cast (R := ℝ)) (mul_edgeForestCount_eq_two_mul_sum_edgeCount n)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hn1] at hint
  rw [meanEdge_eq_div_sum_edgeCount]; field_simp; linarith

/-- Single-edge inclusion probability $N_e(n) / A(n)$ expressed via the mean component count
$\mu_n = \mathbf{E}[c_n]$: $N_e(n) / A(n) = (n - \mu_n) / \binom{n}{2}$. -/
theorem edgeForestCount_div_forestCount_eq {n : ℕ} (hn : 2 ≤ n) :
    (edgeForestCount n : ℝ) / (forestCount n : ℝ) =
      ((n : ℝ) - meanComp n) / (n.choose 2 : ℝ) := by
  have hmom := moment_edge hn
  rw [meanEdge_eq] at hmom
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (two_mul_edgeCount_top n)
    rwa [edgeCount_top, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hc
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hchoose_ne : (n.choose 2 : ℝ) ≠ 0 := hchoose_pos.ne'
  rw [← hchoose] at hmom; field_simp at hmom ⊢; linarith

/-- Adjacent-pair moment identity in the uniform random forest of $K_n$:
$n(n - 1)(n - 2) N_{\mathrm{adj}}(n) / A(n) = \mathbf{E}[D_n] - 2 \mathbf{E}[m_n]$. -/
theorem moment_adj {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        ((adjForestCount n : ℝ) / (forestCount n : ℝ)) =
      meanDegSq n - 2 * meanEdge n := by
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
  have hint := congrArg (Nat.cast (R := ℝ)) (mul_adjForestCount_add_two_mul_sum_edgeCount n)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    hn1, hn2] at hint
  rw [meanDegSq_eq_div, meanEdge_eq_div_sum_edgeCount]; field_simp; linarith

/-- Disjoint-pair moment identity in the uniform random forest of $K_n$:
$n(n - 1)(n - 2)(n - 3) N_{\mathrm{dis}}(n) / A(n) =
4 (\mathbf{E}[m_n^2] + \mathbf{E}[m_n] - \mathbf{E}[D_n])$. -/
theorem moment_dis {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((disForestCount n : ℝ) / (forestCount n : ℝ)) =
      4 * (forestExpect n (fun F ↦ (edgeCount F : ℝ) ^ 2) + meanEdge n - meanDegSq n) := by
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat]
  have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat]
  have hint := congrArg (Nat.cast (R := ℝ)) (mul_disForestCount_add_four_mul_sumDegSq n)
  rw [Finset.sum_add_distrib, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
    hn1, hn2, hn3] at hint
  rw [forestExpect_sq_edgeCount_eq, meanEdge_eq_div_sum_edgeCount, meanDegSq_eq_div]
  field_simp; linarith

/-- Combined statement of the three uniform-forest moment identities for every $n \ge 4$. -/
theorem moments_identities {n : ℕ} (hn : 4 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 1) * ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) =
        2 * meanEdge n) ∧
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
          ((adjForestCount n : ℝ) / (forestCount n : ℝ)) =
        meanDegSq n - 2 * meanEdge n) ∧
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
          ((disForestCount n : ℝ) / (forestCount n : ℝ)) =
        4 * (forestExpect n (fun F ↦ (edgeCount F : ℝ) ^ 2) + meanEdge n - meanDegSq n)) :=
  ⟨moment_edge (by omega), moment_adj (by omega), moment_dis hn⟩

/-! ### Exact reduction of the disjoint orbit via $\Delta(n)$ -/

/-- Exact polynomial gap identity relating $\Delta(n)$ and
$N_e(n)^2 - N_{\mathrm{dis}}(n) A(n)$:
$4 \Delta(n) A(n)^2 = n(n - 1)(n - 2)(n - 3) (N_e(n)^2 - N_{\mathrm{dis}}(n) A(n))$. -/
theorem four_mul_disjointDelta_mul_sq {n : ℕ} (hn : 4 ≤ n) :
    4 * disjointDelta n * (forestCount n : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((edgeForestCount n : ℝ) ^ 2 - (disForestCount n : ℝ) * (forestCount n : ℝ)) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA : (forestCount n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestCount_ne_zero n)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hmom1 := moment_edge (show 2 ≤ n by omega)
  have hmom3 := moment_dis hn
  have hm_mul :
      2 * meanEdge n * (forestCount n : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * (edgeForestCount n : ℝ) := by
    field_simp at hmom1; linarith
  have hd_mul :
      4 * (forestExpect n (fun F ↦ (edgeCount F : ℝ) ^ 2) + meanEdge n - meanDegSq n) *
          (forestCount n : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (disForestCount n : ℝ) := by
    field_simp at hmom3; linarith
  rw [disjointDelta_def, forestVar_eq_sub_sq, ← meanEdge_def]
  field_simp
  linear_combination
    -((n : ℝ) * ((n : ℝ) - 1) * (forestCount n : ℝ)) * hd_mul +
      ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        (2 * meanEdge n * (forestCount n : ℝ) +
          (n : ℝ) * ((n : ℝ) - 1) * (edgeForestCount n : ℝ)) * hm_mul

theorem disjointDelta_eq_gap_div {n : ℕ} (hn : 4 ≤ n) :
    disjointDelta n =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((edgeForestCount n : ℝ) ^ 2 - (disForestCount n : ℝ) * (forestCount n : ℝ)) /
        (4 * (forestCount n : ℝ) ^ 2) := by
  have hA2 : (4 : ℝ) * (forestCount n : ℝ) ^ 2 ≠ 0 := by positivity [forestCount_pos n]
  rw [eq_div_iff hA2]
  simpa [mul_assoc, mul_left_comm, mul_comm] using four_mul_disjointDelta_mul_sq hn

private theorem falling_four_pos {n : ℕ} (hn : 4 ≤ n) :
    (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h4 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  positivity

/-- Exact reversible equivalence $\mathrm{(DIS}_n\mathrm{)} \iff 0 \le \Delta(n)$ for
$n \ge 4$. -/
theorem disOrbitIneq_iff_disjointDelta_nonneg {n : ℕ} (hn : 4 ≤ n) :
    DisOrbitIneq n ↔ 0 ≤ disjointDelta n := by
  have hA2 : (0 : ℝ) < (forestCount n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (forestCount_pos n))
  have hfall := falling_four_pos hn
  have hgap := four_mul_disjointDelta_mul_sq hn
  rw [disOrbitIneq_iff, ← Nat.cast_le (α := ℝ)]; push_cast
  refine ⟨fun hle ↦ ?_, fun hdel ↦ ?_⟩
  · have hnonneg := mul_nonneg hfall.le (sub_nonneg.mpr hle)
    rw [← hgap] at hnonneg; nlinarith
  · have hnonneg : 0 ≤ 4 * disjointDelta n * (forestCount n : ℝ) ^ 2 := by positivity
    rw [hgap] at hnonneg
    linarith [nonneg_of_mul_nonneg_right hnonneg hfall]

/-- Intermediate moment form of $\mathrm{(DIS}_n\mathrm{)}$ prior to separating
$\mathrm{Var}(m_n)$:
$\mathbf{E}[D_n] \ge \mathbf{E}[m_n^2] + \mathbf{E}[m_n] - \frac{(n - 2)(n - 3)}{n(n - 1)}
\mathbf{E}[m_n]^2$. -/
theorem disOrbitIneq_iff_meanDegSq_ge {n : ℕ} (hn : 4 ≤ n) :
    DisOrbitIneq n ↔
      forestExpect n (fun F ↦ (edgeCount F : ℝ) ^ 2) + meanEdge n -
          (((n : ℝ) - 2) * ((n : ℝ) - 3)) / ((n : ℝ) * ((n : ℝ) - 1)) * (meanEdge n) ^ 2 ≤
        meanDegSq n := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hdelta_eq :
      disjointDelta n =
        meanDegSq n -
          (forestExpect n (fun F ↦ (edgeCount F : ℝ) ^ 2) + meanEdge n -
            (((n : ℝ) - 2) * ((n : ℝ) - 3)) /
              ((n : ℝ) * ((n : ℝ) - 1)) * (meanEdge n) ^ 2) := by
    rw [disjointDelta_def, forestVar_eq_sub_sq, ← meanEdge_def]; field_simp; ring
  rw [disOrbitIneq_iff_disjointDelta_nonneg hn, hdelta_eq, sub_nonneg]

/-- Exact reversible equivalence between strict $\mathrm{(DIS}_n\mathrm{)}$ and $0 < \Delta(n)$
for $n \ge 4$. -/
theorem strictDisOrbitIneq_iff_disjointDelta_pos {n : ℕ} (hn : 4 ≤ n) :
    StrictDisOrbitIneq n ↔ 0 < disjointDelta n := by
  have hA2 : (0 : ℝ) < (forestCount n : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (forestCount_pos n))
  have hfall := falling_four_pos hn
  have hgap := four_mul_disjointDelta_mul_sq hn
  rw [strictDisOrbitIneq_iff, ← Nat.cast_lt (α := ℝ)]; push_cast
  refine ⟨fun hlt ↦ ?_, fun hdel ↦ ?_⟩
  · have hpos := mul_pos hfall (sub_pos.mpr hlt)
    rw [← hgap] at hpos; nlinarith
  · have hpos : 0 < 4 * disjointDelta n * (forestCount n : ℝ) ^ 2 := by positivity
    rw [hgap] at hpos
    linarith [pos_of_mul_pos_right hpos hfall.le]

/-- Equality holds in the disjoint-orbit inequality if and only if $\Delta(n) = 0$. -/
theorem disOrbit_eq_iff_disjointDelta_eq_zero {n : ℕ} (hn : 4 ≤ n) :
    disForestCount n * forestCount n = (edgeForestCount n) ^ 2 ↔ disjointDelta n = 0 := by
  have hle := (disOrbitIneq_iff (n := n)).symm.trans (disOrbitIneq_iff_disjointDelta_nonneg hn)
  have hlt :=
    (strictDisOrbitIneq_iff (n := n)).symm.trans (strictDisOrbitIneq_iff_disjointDelta_pos hn)
  refine ⟨fun heq ↦ ?_, fun hz ↦ ?_⟩
  · have h₁ : 0 ≤ disjointDelta n := hle.mp (le_of_eq heq)
    have h₂ : ¬ 0 < disjointDelta n := fun hp ↦ (ne_of_lt (hlt.mpr hp)) heq
    linarith
  · have h₁ : disForestCount n * forestCount n ≤ (edgeForestCount n) ^ 2 :=
      hle.mpr (by linarith)
    have h₂ : ¬ disForestCount n * forestCount n < (edgeForestCount n) ^ 2 :=
      fun hp ↦ by linarith [hlt.mp hp]
    omega

private theorem IsDisjointEdgePair.forestProb_pair_and_prod {n : ℕ} {e f : Sym2 (Fin n)}
    (hdis : IsDisjointEdgePair e f) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) =
        (disForestCount n : ℝ) / (forestCount n : ℝ) ∧
      forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet) =
        ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) *
          ((edgeForestCount n : ℝ) / (forestCount n : ℝ)) := by
  rcases isDisjointEdgePair_iff.mp hdis with ⟨he_nd, hf_nd, _⟩
  rw [forestProb_mem_edgeSet_pair, forestProb_mem_edgeSet, forestProb_mem_edgeSet,
    hdis.forestsWithPair_eq,
    forestsWithEdge_eq_edgeForestCount (mem_edgeSet_top_iff.mpr he_nd),
    forestsWithEdge_eq_edgeForestCount (mem_edgeSet_top_iff.mpr hf_nd)]
  exact ⟨rfl, rfl⟩

/-- Probability-level equivalence on any vertex-disjoint edge pair `{e, f}` of $K_n$:
joint inclusion probability is at most the product of marginals iff $0 \le \Delta(n)$. -/
theorem IsDisjointEdgePair.forestProb_le_iff_disjointDelta_nonneg {n : ℕ} {e f : Sym2 (Fin n)}
    (hdis : IsDisjointEdgePair e f) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) ≤
        forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet) ↔
      0 ≤ disjointDelta n := by
  rcases hdis.forestProb_pair_and_prod with ⟨hp₁, hp₂⟩
  have hA_pos : (0 : ℝ) < (forestCount n : ℝ) := Nat.cast_pos.mpr (forestCount_pos n)
  have hA2 : (0 : ℝ) < (forestCount n : ℝ) ^ 2 := sq_pos_of_pos hA_pos
  have hA_ne : (forestCount n : ℝ) ≠ 0 := hA_pos.ne'
  rw [hp₁, hp₂, ← disOrbitIneq_iff_disjointDelta_nonneg hdis.four_le, disOrbitIneq_iff,
    ← mul_le_mul_iff_left₀ hA2]
  have hl : ((disForestCount n : ℝ) / (forestCount n : ℝ)) * (forestCount n : ℝ) ^ 2 =
      ((disForestCount n * forestCount n : ℕ) : ℝ) := by push_cast; field_simp
  have hr : (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) *
      ((edgeForestCount n : ℝ) / (forestCount n : ℝ))) * (forestCount n : ℝ) ^ 2 =
      (((edgeForestCount n) ^ 2 : ℕ) : ℝ) := by push_cast; field_simp
  rw [hl, hr]; exact_mod_cast Iff.rfl

/-- Strict probability-level equivalence on any vertex-disjoint edge pair `{e, f}` of $K_n$. -/
theorem IsDisjointEdgePair.forestProb_lt_iff_disjointDelta_pos {n : ℕ} {e f : Sym2 (Fin n)}
    (hdis : IsDisjointEdgePair e f) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) <
        forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet) ↔
      0 < disjointDelta n := by
  rcases hdis.forestProb_pair_and_prod with ⟨hp₁, hp₂⟩
  have hA_pos : (0 : ℝ) < (forestCount n : ℝ) := Nat.cast_pos.mpr (forestCount_pos n)
  have hA2 : (0 : ℝ) < (forestCount n : ℝ) ^ 2 := sq_pos_of_pos hA_pos
  have hA_ne : (forestCount n : ℝ) ≠ 0 := hA_pos.ne'
  rw [hp₁, hp₂, ← strictDisOrbitIneq_iff_disjointDelta_pos hdis.four_le, strictDisOrbitIneq_iff,
    ← mul_lt_mul_iff_left₀ hA2]
  have hl : ((disForestCount n : ℝ) / (forestCount n : ℝ)) * (forestCount n : ℝ) ^ 2 =
      ((disForestCount n * forestCount n : ℕ) : ℝ) := by push_cast; field_simp
  have hr : (((edgeForestCount n : ℝ) / (forestCount n : ℝ)) *
      ((edgeForestCount n : ℝ) / (forestCount n : ℝ))) * (forestCount n : ℝ) ^ 2 =
      (((edgeForestCount n) ^ 2 : ℕ) : ℝ) := by push_cast; field_simp
  rw [hl, hr]; exact_mod_cast Iff.rfl

/-- Probability-level independence equivalence on any vertex-disjoint edge pair `{e, f}` of
$K_n$. -/
theorem IsDisjointEdgePair.forestProb_eq_iff_disjointDelta_eq_zero {n : ℕ} {e f : Sym2 (Fin n)}
    (hdis : IsDisjointEdgePair e f) :
    forestProb n (fun F ↦ e ∈ F.edgeSet ∧ f ∈ F.edgeSet) =
        forestProb n (fun F ↦ e ∈ F.edgeSet) * forestProb n (fun F ↦ f ∈ F.edgeSet) ↔
      disjointDelta n = 0 := by
  have hle := hdis.forestProb_le_iff_disjointDelta_nonneg
  have hlt := hdis.forestProb_lt_iff_disjointDelta_pos
  refine ⟨fun heq ↦ ?_, fun hz ↦ ?_⟩
  · have h₁ : 0 ≤ disjointDelta n := hle.mp (le_of_eq heq)
    have h₂ : ¬ 0 < disjointDelta n := fun hp ↦ (ne_of_lt (hlt.mpr hp)) heq
    linarith
  · have h₁ := hle.mpr (by linarith)
    have h₂ := mt hlt.mp (by linarith : ¬ 0 < disjointDelta n)
    linarith

private theorem four_mul_sub_six_mul_sub_sq (x μ : ℝ) :
    (4 * x - 6) * (x - μ) ^ 2 =
      (4 * x - 8 * μ - 2) * (x * (x - 1)) + ((4 * μ ^ 2 + 4 * μ - 2) * x - 6 * μ ^ 2) := by
  ring

/-- Component-moment expansion of $\Delta(n)$ in terms of $\mathbf{E}[D_n]$,
$\mu_n = \mathbf{E}[c_n]$, $\mathbf{E}[c_n^2]$, and $R(n, \mu_n)$. -/
theorem disjointDelta_eq_comp_moments {n : ℕ} (hn : 2 ≤ n) :
    disjointDelta n =
      (meanDegSq n - 5 * (n : ℝ)) + 2 + 9 * meanComp n + (meanComp n) ^ 2 -
        secondMomentComp n - deltaRem n (meanComp n) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have h1 : (0 : ℝ) < (n : ℝ) := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  rw [disjointDelta_def, meanEdge_eq, forestVar_edgeCount_eq, forestVar_compCount_eq,
    four_mul_sub_six_mul_sub_sq (n : ℝ) (meanComp n), add_div, mul_div_cancel_right₀ _ hden,
    ← deltaRem_def]
  ring

/-- Strict positivity $0 < R(n, \mu)$ of the remainder term for $n \ge 2$ and $\mu \ge 1$. -/
theorem deltaRem_pos {n : ℕ} {μ : ℝ} (hn : 2 ≤ n) (hμ1 : 1 ≤ μ) :
    0 < deltaRem n μ := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [deltaRem_def]
  refine div_pos ?_ ?_
  · have hq : 6 ≤ 4 * μ ^ 2 + 4 * μ - 2 := by nlinarith
    have hmul :=
      mul_le_mul_of_nonneg_left hn_real (show (0 : ℝ) ≤ 4 * μ ^ 2 + 4 * μ - 2 by linarith)
    nlinarith
  · have h1 : (0 : ℝ) < (n : ℝ) := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity

/-- Upper bound $R(n, \mu) \le 22 / (n - 1)$ for $n \ge 2$ and $1 \le \mu \le 2$. -/
theorem deltaRem_le {n : ℕ} {μ : ℝ} (hn : 2 ≤ n) (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2) :
    deltaRem n μ ≤ 22 / ((n : ℝ) - 1) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [deltaRem_def]
  have hnum : (4 * μ ^ 2 + 4 * μ - 2) * (n : ℝ) - 6 * μ ^ 2 ≤ 22 * (n : ℝ) := by
    have hmul :=
      mul_le_mul_of_nonneg_right (show 4 * μ ^ 2 + 4 * μ - 2 ≤ 22 by nlinarith) hn0.le
    nlinarith
  calc
    ((4 * μ ^ 2 + 4 * μ - 2) * (n : ℝ) - 6 * μ ^ 2) / ((n : ℝ) * ((n : ℝ) - 1))
        ≤ (22 * (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
    _ = 22 / ((n : ℝ) - 1) := by field_simp

/-- Two-sided enclosure $0 < R(n, \mu) \le 22 / (n - 1)$ for $n \ge 4$ and $1 \le \mu \le 2$. -/
theorem deltaRem_pos_and_le {n : ℕ} {μ : ℝ} (hn : 4 ≤ n) (hμ1 : 1 ≤ μ) (hμ2 : μ ≤ 2) :
    0 < deltaRem n μ ∧ deltaRem n μ ≤ 22 / ((n : ℝ) - 1) :=
  ⟨deltaRem_pos (by omega) hμ1, deltaRem_le (by omega) hμ1 hμ2⟩

/-- Combined statement of the exact disjoint-orbit reduction for every $n \ge 4$. -/
theorem disjoint_orbit_reduction {n : ℕ} (hn : 4 ≤ n) :
    (DisOrbitIneq n ↔ 0 ≤ disjointDelta n) ∧
      (disForestCount n * forestCount n = (edgeForestCount n) ^ 2 ↔ disjointDelta n = 0) ∧
      (disjointDelta n =
        (meanDegSq n - 5 * (n : ℝ)) + 2 + 9 * meanComp n + (meanComp n) ^ 2 -
          secondMomentComp n - deltaRem n (meanComp n)) ∧
      (∀ μ : ℝ, 1 ≤ μ → μ ≤ 2 → 0 < deltaRem n μ ∧ deltaRem n μ ≤ 22 / ((n : ℝ) - 1)) :=
  ⟨disOrbitIneq_iff_disjointDelta_nonneg hn,
    disOrbit_eq_iff_disjointDelta_eq_zero hn,
    disjointDelta_eq_comp_moments (by omega),
    fun _ hμ1 hμ2 ↦ deltaRem_pos_and_le hn hμ1 hμ2⟩

end Papers.arxiv_2609_26134
