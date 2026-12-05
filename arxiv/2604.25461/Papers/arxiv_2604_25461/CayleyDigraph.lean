module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2604_25461.CharacterPrelims
public import Papers.arxiv_2604_25461.Defs

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cayley Digraph Interpretation of Cyclotomic Numbers of Order $q - 1$

This module formalizes Section 4 of Kudo–Nogata (`arXiv:2604.25461`), expressing the cyclotomic
numbers $(a, b)_{q - 1}$ over $\mathbb{F}_{q^r} / \mathbb{F}_q$ via walk counts and adjacency
matrix powers of the directed Cayley graph $\Gamma_q$ on $\mathbb{F}_q^\times \times
\mathbb{F}_q^\times$, together with the explicit $q = 5, r = 6$ computation and the
$\lceil k / 2 \rceil$ adjacency criteria, all under standard Lean axioms.

## Main declarations

* `walkCount`, `cayleyStepSet`, `cayleyDigraph`, `cayleyAdjMatrix`, `cayleyAdjMatrixIndexed`:
  the walk-counting function $W_{u,v}(q, r)$, generating set $\Omega_q$, directed Cayley graph
  $\Gamma_q$ on $K^\times \times K^\times$, and its adjacency matrix $A_q$.
* `walkCount_eq_adjMatrix_pow`, `walkCount_eq_indexed_adjMatrix_pow`: equality
  $W_{u,v}(q, r) = (A_q^r)_{\nu(1,1),\nu(u,v)}$.
* `mul_walkCount_eq_character_sum`, `mul_cyclotomicNumber_eq_walkCount_int`,
  `cyclotomicNumber_eq_walkCount_formula`, `cyclotomicNumber_eq_walkCount_formula_add_sign`,
  `cyclotomicNumber_eq_adjMatrix_pow_formula`: exact character-sum, walk-count, and adjacency-power
  formulas for $(a, b)_{q - 1}$.
* `q5VertexEquiv`, `q5PaperMatrix`, `q5_cayleyAdjMatrixIndexed_eq_paperMatrix`,
  `q5_paperMatrix_pow_six_zero_zero`, `q5_paperMatrix_pow_six_zero_one`,
  `q5_r6_cyclotomicNumber_formula`, `q5_r6_cyclotomicNumber_zero_zero`,
  `q5_r6_cyclotomicNumber_zero_one`: explicit $16 \times 16$ matrix verification for $q = 5$ and
  exact evaluations $(0, 0)_4 = 932$, $(0, 1)_4 = 980$ at $r = 6$.
* `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_odd_finrank`,
  `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_odd_card`,
  `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_even_card`,
  `rem_half_k_adjacency_rhs_odd_card_nonpos`, `rem_half_k_adjacency_rhs_odd_card_neg`,
  `rem_half_k_adjacency_rhs_even_card_neg`, `rem_half_k_adjacency_rhs_eq_zero_of_card_three`:
  adjacency-power reformulations of $(a, b)_{q - 1} \le \lceil k / 2 \rceil$ and sign analysis.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`, Section 4):
  * `\label{def:Wuv-cayley}`: `walkCount`, `cayleyStepSet`, `cayleyDigraph`, `cayleyAdjMatrix`,
    `cayleyAdjMatrixIndexed`.
  * `\label{lem:Wuv-adjacency}`: `walkCount_eq_adjMatrix_pow`, `walkCount_eq_indexed_adjMatrix_pow`.
  * `\label{prop:general-order-qminus1-graph}`, and Theorem 1.4 (2):
    `mul_walkCount_eq_character_sum`, `mul_cyclotomicNumber_eq_walkCount_int`,
    `cyclotomicNumber_eq_walkCount_formula`, `cyclotomicNumber_eq_walkCount_formula_add_sign`,
    `cyclotomicNumber_eq_adjMatrix_pow_formula`.
  * `\label{exam:q5-adjacency-general}`: `q5VertexEquiv`, `q5PaperMatrix`,
    `q5_cayleyAdjMatrixIndexed_eq_paperMatrix`, `q5_paperMatrix_pow_six_zero_zero`,
    `q5_paperMatrix_pow_six_zero_one`, `q5_r6_cyclotomicNumber_formula`,
    `q5_r6_cyclotomicNumber_zero_zero`, `q5_r6_cyclotomicNumber_zero_one`.
  * `\label{rem:half-k-adjacency-criterion}`:
    `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_odd_finrank`,
    `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_odd_card`,
    `cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_even_card`,
    `rem_half_k_adjacency_rhs_odd_card_nonpos`, `rem_half_k_adjacency_rhs_odd_card_neg`,
    `rem_half_k_adjacency_rhs_even_card_neg`, `rem_half_k_adjacency_rhs_eq_zero_of_card_three`,
    `cyclotomicNumber_le_ceil_half_of_even_finrank_of_card_ne_two`.

## Formalization Notes

* In `\label{rem:half-k-adjacency-criterion}` (`main.tex:851`), the paper remarks that for even
  $r$ and $q \neq 2$, the right-hand sides of (2) and (3) are "negative". At $q = 3$ and any even
  $r$, the right-hand side of (2) is identically $0$ rather than strictly negative (proved in
  `rem_half_k_adjacency_rhs_eq_zero_of_card_three`); it is nonpositive for all $q \neq 2$ and
  strictly negative for $q \ge 4$, so the nonnegativity of the walk count still makes the
  inequality hold automatically.
-/

public section

namespace Papers.arxiv_2604_25461

open scoped Finset Matrix

/-! ### 1. Walk Counts, Generating Set, Cayley Digraph, and Adjacency Matrix -/

section CayleyDefs

/-- The walk-counting number $W_{u,v}(q, r)$, counting $r$-tuples $(x_1, \dots, x_r) \in
(K \setminus \{0, 1\})^r$ with $\prod_t x_t = u$ and $\prod_t (1 - x_t) = v$. -/
noncomputable def walkCount (K : Type*) [Field K] [Fintype K] (u v : Kˣ) (r : ℕ) : ℕ :=
  let _ := Classical.decEq K
  #(Finset.univ.filter fun x : Fin r → K ↦
    (∀ t : Fin r, x t ≠ 0 ∧ x t ≠ 1) ∧
    (∏ t : Fin r, x t = (u : K)) ∧
    (∏ t : Fin r, (1 - x t) = (v : K)))

/-- Definitional unfolding of `walkCount`. -/
theorem walkCount_def (K : Type*) [Field K] [Fintype K] (u v : Kˣ) (r : ℕ) :
    walkCount K u v r =
      let _ := Classical.decEq K
      #(Finset.univ.filter fun x : Fin r → K ↦
        (∀ t : Fin r, x t ≠ 0 ∧ x t ≠ 1) ∧
        (∏ t : Fin r, x t = (u : K)) ∧
        (∏ t : Fin r, (1 - x t) = (v : K))) := by rfl

/-- Filter-cardinality characterization of `walkCount`, independent of `DecidablePred`. -/
theorem walkCount_eq_card_filter (K : Type*) [Field K] [Fintype K] (u v : Kˣ) (r : ℕ)
    [DecidablePred fun x : Fin r → K ↦
      (∀ t : Fin r, x t ≠ 0 ∧ x t ≠ 1) ∧
      (∏ t : Fin r, x t = (u : K)) ∧
      (∏ t : Fin r, (1 - x t) = (v : K))] :
    walkCount K u v r =
      #(Finset.univ.filter fun x : Fin r → K ↦
        (∀ t : Fin r, x t ≠ 0 ∧ x t ≠ 1) ∧
        (∏ t : Fin r, x t = (u : K)) ∧
        (∏ t : Fin r, (1 - x t) = (v : K))) := by
  rw [walkCount_def]
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- The Cayley generating set $\Omega_q := \{(x, 1 - x) \mid x \in K \setminus \{0, 1\}\}
\subseteq K^\times \times K^\times$. -/
noncomputable def cayleyStepSet (K : Type*) [Field K] [Fintype K] : Finset (Kˣ × Kˣ) :=
  let _ := Classical.decEq K
  Finset.univ.filter fun s : Kˣ × Kˣ ↦ (s.1 : K) + (s.2 : K) = 1

/-- Definitional unfolding of `cayleyStepSet`. -/
theorem cayleyStepSet_def (K : Type*) [Field K] [Fintype K] :
    cayleyStepSet K =
      let _ := Classical.decEq K
      Finset.univ.filter fun s : Kˣ × Kˣ ↦ (s.1 : K) + (s.2 : K) = 1 := by rfl

/-- Membership criterion for `cayleyStepSet`: $(s_1, s_2) \in \Omega_q$ iff $s_1 + s_2 = 1$. -/
@[simp, grind =]
theorem mem_cayleyStepSet {K : Type*} [Field K] [Fintype K] {s : Kˣ × Kˣ} :
    s ∈ cayleyStepSet K ↔ (s.1 : K) + (s.2 : K) = 1 := by
  rw [cayleyStepSet_def]; simp

/-- Explicit parametric membership characterization of `cayleyStepSet`. -/
theorem mem_cayleyStepSet_iff_exists {K : Type*} [Field K] [Fintype K] {s : Kˣ × Kˣ} :
    s ∈ cayleyStepSet K ↔
      ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ (s.1 : K) = x ∧ (s.2 : K) = 1 - x := by
  rw [mem_cayleyStepSet]
  constructor
  · intro h
    refine ⟨(s.1 : K), s.1.ne_zero, ?_, rfl, eq_sub_of_add_eq' h⟩
    intro h1
    rw [h1] at h
    exact s.2.ne_zero (add_left_cancel (h.trans (add_zero (1 : K)).symm))
  · rintro ⟨x, _, _, h1, h2⟩
    rw [h1, h2, add_sub_cancel]

/-- The directed Cayley graph $\Gamma_q$ on $K^\times \times K^\times$ with generating set
$\Omega_q = \{(s_1, s_2) \in K^\times \times K^\times \mid s_1 + s_2 = 1\}$, realized via the
canonical `Digraph.cayley` carrier. -/
def cayleyDigraph (K : Type*) [Field K] : Digraph (Kˣ × Kˣ) :=
  Digraph.cayley (Kˣ × Kˣ) {s : Kˣ × Kˣ | (s.1 : K) + (s.2 : K) = 1}

/-- Definitional unfolding of `cayleyDigraph`. -/
theorem cayleyDigraph_def (K : Type*) [Field K] :
    cayleyDigraph K = Digraph.cayley (Kˣ × Kˣ) {s : Kˣ × Kˣ | (s.1 : K) + (s.2 : K) = 1} := by
  rfl

/-- Over a finite field $K$, `cayleyDigraph K` equals `Digraph.cayley` on `cayleyStepSet K`. -/
theorem cayleyDigraph_eq_cayley_cayleyStepSet (K : Type*) [Field K] [Fintype K] :
    cayleyDigraph K = Digraph.cayley (Kˣ × Kˣ) (cayleyStepSet K : Set (Kˣ × Kˣ)) := by
  rw [cayleyDigraph_def]
  congr 1
  ext s
  simp

/-- Quotient-sum characterization of adjacency in `cayleyDigraph`: $g \to h$ iff
$g_1^{-1} h_1 + g_2^{-1} h_2 = 1$ in $K$. -/
@[simp, grind =]
theorem cayleyDigraph_adj_iff_add_eq_one {K : Type*} [Field K] {g h : Kˣ × Kˣ} :
    (cayleyDigraph K).Adj g h ↔
      ((g.1⁻¹ * h.1 : Kˣ) : K) + ((g.2⁻¹ * h.2 : Kˣ) : K) = 1 := by
  rw [cayleyDigraph_def, Digraph.cayley_adj]
  rfl

/-- Parametric adjacency characterization of `cayleyDigraph`: $g \to h$ iff
$h = (g_1 x, g_2 (1 - x))$ for some $x \in K \setminus \{0, 1\}$. -/
theorem cayleyDigraph_adj {K : Type*} [Field K] {g h : Kˣ × Kˣ} :
    (cayleyDigraph K).Adj g h ↔
      ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ (h.1 : K) = (g.1 : K) * x ∧ (h.2 : K) = (g.2 : K) * (1 - x) := by
  rw [cayleyDigraph_adj_iff_add_eq_one]
  constructor
  · intro hadd
    refine ⟨((g.1⁻¹ * h.1 : Kˣ) : K), (g.1⁻¹ * h.1).ne_zero, ?_, ?_, ?_⟩
    · intro h1
      rw [h1] at hadd
      exact (g.2⁻¹ * h.2).ne_zero (add_left_cancel (hadd.trans (add_zero (1 : K)).symm))
    · rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    · have h2 : 1 - ((g.1⁻¹ * h.1 : Kˣ) : K) = ((g.2⁻¹ * h.2 : Kˣ) : K) :=
        (eq_sub_of_add_eq' hadd).symm
      rw [h2, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨x, _, _, h1, h2⟩
    have h1' : ((g.1⁻¹ * h.1 : Kˣ) : K) = x := by
      rw [Units.val_mul, h1, ← mul_assoc, Units.inv_mul, one_mul]
    have h2' : ((g.2⁻¹ * h.2 : Kˣ) : K) = 1 - x := by
      rw [Units.val_mul, h2, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1', h2', add_sub_cancel]

/-- Cayley-step characterization of adjacency in `cayleyDigraph`: $g \to h$ iff
$h = g s$ for some $s \in \Omega_q$. -/
theorem cayleyDigraph_adj_iff_exists_mem_cayleyStepSet {K : Type*} [Field K] [Fintype K]
    {g h : Kˣ × Kˣ} :
    (cayleyDigraph K).Adj g h ↔ ∃ s ∈ cayleyStepSet K, h = g * s := by
  rw [cayleyDigraph_adj_iff_add_eq_one]
  constructor
  · intro hadd
    refine ⟨(g.1⁻¹ * h.1, g.2⁻¹ * h.2), mem_cayleyStepSet.mpr hadd, ?_⟩
    exact Prod.ext (mul_inv_cancel_left g.1 h.1).symm (mul_inv_cancel_left g.2 h.2).symm
  · rintro ⟨s, hs, rfl⟩
    simpa [Prod.fst_mul, Prod.snd_mul] using mem_cayleyStepSet.mp hs

/-- The $\mathbb{N}$-valued adjacency matrix of `cayleyDigraph K` indexed by $K^\times \times
K^\times$. -/
noncomputable def cayleyAdjMatrix (K : Type*) [Field K] : Matrix (Kˣ × Kˣ) (Kˣ × Kˣ) ℕ :=
  (cayleyDigraph K).adjMatrix ℕ

/-- Definitional unfolding of `cayleyAdjMatrix`. -/
theorem cayleyAdjMatrix_def (K : Type*) [Field K] :
    cayleyAdjMatrix K = (cayleyDigraph K).adjMatrix ℕ := by rfl

/-- Entry evaluation of `cayleyAdjMatrix`. -/
theorem cayleyAdjMatrix_apply {K : Type*} [Field K] (g h : Kˣ × Kˣ)
    [Decidable ((cayleyDigraph K).Adj g h)] :
    cayleyAdjMatrix K g h = if (cayleyDigraph K).Adj g h then 1 else 0 := by
  rw [cayleyAdjMatrix_def]
  split_ifs with hadj
  · exact Digraph.adjMatrix_apply_of_adj hadj
  · exact Digraph.adjMatrix_apply_of_not_adj hadj

/-- Entry of `cayleyAdjMatrix` on an adjacent pair. -/
theorem cayleyAdjMatrix_apply_of_adj {K : Type*} [Field K] {g h : Kˣ × Kˣ}
    (hadj : (cayleyDigraph K).Adj g h) :
    cayleyAdjMatrix K g h = 1 :=
  Digraph.adjMatrix_apply_of_adj hadj

/-- Entry of `cayleyAdjMatrix` on a non-adjacent pair. -/
theorem cayleyAdjMatrix_apply_of_not_adj {K : Type*} [Field K] {g h : Kˣ × Kˣ}
    (hadj : ¬ (cayleyDigraph K).Adj g h) :
    cayleyAdjMatrix K g h = 0 :=
  Digraph.adjMatrix_apply_of_not_adj hadj

/-- The adjacency matrix of `cayleyDigraph K` reindexed along a vertex bijection
$\nu : K^\times \times K^\times \simeq \iota$. -/
noncomputable def cayleyAdjMatrixIndexed {K ι : Type*} [Field K] (ν : Kˣ × Kˣ ≃ ι) :
    Matrix ι ι ℕ :=
  (cayleyAdjMatrix K).submatrix ν.symm ν.symm

/-- Definitional unfolding of `cayleyAdjMatrixIndexed`. -/
theorem cayleyAdjMatrixIndexed_def {K ι : Type*} [Field K] (ν : Kˣ × Kˣ ≃ ι) :
    cayleyAdjMatrixIndexed ν = (cayleyAdjMatrix K).submatrix ν.symm ν.symm := by rfl

/-- Entry evaluation of `cayleyAdjMatrixIndexed`. -/
@[simp, grind =]
theorem cayleyAdjMatrixIndexed_apply {K ι : Type*} [Field K] (ν : Kˣ × Kˣ ≃ ι) (i j : ι) :
    cayleyAdjMatrixIndexed ν i j = cayleyAdjMatrix K (ν.symm i) (ν.symm j) := by rfl

/-- Powers of `cayleyAdjMatrixIndexed` are obtained by reindexing powers of `cayleyAdjMatrix`. -/
theorem cayleyAdjMatrixIndexed_pow {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] (ν : Kˣ × Kˣ ≃ ι) (r : ℕ) :
    cayleyAdjMatrixIndexed ν ^ r = (cayleyAdjMatrix K ^ r).submatrix ν.symm ν.symm := by
  induction r with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ, pow_succ, ih, cayleyAdjMatrixIndexed_def,
      Matrix.submatrix_mul_equiv (cayleyAdjMatrix K ^ r) (cayleyAdjMatrix K) ν.symm ν.symm ν.symm]

end CayleyDefs

/-! ### 2. Walk Counts via Powers of the Adjacency Matrix -/

section WalkCountAdjacency

private lemma walkCount_eq_adjMatrix_pow_aux {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (r : ℕ) :
    ∀ u v : Kˣ, walkCount K u v r = (cayleyAdjMatrix K ^ r) (1, 1) (u, v) := by
  induction r with
  | zero =>
    intro u v
    rw [walkCount_eq_card_filter, pow_zero, Matrix.one_apply]
    by_cases h : ((1 : Kˣ), (1 : Kˣ)) = (u, v)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim]
      have hfilt : (Finset.univ.filter fun x : Fin 0 → K ↦
          (∀ t : Fin 0, x t ≠ 0 ∧ x t ≠ 1) ∧
          (∏ t : Fin 0, x t = ((1 : Kˣ) : K)) ∧
          (∏ t : Fin 0, (1 - x t) = ((1 : Kˣ) : K))) = Finset.univ := by
        ext x; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]
      have hfilt : (Finset.univ.filter fun x : Fin 0 → K ↦
          (∀ t : Fin 0, x t ≠ 0 ∧ x t ≠ 1) ∧
          (∏ t : Fin 0, x t = (u : K)) ∧
          (∏ t : Fin 0, (1 - x t) = (v : K))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ ⟨_, hu, hv⟩
        simp only [Finset.univ_eq_empty, Finset.prod_empty] at hu hv
        exact h (Prod.ext (Units.ext hu) (Units.ext hv))
      rw [hfilt, Finset.card_empty]
  | succ r ih =>
    classical
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    have hsum : ∑ g : Kˣ × Kˣ, (cayleyAdjMatrix K ^ r) (1, 1) g * cayleyAdjMatrix K g (u, v) =
        ∑ g ∈ Finset.univ.filter (fun g : Kˣ × Kˣ ↦ (cayleyDigraph K).Adj g (u, v)),
          walkCount K g.1 g.2 r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← ih g.1 g.2, cayleyAdjMatrix_apply]
      split_ifs <;> simp
    rw [hsum, walkCount_eq_card_filter]
    let valid (w₁ w₂ : Kˣ) (n : ℕ) : Finset (Fin n → K) :=
      Finset.univ.filter fun x : Fin n → K ↦
        (∀ t : Fin n, x t ≠ 0 ∧ x t ≠ 1) ∧
        (∏ t : Fin n, x t = (w₁ : K)) ∧
        (∏ t : Fin n, (1 - x t) = (w₂ : K))
    let adjIn : Finset (Kˣ × Kˣ) :=
      Finset.univ.filter fun g : Kˣ × Kˣ ↦ (cayleyDigraph K).Adj g (u, v)
    have hsigma : ∑ g ∈ adjIn, walkCount K g.1 g.2 r = #(adjIn.sigma fun g ↦ valid g.1 g.2 r) := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun g _ ↦ walkCount_eq_card_filter K g.1 g.2 r
    rw [hsigma]
    have hprod_ne : ∀ {x : Fin (r + 1) → K}, x ∈ valid u v (r + 1) →
        (∏ t : Fin r, x t.castSucc) ≠ 0 ∧ (∏ t : Fin r, (1 - x t.castSucc)) ≠ 0 := by
      intro x hx
      have hne := (Finset.mem_filter.mp hx).2.1
      exact ⟨Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hne t.castSucc).1,
        Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (hne t.castSucc).2.symm⟩
    refine Finset.card_bij
      (fun x hx ↦
        ⟨(Units.mk0 (∏ t : Fin r, x t.castSucc) (hprod_ne hx).1,
          Units.mk0 (∏ t : Fin r, (1 - x t.castSucc)) (hprod_ne hx).2),
         fun t : Fin r ↦ x t.castSucc⟩)
      (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun p hp ↦ ?_)
    · rw [Finset.mem_sigma]
      have hx' := (Finset.mem_filter.mp hx).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ hx'.1 t.castSucc, rfl, rfl⟩⟩
      rw [cayleyDigraph_adj]
      refine ⟨x (Fin.last r), (hx'.1 (Fin.last r)).1, (hx'.1 (Fin.last r)).2, ?_, ?_⟩
      · simpa [Fin.prod_univ_castSucc] using hx'.2.1.symm
      · simpa [Fin.prod_univ_castSucc] using hx'.2.2.symm
    · have hinit : ∀ t : Fin r, x t.castSucc = y t.castSucc := by
        have h2 := eq_of_heq (Sigma.mk.inj hxy).2
        exact fun t ↦ congrFun h2 t
      have hxprod : (∏ t : Fin r, x t.castSucc) * x (Fin.last r) = (u : K) := by
        simpa [Fin.prod_univ_castSucc] using (Finset.mem_filter.mp hx).2.2.1
      have hyprod : (∏ t : Fin r, x t.castSucc) * y (Fin.last r) = (u : K) := by
        have hy' := (Finset.mem_filter.mp hy).2.2.1
        rw [Fin.prod_univ_castSucc] at hy'
        simpa [hinit] using hy'
      have hlast : x (Fin.last r) = y (Fin.last r) :=
        mul_left_cancel₀ (hprod_ne hx).1 (hxprod.trans hyprod.symm)
      funext t
      exact Fin.lastCases hlast hinit t
    · rw [Finset.mem_sigma] at hp
      obtain ⟨⟨g₁, g₂⟩, init⟩ := p
      obtain ⟨hg_adj, hinit⟩ := hp
      rw [Finset.mem_filter] at hg_adj hinit
      obtain ⟨z, hz0, hz1, hu_eq, hv_eq⟩ := cayleyDigraph_adj.mp hg_adj.2
      let x : Fin (r + 1) → K := Fin.snoc init z
      have hx_mem : x ∈ valid u v (r + 1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro t
          refine Fin.lastCases ?_ (fun i ↦ ?_) t
          · simpa [x] using And.intro hz0 hz1
          · simpa [x] using hinit.2.1 i
        · rw [Fin.prod_univ_castSucc]
          have h1 : ∏ i : Fin r, x i.castSucc = (g₁ : K) := by
            simpa [x] using hinit.2.2.1
          rw [h1, show x (Fin.last r) = z by simp [x], hu_eq]
        · rw [Fin.prod_univ_castSucc]
          have h2 : ∏ i : Fin r, (1 - x i.castSucc) = (g₂ : K) := by
            simpa [x] using hinit.2.2.2
          rw [h2, show x (Fin.last r) = z by simp [x], hv_eq]
      refine ⟨x, hx_mem, ?_⟩
      refine Sigma.ext ?_ (heq_of_eq (funext fun t ↦ by simp [x]))
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · simpa [x] using hinit.2.2.1
      · simpa [x] using hinit.2.2.2

/-- Walk counts $W_{u,v}(q, r)$ coincide with the $((1, 1), (u, v))$ entry of the $r$-th power
of `cayleyAdjMatrix K`. -/
theorem walkCount_eq_adjMatrix_pow {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (u v : Kˣ) (r : ℕ) :
    walkCount K u v r = (cayleyAdjMatrix K ^ r) (1, 1) (u, v) :=
  walkCount_eq_adjMatrix_pow_aux r u v

/-- Walk counts $W_{u,v}(q, r)$ coincide with the $(\nu(1, 1), \nu(u, v))$ entry of the $r$-th
power of `cayleyAdjMatrixIndexed ν` for any vertex bijection $\nu : K^\times \times K^\times
\simeq \iota$. -/
theorem walkCount_eq_indexed_adjMatrix_pow {K ι : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] (ν : Kˣ × Kˣ ≃ ι) (u v : Kˣ) (r : ℕ) :
    walkCount K u v r = (cayleyAdjMatrixIndexed ν ^ r) (ν (1, 1)) (ν (u, v)) := by
  classical
  rw [cayleyAdjMatrixIndexed_pow, Matrix.submatrix_apply, ν.symm_apply_apply, ν.symm_apply_apply,
    walkCount_eq_adjMatrix_pow]

end WalkCountAdjacency

/-! ### 3. Character-Sum, Walk-Count, and Adjacency-Power Formulas for $(a, b)_{q-1}$ -/

section WalkCountFormula

private lemma jacobiSum_eq_mul_shiftedJacobiSum {K : Type*} [Field K] [Fintype K]
    (χ ψ : MulChar K ℂ) :
    jacobiSum χ ψ = χ (-1) * shiftedJacobiSum χ ψ := by
  rw [shiftedJacobiSum_eq_mul_jacobiSum, ← mul_assoc, ← map_mul, neg_one_mul, neg_neg, map_one,
    one_mul]

/-- Character-sum identity for walk counts:
$(|K| - 1)^2 W_{u,v}(q, r) = \sum_{\chi, \psi} \chi((-1)^r u^{-1}) \psi(v^{-1})
J_K(\chi, \psi)^r$. -/
theorem mul_walkCount_eq_character_sum {K : Type*} [Field K] [Fintype K]
    (u v : Kˣ) (r : ℕ) :
    ((Fintype.card K : ℂ) - 1) ^ 2 * (walkCount K u v r : ℂ) =
      ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
        χ ((((-1 : Kˣ) ^ r * u⁻¹ : Kˣ) : K)) * ψ ((v⁻¹ : Kˣ) : K) *
          shiftedJacobiSum χ ψ ^ r := by
  classical
  rw [walkCount_eq_card_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have hauto : ∀ x : Fin r → K,
      ((∀ t : Fin r, x t ≠ 0 ∧ x t ≠ 1) ∧
        (∏ t : Fin r, x t = (u : K)) ∧ (∏ t : Fin r, (1 - x t) = (v : K))) ↔
      ((∏ t : Fin r, x t = (u : K)) ∧ (∏ t : Fin r, (1 - x t) = (v : K))) := by
    intro x
    refine ⟨fun h ↦ h.2, fun ⟨hu, hv⟩ ↦ ⟨fun t ↦ ⟨?_, ?_⟩, hu, hv⟩⟩
    · intro ht0
      have h0 : ∏ i : Fin r, x i = 0 := Finset.prod_eq_zero (Finset.mem_univ t) ht0
      exact u.ne_zero (hu.symm.trans h0)
    · intro ht1
      have h0 : ∏ i : Fin r, (1 - x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) (sub_eq_zero.mpr ht1.symm)
      exact v.ne_zero (hv.symm.trans h0)
  trans ∑ x : Fin r → K, ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
      χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) * ∏ t : Fin r, (χ (x t) * ψ (1 - x t))
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hprod :
        ((Fintype.card K : ℂ) - 1) ^ 2 *
            ((if (∀ t : Fin r, x t ≠ 0 ∧ x t ≠ 1) ∧
                (∏ t : Fin r, x t = (u : K)) ∧ (∏ t : Fin r, (1 - x t) = (v : K))
              then (1 : ℕ) else 0 : ℕ) : ℂ) =
          (if ∏ t : Fin r, x t = (u : K) then (Fintype.card K : ℂ) - 1 else 0) *
            (if ∏ t : Fin r, (1 - x t) = (v : K) then (Fintype.card K : ℂ) - 1 else 0) := by
      simp only [hauto x]
      split_ifs <;> simp_all [sq]
    rw [hprod, ← sum_mulChar_mul_inv_unit_eq_ite (∏ t : Fin r, x t) u,
      ← sum_mulChar_mul_inv_unit_eq_ite (∏ t : Fin r, (1 - x t)) v, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [← Finset.mul_sum, ← Fintype.sum_pow (fun y : K ↦ χ y * ψ (1 - y)) r]
    change χ ((u⁻¹ : Kˣ) : K) * ψ ((v⁻¹ : Kˣ) : K) * jacobiSum χ ψ ^ r = _
    rw [jacobiSum_eq_mul_shiftedJacobiSum, mul_pow]
    have hneg : χ ((((-1 : Kˣ) ^ r * u⁻¹ : Kˣ) : K)) = χ (-1) ^ r * χ ((u⁻¹ : Kˣ) : K) := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_mul, map_pow]
    rw [hneg]
    ring

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Cleared-denominator integer identity linking $(a, b)_{|K|-1}$ to the walk count
$W_{(-1)^r \mathrm{N}(\omega)^a, \mathrm{N}(\omega)^b}(q, r)$. -/
theorem mul_cyclotomicNumber_eq_walkCount_int {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    ((Fintype.card K : ℤ) - 1) ^ 2 * (cyclotomicNumber ω (Fintype.card K - 1) a b : ℤ) =
      (Fintype.card K : ℤ) ^ Module.finrank K L - 2 +
        (-1 : ℤ) ^ (Module.finrank K L - 1) *
          (((Fintype.card K : ℤ) - 1) ^ 2 *
            (walkCount K ((-1 : Kˣ) ^ Module.finrank K L * normGen K ω ^ a) (normGen K ω ^ b)
              (Module.finrank K L) : ℤ) -
            ((Fintype.card K : ℤ) - 2) ^ Module.finrank K L) := by
  set r : ℕ := Module.finrank K L
  set u₀ : Kˣ := normGen K ω ^ a
  set v₀ : Kˣ := normGen K ω ^ b
  have hunit : (-1 : Kˣ) ^ r * ((-1 : Kˣ) ^ r * u₀)⁻¹ = u₀⁻¹ := by
    rw [mul_inv, mul_left_comm, inv_mul_cancel_left]
  have hW : ((Fintype.card K : ℂ) - 1) ^ 2 * (walkCount K ((-1 : Kˣ) ^ r * u₀) v₀ r : ℂ) =
      ∑ χ ∈ mulCharFinset K, ∑ ψ ∈ mulCharFinset K,
        χ ((u₀⁻¹ : Kˣ) : K) * ψ ((v₀⁻¹ : Kˣ) : K) * shiftedJacobiSum χ ψ ^ r := by
    simpa [hunit] using mul_walkCount_eq_character_sum ((-1 : Kˣ) ^ r * u₀) v₀ r
  have hC : ((Fintype.card K : ℂ) - 1) ^ 2 * (cyclotomicNumber ω (Fintype.card K - 1) a b : ℂ) =
      (Fintype.card K : ℂ) ^ r - 2 +
        (-1 : ℂ) ^ (r - 1) *
          (((Fintype.card K : ℂ) - 1) ^ 2 * (walkCount K ((-1 : Kˣ) ^ r * u₀) v₀ r : ℂ) -
            ((Fintype.card K : ℂ) - 2) ^ r) := by
    rw [mul_cyclotomicNumber_eq_character_sum hω a b, sum_weighted_shiftedJacobiSum_normLift u₀ v₀,
      hW]
  exact Int.cast_injective (α := ℂ) (by push_cast; exact hC)

/-- Exact rational walk-count formula for $(a, b)_{|K|-1}$ in $L / K$. -/
theorem cyclotomicNumber_eq_walkCount_formula {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L -
        (-1 : ℚ) ^ (Module.finrank K L - 1) *
          ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L - 2) /
        ((Fintype.card K : ℚ) - 1) ^ 2 +
      (-1 : ℚ) ^ (Module.finrank K L - 1) *
        (walkCount K ((-1 : Kˣ) ^ Module.finrank K L * normGen K ω ^ a) (normGen K ω ^ b)
          (Module.finrank K L) : ℚ) := by
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := by
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    exact sub_ne_zero.mpr (by exact_mod_cast h1.ne')
  have hint := congrArg (Int.cast (R := ℚ)) (mul_cyclotomicNumber_eq_walkCount_int (K := K) hω a b)
  push_cast at hint
  field_simp [hq1]
  linarith [hint]

/-- Sign-adjusted rational walk-count formula with numerator
$q^r + (-1)^r (q - 2)^r - 2$. -/
theorem cyclotomicNumber_eq_walkCount_formula_add_sign {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤)
    (a b : ℕ) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L +
        (-1 : ℚ) ^ Module.finrank K L *
          ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L - 2) /
        ((Fintype.card K : ℚ) - 1) ^ 2 +
      (-1 : ℚ) ^ (Module.finrank K L - 1) *
        (walkCount K ((-1 : Kˣ) ^ Module.finrank K L * normGen K ω ^ a) (normGen K ω ^ b)
          (Module.finrank K L) : ℚ) := by
  have hr : 1 ≤ Module.finrank K L := Module.finrank_pos
  have hsign : (-1 : ℚ) ^ Module.finrank K L = -(-1 : ℚ) ^ (Module.finrank K L - 1) := by
    conv_lhs => rw [show Module.finrank K L = Module.finrank K L - 1 + 1 by omega]
    rw [pow_succ]; ring
  rw [cyclotomicNumber_eq_walkCount_formula hω a b, hsign]
  ring

/-- Exact rational adjacency-matrix-power formula for $(a, b)_{|K|-1}$ under any vertex indexing
$\nu : K^\times \times K^\times \simeq \iota$. -/
theorem cyclotomicNumber_eq_adjMatrix_pow_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Kˣ × Kˣ ≃ ι) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L -
        (-1 : ℚ) ^ (Module.finrank K L - 1) *
          ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L - 2) /
        ((Fintype.card K : ℚ) - 1) ^ 2 +
      (-1 : ℚ) ^ (Module.finrank K L - 1) *
        ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
          (ν (1, 1)) (ν ((-1 : Kˣ) ^ Module.finrank K L * normGen K ω ^ a, normGen K ω ^ b)) :
          ℚ) := by
  rw [cyclotomicNumber_eq_walkCount_formula hω a b, walkCount_eq_indexed_adjMatrix_pow ν]

end WalkCountFormula

/-! ### 4. Explicit $q = 5, r = 6$ Matrix Verification and Computation -/

section ExampleQ5

private lemma zmod5Unit_val_pos (u : (ZMod 5)ˣ) : 1 ≤ (u : ZMod 5).val := by
  have hne : (u : ZMod 5) ≠ 0 := by
    intro h0
    have h1 := congrArg (· * (u⁻¹ : (ZMod 5)ˣ).val) h0
    rw [zero_mul, Units.mul_inv] at h1
    exact absurd h1 (by decide)
  have hval : (u : ZMod 5).val ≠ 0 := fun h ↦ hne ((ZMod.val_eq_zero _).mp h)
  omega

private lemma zmod5Unit_val_lt (u : (ZMod 5)ˣ) : (u : ZMod 5).val < 5 :=
  ZMod.val_lt (u : ZMod 5)

/-- Explicit bijection between `Fin 4` and `(ZMod 5)ˣ` sending `k` to `k + 1`. -/
def q5UnitOfNat (k : ℕ) : (ZMod 5)ˣ :=
  match k with
  | 0 => ⟨1, 1, by decide, by decide⟩
  | 1 => ⟨2, 3, by decide, by decide⟩
  | 2 => ⟨3, 2, by decide, by decide⟩
  | _ => ⟨4, 4, by decide, by decide⟩

/-- Definitional unfolding of `q5UnitOfNat`. -/
theorem q5UnitOfNat_def (k : ℕ) :
    q5UnitOfNat k =
      match k with
      | 0 => ⟨1, 1, by decide, by decide⟩
      | 1 => ⟨2, 3, by decide, by decide⟩
      | 2 => ⟨3, 2, by decide, by decide⟩
      | _ => ⟨4, 4, by decide, by decide⟩ := by rfl

private lemma q5UnitOfNat_val {k : ℕ} (hk : k < 4) : (q5UnitOfNat k : ZMod 5).val = k + 1 := by
  match k with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 => omega

private lemma q5UnitOfNat_left_inv (u : (ZMod 5)ˣ) :
    q5UnitOfNat ((u : ZMod 5).val - 1) = u := by
  apply Units.ext
  have h1 := zmod5Unit_val_pos u
  have h2 := zmod5Unit_val_lt u
  apply ZMod.val_injective
  rw [q5UnitOfNat_val (by omega)]
  omega

/-- Vertex bijection $\nu : (\mathbb{Z}/5\mathbb{Z})^\times \times (\mathbb{Z}/5\mathbb{Z})^\times
\simeq \mathrm{Fin}\,16$ sending $(s, t)$ to $4(s - 1) + (t - 1)$ (0-indexed). -/
def q5VertexEquiv : (ZMod 5)ˣ × (ZMod 5)ˣ ≃ Fin 16 where
  toFun p :=
    ⟨4 * ((p.1 : ZMod 5).val - 1) + ((p.2 : ZMod 5).val - 1), by
      have := zmod5Unit_val_pos p.1; have := zmod5Unit_val_lt p.1
      have := zmod5Unit_val_pos p.2; have := zmod5Unit_val_lt p.2
      omega⟩
  invFun i := (q5UnitOfNat (i.val / 4), q5UnitOfNat (i.val % 4))
  left_inv p := by
    have h1 := zmod5Unit_val_pos p.1; have h2 := zmod5Unit_val_lt p.1
    have h3 := zmod5Unit_val_pos p.2; have h4 := zmod5Unit_val_lt p.2
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [show (4 * ((p.1 : ZMod 5).val - 1) + ((p.2 : ZMod 5).val - 1)) / 4 =
        (p.1 : ZMod 5).val - 1 by omega]
      exact q5UnitOfNat_left_inv p.1
    · dsimp only
      rw [show (4 * ((p.1 : ZMod 5).val - 1) + ((p.2 : ZMod 5).val - 1)) % 4 =
        (p.2 : ZMod 5).val - 1 by omega]
      exact q5UnitOfNat_left_inv p.2
  right_inv i := by
    ext
    dsimp only
    rw [q5UnitOfNat_val (by omega), q5UnitOfNat_val (by omega)]
    omega

/-- Explicit index evaluation of `q5VertexEquiv`. -/
@[simp, grind =]
theorem q5VertexEquiv_apply (p : (ZMod 5)ˣ × (ZMod 5)ˣ) :
    (q5VertexEquiv p).val = 4 * ((p.1 : ZMod 5).val - 1) + ((p.2 : ZMod 5).val - 1) := by rfl

/-- Explicit inverse evaluation of `q5VertexEquiv`. -/
@[simp, grind =]
theorem q5VertexEquiv_symm_apply (i : Fin 16) :
    q5VertexEquiv.symm i = (q5UnitOfNat (i.val / 4), q5UnitOfNat (i.val % 4)) := by rfl

/-- Explicit row list for the $16 \times 16$ binary adjacency matrix $A_5$ of $\Gamma_5$. -/
def q5PaperRow (i : Fin 16) : List ℕ :=
  match i.val with
  | 0  => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
  | 1  => [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1]
  | 2  => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
  | 3  => [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
  | 4  => [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]
  | 5  => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]
  | 6  => [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]
  | 7  => [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]
  | 8  => [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
  | 9  => [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
  | 10 => [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 11 => [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
  | 12 => [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 13 => [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 14 => [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]
  | 15 => [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | _  => []

/-- Definitional unfolding of `q5PaperRow`. -/
theorem q5PaperRow_def (i : Fin 16) :
    q5PaperRow i =
      match i.val with
      | 0  => [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
      | 1  => [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1]
      | 2  => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]
      | 3  => [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
      | 4  => [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]
      | 5  => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]
      | 6  => [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]
      | 7  => [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]
      | 8  => [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
      | 9  => [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
      | 10 => [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
      | 11 => [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
      | 12 => [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]
      | 13 => [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
      | 14 => [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0]
      | 15 => [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
      | _  => [] := by rfl

/-- The explicit $16 \times 16$ binary adjacency matrix $A_5$ for $\Gamma_5$. -/
def q5PaperMatrix : Matrix (Fin 16) (Fin 16) ℕ :=
  Matrix.of fun i j ↦ (q5PaperRow i).getD j.val 0

/-- Definitional unfolding of `q5PaperMatrix`. -/
theorem q5PaperMatrix_def :
    q5PaperMatrix = Matrix.of fun i j ↦ (q5PaperRow i).getD j.val 0 := by rfl

/-- Entry evaluation of `q5PaperMatrix`. -/
@[simp, grind =]
theorem q5PaperMatrix_apply (i j : Fin 16) :
    q5PaperMatrix i j = (q5PaperRow i).getD j.val 0 := by rfl

/-- The reindexed Cayley adjacency matrix for $\mathbb{F}_5$ equals `q5PaperMatrix`. -/
theorem q5_cayleyAdjMatrixIndexed_eq_paperMatrix :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    cayleyAdjMatrixIndexed q5VertexEquiv = q5PaperMatrix := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ext i j
  rw [cayleyAdjMatrixIndexed_apply, q5PaperMatrix_apply]
  have hiff := cayleyDigraph_adj_iff_add_eq_one (K := ZMod 5)
    (g := q5VertexEquiv.symm i) (h := q5VertexEquiv.symm j)
  have hdec : cayleyAdjMatrix (ZMod 5) (q5VertexEquiv.symm i) (q5VertexEquiv.symm j) =
      if (((q5VertexEquiv.symm i).1⁻¹ * (q5VertexEquiv.symm j).1 : (ZMod 5)ˣ) : ZMod 5) +
         (((q5VertexEquiv.symm i).2⁻¹ * (q5VertexEquiv.symm j).2 : (ZMod 5)ˣ) : ZMod 5) = 1
      then 1 else 0 := by
    split_ifs with h
    · exact cayleyAdjMatrix_apply_of_adj (hiff.mpr h)
    · exact cayleyAdjMatrix_apply_of_not_adj (fun hadj ↦ h (hiff.mp hadj))
  rw [hdec]
  clear hiff hdec
  revert i j
  decide

private lemma row_pow_succ_fin16 {M : Matrix (Fin 16) (Fin 16) ℕ} {k : ℕ} {v w : Fin 16 → ℕ}
    (hv : ∀ j : Fin 16, (M ^ k) 0 j = v j)
    (hstep : ∀ j : Fin 16, ∑ m : Fin 16, v m * M m j = w j) :
    ∀ j : Fin 16, (M ^ (k + 1)) 0 j = w j := by
  intro j
  rw [pow_succ, Matrix.mul_apply]
  simp_rw [hv]
  exact hstep j

private def q5Row0 : Fin 16 → ℕ := fun j ↦ if j = 0 then 1 else 0
private def q5Row1 : Fin 16 → ℕ :=
  fun j ↦ ([0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] : List ℕ).getD j.val 0
private def q5Row2 : Fin 16 → ℕ :=
  fun j ↦ ([0, 2, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1] : List ℕ).getD j.val 0
private def q5Row3 : Fin 16 → ℕ :=
  fun j ↦ ([0, 3, 3, 0, 3, 1, 3, 0, 3, 3, 0, 1, 0, 0, 1, 6] : List ℕ).getD j.val 0
private def q5Row4 : Fin 16 → ℕ :=
  fun j ↦ ([3, 0, 12, 6, 0, 12, 4, 4, 12, 4, 0, 4, 6, 4, 4, 6] : List ℕ).getD j.val 0
private def q5Row5 : Fin 16 → ℕ :=
  fun j ↦ ([20, 10, 10, 20, 10, 30, 10, 11, 10, 10, 11, 30, 20, 11, 30, 0] : List ℕ).getD j.val 0
private def q5Row6 : Fin 16 → ℕ :=
  fun j ↦ ([90, 42, 20, 31, 42, 20, 60, 60, 20, 60, 42, 60, 31, 60, 60, 31] : List ℕ).getD j.val 0

private lemma q5PaperMatrix_pow_six_row_zero (j : Fin 16) :
    (q5PaperMatrix ^ 6) 0 j = q5Row6 j := by
  have h0 : ∀ i : Fin 16, (q5PaperMatrix ^ 0) 0 i = q5Row0 i := by
    intro i; simp [q5Row0, Matrix.one_apply, eq_comm]
  have h1 := row_pow_succ_fin16 h0 (w := q5Row1) (by decide)
  have h2 := row_pow_succ_fin16 h1 (w := q5Row2) (by decide)
  have h3 := row_pow_succ_fin16 h2 (w := q5Row3) (by decide)
  have h4 := row_pow_succ_fin16 h3 (w := q5Row4) (by decide)
  have h5 := row_pow_succ_fin16 h4 (w := q5Row5) (by decide)
  have h6 := row_pow_succ_fin16 h5 (w := q5Row6) (by decide)
  exact h6 j

/-- Diagonal entry $(A_5^6)_{0, 0} = 90$ (1-indexed $(1, 1)$). -/
theorem q5_paperMatrix_pow_six_zero_zero :
    (q5PaperMatrix ^ 6) ⟨0, by decide⟩ ⟨0, by decide⟩ = 90 := by
  exact q5PaperMatrix_pow_six_row_zero ⟨0, by decide⟩

/-- Off-diagonal entry $(A_5^6)_{0, 1} = 42$ (1-indexed $(1, 2)$). -/
theorem q5_paperMatrix_pow_six_zero_one :
    (q5PaperMatrix ^ 6) ⟨0, by decide⟩ ⟨1, by decide⟩ = 42 := by
  exact q5PaperMatrix_pow_six_row_zero ⟨1, by decide⟩

/-- Exact formula $(a, b)_4 = 1022 - (A_5^6)_{\nu(1, 1), \nu(\mathrm{N}(\omega)^a,
\mathrm{N}(\omega)^b)}$ in any degree-$6$ extension of $\mathbb{F}_5$. -/
theorem q5_r6_cyclotomicNumber_formula {L : Type*} [Field L] [Fintype L] [Algebra (ZMod 5) L]
    (hr : Module.finrank (ZMod 5) L = 6) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    cyclotomicNumber ω 4 a b =
      1022 - (q5PaperMatrix ^ 6) (q5VertexEquiv (1, 1))
        (q5VertexEquiv (normGen (ZMod 5) ω ^ a, normGen (ZMod 5) ω ^ b)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := cyclotomicNumber_eq_adjMatrix_pow_formula q5VertexEquiv hω a b
  rw [ZMod.card, hr, q5_cayleyAdjMatrixIndexed_eq_paperMatrix] at h
  have hneg : ((-1 : (ZMod 5)ˣ) ^ 6 : (ZMod 5)ˣ) = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, neg_one_sq, one_pow]
  rw [hneg, one_mul] at h
  set W : ℕ := (q5PaperMatrix ^ 6) (q5VertexEquiv (1, 1))
    (q5VertexEquiv (normGen (ZMod 5) ω ^ a, normGen (ZMod 5) ω ^ b))
  have hconst : ((5 : ℚ) ^ 6 - (-1 : ℚ) ^ (6 - 1) * ((5 : ℚ) - 2) ^ 6 - 2) /
      ((5 : ℚ) - 1) ^ 2 = 1022 := by norm_num
  have hsign : (-1 : ℚ) ^ (6 - 1) = -1 := by norm_num
  have h54 : (5 : ℕ) - 1 = 4 := rfl
  rw [h54, Nat.cast_ofNat, hconst, hsign] at h
  have hq : (cyclotomicNumber ω 4 a b : ℚ) + (W : ℚ) = (1022 : ℚ) := by linarith
  have hnat : cyclotomicNumber ω 4 a b + W = 1022 := by exact_mod_cast hq
  omega

/-- Exact value $(0, 0)_4 = 932$ in any degree-$6$ extension of $\mathbb{F}_5$. -/
theorem q5_r6_cyclotomicNumber_zero_zero {L : Type*} [Field L] [Fintype L] [Algebra (ZMod 5) L]
    (hr : Module.finrank (ZMod 5) L = 6) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) :
    cyclotomicNumber ω 4 0 0 = 932 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf := q5_r6_cyclotomicNumber_formula hr hω 0 0
  dsimp only at hf
  rw [hf, pow_zero]
  have h0 : q5VertexEquiv ((1 : (ZMod 5)ˣ), (1 : (ZMod 5)ˣ)) = ⟨0, by decide⟩ := by
    ext; rw [q5VertexEquiv_apply, Units.val_one]; decide
  rw [h0, q5_paperMatrix_pow_six_zero_zero]

/-- Exact value $(0, 1)_4 = 980$ in any degree-$6$ extension of $\mathbb{F}_5$ when
$\mathrm{N}(\omega) = 2$. -/
theorem q5_r6_cyclotomicNumber_zero_one {L : Type*} [Field L] [Fintype L] [Algebra (ZMod 5) L]
    (hr : Module.finrank (ZMod 5) L = 6) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤)
    (hgen : (let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; (normGen (ZMod 5) ω : ZMod 5)) = 2) :
    cyclotomicNumber ω 4 0 1 = 980 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hf := q5_r6_cyclotomicNumber_formula hr hω 0 1
  dsimp only at hf
  rw [hf, pow_zero, pow_one]
  have h0 : q5VertexEquiv ((1 : (ZMod 5)ˣ), (1 : (ZMod 5)ˣ)) = ⟨0, by decide⟩ := by
    ext; rw [q5VertexEquiv_apply, Units.val_one]; decide
  have h1 : q5VertexEquiv ((1 : (ZMod 5)ˣ), normGen (ZMod 5) ω) = ⟨1, by decide⟩ := by
    ext; rw [q5VertexEquiv_apply, Units.val_one, hgen]; decide
  rw [h0, h1, q5_paperMatrix_pow_six_zero_one]

end ExampleQ5

/-! ### 5. Adjacency-Power Criteria for $(a, b)_{q-1} \le \lceil k / 2 \rceil$ -/

section HalfKAdjacencyCriterion

variable {K L ι : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

private lemma card_sub_one_pos_rat :
    (0 : ℚ) < (Fintype.card K : ℚ) - 1 := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  have h1q : (1 : ℚ) < (Fintype.card K : ℚ) := by exact_mod_cast h1
  linarith

private lemma ceil_half_rat_of_odd_finrank (hr : Odd (Module.finrank K L)) :
    (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L + (Fintype.card K : ℚ) - 2) /
        (2 * ((Fintype.card K : ℚ) - 1)) := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hnat : 2 * (Fintype.card K - 1) * ⌈(relNormIndex K L : ℚ) / 2⌉₊ =
      Fintype.card K ^ Module.finrank K L + Fintype.card K - 2 := by
    rcases Nat.even_or_odd (Fintype.card K) with hq | hq
    · exact mul_ceil_half_relNormIndex_of_even_card hq
    · exact mul_ceil_half_relNormIndex_of_odd_card_odd_finrank hq hr
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have hpow : 1 ≤ Fintype.card K ^ Module.finrank K L := Nat.one_le_pow _ _ h1lt.le
  have hq := congrArg (Nat.cast (R := ℚ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_sub h1lt.le, Nat.cast_one,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_two] at hq
  rw [eq_div_iff (by positivity)]
  linarith

private lemma ceil_half_rat_of_even_finrank_odd_card (hq : Odd (Fintype.card K))
    (hr : Even (Module.finrank K L)) :
    (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L - 1) /
        (2 * ((Fintype.card K : ℚ) - 1)) := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hnat := mul_ceil_half_relNormIndex_of_odd_card_even_finrank (L := L) hq hr
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have hpow : 1 ≤ Fintype.card K ^ Module.finrank K L := Nat.one_le_pow _ _ h1lt.le
  have hq' := congrArg (Nat.cast (R := ℚ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_sub h1lt.le, Nat.cast_one,
    Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hq'
  rw [eq_div_iff (by positivity)]
  linarith

private lemma ceil_half_rat_of_even_card (hq : Even (Fintype.card K)) :
    (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L + (Fintype.card K : ℚ) - 2) /
        (2 * ((Fintype.card K : ℚ) - 1)) := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hnat := mul_ceil_half_relNormIndex_of_even_card (L := L) hq
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have hpow : 1 ≤ Fintype.card K ^ Module.finrank K L := Nat.one_le_pow _ _ h1lt.le
  have hq' := congrArg (Nat.cast (R := ℚ)) hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two, Nat.cast_sub h1lt.le, Nat.cast_one,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_two] at hq'
  rw [eq_div_iff (by positivity)]
  linarith

/-- Equivalence for $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ when $[L : K]$ is odd. -/
theorem cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_odd_finrank (ν : Kˣ × Kˣ ≃ ι)
    (hr : Odd (Module.finrank K L)) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ ↔
      ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
        (ν (1, 1)) (ν (-(normGen K ω ^ a), normGen K ω ^ b)) : ℚ) ≤
      (((Fintype.card K : ℚ) - 3) * (Fintype.card K : ℚ) ^ Module.finrank K L +
        2 * ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L +
        (Fintype.card K : ℚ) ^ 2 - 3 * (Fintype.card K : ℚ) + 6) /
        (2 * ((Fintype.card K : ℚ) - 1) ^ 2) := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := hpos.ne'
  have hform := cyclotomicNumber_eq_adjMatrix_pow_formula ν hω a b
  have hceil := ceil_half_rat_of_odd_finrank (K := K) (L := L) hr
  obtain ⟨m, hm⟩ := hr
  have hpow_neg : (-1 : Kˣ) ^ Module.finrank K L = -1 := by
    rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have hpow_sub : (-1 : ℚ) ^ (Module.finrank K L - 1) = 1 := by
    rw [show Module.finrank K L - 1 = 2 * m by omega, pow_mul, neg_one_sq, one_pow]
  rw [hpow_neg, neg_one_mul, hpow_sub, one_mul, one_mul] at hform
  rw [← Nat.cast_le (α := ℚ), hform, hceil]
  set q : ℚ := (Fintype.card K : ℚ)
  set W : ℚ := ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
    (ν (1, 1)) (ν (-(normGen K ω ^ a), normGen K ω ^ b)) : ℚ)
  have hden : (0 : ℚ) < 2 * (q - 1) ^ 2 := by positivity
  constructor
  · intro hle
    rw [le_div_iff₀ hden]
    have h1 : 2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L - (q - 2) ^ Module.finrank K L - 2) /
        (q - 1) ^ 2 + W) ≤
        2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L + q - 2) / (2 * (q - 1))) :=
      mul_le_mul_of_nonneg_left hle hden.le
    field_simp [hq1] at h1
    linarith
  · intro hle
    rw [le_div_iff₀ hden] at hle
    have h1 : 2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L - (q - 2) ^ Module.finrank K L - 2) /
        (q - 1) ^ 2 + W) ≤
        2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L + q - 2) / (2 * (q - 1))) := by
      field_simp [hq1]
      linarith
    exact le_of_mul_le_mul_left h1 hden

/-- Equivalence for $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ when $[L : K]$ is even and $|K|$ is
odd. -/
theorem cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_odd_card
    (ν : Kˣ × Kˣ ≃ ι) (hr : Even (Module.finrank K L)) (hq : Odd (Fintype.card K)) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ ↔
      (-((Fintype.card K : ℚ) - 3) * (Fintype.card K : ℚ) ^ Module.finrank K L +
        2 * ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L +
        (Fintype.card K : ℚ) - 5) /
        (2 * ((Fintype.card K : ℚ) - 1) ^ 2) ≤
      ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
        (ν (1, 1)) (ν (normGen K ω ^ a, normGen K ω ^ b)) : ℚ) := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := hpos.ne'
  have hform := cyclotomicNumber_eq_adjMatrix_pow_formula ν hω a b
  have hceil := ceil_half_rat_of_even_finrank_odd_card (K := K) (L := L) hq hr
  have hr_pos : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨m, hm⟩ := hr
  have hpow_even : (-1 : Kˣ) ^ Module.finrank K L = 1 := by
    rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow_sub : (-1 : ℚ) ^ (Module.finrank K L - 1) = -1 := by
    rw [show Module.finrank K L - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [hpow_even, one_mul, hpow_sub] at hform
  rw [← Nat.cast_le (α := ℚ), hform, hceil]
  set q : ℚ := (Fintype.card K : ℚ)
  set W : ℚ := ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
    (ν (1, 1)) (ν (normGen K ω ^ a, normGen K ω ^ b)) : ℚ)
  have hden : (0 : ℚ) < 2 * (q - 1) ^ 2 := by positivity
  constructor
  · intro hle
    rw [div_le_iff₀ hden]
    have h1 : 2 * (q - 1) ^ 2 *
        ((q ^ Module.finrank K L - (-1) * (q - 2) ^ Module.finrank K L - 2) / (q - 1) ^ 2 +
          (-1) * W) ≤
        2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L - 1) / (2 * (q - 1))) :=
      mul_le_mul_of_nonneg_left hle hden.le
    field_simp [hq1] at h1
    linarith
  · intro hle
    rw [div_le_iff₀ hden] at hle
    have h1 : 2 * (q - 1) ^ 2 *
        ((q ^ Module.finrank K L - (-1) * (q - 2) ^ Module.finrank K L - 2) / (q - 1) ^ 2 +
          (-1) * W) ≤
        2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L - 1) / (2 * (q - 1))) := by
      field_simp [hq1]
      linarith
    exact le_of_mul_le_mul_left h1 hden

/-- Equivalence for $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ when both $[L : K]$ and $|K|$ are
even. -/
theorem cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_even_card
    (ν : Kˣ × Kˣ ≃ ι) (hr : Even (Module.finrank K L)) (hq : Even (Fintype.card K)) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ ↔
      (-((Fintype.card K : ℚ) - 3) * (Fintype.card K : ℚ) ^ Module.finrank K L +
        2 * ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L -
        (Fintype.card K : ℚ) ^ 2 + 3 * (Fintype.card K : ℚ) - 6) /
        (2 * ((Fintype.card K : ℚ) - 1) ^ 2) ≤
      ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
        (ν (1, 1)) (ν (normGen K ω ^ a, normGen K ω ^ b)) : ℚ) := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hq1 : (Fintype.card K : ℚ) - 1 ≠ 0 := hpos.ne'
  have hform := cyclotomicNumber_eq_adjMatrix_pow_formula ν hω a b
  have hceil := ceil_half_rat_of_even_card (K := K) (L := L) hq
  have hr_pos : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨m, hm⟩ := hr
  have hpow_even : (-1 : Kˣ) ^ Module.finrank K L = 1 := by
    rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpow_sub : (-1 : ℚ) ^ (Module.finrank K L - 1) = -1 := by
    rw [show Module.finrank K L - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [hpow_even, one_mul, hpow_sub] at hform
  rw [← Nat.cast_le (α := ℚ), hform, hceil]
  set q : ℚ := (Fintype.card K : ℚ)
  set W : ℚ := ((cayleyAdjMatrixIndexed ν ^ Module.finrank K L)
    (ν (1, 1)) (ν (normGen K ω ^ a, normGen K ω ^ b)) : ℚ)
  have hden : (0 : ℚ) < 2 * (q - 1) ^ 2 := by positivity
  constructor
  · intro hle
    rw [div_le_iff₀ hden]
    have h1 : 2 * (q - 1) ^ 2 *
        ((q ^ Module.finrank K L - (-1) * (q - 2) ^ Module.finrank K L - 2) / (q - 1) ^ 2 +
          (-1) * W) ≤
        2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L + q - 2) / (2 * (q - 1))) :=
      mul_le_mul_of_nonneg_left hle hden.le
    field_simp [hq1] at h1
    linarith
  · intro hle
    rw [div_le_iff₀ hden] at hle
    have h1 : 2 * (q - 1) ^ 2 *
        ((q ^ Module.finrank K L - (-1) * (q - 2) ^ Module.finrank K L - 2) / (q - 1) ^ 2 +
          (-1) * W) ≤
        2 * (q - 1) ^ 2 * ((q ^ Module.finrank K L + q - 2) / (2 * (q - 1))) := by
      field_simp [hq1]
      linarith
    exact le_of_mul_le_mul_left h1 hden

private lemma numer_odd_card_neg_of_four_le {q r : ℕ} (hq : 4 ≤ q) (hr : 2 ≤ r) :
    -((q : ℚ) - 3) * (q : ℚ) ^ r + 2 * ((q : ℚ) - 2) ^ r + (q : ℚ) - 5 < 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hx : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  set x : ℚ := (q : ℚ)
  have hx2 : 2 ≤ x - 2 := by linarith
  have hpow_le : (x - 2) ^ s ≤ x ^ s := pow_le_pow_left₀ (by linarith) (by linarith) s
  have hpow_ge1 : (1 : ℚ) ≤ (x - 2) ^ s := one_le_pow₀ (by linarith)
  have hcoeff : 0 < (x - 3) * x ^ 2 - 2 * (x - 2) ^ 2 := by nlinarith
  have hstep1 :
      ((x - 3) * x ^ 2 - 2 * (x - 2) ^ 2) * (x - 2) ^ s ≤
        (x - 3) * x ^ (s + 2) - 2 * (x - 2) ^ (s + 2) := by
    rw [pow_add, pow_add]
    have hmul : (x - 3) * x ^ 2 * (x - 2) ^ s ≤ (x - 3) * x ^ 2 * x ^ s :=
      mul_le_mul_of_nonneg_left hpow_le (by nlinarith)
    linarith
  have hstep2 : (x - 3) * x ^ 2 - 2 * (x - 2) ^ 2 ≤
      ((x - 3) * x ^ 2 - 2 * (x - 2) ^ 2) * (x - 2) ^ s :=
    le_mul_of_one_le_right hcoeff.le hpow_ge1
  have hstep3 : x - 5 < (x - 3) * x ^ 2 - 2 * (x - 2) ^ 2 := by nlinarith
  linarith

/-- Boundary evaluation at $q = 3$: for every $r \in \mathbb{N}$ (in particular every even $r$),
the odd-$q$ adjacency lower bound equals $0$ rather than being strictly negative. -/
theorem rem_half_k_adjacency_rhs_eq_zero_of_card_three (r : ℕ) :
    (-((3 : ℚ) - 3) * (3 : ℚ) ^ r + 2 * ((3 : ℚ) - 2) ^ r + (3 : ℚ) - 5) /
      (2 * ((3 : ℚ) - 1) ^ 2) = 0 := by
  norm_num

end HalfKAdjacencyCriterion

section HalfKAdjacencyRhsSign

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

/-- For $|K| \ge 4$ and even $[L : K]$, the odd-$|K|$ adjacency lower bound is strictly
negative. -/
theorem rem_half_k_adjacency_rhs_odd_card_neg (hq : 4 ≤ Fintype.card K)
    (hr : Even (Module.finrank K L)) :
    (-((Fintype.card K : ℚ) - 3) * (Fintype.card K : ℚ) ^ Module.finrank K L +
      2 * ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L + (Fintype.card K : ℚ) - 5) /
      (2 * ((Fintype.card K : ℚ) - 1) ^ 2) < 0 := by
  have hr_pos : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨m, hm⟩ := hr
  have hr2 : 2 ≤ Module.finrank K L := by omega
  have hpos := card_sub_one_pos_rat (K := K)
  exact div_neg_of_neg_of_pos (numer_odd_card_neg_of_four_le hq hr2) (by positivity)

/-- For $|K| \neq 2$ and even $[L : K]$, the odd-$|K|$ adjacency lower bound is nonpositive
(vanishing at $|K| = 3$ and strictly negative for $|K| \ge 4$). -/
theorem rem_half_k_adjacency_rhs_odd_card_nonpos (hq : Fintype.card K ≠ 2)
    (hr : Even (Module.finrank K L)) :
    (-((Fintype.card K : ℚ) - 3) * (Fintype.card K : ℚ) ^ Module.finrank K L +
      2 * ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L + (Fintype.card K : ℚ) - 5) /
      (2 * ((Fintype.card K : ℚ) - 1) ^ 2) ≤ 0 := by
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  by_cases h3 : Fintype.card K = 3
  · rw [h3]; exact (rem_half_k_adjacency_rhs_eq_zero_of_card_three _).le
  · exact (rem_half_k_adjacency_rhs_odd_card_neg (by omega) hr).le

/-- For $|K| \neq 2$ and even $[L : K]$, the even-$|K|$ adjacency lower bound is strictly
negative. -/
theorem rem_half_k_adjacency_rhs_even_card_neg (hq : Fintype.card K ≠ 2)
    (hr : Even (Module.finrank K L)) :
    (-((Fintype.card K : ℚ) - 3) * (Fintype.card K : ℚ) ^ Module.finrank K L +
      2 * ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L -
      (Fintype.card K : ℚ) ^ 2 + 3 * (Fintype.card K : ℚ) - 6) /
      (2 * ((Fintype.card K : ℚ) - 1) ^ 2) < 0 := by
  have hpos := card_sub_one_pos_rat (K := K)
  have hle := rem_half_k_adjacency_rhs_odd_card_nonpos (K := K) (L := L) hq hr
  set q : ℚ := (Fintype.card K : ℚ)
  have hdiff :
      (-(q - 3) * q ^ Module.finrank K L + 2 * (q - 2) ^ Module.finrank K L -
          q ^ 2 + 3 * q - 6) / (2 * (q - 1) ^ 2) =
        (-(q - 3) * q ^ Module.finrank K L + 2 * (q - 2) ^ Module.finrank K L +
          q - 5) / (2 * (q - 1) ^ 2) - 1 / 2 := by
    have hq1 : q - 1 ≠ 0 := hpos.ne'
    field_simp [hq1]
    ring
  rw [hdiff]
  linarith

end HalfKAdjacencyRhsSign

section HalfKAdjacencyAuto

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Whenever $[L : K]$ is even and $|K| \neq 2$, $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ holds
directly from nonnegativity of walk counts in $\Gamma_q$. -/
theorem cyclotomicNumber_le_ceil_half_of_even_finrank_of_card_ne_two (hq : Fintype.card K ≠ 2)
    (hr : Even (Module.finrank K L)) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ := by
  classical
  rcases Nat.even_or_odd (Fintype.card K) with hq_even | hq_odd
  · rw [cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_even_card
      (Equiv.refl (Kˣ × Kˣ)) hr hq_even hω a b]
    exact (rem_half_k_adjacency_rhs_even_card_neg (K := K) (L := L) hq hr).le.trans
      (Nat.cast_nonneg _)
  · rw [cyclotomicNumber_le_ceil_half_iff_adjMatrix_pow_of_even_finrank_odd_card
      (Equiv.refl (Kˣ × Kˣ)) hr hq_odd hω a b]
    exact (rem_half_k_adjacency_rhs_odd_card_nonpos (K := K) (L := L) hq hr).trans
      (Nat.cast_nonneg _)

end HalfKAdjacencyAuto

/-! ### 6. Concrete Non-Vacuity Witness for $q = 5, r = 6$ -/

section Examples

/-- Concrete non-vacuity witness on `GaloisField 5 6 / ZMod 5` exhibiting a generator $\omega$
with $\mathrm{N}(\omega) = 2$ and realizing $(0, 0)_4 = 932$ and $(0, 1)_4 = 980$. -/
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 6) := Fintype.ofFinite _
    ∃ ω : (GaloisField 5 6)ˣ, Subgroup.zpowers ω = ⊤ ∧
      (normGen (ZMod 5) ω : ZMod 5) = 2 ∧
      cyclotomicNumber ω 4 0 0 = 932 ∧
      cyclotomicNumber ω 4 0 1 = 980 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype (GaloisField 5 6) := Fintype.ofFinite _
  obtain ⟨ω₀, hω₀_surj⟩ := IsCyclic.exists_zpow_surjective (G := (GaloisField 5 6)ˣ)
  have hω₀ : Subgroup.zpowers ω₀ = ⊤ :=
    top_unique fun u _ ↦ Subgroup.mem_zpowers_iff.mpr (hω₀_surj u)
  have hr : Module.finrank (ZMod 5) (GaloisField 5 6) = 6 :=
    GaloisField.finrank 5 (by decide)
  have htop := zpowers_normGen_eq_top (K := ZMod 5) hω₀
  have hord_g : orderOf (normGen (ZMod 5) ω₀) = 4 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card,
      ZMod.card]
  have hcases : (normGen (ZMod 5) ω₀ : ZMod 5) = 2 ∨ (normGen (ZMod 5) ω₀ : ZMod 5) = 3 := by
    have hg0 : (normGen (ZMod 5) ω₀ : ZMod 5) ≠ 0 := (normGen (ZMod 5) ω₀).ne_zero
    have hg1 : (normGen (ZMod 5) ω₀ : ZMod 5) ≠ 1 := by
      intro h1
      have h1u : normGen (ZMod 5) ω₀ = 1 := Units.ext h1
      rw [h1u, orderOf_one] at hord_g
      omega
    have hg4 : (normGen (ZMod 5) ω₀ : ZMod 5) ≠ 4 := by
      intro h4
      have hsq : normGen (ZMod 5) ω₀ ^ 2 = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, h4, Units.val_one]; decide)
      have hdvd : 4 ∣ 2 := hord_g ▸ orderOf_dvd_of_pow_eq_one hsq
      omega
    revert hg0 hg1 hg4
    generalize (normGen (ZMod 5) ω₀ : ZMod 5) = x
    revert x; decide
  rcases hcases with h2 | h3
  · exact ⟨ω₀, hω₀, h2, q5_r6_cyclotomicNumber_zero_zero hr hω₀,
      q5_r6_cyclotomicNumber_zero_one hr hω₀ h2⟩
  · have hord_ω₀ : orderOf ω₀ = 15624 := by
      rw [← Nat.card_zpowers, hω₀, Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := ZMod 5) (V := GaloisField 5 6), ZMod.card, hr]
      rfl
    have hcop : Nat.Coprime 11 (orderOf ω₀) := by rw [hord_ω₀]; decide
    have hord_11 : orderOf (ω₀ ^ 11) = orderOf ω₀ := by
      rw [orderOf_pow, hcop.symm.gcd_eq_one, Nat.div_one]
    have hω : Subgroup.zpowers (ω₀ ^ 11) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord_11, ← Nat.card_zpowers, hω₀, Subgroup.card_top]
    have hgen : (normGen (ZMod 5) (ω₀ ^ 11) : ZMod 5) = 2 := by
      rw [normGen_pow, Units.val_pow_eq_pow_val, h3]; decide
    exact ⟨ω₀ ^ 11, hω, hgen, q5_r6_cyclotomicNumber_zero_zero hr hω,
      q5_r6_cyclotomicNumber_zero_one hr hω hgen⟩

end Examples

end Papers.arxiv_2604_25461
