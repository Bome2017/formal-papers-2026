module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Beckey, Fernando Granha Jeronimo, Pei
   Wu, "An Optimal Analysis of the Product Test", arXiv:2607.21477,
   https://arxiv.org/abs/2607.21477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21477.Bipartite
public import Papers.arxiv_2607_21477.CappedSimplex

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Exact Product-Test Acceptance Curve

Formalization of Sections 1 (`thm:main-intro`, `cor:small-overlap`), 4 (`prop:lower`),
5 (`lem:first-swap`, `lem:branch-overlap`), and 6 (`prop:upper`, `cor:at-most`) of
*An Optimal Analysis of the Product Test* (`arXiv:2607.21477`).

## Main definitions

* `Papers.arxiv_2607_21477.bipartiteTensorProduct`: tensoring a bipartite state on registers
  `0, 1` with local states on registers `2, …, n - 1`.
* `Papers.arxiv_2607_21477.extremizerBipartite`: the explicit bipartite state `|ψ_ω⟩` with
  squared Schmidt spectrum `(ω, …, ω, r)` (`eq:extremizer`).
* `Papers.arxiv_2607_21477.firstCutEquiv`, `Papers.arxiv_2607_21477.cutProdState`:
  bipartition of `n + 1` registers across register `0` versus registers `1, …, n`.

## Main results

* `Papers.arxiv_2607_21477.ptWorstCase_lower_bound`,
  `Papers.arxiv_2607_21477.ptWorstCaseLe_lower_bound`: matching bipartite lower bound
  (`prop:lower`).
* `Papers.arxiv_2607_21477.first_swap_reduction`: sharp first-SWAP reduction (`lem:first-swap`).
* `Papers.arxiv_2607_21477.branch_overlap_constraint`: `λ_i φ_i ≤ ω` (`lem:branch-overlap`).
* `Papers.arxiv_2607_21477.productTestProb_le_capped_curve`: pointwise upper bound
  `PT_n(|ψ⟩) ≤ (1 + s(Overlap_n(|ψ⟩))) / 2` (`prop:upper`).
* `Papers.arxiv_2607_21477.exact_product_test_curve`: main theorem `PT_n(ω) = (1 + s(ω)) / 2`
  with piecewise quadratic formulas and bipartite attainment (`thm:main-intro`).
* `Papers.arxiv_2607_21477.small_overlap_limit`,
  `Papers.arxiv_2607_21477.ptWorstCase_bounds`: `PT_n(ω) → 1 / 2` and
  `1 / 2 ≤ PT_n(ω) ≤ 1 / 2 + ω / 2` (`cor:small-overlap`).
* `Papers.arxiv_2607_21477.ptWorstCaseLe_eq`: monotone variant (`cor:at-most`).
-/

public section

namespace Papers.arxiv_2607_21477

open Finset Matrix Cslib.Quantum Filter
open scoped Topology

/-! ### Section 4 (`sec:lower`): Tensoring a bipartite state with extra product registers -/

/-- Tensor a bipartite state `ψ₂` on registers `0, 1` with local states `u i` on registers
`i ≥ 2`. -/
noncomputable def bipartiteTensorProduct {n : ℕ} (hn : 2 ≤ n) {ι : Fin n → Type*}
    (ψ₂ : EuclideanSpace ℂ (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩))
    (u : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) :
    EuclideanSpace ℂ (∀ i : Fin n, ι i) :=
  WithLp.toLp 2 fun x =>
    ψ₂.ofLp (x ⟨0, by omega⟩, x ⟨1, by omega⟩) *
      ∏ i ∈ univ.filter (fun i : Fin n => 2 ≤ (i : ℕ)), (u i).ofLp (x i)

theorem bipartiteTensorProduct_apply {n : ℕ} (hn : 2 ≤ n) {ι : Fin n → Type*}
    (ψ₂ : EuclideanSpace ℂ (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩))
    (u : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) (x : ∀ i : Fin n, ι i) :
    (bipartiteTensorProduct hn ψ₂ u).ofLp x =
      ψ₂.ofLp (x ⟨0, by omega⟩, x ⟨1, by omega⟩) *
        ∏ i ∈ univ.filter (fun i : Fin n => 2 ≤ (i : ℕ)), (u i).ofLp (x i) := by
  rfl

/-- Splitting `∀ i : Fin n, ι i` (for `n ≥ 2`) into registers `(0, 1)` and registers `i ≥ 2`. -/
private def splitFirstTwoEquiv {n : ℕ} (hn : 2 ≤ n) (ι : Fin n → Type*) :
    (∀ i : Fin n, ι i) ≃
      (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩) ×
        (∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1) where
  toFun x := ((x ⟨0, by omega⟩, x ⟨1, by omega⟩), fun i => x i.1)
  invFun p i :=
    if h0 : (i : ℕ) = 0 then
      (show i = ⟨0, by omega⟩ from Fin.ext h0) ▸ p.1.1
    else if h1 : (i : ℕ) = 1 then
      (show i = ⟨1, by omega⟩ from Fin.ext h1) ▸ p.1.2
    else p.2 ⟨i, by omega⟩
  left_inv x := by
    have hcast (a b : Fin n) (h : a = b) : (h ▸ x b : ι a) = x a := by cases h; rfl
    funext i
    dsimp only
    split_ifs with h0 h1
    · exact hcast i ⟨0, by omega⟩ (Fin.ext h0)
    · exact hcast i ⟨1, by omega⟩ (Fin.ext h1)
    · rfl
  right_inv p := by
    ext
    · simp
    · simp
    · rename_i i
      have h0 : (i.1 : ℕ) ≠ 0 := by have := i.2; omega
      have h1 : (i.1 : ℕ) ≠ 1 := by have := i.2; omega
      simp [h0, h1]

/-- Inner product of `bipartiteTensorProduct hn ψ₂ u` with a product state `multiProdState v`. -/
theorem inner_bipartiteTensorProduct_multiProdState {n : ℕ} (hn : 2 ≤ n) {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)]
    (ψ₂ : EuclideanSpace ℂ (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩))
    (u v : ∀ i : Fin n, EuclideanSpace ℂ (ι i)) :
    inner ℂ (bipartiteTensorProduct hn ψ₂ u) (multiProdState v) =
      inner ℂ ψ₂ (prodState (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)) *
        ∏ i ∈ univ.filter (fun i : Fin n => 2 ≤ (i : ℕ)), inner ℂ (u i) (v i) := by
  let S := univ.filter (fun i : Fin n => 2 ≤ (i : ℕ))
  have hprod_split (x : ∀ i : Fin n, ι i) :
      ∏ i : Fin n, (v i).ofLp (x i) =
        ((v ⟨0, by omega⟩).ofLp (x ⟨0, by omega⟩) * (v ⟨1, by omega⟩).ofLp (x ⟨1, by omega⟩)) *
          ∏ i ∈ S, (v i).ofLp (x i) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => 2 ≤ (i : ℕ))]
    rw [mul_comm]
    congr 1
    have hlt : univ.filter (fun i : Fin n => ¬ 2 ≤ (i : ℕ)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    rw [hlt, prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hrew :
      ∑ x : ∀ i : Fin n, ι i,
        (multiProdState v).ofLp x * star ((bipartiteTensorProduct hn ψ₂ u).ofLp x) =
      ∑ p : (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩) × (∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1),
        ((prodState (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)).ofLp p.1 * star (ψ₂.ofLp p.1)) *
          ∏ i : { i : Fin n // 2 ≤ (i : ℕ) },
            (v i.1).ofLp (p.2 i) * star ((u i.1).ofLp (p.2 i)) := by
    refine Fintype.sum_equiv (splitFirstTwoEquiv hn ι) _ _ fun x => ?_
    rw [multiProdState_apply, bipartiteTensorProduct_apply, hprod_split x, star_mul', star_prod]
    have hprod_coe :
        (∏ i ∈ S, (v i).ofLp (x i)) * (∏ i ∈ S, star ((u i).ofLp (x i))) =
        ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, (v i.1).ofLp (x i.1) * star ((u i.1).ofLp (x i.1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp [S]) _ _ fun _ => rfl
    simp only [splitFirstTwoEquiv, Equiv.coe_fn_mk, prodState_apply]
    calc
      (v ⟨0, by omega⟩).ofLp (x ⟨0, by omega⟩) * (v ⟨1, by omega⟩).ofLp (x ⟨1, by omega⟩) *
          (∏ i ∈ S, (v i).ofLp (x i)) *
          (star (ψ₂.ofLp (x ⟨0, by omega⟩, x ⟨1, by omega⟩)) *
            ∏ i ∈ S, star ((u i).ofLp (x i)))
        = ((v ⟨0, by omega⟩).ofLp (x ⟨0, by omega⟩) * (v ⟨1, by omega⟩).ofLp (x ⟨1, by omega⟩) *
            star (ψ₂.ofLp (x ⟨0, by omega⟩, x ⟨1, by omega⟩))) *
          ((∏ i ∈ S, (v i).ofLp (x i)) * (∏ i ∈ S, star ((u i).ofLp (x i)))) := by ring
      _ = _ := by rw [hprod_coe]
  simp only [Pi.star_apply]
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  congr 1
  rw [← Fintype.prod_sum fun (i : { i : Fin n // 2 ≤ (i : ℕ) }) x =>
    (v i.1).ofLp x * star ((u i.1).ofLp x)]
  rw [← Finset.prod_coe_sort S]
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp [S]) _ _ fun i => ?_
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rfl

/-- Tensoring with unit states on registers `i ≥ 2` preserves norm. -/
theorem norm_bipartiteTensorProduct {n : ℕ} (hn : 2 ≤ n) {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    (ψ₂ : EuclideanSpace ℂ (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩))
    {u : ∀ i : Fin n, EuclideanSpace ℂ (ι i)} (hu : ∀ i : Fin n, 2 ≤ (i : ℕ) → ‖u i‖ = 1) :
    ‖bipartiteTensorProduct hn ψ₂ u‖ = ‖ψ₂‖ := by
  let S := univ.filter (fun i : Fin n => 2 ≤ (i : ℕ))
  have hsq : ‖bipartiteTensorProduct hn ψ₂ u‖ ^ 2 = ‖ψ₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrew :
        ∑ x : ∀ i : Fin n, ι i, ‖(bipartiteTensorProduct hn ψ₂ u).ofLp x‖ ^ 2 =
        ∑ p : (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩) × (∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1),
          ‖ψ₂.ofLp p.1‖ ^ 2 *
            ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (p.2 i)‖ ^ 2 := by
      refine Fintype.sum_equiv (splitFirstTwoEquiv hn ι) _ _ fun x => ?_
      rw [bipartiteTensorProduct_apply, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      congr 1
      rw [← Finset.prod_coe_sort S]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp [S]) _ _ fun _ => rfl
    rw [hrew, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum,
      ← Fintype.prod_sum fun (i : { i : Fin n // 2 ≤ (i : ℕ) }) a => ‖(u i.1).ofLp a‖ ^ 2]
    have hprod1 : ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ∑ a : ι i.1, ‖(u i.1).ofLp a‖ ^ 2 = 1 :=
      prod_eq_one fun i _ => by rw [← EuclideanSpace.norm_sq_eq, hu i.1 i.2, one_pow]
    rw [hprod1, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Tensoring a bipartite state with unit product states on extra registers preserves
`productOverlap`. -/
theorem productOverlap_bipartiteTensorProduct.{u} {n : ℕ} (hn : 2 ≤ n) {ι : Fin n → Type u}
    [∀ i, Fintype (ι i)]
    (ψ₂ : EuclideanSpace ℂ (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩))
    {u : ∀ i : Fin n, EuclideanSpace ℂ (ι i)} (hu : ∀ i : Fin n, 2 ≤ (i : ℕ) → ‖u i‖ = 1)
    (h0 : Nonempty (ι ⟨0, by omega⟩)) (h1 : Nonempty (ι ⟨1, by omega⟩)) :
    productOverlap (bipartiteTensorProduct hn ψ₂ u) = productOverlap (ofBipartiteState ψ₂) := by
  classical
  have hnorm_cast (a b : Fin n) (h : a = b) (z : EuclideanSpace ℂ (ι b)) :
      ‖(h ▸ z : EuclideanSpace ℂ (ι a))‖ = ‖z‖ := by cases h; rfl
  have hne2 :
      ∃ v : ∀ i : Fin 2, EuclideanSpace ℂ (bipartiteFamily (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) i),
        ∀ i, ‖v i‖ = 1 := by
    let v : ∀ i : Fin 2, EuclideanSpace ℂ (bipartiteFamily (ι ⟨0, by omega⟩)
        (ι ⟨1, by omega⟩) i) := fun i =>
      match i with
      | ⟨0, _⟩ => ket (Classical.arbitrary _)
      | ⟨1, _⟩ => ket (Classical.arbitrary _)
    refine ⟨v, fun i => ?_⟩
    fin_cases i <;> exact norm_ket _
  have hneN : ∃ v : ∀ i : Fin n, EuclideanSpace ℂ (ι i), ∀ i, ‖v i‖ = 1 := by
    let v : ∀ i : Fin n, EuclideanSpace ℂ (ι i) := fun i =>
      if h : (i : ℕ) = 0 then
        (show i = ⟨0, by omega⟩ from Fin.ext h) ▸ ket h0.some
      else if h' : (i : ℕ) = 1 then
        (show i = ⟨1, by omega⟩ from Fin.ext h') ▸ ket h1.some
      else u i
    refine ⟨v, fun i => ?_⟩
    dsimp only [v]
    split_ifs with h0' h1'
    · rw [hnorm_cast i ⟨0, by omega⟩ (Fin.ext h0'), norm_ket]
    · rw [hnorm_cast i ⟨1, by omega⟩ (Fin.ext h1'), norm_ket]
    · exact hu i (by omega)
  apply le_antisymm
  · refine productOverlap_le_of_forall hneN fun v hv => ?_
    rw [inner_bipartiteTensorProduct_multiProdState, norm_mul, mul_pow, norm_prod,
      ← Finset.prod_pow]
    have hprod_aux (s : Finset (Fin n)) (hs : ∀ i ∈ s, ‖inner ℂ (u i) (v i)‖ ^ 2 ≤ 1) :
        ∏ i ∈ s, ‖inner ℂ (u i) (v i)‖ ^ 2 ≤ 1 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha]
        have h1 := hs a (mem_insert_self a s)
        have h2 := ih fun i hi => hs i (mem_insert_of_mem hi)
        have h2nn : 0 ≤ ∏ i ∈ s, ‖inner ℂ (u i) (v i)‖ ^ 2 := prod_nonneg fun _ _ => sq_nonneg _
        calc
          ‖inner ℂ (u a) (v a)‖ ^ 2 * ∏ i ∈ s, ‖inner ℂ (u i) (v i)‖ ^ 2 ≤ 1 * 1 :=
            mul_le_mul h1 h2 h2nn zero_le_one
          _ = 1 := one_mul 1
    have hprod_le :
        ∏ i ∈ univ.filter (fun i : Fin n => 2 ≤ (i : ℕ)), ‖inner ℂ (u i) (v i)‖ ^ 2 ≤ 1 :=
      hprod_aux _ fun i hi => by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (u i) (v i)
        rw [hu i (mem_filter.mp hi).2, hv i, mul_one] at hcs
        nlinarith [norm_nonneg (inner ℂ (u i) (v i))]
    have h2_le : ‖inner ℂ ψ₂ (prodState (v ⟨0, by omega⟩) (v ⟨1, by omega⟩))‖ ^ 2 ≤
        productOverlap (ofBipartiteState ψ₂) := by
      let w : ∀ i : Fin 2, EuclideanSpace ℂ (bipartiteFamily (ι ⟨0, by omega⟩)
          (ι ⟨1, by omega⟩) i) := fun i =>
        match i with | ⟨0, _⟩ => v ⟨0, by omega⟩ | ⟨1, _⟩ => v ⟨1, by omega⟩
      have hw : ∀ i, ‖w i‖ = 1 := fun i => by fin_cases i <;> exact hv _
      have hle := norm_inner_multiProdState_sq_le_productOverlap (ofBipartiteState ψ₂) hw
      rwa [multiProdState_two_eq, inner_ofBipartiteState] at hle
    exact (mul_le_of_le_one_right (sq_nonneg _) hprod_le).trans h2_le
  · refine productOverlap_le_of_forall hne2 fun w hw => ?_
    rw [multiProdState_two_eq, inner_ofBipartiteState]
    let v : ∀ i : Fin n, EuclideanSpace ℂ (ι i) := fun i =>
      if h0' : (i : ℕ) = 0 then (show i = ⟨0, by omega⟩ from Fin.ext h0') ▸ (w 0)
      else if h1' : (i : ℕ) = 1 then (show i = ⟨1, by omega⟩ from Fin.ext h1') ▸ (w 1)
      else u i
    have hv : ∀ i, ‖v i‖ = 1 := fun i => by
      dsimp only [v]
      split_ifs with h0' h1'
      · rw [hnorm_cast i ⟨0, by omega⟩ (Fin.ext h0')]; exact hw 0
      · rw [hnorm_cast i ⟨1, by omega⟩ (Fin.ext h1')]; exact hw 1
      · exact hu i (by omega)
    have hle := norm_inner_multiProdState_sq_le_productOverlap (bipartiteTensorProduct hn ψ₂ u) hv
    rw [inner_bipartiteTensorProduct_multiProdState] at hle
    have hv0 : v ⟨0, by omega⟩ = w 0 := by simp [v]
    have hv1 : v ⟨1, by omega⟩ = w 1 := by simp [v]
    have hprod1 :
        ∏ i ∈ univ.filter (fun i : Fin n => 2 ≤ (i : ℕ)), inner ℂ (u i) (v i) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hi2 : 2 ≤ (i : ℕ) := (mem_filter.mp hi).2
      have hvi : v i = u i := by
        dsimp only [v]
        have h0' : (i : ℕ) ≠ 0 := by omega
        have h1' : (i : ℕ) ≠ 1 := by omega
        simp [h0', h1']
      rw [hvi, inner_self_eq_norm_sq_to_K, hu i hi2]
      norm_num
    rw [hv0, hv1, hprod1, mul_one] at hle
    exact hle

/-- Tensoring a bipartite state with unit product states on extra registers preserves
`productTestProb`. -/
theorem productTestProb_bipartiteTensorProduct.{u} {n : ℕ} (hn : 2 ≤ n) {ι : Fin n → Type u}
    [∀ i, Fintype (ι i)]
    (ψ₂ : EuclideanSpace ℂ (ι ⟨0, by omega⟩ × ι ⟨1, by omega⟩))
    {u : ∀ i : Fin n, EuclideanSpace ℂ (ι i)} (hu : ∀ i : Fin n, 2 ≤ (i : ℕ) → ‖u i‖ = 1) :
    productTestProb (bipartiteTensorProduct hn ψ₂ u) = productTestProb (ofBipartiteState ψ₂) := by
  classical
  let ι0 := ι ⟨0, by omega⟩
  let ι1 := ι ⟨1, by omega⟩
  let S₂ := univ.filter (fun i : Fin n => 2 ≤ (i : ℕ))
  let Φ := bipartiteTensorProduct hn ψ₂ u
  -- Compute `(productTestProj ι (prodState Φ Φ))` explicitly at any `(x, y)`.
  have hproj_entry (x y : ∀ i : Fin n, ι i) :
      (productTestProj ι (prodState Φ Φ)).ofLp (x, y) =
        (productTestProj (bipartiteFamily ι0 ι1)
            (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
          ((bipartiteEquiv ι0 ι1).symm (x ⟨0, by omega⟩, x ⟨1, by omega⟩),
           (bipartiteEquiv ι0 ι1).symm (y ⟨0, by omega⟩, y ⟨1, by omega⟩)) *
          ∏ i ∈ S₂, (u i).ofLp (x i) * (u i).ofLp (y i) := by
    rw [productTestProj_apply, productTestProj_apply]
    -- On coordinates `i ≥ 2`, swapping `x i` and `y i` leaves `(u i)(x i) * (u i)(y i)` invariant!
    have hterm (S : Finset (Fin n)) :
        (prodState Φ Φ).ofLp (swapSubset S x y, swapSubset S y x) =
          (prodState ψ₂ ψ₂).ofLp
            ((swapSubset S x y ⟨0, by omega⟩, swapSubset S x y ⟨1, by omega⟩),
             (swapSubset S y x ⟨0, by omega⟩, swapSubset S y x ⟨1, by omega⟩)) *
            ∏ i ∈ S₂, (u i).ofLp (x i) * (u i).ofLp (y i) := by
      rw [prodState_apply, prodState_apply, bipartiteTensorProduct_apply,
        bipartiteTensorProduct_apply]
      have hcomm :
          (∏ i ∈ S₂, (u i).ofLp (swapSubset S x y i)) *
            (∏ i ∈ S₂, (u i).ofLp (swapSubset S y x i)) =
          ∏ i ∈ S₂, (u i).ofLp (x i) * (u i).ofLp (y i) := by
        rw [← Finset.prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [swapSubset_apply, hi, mul_comm]
        · simp [swapSubset_apply, hi]
      calc
        ψ₂.ofLp (swapSubset S x y ⟨0, by omega⟩, swapSubset S x y ⟨1, by omega⟩) *
            (∏ i ∈ S₂, (u i).ofLp (swapSubset S x y i)) *
            (ψ₂.ofLp (swapSubset S y x ⟨0, by omega⟩, swapSubset S y x ⟨1, by omega⟩) *
              ∏ i ∈ S₂, (u i).ofLp (swapSubset S y x i))
          = (ψ₂.ofLp (swapSubset S x y ⟨0, by omega⟩, swapSubset S x y ⟨1, by omega⟩) *
              ψ₂.ofLp (swapSubset S y x ⟨0, by omega⟩, swapSubset S y x ⟨1, by omega⟩)) *
            ((∏ i ∈ S₂, (u i).ofLp (swapSubset S x y i)) *
              (∏ i ∈ S₂, (u i).ofLp (swapSubset S y x i))) := by ring
        _ = _ := by rw [hcomm]
    simp_rw [hterm, ← sum_mul]
    -- Split `S : Finset (Fin n)` into `A : Finset (Fin 2)` (registers 0, 1) and `B : Finset S₂`.
    let eSet : Finset (Fin n) ≃ Finset (Fin 2) × Finset { i : Fin n // 2 ≤ (i : ℕ) } :=
      { toFun := fun S =>
          (univ.filter fun j : Fin 2 => ⟨j.1, by omega⟩ ∈ S,
           univ.filter fun j : { i : Fin n // 2 ≤ (i : ℕ) } => j.1 ∈ S)
        invFun := fun ⟨A, B⟩ =>
          univ.filter fun i : Fin n =>
            if h : (i : ℕ) < 2 then ⟨i.1, h⟩ ∈ A else ⟨i, by omega⟩ ∈ B
        left_inv := fun S => by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          split_ifs with h
          · simp
          · simp
        right_inv := fun ⟨A, B⟩ => by
          ext j
          · have hj2 : (j : ℕ) < 2 := j.2
            simp only [mem_filter, mem_univ, true_and, hj2, ↓reduceDIte]
          · have hnot : ¬ (j.1 : ℕ) < 2 := by have := j.2; omega
            simp only [mem_filter, mem_univ, true_and, hnot, ↓reduceDIte] }
    have hsum_split :
        ∑ S : Finset (Fin n),
          (prodState ψ₂ ψ₂).ofLp
            ((swapSubset S x y ⟨0, by omega⟩, swapSubset S x y ⟨1, by omega⟩),
             (swapSubset S y x ⟨0, by omega⟩, swapSubset S y x ⟨1, by omega⟩)) =
        (2 : ℂ) ^ (n - 2) *
          ∑ A : Finset (Fin 2),
            (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂)).ofLp
              (swapSubset A ((bipartiteEquiv ι0 ι1).symm (x ⟨0, by omega⟩, x ⟨1, by omega⟩))
                  ((bipartiteEquiv ι0 ι1).symm (y ⟨0, by omega⟩, y ⟨1, by omega⟩)),
               swapSubset A ((bipartiteEquiv ι0 ι1).symm (y ⟨0, by omega⟩, y ⟨1, by omega⟩))
                  ((bipartiteEquiv ι0 ι1).symm (x ⟨0, by omega⟩, x ⟨1, by omega⟩))) := by
      rw [Fintype.sum_equiv eSet _
        (fun p : Finset (Fin 2) × Finset { i : Fin n // 2 ≤ (i : ℕ) } =>
          (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂)).ofLp
            (swapSubset p.1 ((bipartiteEquiv ι0 ι1).symm (x ⟨0, by omega⟩, x ⟨1, by omega⟩))
                ((bipartiteEquiv ι0 ι1).symm (y ⟨0, by omega⟩, y ⟨1, by omega⟩)),
             swapSubset p.1 ((bipartiteEquiv ι0 ι1).symm (y ⟨0, by omega⟩, y ⟨1, by omega⟩))
                ((bipartiteEquiv ι0 ι1).symm (x ⟨0, by omega⟩, x ⟨1, by omega⟩))))]
      · rw [Fintype.sum_prod_type]
        simp_rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, ← mul_sum]
        have hcard : Fintype.card { i : Fin n // 2 ≤ (i : ℕ) } = n - 2 := by
          rw [Fintype.card_subtype]
          have hcomp : S₂.card + (univ.filter fun i : Fin n => ¬ 2 ≤ (i : ℕ)).card = n := by
            have hsum1 := Finset.sum_filter_add_sum_filter_not univ
              (fun i : Fin n => 2 ≤ (i : ℕ)) (fun _ => (1 : ℕ))
            simpa [S₂, Fintype.card_fin] using hsum1
          have hlt : (univ.filter fun i : Fin n => ¬ 2 ≤ (i : ℕ)) =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
            omega
          rw [hlt, card_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hcomp
          simpa [S₂] using (show S₂.card = n - 2 by omega)
        rw [hcard]
        push_cast
        rfl
      · intro S
        simp only [prodState_apply, ofBipartiteState_apply, swapSubset_apply, eSet,
          Equiv.coe_fn_mk, mem_filter, mem_univ, true_and, bipartiteEquiv_symm_apply_zero,
          bipartiteEquiv_symm_apply_one, Fin.val_zero, Fin.val_one]
    rw [hsum_split]
    have hpow : ((2 : ℂ)⁻¹) ^ n * (2 : ℂ) ^ (n - 2) = ((2 : ℂ)⁻¹) ^ 2 := by
      have hn2 : n = 2 + (n - 2) := by omega
      calc
        ((2 : ℂ)⁻¹) ^ n * (2 : ℂ) ^ (n - 2)
          = ((2 : ℂ)⁻¹) ^ (2 + (n - 2)) * (2 : ℂ) ^ (n - 2) := by rw [← hn2]
        _ = ((2 : ℂ)⁻¹) ^ 2 * (((2 : ℂ)⁻¹) * 2) ^ (n - 2) := by
              rw [pow_add, mul_assoc, ← mul_pow]
        _ = ((2 : ℂ)⁻¹) ^ 2 := by rw [inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
    rw [← mul_assoc, ← mul_assoc, hpow]
  -- Now sum `‖·‖²` over `(x, y)` using `splitFirstTwoEquiv`.
  rw [productTestProb_eq_norm_sq, productTestProb_eq_norm_sq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let E := Equiv.prodCongr (splitFirstTwoEquiv hn ι) (splitFirstTwoEquiv hn ι)
  let E₂ := Equiv.prodCongr (bipartiteEquiv ι0 ι1) (bipartiteEquiv ι0 ι1)
  have hsum :
      ∑ p : (∀ i : Fin n, ι i) × (∀ i : Fin n, ι i),
        ‖(productTestProj ι (prodState Φ Φ)).ofLp p‖ ^ 2 =
      (∑ q : (ι0 × ι1) × (ι0 × ι1),
        ‖(productTestProj (bipartiteFamily ι0 ι1)
            (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp (E₂.symm q)‖ ^ 2) *
      ((∑ r : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
          ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r i)‖ ^ 2) *
       (∑ r : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
          ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r i)‖ ^ 2)) := by
    rw [Fintype.sum_equiv E _ (fun z =>
      ‖(productTestProj (bipartiteFamily ι0 ι1)
          (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
            (E₂.symm (z.1.1, z.2.1))‖ ^ 2 *
        ((∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (z.1.2 i)‖ ^ 2) *
         (∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (z.2.2 i)‖ ^ 2)))]
    · rw [Fintype.sum_prod_type]
      have h1' :
          ∑ x₁ : (ι0 × ι1) × (∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1),
            ∑ x₂ : (ι0 × ι1) × (∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1),
              ‖(productTestProj (bipartiteFamily ι0 ι1)
                  (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
                    (E₂.symm (x₁.1, x₂.1))‖ ^ 2 *
                ((∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (x₁.2 i)‖ ^ 2) *
                 (∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (x₂.2 i)‖ ^ 2)) =
          ∑ a₁ : ι0 × ι1, ∑ r₁ : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
            ∑ a₂ : ι0 × ι1, ∑ r₂ : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
              ‖(productTestProj (bipartiteFamily ι0 ι1)
                  (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
                    (E₂.symm (a₁, a₂))‖ ^ 2 *
                ((∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r₁ i)‖ ^ 2) *
                 (∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r₂ i)‖ ^ 2)) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a₁ _ => sum_congr rfl fun r₁ _ => ?_
        rw [Fintype.sum_prod_type]
      rw [h1']
      calc
        ∑ a₁ : ι0 × ι1, ∑ r₁ : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
            ∑ a₂ : ι0 × ι1, ∑ r₂ : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
              ‖(productTestProj (bipartiteFamily ι0 ι1)
                (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
                  (E₂.symm (a₁, a₂))‖ ^ 2 *
                ((∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r₁ i)‖ ^ 2) *
                 (∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r₂ i)‖ ^ 2))
          = ∑ a₁ : ι0 × ι1, ∑ a₂ : ι0 × ι1,
              ∑ r₁ : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
                ∑ r₂ : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
              ‖(productTestProj (bipartiteFamily ι0 ι1)
                (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
                  (E₂.symm (a₁, a₂))‖ ^ 2 *
                ((∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r₁ i)‖ ^ 2) *
                 (∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r₂ i)‖ ^ 2)) := by
              refine sum_congr rfl fun a₁ _ => sum_comm
        _ = (∑ q : (ι0 × ι1) × (ι0 × ι1),
              ‖(productTestProj (bipartiteFamily ι0 ι1)
                (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp (E₂.symm q)‖ ^ 2) *
            ((∑ r : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
                ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r i)‖ ^ 2) *
             (∑ r : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
                ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r i)‖ ^ 2)) := by
              simp_rw [← mul_sum, ← sum_mul]
              rw [← Fintype.sum_prod_type (f := fun q : (ι0 × ι1) × (ι0 × ι1) =>
                ‖(productTestProj (bipartiteFamily ι0 ι1)
                  (prodState (ofBipartiteState ψ₂) (ofBipartiteState ψ₂))).ofLp
                    (E₂.symm q)‖ ^ 2)]
    · intro ⟨x, y⟩
      rw [hproj_entry x y, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      congr 1
      have hfactor :
          ∏ i ∈ S₂, ‖(u i).ofLp (x i) * (u i).ofLp (y i)‖ ^ 2 =
          (∏ i ∈ S₂, ‖(u i).ofLp (x i)‖ ^ 2) * (∏ i ∈ S₂, ‖(u i).ofLp (y i)‖ ^ 2) := by
        simp_rw [norm_mul, mul_pow]
        exact Finset.prod_mul_distrib
      rw [hfactor]
      congr 1
      · rw [← Finset.prod_coe_sort S₂]
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp [S₂]) _ _ fun _ => rfl
      · rw [← Finset.prod_coe_sort S₂]
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp [S₂]) _ _ fun _ => rfl
  have h1 :
      ∑ r : ∀ i : { i : Fin n // 2 ≤ (i : ℕ) }, ι i.1,
        ∏ i : { i : Fin n // 2 ≤ (i : ℕ) }, ‖(u i.1).ofLp (r i)‖ ^ 2 = 1 := by
    rw [← Fintype.prod_sum fun (i : { i : Fin n // 2 ≤ (i : ℕ) }) a => ‖(u i.1).ofLp a‖ ^ 2]
    exact prod_eq_one fun i _ => by rw [← EuclideanSpace.norm_sq_eq, hu i.1 i.2, one_pow]
  rw [hsum, h1, mul_one, mul_one]
  exact Fintype.sum_equiv E₂.symm _ _ fun _ => rfl

/-- The explicit **extremizing bipartite state** `|ψ_ω⟩` (`eq:extremizer`) on
`ℂ^{cappedOptimizerLen ω} ⊗ ℂ^{cappedOptimizerLen ω}` with squared Schmidt coefficients
`(ω, …, ω, r)`. -/
noncomputable def extremizerBipartite (ω : ℝ) :
    EuclideanSpace ℂ (Fin (cappedOptimizerLen ω) × Fin (cappedOptimizerLen ω)) :=
  ∑ j : Fin (cappedOptimizerLen ω),
    ((Real.sqrt (cappedOptimizer ω j) : ℝ) : ℂ) • prodState (ket j) (ket j)

/-- `extremizerBipartite ω` is a unit vector for `ω > 0`. -/
theorem norm_extremizerBipartite {ω : ℝ} (hω0 : 0 < ω) :
    ‖extremizerBipartite ω‖ = 1 := by
  have hsq : ‖extremizerBipartite ω‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    have hself : ((‖extremizerBipartite ω‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (extremizerBipartite ω) (extremizerBipartite ω) := by
      rw [Complex.ofReal_pow]
      simpa only [Complex.coe_algebraMap] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (extremizerBipartite ω)).symm
    have hket : Orthonormal ℂ (fun j : Fin (cappedOptimizerLen ω) => ket j) := by
      rw [orthonormal_iff_ite]
      intro i j
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
    have hkk := orthonormal_iff_ite.mp hket
    rw [hself, extremizerBipartite, sum_inner]
    have hsum :
        ∑ j : Fin (cappedOptimizerLen ω),
          inner ℂ (((Real.sqrt (cappedOptimizer ω j) : ℝ) : ℂ) • prodState (ket j) (ket j))
            (∑ l : Fin (cappedOptimizerLen ω),
              ((Real.sqrt (cappedOptimizer ω l) : ℝ) : ℂ) • prodState (ket l) (ket l)) =
        ∑ j : Fin (cappedOptimizerLen ω), ((cappedOptimizer ω j : ℝ) : ℂ) := by
      refine sum_congr rfl fun j _ => ?_
      rw [inner_sum, sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, inner_prodState, hkk j j, ite_eq_left rfl,
          Complex.conj_ofReal, mul_one, mul_one, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (cappedOptimizer_nonneg hω0 j)]
      · intro l _ hlj
        rw [inner_smul_left, inner_smul_right, inner_prodState, hkk j l, ite_eq_right hlj.symm,
          zero_mul, mul_zero, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
    rw [hsum, ← Complex.ofReal_sum, sum_cappedOptimizer]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (extremizerBipartite ω)])

/-- `extremizerBipartite ω` has product overlap `ω` and product-test acceptance `(1 + s(ω)) / 2`. -/
theorem extremizerBipartite_spec {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    productOverlap (ofBipartiteState (extremizerBipartite ω)) = ω ∧
    productTestProb (ofBipartiteState (extremizerBipartite ω)) =
      (1 + cappedCollisionProb ω) / 2 := by
  have hket : Orthonormal ℂ (fun j : Fin (cappedOptimizerLen ω) => ket j) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
  have hex : extremizerBipartite ω =
      ∑ j : Fin (cappedOptimizerLen ω),
        ((Real.sqrt (cappedOptimizer ω j) : ℝ) : ℂ) • prodState (ket j) (ket j) := rfl
  constructor
  · obtain ⟨j₀, hj₀_eq, hj₀_max⟩ := bipartite_overlap_eq_max hket hket
      (cappedOptimizer_pos hω0) sum_cappedOptimizer hex
    obtain ⟨j₁, hj₁⟩ := exists_cappedOptimizer_eq hω0 hω1
    rw [← hj₀_eq]
    have h1 := hj₀_max j₁
    rw [hj₁] at h1
    exact le_antisymm (cappedOptimizer_le hω0 j₀) h1
  · rw [bipartite_productTestProb_eq hket hket (cappedOptimizer_pos hω0) sum_cappedOptimizer hex,
      sum_sq_cappedOptimizer, cappedCollisionProb_eq hω0]

/-- **Explicit bipartite extremizer tensored with product states on registers `2..n-1`**
(`prop:lower` and the "Moreover" clause of `thm:main-intro`): for every `n ≥ 2` and `ω ∈ (0, 1]`,
for any choice of dimensions `d i ≥ 1` on registers `i ≥ 2` and any unit vectors `u i` on those
registers, there is a unit `n`-partite state achieving exact overlap `ω` and product-test
acceptance `(1 + s(ω)) / 2`. -/
theorem exists_bipartite_extremizer {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ (d : Fin n → ℕ)
      (ψ₂ : EuclideanSpace ℂ (Fin (d ⟨0, by omega⟩) × Fin (d ⟨1, by omega⟩)))
      (u : ∀ i : Fin n, EuclideanSpace ℂ (Fin (d i))),
      (∀ i : Fin n, 2 ≤ (i : ℕ) → ‖u i‖ = 1) ∧
      ‖bipartiteTensorProduct hn ψ₂ u‖ = 1 ∧
      productOverlap (bipartiteTensorProduct hn ψ₂ u) = ω ∧
      productTestProb (bipartiteTensorProduct hn ψ₂ u) = (1 + cappedCollisionProb ω) / 2 := by
  let L := cappedOptimizerLen ω
  have hL_pos : 0 < L := by
    obtain ⟨j, _⟩ := exists_cappedOptimizer_eq hω0 hω1
    exact Nat.pos_of_ne_zero (fun h => by
      have h0 : cappedOptimizerLen ω = 0 := h
      rw [h0] at j
      exact Fin.elim0 j)
  let d : Fin n → ℕ := fun i => if (i : ℕ) < 2 then L else 1
  have hd0 : d ⟨0, by omega⟩ = L := by simp [d]
  have hd1 : d ⟨1, by omega⟩ = L := by simp [d]
  let e0 : Fin (d ⟨0, by omega⟩) ≃ Fin L := finCongr hd0
  let e1 : Fin (d ⟨1, by omega⟩) ≃ Fin L := finCongr hd1
  let ψ₂ : EuclideanSpace ℂ (Fin (d ⟨0, by omega⟩) × Fin (d ⟨1, by omega⟩)) :=
    WithLp.toLp 2 fun p => (extremizerBipartite ω).ofLp (e0 p.1, e1 p.2)
  let u : ∀ i : Fin n, EuclideanSpace ℂ (Fin (d i)) := fun i =>
    if h : (i : ℕ) < 2 then
      WithLp.toLp 2 fun _ => 0
    else
      have hdi : d i = 1 := by dsimp only [d]; rw [ite_eq_right h]
      ket ((finCongr hdi.symm) ⟨0, Nat.zero_lt_one⟩)
  have hu : ∀ i : Fin n, 2 ≤ (i : ℕ) → ‖u i‖ = 1 := fun i hi => by
    have hnot : ¬ (i : ℕ) < 2 := by omega
    dsimp only [u]
    rw [dite_eq_right hnot, norm_ket]
  have hψ₂_norm : ‖ψ₂‖ = 1 := by
    have hsq : ‖ψ₂‖ ^ 2 = ‖extremizerBipartite ω‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (Equiv.prodCongr e0 e1) _ _ fun _ => rfl
    rw [norm_extremizerBipartite hω0, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ₂])
  let eb : ∀ i : Fin 2, bipartiteFamily (Fin (d ⟨0, by omega⟩)) (Fin (d ⟨1, by omega⟩)) i ≃
      bipartiteFamily (Fin L) (Fin L) i := fun i =>
    match i with | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1
  have hre : reindexMultiState eb (ofBipartiteState ψ₂) =
      ofBipartiteState (extremizerBipartite ω) := by
    ext f
    rw [reindexMultiState_apply, ofBipartiteState_apply, ofBipartiteState_apply]
    change (extremizerBipartite ω).ofLp (e0 (e0.symm (f 0)), e1 (e1.symm (f 1))) = _
    simp
  have hspec := extremizerBipartite_spec hω0 hω1
  have hov₂ : productOverlap (ofBipartiteState ψ₂) = ω := by
    rw [← productOverlap_reindex eb, hre, hspec.1]
  have hpt₂ : productTestProb (ofBipartiteState ψ₂) = (1 + cappedCollisionProb ω) / 2 := by
    rw [← productTestProb_reindex eb, hre, hspec.2]
  have hne0 : Nonempty (Fin (d ⟨0, by omega⟩)) := ⟨e0.symm ⟨0, hL_pos⟩⟩
  have hne1 : Nonempty (Fin (d ⟨1, by omega⟩)) := ⟨e1.symm ⟨0, hL_pos⟩⟩
  refine ⟨d, ψ₂, u, hu, ?_, ?_, ?_⟩
  · rw [norm_bipartiteTensorProduct hn ψ₂ hu, hψ₂_norm]
  · rw [productOverlap_bipartiteTensorProduct hn ψ₂ hu hne0 hne1, hov₂]
  · rw [productTestProb_bipartiteTensorProduct hn ψ₂ hu, hpt₂]

/-- **Proposition (`prop:lower`, Extremizing construction — exact overlap)**:
for every `n ≥ 2` and `ω ∈ (0, 1]`, `PT_n(ω) ≥ (1 + s(ω)) / 2`. -/
theorem ptWorstCase_lower_bound {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    (1 + cappedCollisionProb ω) / 2 ≤ ptWorstCase n ω := by
  obtain ⟨d, ψ₂, u, _, hnorm, hov, hpt⟩ := exists_bipartite_extremizer hn hω0 hω1
  rw [← hpt]
  exact le_ptWorstCase_of_unit hnorm hov

/-- **Proposition (`prop:lower`, Extremizing construction — at-most overlap)**:
for every `n ≥ 2` and `ω ∈ (0, 1]`, `PT_n^≤(ω) ≥ (1 + s(ω)) / 2`. -/
theorem ptWorstCaseLe_lower_bound {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    (1 + cappedCollisionProb ω) / 2 ≤ ptWorstCaseLe n ω := by
  obtain ⟨d, ψ₂, u, _, hnorm, hov, hpt⟩ := exists_bipartite_extremizer hn hω0 hω1
  rw [← hpt]
  exact le_ptWorstCaseLe_of_unit hnorm hov.le

/-! ### Section 5 (`sec:first-swap`): Sharp first-SWAP reduction and branch-overlap constraint -/

/-- Canonical equivalence splitting `n + 1` registers into register `0` and registers `1, …, n`. -/
def firstCutEquiv {n : ℕ} (ι : Fin (n + 1) → Type*) :
    (∀ i : Fin (n + 1), ι i) ≃ ι 0 × (∀ j : Fin n, ι j.succ) where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext
    · simp
    · simp

/-- Tensor product `|a⟩ ⊗ |b⟩` across the first cut `H_1 | H_{[2:n+1]}`. -/
noncomputable def cutProdState {n : ℕ} {ι : Fin (n + 1) → Type*}
    (a : EuclideanSpace ℂ (ι 0)) (b : EuclideanSpace ℂ (∀ j : Fin n, ι j.succ)) :
    EuclideanSpace ℂ (∀ i : Fin (n + 1), ι i) :=
  WithLp.toLp 2 fun x => a.ofLp (x 0) * b.ofLp (fun j => x j.succ)

theorem cutProdState_apply {n : ℕ} {ι : Fin (n + 1) → Type*}
    (a : EuclideanSpace ℂ (ι 0)) (b : EuclideanSpace ℂ (∀ j : Fin n, ι j.succ))
    (x : ∀ i : Fin (n + 1), ι i) :
    (cutProdState a b).ofLp x = a.ofLp (x 0) * b.ofLp (fun j => x j.succ) := by
  rfl

/-- Inner product of two states factored across the first cut. -/
theorem inner_cutProdState {n : ℕ} {ι : Fin (n + 1) → Type*} [∀ i, Fintype (ι i)]
    (a a' : EuclideanSpace ℂ (ι 0)) (b b' : EuclideanSpace ℂ (∀ j : Fin n, ι j.succ)) :
    inner ℂ (cutProdState a b) (cutProdState a' b') = inner ℂ a a' * inner ℂ b b' := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hrew :
      ∑ x : ∀ i : Fin (n + 1), ι i, (cutProdState a' b').ofLp x * star ((cutProdState a b).ofLp x) =
      ∑ p : ι 0 × (∀ j : Fin n, ι j.succ),
        (a'.ofLp p.1 * star (a.ofLp p.1)) * (b'.ofLp p.2 * star (b.ofLp p.2)) := by
    refine Fintype.sum_equiv (firstCutEquiv ι) _ _ fun x => ?_
    simp only [cutProdState_apply, firstCutEquiv, Equiv.coe_fn_mk, star_mul']
    ring
  simp only [Pi.star_apply]
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

/-- Splitting a multipartite product state across the first cut. -/
theorem multiProdState_cons {n : ℕ} {ι : Fin (n + 1) → Type*}
    (a : EuclideanSpace ℂ (ι 0)) (v : ∀ j : Fin n, EuclideanSpace ℂ (ι j.succ)) :
    multiProdState (Fin.cons a v : ∀ i : Fin (n + 1), EuclideanSpace ℂ (ι i)) =
      cutProdState a (multiProdState v) := by
  ext x
  rw [multiProdState_apply, Fin.prod_univ_succ, cutProdState_apply, multiProdState_apply]
  simp

/-- Two-copy tensor product of a first-register two-copy state `A` and a rest-registers two-copy
state `B`. -/
private noncomputable def twoCopyCutProd {n : ℕ} {ι : Fin (n + 1) → Type*}
    (A : EuclideanSpace ℂ (ι 0 × ι 0))
    (B : EuclideanSpace ℂ ((∀ j : Fin n, ι j.succ) × (∀ j : Fin n, ι j.succ))) :
    EuclideanSpace ℂ ((∀ i : Fin (n + 1), ι i) × (∀ i : Fin (n + 1), ι i)) :=
  WithLp.toLp 2 fun p => A.ofLp (p.1 0, p.2 0) * B.ofLp (fun j => p.1 j.succ, fun j => p.2 j.succ)

private theorem inner_twoCopyCutProd {n : ℕ} {ι : Fin (n + 1) → Type*} [∀ i, Fintype (ι i)]
    (A A' : EuclideanSpace ℂ (ι 0 × ι 0))
    (B B' : EuclideanSpace ℂ ((∀ j : Fin n, ι j.succ) × (∀ j : Fin n, ι j.succ))) :
    inner ℂ (twoCopyCutProd A B) (twoCopyCutProd A' B') = inner ℂ A A' * inner ℂ B B' := by
  let E : ((∀ i : Fin (n + 1), ι i) × (∀ i : Fin (n + 1), ι i)) ≃
      (ι 0 × ι 0) × ((∀ j : Fin n, ι j.succ) × (∀ j : Fin n, ι j.succ)) :=
    { toFun := fun p => ((p.1 0, p.2 0), (fun j => p.1 j.succ, fun j => p.2 j.succ))
      invFun := fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
      left_inv := fun ⟨x, y⟩ => by
        ext i <;> refine Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ => by simp }
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  have hrew :
      ∑ p, (twoCopyCutProd A' B').ofLp p * star ((twoCopyCutProd A B).ofLp p) =
      ∑ q : (ι 0 × ι 0) × ((∀ j : Fin n, ι j.succ) × (∀ j : Fin n, ι j.succ)),
        (A'.ofLp q.1 * star (A.ofLp q.1)) * (B'.ofLp q.2 * star (B.ofLp q.2)) := by
    refine Fintype.sum_equiv E _ _ fun p => ?_
    simp only [twoCopyCutProd, E, Equiv.coe_fn_mk, star_mul']
    ring
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

private theorem norm_twoCopyCutProd_sq {n : ℕ} {ι : Fin (n + 1) → Type*} [∀ i, Fintype (ι i)]
    (A : EuclideanSpace ℂ (ι 0 × ι 0))
    (B : EuclideanSpace ℂ ((∀ j : Fin n, ι j.succ) × (∀ j : Fin n, ι j.succ))) :
    ‖twoCopyCutProd A B‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have h := inner_twoCopyCutProd A A B B
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
  simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] using h

private theorem productTestProj_twoCopyCutProd {n : ℕ} {ι : Fin (n + 1) → Type*}
    (A : EuclideanSpace ℂ (ι 0 × ι 0))
    (B : EuclideanSpace ℂ ((∀ j : Fin n, ι j.succ) × (∀ j : Fin n, ι j.succ))) :
    productTestProj ι (twoCopyCutProd A B) =
      twoCopyCutProd (symProj (ι 0) A) (productTestProj (fun j : Fin n => ι j.succ) B) := by
  classical
  ext ⟨x, y⟩
  rw [productTestProj_apply]
  simp only [twoCopyCutProd, symProj_apply, productTestProj_apply]
  let eSet : Finset (Fin (n + 1)) ≃ Bool × Finset (Fin n) :=
    { toFun := fun S => (decide ((0 : Fin (n + 1)) ∈ S), univ.filter fun j : Fin n => j.succ ∈ S)
      invFun := fun ⟨b, T⟩ =>
        univ.filter fun i : Fin (n + 1) =>
          Fin.cases b (fun j => decide (j ∈ T)) i
      left_inv := fun S => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨b, T⟩ => by
        ext
        · simp
        · simp }
  rw [Fintype.sum_equiv eSet _ (fun q : Bool × Finset (Fin n) =>
    A.ofLp (if q.1 then (y 0, x 0) else (x 0, y 0)) *
      B.ofLp (swapSubset q.2 (fun j => x j.succ) (fun j => y j.succ),
              swapSubset q.2 (fun j => y j.succ) (fun j => x j.succ)))]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.swap_prod_mk, pow_succ]
    rw [← mul_sum, ← mul_sum, ← add_mul]
    ring
  · intro S
    simp only [eSet, Equiv.coe_fn_mk, swapSubset_apply, decide_eq_true_eq]
    congr 1
    · by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
    · exact congrArg B.ofLp (Prod.ext
        (funext fun j : Fin n => by by_cases hj : j.succ ∈ S <;> simp [swapSubset_apply, hj])
        (funext fun j : Fin n => by by_cases hj : j.succ ∈ S <;> simp [swapSubset_apply, hj]))

/-- **Lemma (`lem:first-swap`, First-SWAP reduction)**: for `n + 1 ≥ 2` parties and a Schmidt
decomposition `|ψ⟩ = ∑ i, √(λ_i) |a_i⟩|b_i⟩` across `H_1 | H_{[2:n+1]}`,
`PT_{n+1}(|ψ⟩) ≤ ∑_i λ_i² PT_n(|b_i⟩) + ∑_{i < j} λ_i λ_j`. -/
theorem first_swap_reduction {n : ℕ} {ι : Fin (n + 1) → Type*} [∀ i, Fintype (ι i)]
    {κ : Type*} [Fintype κ] [LinearOrder κ]
    {ψ : EuclideanSpace ℂ (∀ i : Fin (n + 1), ι i)} {lam : κ → ℝ}
    {a : κ → EuclideanSpace ℂ (ι 0)} {b : κ → EuclideanSpace ℂ (∀ j : Fin n, ι j.succ)}
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (hlam_pos : ∀ i, 0 < lam i)
    (hψ : ψ = ∑ i : κ, ((Real.sqrt (lam i) : ℝ) : ℂ) • cutProdState (a i) (b i)) :
    productTestProb ψ ≤
      ∑ i : κ, lam i ^ 2 * productTestProb (b i) +
      ∑ i : κ, ∑ j ∈ univ.filter (fun j : κ => i < j), lam i * lam j := by
  classical
  let ιRest : Fin n → Type _ := fun j => ι j.succ
  let P_rest := productTestProj ιRest
  have haa := orthonormal_iff_ite.mp ha
  have hbb := orthonormal_iff_ite.mp hb
  -- Expand `Π_{Prod, n+1}(ψ ⊗ ψ)` into orthogonal diagonal and off-diagonal branches.
  have hprod_expand :
      prodState ψ ψ =
        ∑ i : κ, ∑ j : κ,
          (((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam j) : ℝ) : ℂ)) •
            twoCopyCutProd (prodState (a i) (a j)) (prodState (b i) (b j)) := by
    ext ⟨x, y⟩
    simp only [prodState_apply, hψ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, cutProdState_apply, twoCopyCutProd]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  let diagBranch (i : κ) :
      EuclideanSpace ℂ ((∀ k : Fin (n + 1), ι k) × (∀ k : Fin (n + 1), ι k)) :=
    ((lam i : ℝ) : ℂ) •
      twoCopyCutProd (prodState (a i) (a i)) (P_rest (prodState (b i) (b i)))
  let symA (i j : κ) : EuclideanSpace ℂ (ι 0 × ι 0) :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (prodState (a i) (a j) + prodState (a j) (a i))
  let symB (i j : κ) :
      EuclideanSpace ℂ ((∀ k : Fin n, ιRest k) × (∀ k : Fin n, ιRest k)) :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (prodState (b i) (b j) + prodState (b j) (b i))
  let offBranch (p : { p : κ × κ // p.1 < p.2 }) :
      EuclideanSpace ℂ ((∀ k : Fin (n + 1), ι k) × (∀ k : Fin (n + 1), ι k)) :=
    ((Real.sqrt (lam p.1.1 * lam p.1.2) : ℝ) : ℂ) •
      twoCopyCutProd (symA p.1.1 p.1.2) (P_rest (symB p.1.1 p.1.2))
  -- Apply `productTestProj` term-by-term and pair `(i, j)` with `(j, i)` for `i < j`.
  have hproj_eq :
      productTestProj ι (prodState ψ ψ) =
        (∑ i : κ, diagBranch i) + ∑ p : { p : κ × κ // p.1 < p.2 }, offBranch p := by
    rw [hprod_expand, map_sum]
    simp_rw [map_sum, map_smul, productTestProj_twoCopyCutProd]
    -- Split `∑ i, ∑ j` into diagonal `i = j`, upper `i < j`, and lower `j < i`.
    have hsplit (f : κ → κ →
        EuclideanSpace ℂ ((∀ k : Fin (n + 1), ι k) × (∀ k : Fin (n + 1), ι k))) :
        ∑ i : κ, ∑ j : κ, f i j =
          (∑ i : κ, f i i) +
            ∑ p : { p : κ × κ // p.1 < p.2 }, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
      rw [← Fintype.sum_prod_type (f := fun q : κ × κ => f q.1 q.2)]
      have hpart :
          ∑ q : κ × κ, f q.1 q.2 =
            (∑ q ∈ univ.filter (fun q : κ × κ => q.1 = q.2), f q.1 q.2) +
            ((∑ q ∈ univ.filter (fun q : κ × κ => q.1 < q.2), f q.1 q.2) +
             (∑ q ∈ univ.filter (fun q : κ × κ => q.2 < q.1), f q.1 q.2)) := by
        rw [← sum_filter_add_sum_filter_not univ (fun q : κ × κ => q.1 = q.2)]
        congr 1
        rw [← sum_filter_add_sum_filter_not (univ.filter fun q : κ × κ => ¬ q.1 = q.2)
          (fun q : κ × κ => q.1 < q.2)]
        congr 1
        · refine sum_congr ?_ fun _ _ => rfl
          ext q; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
        · refine sum_congr ?_ fun _ _ => rfl
          ext q; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨hne, hnl⟩ => lt_of_le_of_ne (not_lt.mp hnl) (Ne.symm hne),
            fun h => ⟨ne_of_gt h, not_lt.mpr h.le⟩⟩
      rw [hpart]
      congr 1
      · refine sum_nbij (fun q => q.1) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro q₁ hq₁ q₂ hq₂ heq
          have h1 := (mem_filter.mp hq₁).2
          have h2 := (mem_filter.mp hq₂).2
          exact Prod.ext heq (h1.symm.trans (heq.trans h2))
        · intro i _
          exact ⟨(i, i), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
        · intro q hq
          have h1 := (mem_filter.mp hq).2
          rw [h1]
      · rw [sum_add_distrib]
        congr 1
        · rw [← Finset.sum_coe_sort (univ.filter fun q : κ × κ => q.1 < q.2)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun q => by simp) _ _ fun _ => rfl
        · rw [← Finset.sum_coe_sort (univ.filter fun q : κ × κ => q.2 < q.1)]
          let eSwap : { q : κ × κ // q ∈ univ.filter fun q : κ × κ => q.2 < q.1 } ≃
              { p : κ × κ // p.1 < p.2 } :=
            { toFun := fun q => ⟨q.1.swap, (mem_filter.mp q.2).2⟩
              invFun := fun p => ⟨p.1.swap, mem_filter.mpr ⟨mem_univ _, p.2⟩⟩
              left_inv := fun q => Subtype.ext (Prod.swap_swap _)
              right_inv := fun p => Subtype.ext (Prod.swap_swap _) }
          exact Fintype.sum_equiv eSwap _ _ fun _ => rfl
    rw [hsplit]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      have hsym_diag : symProj (ι 0) (prodState (a i) (a i)) = prodState (a i) (a i) := by
        ext ⟨u, v⟩
        simp only [symProj_apply, prodState_apply, Prod.swap_prod_mk]
        ring
      have hsq : ((Real.sqrt (lam i) : ℝ) : ℂ) * ((Real.sqrt (lam i) : ℝ) : ℂ) =
          ((lam i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos i).le]
      rw [hsym_diag, hsq]
    · refine sum_congr rfl fun p _ => ?_
      have hsym_ij : symProj (ι 0) (prodState (a p.1.1) (a p.1.2)) =
          (2⁻¹ : ℂ) • (prodState (a p.1.1) (a p.1.2) + prodState (a p.1.2) (a p.1.1)) := by
        ext ⟨u, v⟩
        simp only [symProj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_add, Pi.add_apply, prodState_apply, Prod.swap_prod_mk]
        ring
      have hsym_ji : symProj (ι 0) (prodState (a p.1.2) (a p.1.1)) =
          (2⁻¹ : ℂ) • (prodState (a p.1.1) (a p.1.2) + prodState (a p.1.2) (a p.1.1)) := by
        ext ⟨u, v⟩
        simp only [symProj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_add, Pi.add_apply, prodState_apply, Prod.swap_prod_mk]
        ring
      have hsqrt_mul :
          ((Real.sqrt (lam p.1.1) : ℝ) : ℂ) * ((Real.sqrt (lam p.1.2) : ℝ) : ℂ) =
            ((Real.sqrt (lam p.1.1 * lam p.1.2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hlam_pos p.1.1).le]
      have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        push_cast
        rfl
      ext ⟨x, y⟩
      simp only [offBranch, symA, symB, hsym_ij, hsym_ji, hsqrt_mul, map_smul, map_add,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        twoCopyCutProd]
      rw [mul_comm ((Real.sqrt (lam p.1.2) : ℝ) : ℂ), hsqrt_mul]
      calc
        ((Real.sqrt (lam p.1.1 * lam p.1.2) : ℝ) : ℂ) *
            ((2⁻¹ : ℂ) * ((prodState (a p.1.1) (a p.1.2)).ofLp (x 0, y 0) +
              (prodState (a p.1.2) (a p.1.1)).ofLp (x 0, y 0)) *
              (P_rest (prodState (b p.1.1) (b p.1.2))).ofLp
                (fun j => x j.succ, fun j => y j.succ)) +
        ((Real.sqrt (lam p.1.1 * lam p.1.2) : ℝ) : ℂ) *
            ((2⁻¹ : ℂ) * ((prodState (a p.1.1) (a p.1.2)).ofLp (x 0, y 0) +
              (prodState (a p.1.2) (a p.1.1)).ofLp (x 0, y 0)) *
              (P_rest (prodState (b p.1.2) (b p.1.1))).ofLp
                (fun j => x j.succ, fun j => y j.succ))
          = ((Real.sqrt (lam p.1.1 * lam p.1.2) : ℝ) : ℂ) *
              ((2⁻¹ : ℂ) * ((prodState (a p.1.1) (a p.1.2)).ofLp (x 0, y 0) +
                (prodState (a p.1.2) (a p.1.1)).ofLp (x 0, y 0)) *
                ((P_rest (prodState (b p.1.1) (b p.1.2))).ofLp
                    (fun j => x j.succ, fun j => y j.succ) +
                 (P_rest (prodState (b p.1.2) (b p.1.1))).ofLp
                    (fun j => x j.succ, fun j => y j.succ))) := by
              ring
        _ = _ := by rw [← hhalf]; ring
  -- Pairwise orthogonality of all diagonal and off-diagonal branches via the first register!
  have horth_dd {i j : κ} (hij : i ≠ j) : inner ℂ (diagBranch i) (diagBranch j) = 0 := by
    simp only [diagBranch, inner_smul_left, inner_smul_right, inner_twoCopyCutProd, inner_prodState,
      haa i j, ite_eq_right hij, zero_mul, mul_zero]
  have horth_do (i : κ) (p : { p : κ × κ // p.1 < p.2 }) :
      inner ℂ (diagBranch i) (offBranch p) = 0 := by
    have hinnerA : inner ℂ (prodState (a i) (a i)) (symA p.1.1 p.1.2) = 0 := by
      simp only [symA, inner_smul_right, inner_add_right, inner_prodState]
      have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have h1 : inner ℂ (a i) (a p.1.1) * inner ℂ (a i) (a p.1.2) = 0 := by
        by_cases hi : i = p.1.1
        · rw [hi, haa p.1.1 p.1.2, ite_eq_right hne, mul_zero]
        · rw [haa i p.1.1, ite_eq_right hi, zero_mul]
      have h2 : inner ℂ (a i) (a p.1.2) * inner ℂ (a i) (a p.1.1) = 0 := by
        rw [mul_comm, h1]
      rw [h1, h2, add_zero, mul_zero]
    simp only [diagBranch, offBranch, inner_smul_left, inner_smul_right, inner_twoCopyCutProd,
      hinnerA, zero_mul, mul_zero]
  have horth_oo {p q : { p : κ × κ // p.1 < p.2 }} (hpq : p ≠ q) :
      inner ℂ (offBranch p) (offBranch q) = 0 := by
    have hinnerA : inner ℂ (symA p.1.1 p.1.2) (symA q.1.1 q.1.2) = 0 := by
      simp only [symA, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_prodState]
      have h1 : inner ℂ (a p.1.1) (a q.1.1) * inner ℂ (a p.1.2) (a q.1.2) = 0 := by
        by_cases h11 : p.1.1 = q.1.1
        · have h22 : p.1.2 ≠ q.1.2 := fun h22 => hpq (Subtype.ext (Prod.ext h11 h22))
          rw [haa p.1.2 q.1.2, ite_eq_right h22, mul_zero]
        · rw [haa p.1.1 q.1.1, ite_eq_right h11, zero_mul]
      have h2 : inner ℂ (a p.1.1) (a q.1.2) * inner ℂ (a p.1.2) (a q.1.1) = 0 := by
        by_cases h12 : p.1.1 = q.1.2
        · have h21 : p.1.2 ≠ q.1.1 := fun h21 => by
            have := lt_trans p.2 (h21.symm ▸ q.2)
            exact lt_irrefl _ (h12 ▸ this)
          rw [haa p.1.2 q.1.1, ite_eq_right h21, mul_zero]
        · rw [haa p.1.1 q.1.2, ite_eq_right h12, zero_mul]
      have h3 : inner ℂ (a p.1.2) (a q.1.1) * inner ℂ (a p.1.1) (a q.1.2) = 0 := by
        rw [mul_comm, h2]
      have h4 : inner ℂ (a p.1.2) (a q.1.2) * inner ℂ (a p.1.1) (a q.1.1) = 0 := by
        rw [mul_comm, h1]
      rw [h1, h2, h3, h4]
      ring
    simp only [offBranch, inner_smul_left, inner_smul_right, inner_twoCopyCutProd, hinnerA,
      zero_mul, mul_zero]
  -- Pythagoras on orthogonal sum `∑ diagBranch + ∑ offBranch`.
  have hsum_orth {α : Type _} (s : Finset α)
      (f : α → EuclideanSpace ℂ ((∀ k : Fin (n + 1), ι k) × (∀ k : Fin (n + 1), ι k)))
      (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (f i) (f j) = 0) :
      ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_sum]
    have hself : ((‖∑ i ∈ s, f i‖ : ℂ) ^ 2) = inner ℂ (∑ i ∈ s, f i) (∑ i ∈ s, f i) := by
      simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
    rw [hself, sum_inner]
    refine sum_congr rfl fun i hi => ?_
    rw [inner_sum, sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
    · intro j hj hji
      exact hf i hi j hj hji.symm
    · intro h; exact (h hi).elim
  have hinner_cross :
      inner ℂ (∑ i : κ, diagBranch i) (∑ p : { p : κ × κ // p.1 < p.2 }, offBranch p) = 0 := by
    rw [sum_inner]
    refine sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    exact sum_eq_zero fun p _ => horth_do i p
  have hpt_eq :
      productTestProb ψ =
        (∑ i : κ, ‖diagBranch i‖ ^ 2) + ∑ p : { p : κ × κ // p.1 < p.2 }, ‖offBranch p‖ ^ 2 := by
    rw [productTestProb_eq_norm_sq, hproj_eq]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner_cross
    rw [← sq, ← sq, ← sq] at hpyth
    rw [hpyth, hsum_orth univ diagBranch (fun i _ j _ hij => horth_dd hij),
      hsum_orth univ offBranch (fun p _ q _ hpq => horth_oo hpq)]
  -- Compute `‖diagBranch i‖² = λ_i² PT_n(|b_i⟩)` and bound `‖offBranch p‖² ≤ λ_i λ_j`.
  have hdiag_norm (i : κ) : ‖diagBranch i‖ ^ 2 = lam i ^ 2 * productTestProb (b i) := by
    dsimp only [diagBranch]
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hlam_pos i).le,
      norm_twoCopyCutProd_sq, norm_prodState, ha.1 i, mul_one, one_pow, one_mul,
      productTestProb_eq_norm_sq]
  have hoff_norm (p : { p : κ × κ // p.1 < p.2 }) :
      ‖offBranch p‖ ^ 2 ≤ lam p.1.1 * lam p.1.2 := by
    have hnormA : ‖symA p.1.1 p.1.2‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      have hself : ((‖symA p.1.1 p.1.2‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (symA p.1.1 p.1.2) (symA p.1.1 p.1.2) := by
        rw [Complex.ofReal_pow]
        simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
      rw [hself]
      simp only [symA, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_prodState, Complex.conj_ofReal, haa p.1.1 p.1.1, haa p.1.2 p.1.2,
        haa p.1.1 p.1.2, haa p.1.2 p.1.1, ↓reduceIte, ite_eq_right (ne_of_lt p.2),
        ite_eq_right (ne_of_gt p.2)]
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        push_cast; rfl
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 * 1 + 0 * 0) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (0 * 0 + 1 * 1))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 := by ring
        _ = 1 := by rw [h2]; norm_num
    have hnormB : ‖symB p.1.1 p.1.2‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      have hself : ((‖symB p.1.1 p.1.2‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (symB p.1.1 p.1.2) (symB p.1.1 p.1.2) := by
        rw [Complex.ofReal_pow]
        simpa only [Complex.coe_algebraMap] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm
      rw [hself]
      simp only [symB, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_prodState, Complex.conj_ofReal, hbb p.1.1 p.1.1, hbb p.1.2 p.1.2,
        hbb p.1.1 p.1.2, hbb p.1.2 p.1.1, ↓reduceIte, ite_eq_right (ne_of_lt p.2),
        ite_eq_right (ne_of_gt p.2)]
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        push_cast; rfl
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 * 1 + 0 * 0) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (0 * 0 + 1 * 1))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 := by ring
        _ = 1 := by rw [h2]; norm_num
    have hcontr : ‖P_rest (symB p.1.1 p.1.2)‖ ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_productTestProj_le (symB p.1.1 p.1.2))
      rwa [hnormB] at h
    have hprod_nn : 0 ≤ lam p.1.1 * lam p.1.2 := mul_nonneg (hlam_pos _).le (hlam_pos _).le
    dsimp only [offBranch]
    rw [norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hprod_nn,
      norm_twoCopyCutProd_sq, hnormA, one_mul]
    exact mul_le_of_le_one_right hprod_nn hcontr
  have hoff_sum :
      ∑ p : { p : κ × κ // p.1 < p.2 }, lam p.1.1 * lam p.1.2 =
        ∑ i : κ, ∑ j ∈ univ.filter (fun j : κ => i < j), lam i * lam j := by
    let eSig : { p : κ × κ // p.1 < p.2 } ≃ Σ i : κ, { j : κ // i < j } :=
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Fintype.sum_equiv eSig _ (fun s => lam s.1 * lam s.2.1) fun _ => rfl).trans ?_
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort (univ.filter fun j : κ => i < j)]
    let eFilt : { j : κ // j ∈ univ.filter fun j : κ => i < j } ≃ { j : κ // i < j } :=
      Equiv.subtypeEquivRight fun j => by simp
    exact (Fintype.sum_equiv eFilt _ _ fun _ => rfl).symm
  rw [hpt_eq]
  simp_rw [hdiag_norm]
  rw [← hoff_sum]
  exact add_le_add_right (sum_le_sum fun p _ => hoff_norm p) _

/-- **Lemma (`lem:branch-overlap`, Branch-overlap constraint)**: in the Schmidt decomposition
`|ψ⟩ = ∑_i √(λ_i) |a_i⟩|b_i⟩` across `H_1 | H_{[2:n+1]}`, every branch satisfies
`λ_i * Overlap_n(|b_i⟩) ≤ Overlap_{n+1}(|ψ⟩)`. -/
theorem branch_overlap_constraint {n : ℕ} {ι : Fin (n + 1) → Type*} [∀ i, Fintype (ι i)]
    {κ : Type*} [Fintype κ]
    {ψ : EuclideanSpace ℂ (∀ i : Fin (n + 1), ι i)} {lam : κ → ℝ}
    {a : κ → EuclideanSpace ℂ (ι 0)} {b : κ → EuclideanSpace ℂ (∀ j : Fin n, ι j.succ)}
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (hlam_pos : ∀ i, 0 < lam i)
    (hψ : ψ = ∑ i : κ, ((Real.sqrt (lam i) : ℝ) : ℂ) • cutProdState (a i) (b i))
    (i : κ) :
    lam i * productOverlap (b i) ≤ productOverlap ψ := by
  classical
  have hι_rest : ∀ j : Fin n, Nonempty (ι j.succ) :=
    nonempty_of_norm_multi_eq_one (hb.1 i)
  obtain ⟨v, hv, hv_eq⟩ := exists_productOverlap_eq hι_rest (b i)
  let u : ∀ k : Fin (n + 1), EuclideanSpace ℂ (ι k) := Fin.cons (a i) v
  have hu : ∀ k : Fin (n + 1), ‖u k‖ = 1 := fun k => by
    refine Fin.cases ?_ ?_ k
    · simpa [u] using ha.1 i
    · intro j; simpa [u] using hv j
  have hle := norm_inner_multiProdState_sq_le_productOverlap ψ hu
  have hinner : inner ℂ ψ (multiProdState u) =
      ((Real.sqrt (lam i) : ℝ) : ℂ) * inner ℂ (b i) (multiProdState v) := by
    rw [hψ, multiProdState_cons, sum_inner, sum_eq_single i]
    · rw [inner_smul_left, inner_cutProdState, Complex.conj_ofReal,
        (orthonormal_iff_ite.mp ha) i i, ite_eq_left rfl, one_mul]
    · intro j _ hji
      rw [inner_smul_left, inner_cutProdState, (orthonormal_iff_ite.mp ha) j i, ite_eq_right hji,
        zero_mul, mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  rw [hinner, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hlam_pos i).le, hv_eq] at hle
  exact hle

/-! ### Section 6 & 1 (`prop:upper`, `thm:main-intro`, `cor:small-overlap`, `cor:at-most`) -/

/-- **Proposition (`prop:upper`, Upper bound on `PT_n(|ψ⟩)`)**: for every `n ≥ 1` and every
finite-dimensional `n`-partite unit state `|ψ⟩`,
`PT_n(|ψ⟩) ≤ (1 + s(Overlap_n(|ψ⟩))) / 2`. -/
theorem productTestProb_le_capped_curve :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
      {ψ : EuclideanSpace ℂ (∀ i : Fin n, ι i)}, ‖ψ‖ = 1 →
      productTestProb ψ ≤ (1 + cappedCollisionProb (productOverlap ψ)) / 2
  | 0, hn, _, _, _, _ => (Nat.not_succ_le_zero 0 hn).elim
  | 1, _, ι, _, ψ, hψ => by
    rw [productTestProb_one hψ, productOverlap_one hψ, cappedCollisionProb_one]
    norm_num
  | n + 2, _, ι, _, ψ, hψ => by
    -- Rewrite `ψ` across the first cut `0 | {1, …, n + 1}` and apply Schmidt decomposition.
    let ψcut : EuclideanSpace ℂ (ι 0 × (∀ j : Fin (n + 1), ι j.succ)) :=
      WithLp.toLp 2 fun p => ψ.ofLp ((firstCutEquiv ι).symm p)
    have hψcut_norm : ‖ψcut‖ = 1 := by
      have hsq : ‖ψcut‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (firstCutEquiv ι).symm _ _ fun _ => rfl
      rw [hψ, one_pow] at hsq
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψcut])
    obtain ⟨r, lam, a, b, ha, hb, hlam_pos, hlam_sum, hschmidt⟩ :=
      exists_schmidt_decomposition hψcut_norm
    have hψ_schmidt :
        ψ = ∑ i : Fin r, ((Real.sqrt (lam i) : ℝ) : ℂ) • cutProdState (a i) (b i) := by
      ext x
      have hx := congrArg (fun v : EuclideanSpace ℂ _ => v.ofLp (firstCutEquiv ι x)) hschmidt
      have hlhs : ψcut.ofLp (firstCutEquiv ι x) = ψ.ofLp x := by
        change ψ.ofLp ((firstCutEquiv ι).symm (firstCutEquiv ι x)) = ψ.ofLp x
        rw [Equiv.symm_apply_apply]
      rw [hlhs] at hx
      rw [hx, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      simp [cutProdState_apply, firstCutEquiv]
    -- Step 1: First-SWAP reduction (`lem:first-swap`).
    have hstep1 := first_swap_reduction ha hb hlam_pos hψ_schmidt
    -- Step 2: Induction hypothesis on each `(n + 1)`-partite branch `b i`.
    have hih (i : Fin r) :
        productTestProb (b i) ≤ (1 + cappedCollisionProb (productOverlap (b i))) / 2 :=
      productTestProb_le_capped_curve (Nat.succ_pos n) (hb.1 i)
    -- Step 3: Algebraic identity `(1/2) ∑ λ_i² + ∑_{i < j} λ_i λ_j = (1/2) (∑ λ_i)² = 1/2`.
    have halg :
        (1 / 2 : ℝ) * ∑ i : Fin r, lam i ^ 2 +
          ∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => i < j), lam i * lam j = 1 / 2 := by
      have hsq_expand :
          (∑ i : Fin r, lam i) ^ 2 =
            (∑ i : Fin r, lam i ^ 2) +
              2 * ∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => i < j), lam i * lam j := by
        rw [sq, sum_mul_sum]
        have hpart :
            ∑ i : Fin r, ∑ j : Fin r, lam i * lam j =
              (∑ i : Fin r, lam i ^ 2) +
                (∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => i < j), lam i * lam j) +
                (∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => j < i), lam i * lam j) := by
          have hrow (i : Fin r) :
              ∑ j : Fin r, lam i * lam j =
                lam i ^ 2 +
                  (∑ j ∈ univ.filter (fun j : Fin r => i < j), lam i * lam j) +
                  (∑ j ∈ univ.filter (fun j : Fin r => j < i), lam i * lam j) := by
            rw [← add_sum_erase _ _ (mem_univ i)]
            rw [← sum_filter_add_sum_filter_not (univ.erase i) (fun j : Fin r => i < j)]
            have hlt : (univ.erase i).filter (fun j : Fin r => i < j) =
                univ.filter (fun j : Fin r => i < j) := by
              ext j; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
              exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
            have hgt : (univ.erase i).filter (fun j : Fin r => ¬ i < j) =
                univ.filter (fun j : Fin r => j < i) := by
              ext j; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
              exact ⟨fun ⟨hne, hnl⟩ => lt_of_le_of_ne (not_lt.mp hnl) hne,
                fun h => ⟨ne_of_lt h, not_lt.mpr h.le⟩⟩
            rw [hlt, hgt, sq]
            ring
          simp_rw [hrow, sum_add_distrib]
        have hsym :
            ∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => j < i), lam i * lam j =
            ∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => i < j), lam i * lam j := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          by_cases h : i < j <;> simp [h, mul_comm]
        rw [hpart, hsym]
        ring
      rw [hlam_sum, one_pow] at hsq_expand
      linarith
    -- Step 4: Branch-overlap (`lem:branch-overlap`) + capped refinement (`lem:refinement`).
    have href :
        ∑ i : Fin r, lam i ^ 2 * cappedCollisionProb (productOverlap (b i)) ≤
          cappedCollisionProb (productOverlap ψ) :=
      capped_refinement_ineq (fun i => (hlam_pos i).le) hlam_sum
        (fun i => ⟨productOverlap_pos (hb.1 i), productOverlap_le_one (hb.1 i)⟩)
        (fun i _ => branch_overlap_constraint ha hb hlam_pos hψ_schmidt i)
    -- Step 5: Combine all inequalities.
    have hdiag_le :
        ∑ i : Fin r, lam i ^ 2 * productTestProb (b i) ≤
          (1 / 2 : ℝ) * ∑ i : Fin r, lam i ^ 2 +
            (1 / 2 : ℝ) * ∑ i : Fin r, lam i ^ 2 * cappedCollisionProb (productOverlap (b i)) := by
      have hterm (i : Fin r) :
          lam i ^ 2 * productTestProb (b i) ≤
            (1 / 2 : ℝ) * lam i ^ 2 +
              (1 / 2 : ℝ) * (lam i ^ 2 * cappedCollisionProb (productOverlap (b i))) := by
        have h := mul_le_mul_of_nonneg_left (hih i) (sq_nonneg (lam i))
        linarith
      calc
        ∑ i : Fin r, lam i ^ 2 * productTestProb (b i)
          ≤ ∑ i : Fin r, ((1 / 2 : ℝ) * lam i ^ 2 +
              (1 / 2 : ℝ) * (lam i ^ 2 * cappedCollisionProb (productOverlap (b i)))) :=
            sum_le_sum fun i _ => hterm i
        _ = (1 / 2 : ℝ) * ∑ i : Fin r, lam i ^ 2 +
              (1 / 2 : ℝ) *
                ∑ i : Fin r, lam i ^ 2 * cappedCollisionProb (productOverlap (b i)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith

/-- **Theorem (`thm:main-intro`, Eq. `eq:main-intro`)**: for every `n ≥ 2` and every `ω ∈ (0, 1]`,
`PT_n(ω) = (1 + s(ω)) / 2`. -/
theorem exact_product_test_curve {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ptWorstCase n ω = (1 + cappedCollisionProb ω) / 2 := by
  apply le_antisymm
  · obtain ⟨d, ψ₂, u, _, hnorm, hov, _⟩ := exists_bipartite_extremizer hn hω0 hω1
    refine ptWorstCase_le_of_forall ⟨d, bipartiteTensorProduct hn ψ₂ u, hnorm, hov⟩ ?_
    intro _ ψ hψ hψ_ov
    rw [← hψ_ov]
    exact productTestProb_le_capped_curve (by omega) hψ
  · exact ptWorstCase_lower_bound hn hω0 hω1

/-- **Theorem (`thm:main-intro`, Eq. `eq:main-piecewise-intro`)**: closed form with
`m = ⌊1 / ω⌋`, `PT_n(ω) = (1 + m ω² + (1 - m ω)²) / 2`. -/
theorem exact_product_test_curve_closed {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ptWorstCase n ω =
      ((1 : ℝ) + (Nat.floor (1 / ω) : ℝ) * ω ^ 2 + (1 - (Nat.floor (1 / ω) : ℝ) * ω) ^ 2) / 2 := by
  rw [exact_product_test_curve hn hω0 hω1, cappedCollisionProb_eq hω0]
  ring

/-- **Theorem (`thm:main-intro`, Eq. `eq:main-piece-m-intro`)**: on each piece
`ω ∈ (1 / (m + 1), 1 / m]` (`m ≥ 1`), `PT_n(ω) = 1 - m ω + m (m + 1) / 2 * ω²`. -/
theorem exact_product_test_curve_piece {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ω : ℝ}
    (hlo : 1 / ((m : ℝ) + 1) < ω) (hhi : ω ≤ 1 / (m : ℝ)) :
    ptWorstCase n ω = 1 - (m : ℝ) * ω + (m : ℝ) * ((m : ℝ) + 1) / 2 * ω ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hω0 : 0 < ω := lt_trans (by positivity) hlo
  have hω1 : ω ≤ 1 := hhi.trans (div_le_one hm_pos |>.mpr (by exact_mod_cast hm))
  rw [exact_product_test_curve hn hω0 hω1, half_one_add_cappedCollisionProb_piece hm hlo hhi]

/-- **Corollary (`cor:small-overlap`, quantitative bounds)**: for every `n ≥ 2` and `ω ∈ (0, 1]`,
`1 / 2 ≤ PT_n(ω) ≤ 1 / 2 + ω / 2`. -/
theorem ptWorstCase_bounds {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    (1 / 2 : ℝ) ≤ ptWorstCase n ω ∧ ptWorstCase n ω ≤ 1 / 2 + ω / 2 := by
  rw [exact_product_test_curve hn hω0 hω1]
  have hpos := cappedCollisionProb_nonneg hω0.le
  have hle := cappedCollisionProb_le hω0.le
  constructor <;> linarith

/-- **Corollary (`cor:small-overlap`, Small-overlap limit)**: for every `n ≥ 2`,
`lim_{ω → 0⁺} PT_n(ω) = 1 / 2`. -/
theorem small_overlap_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (ptWorstCase n) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hlo : ∀ᶠ ω in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ ptWorstCase n ω := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ω hω
    exact (ptWorstCase_bounds hn hω.1 hω.2.le).1
  have hhi : ∀ᶠ ω in 𝓝[>] (0 : ℝ), ptWorstCase n ω ≤ 1 / 2 + ω / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ω hω
    exact (ptWorstCase_bounds hn hω.1 hω.2.le).2
  have hlim_hi : Tendsto (fun ω : ℝ => (1 / 2 : ℝ) + ω / 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have h0 : Tendsto (fun ω : ℝ => (1 / 2 : ℝ) + ω / 2) (𝓝 (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) + 0 / 2)) :=
      tendsto_const_nhds.add (tendsto_id.div_const 2)
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- **Corollary (`cor:at-most`, pointwise form)**: every finite-dimensional `n`-partite unit state
(`n ≥ 1`) with `Overlap_n(|ψ⟩) ≤ ω` satisfies `PT_n(|ψ⟩) ≤ (1 + s(ω)) / 2`. -/
theorem productTestProb_le_of_overlap_le {n : ℕ} (hn : 1 ≤ n) {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] {ψ : EuclideanSpace ℂ (∀ i : Fin n, ι i)} (hψ : ‖ψ‖ = 1) {ω : ℝ}
    (hov : productOverlap ψ ≤ ω) :
    productTestProb ψ ≤ (1 + cappedCollisionProb ω) / 2 := by
  have h1 := productTestProb_le_capped_curve hn hψ
  have h2 := cappedCollisionProb_mono (productOverlap_pos hψ).le hov
  linarith

/-- **Corollary (`cor:at-most`, supremum form)**: for every `n ≥ 2` and `ω ∈ (0, 1]`,
`PT_n^≤(ω) = (1 + s(ω)) / 2`. -/
theorem ptWorstCaseLe_eq {n : ℕ} (hn : 2 ≤ n) {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    ptWorstCaseLe n ω = (1 + cappedCollisionProb ω) / 2 := by
  apply le_antisymm
  · obtain ⟨d, ψ₂, u, _, hnorm, hov, _⟩ := exists_bipartite_extremizer hn hω0 hω1
    refine ptWorstCaseLe_le_of_forall ⟨d, bipartiteTensorProduct hn ψ₂ u, hnorm, hov.le⟩ ?_
    intro _ ψ hψ hψ_ov
    exact productTestProb_le_of_overlap_le (by omega) hψ hψ_ov
  · exact ptWorstCaseLe_lower_bound hn hω0 hω1

end Papers.arxiv_2607_21477

end
