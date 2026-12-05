module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Claims for the `β ≤ n` Case of `arXiv:2605.03825`

This module formalizes the structural setup and intermediate claims of Section 4 (`β ≤ n`) of
Zhao, Wang, and Lu, *A generalization of Erdős-Hajnal problem on paths with equal-degree
endpoints* (`arXiv:2605.03825`):

* Claim 4.1 (`claim_maxDegree_ge_add_sqrt`): `n + √n ≤ Δ`.
* The vertex partition `S₁, S₂, A₁, A₂, A, V₁, C, B, Z` around a maximum-degree vertex `u`, where
  `C` is the `2ℓ`-core of `G[V \ (A ∪ {u})]` and `B = V₁ \ C`.
* Claim 4.2 (`claim_pairwise_distinct_deg_kCore_insert`): vertices in `C ∪ {u}` have pairwise
  distinct degrees in `G`.
* Peeling degree-sum bound (`sum_induce_degree_le_of_subset_betaB1`) and high-degree peeled set
  bound (`card_betaZ1_le`): `|Z| ≤ 4ℓ b^{0.1}`.
* Claim 4.3 (`claim_a_le`): `a ≤ n + n^{0.6}`.

## Main declarations

* `Papers.arxiv_2605_03825.card_mul_pred_le_two_mul_sum_of_injOn`,
  `Papers.arxiv_2605_03825.two_mul_sum_le_of_injOn`
* `Papers.arxiv_2605_03825.claim_maxDegree_ge_add_sqrt`
* `Papers.arxiv_2605_03825.betaS1`, `Papers.arxiv_2605_03825.betaS2`,
  `Papers.arxiv_2605_03825.betaA1`, `Papers.arxiv_2605_03825.betaA2`,
  `Papers.arxiv_2605_03825.betaA`, `Papers.arxiv_2605_03825.betaV1`,
  `Papers.arxiv_2605_03825.betaCore1`, `Papers.arxiv_2605_03825.betaC`,
  `Papers.arxiv_2605_03825.betaB1`, `Papers.arxiv_2605_03825.betaB`,
  `Papers.arxiv_2605_03825.betaZ1`
* `Papers.arxiv_2605_03825.claim_pairwise_distinct_deg_kCore_insert`
* `Papers.arxiv_2605_03825.sum_induce_degree_le_of_subset_betaB1`,
  `Papers.arxiv_2605_03825.card_betaZ1_le`
* `Papers.arxiv_2605_03825.claim_a_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 4
(`sec: beta < n`, L672–761):
* Claim 4.1 (`claim: Delta > n + sqrt n`, L674–689): `claim_maxDegree_ge_add_sqrt`.
* Partition definitions and Figure `EqualDegree-02.png` (L697–712): `betaS1`, `betaS2`, `betaA1`,
  `betaA2`, `betaA`, `betaV1`, `betaCore1`, `betaC`, `betaB1`, `betaB`.
* Claim 4.2 (`claim: different degrees in C`, L714–726):
  `claim_pairwise_distinct_deg_kCore_insert`.
* Peeling bound and `Z` bound (L729–739): `sum_induce_degree_le_of_subset_betaB1`,
  `card_betaZ1_le`.
* Claim 4.3 (`claim: upper bound of a`, L743–761): `claim_a_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Elementary counting, degree-sum, and quadratic helpers -/

section CountingHelpers

private lemma card_mul_pred_le_two_mul_sum_finset_nat :
    ∀ n : ℕ, ∀ T : Finset ℕ, #T = n → #T * (#T - 1) ≤ 2 * ∑ k ∈ T, k
  | 0, T, hT => by simp [hT]
  | m + 1, T, hT => by
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let M := T.max' hne
    have hM_mem : M ∈ T := Finset.max'_mem T hne
    let T' := T.erase M
    have hT'_card : #T' = m := by
      rw [Finset.card_erase_of_mem hM_mem, hT]
      omega
    have hsub : T' ⊆ Finset.range M := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hneM, hxT⟩
      have hle : x ≤ M := Finset.le_max' T x hxT
      exact Finset.mem_range.mpr (lt_of_le_of_ne hle hneM)
    have hm_le_M : m ≤ M := by
      have h := Finset.card_le_card hsub
      rw [hT'_card, Finset.card_range] at h
      exact h
    have hih := card_mul_pred_le_two_mul_sum_finset_nat m T' hT'_card
    have hsum : ∑ k ∈ T, k = M + ∑ k ∈ T', k := by
      rw [← Finset.add_sum_erase T _ hM_mem]
    rw [hT, hsum]
    rw [hT'_card] at hih
    have hid : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
    omega

/-- If `f : α → ℕ` is injective on `S`, then `#S * (#S - 1) ≤ 2 * ∑ x ∈ S, f x`. -/
theorem card_mul_pred_le_two_mul_sum_of_injOn {α : Type*} (S : Finset α) (f : α → ℕ)
    (hinj : Set.InjOn f (S : Set α)) :
    #S * (#S - 1) ≤ 2 * ∑ x ∈ S, f x := by
  classical
  have hcard : #(S.image f) = #S := Finset.card_image_of_injOn hinj
  have hsum : ∑ k ∈ S.image f, k = ∑ x ∈ S, f x := Finset.sum_image (by simpa using hinj)
  have h := card_mul_pred_le_two_mul_sum_finset_nat #(S.image f) (S.image f) rfl
  rw [hcard, hsum] at h
  exact h

/-- If `f : α → ℕ` is injective on `S` and bounded above by `M`, then
`2 * ∑ x ∈ S, (f x : ℝ) ≤ #S * (2 * M + 1 - #S)`. -/
theorem two_mul_sum_le_of_injOn {α : Type*} (S : Finset α) (f : α → ℕ) {M : ℕ}
    (hinj : Set.InjOn f (S : Set α)) (hM : ∀ x ∈ S, f x ≤ M) :
    2 * ∑ x ∈ S, (f x : ℝ) ≤ (#S : ℝ) * (2 * (M : ℝ) + 1 - (#S : ℝ)) := by
  have hginj : Set.InjOn (fun x ↦ M - f x) (S : Set α) := by
    intro a ha b hb hab
    dsimp only at hab
    have hfa := hM a ha
    have hfb := hM b hb
    exact hinj ha hb (by omega)
  have hlow := card_mul_pred_le_two_mul_sum_of_injOn S (fun x ↦ M - f x) hginj
  have hlowR : (#S : ℝ) * ((#S : ℝ) - 1) ≤ 2 * ∑ x ∈ S, ((M : ℝ) - (f x : ℝ)) := by
    have h1 : ((#S * (#S - 1) : ℕ) : ℝ) ≤ (2 * ∑ x ∈ S, (M - f x) : ℕ) := by
      exact_mod_cast hlow
    have h2 : ((#S * (#S - 1) : ℕ) : ℝ) = (#S : ℝ) * ((#S : ℝ) - 1) := by
      cases hS : #S with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
    have h3 : ((∑ x ∈ S, (M - f x) : ℕ) : ℝ) = ∑ x ∈ S, ((M : ℝ) - (f x : ℝ)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact Nat.cast_sub (hM x hx)
    rw [h2, Nat.cast_mul, Nat.cast_ofNat, h3] at h1
    exact h1
  have hsub : ∑ x ∈ S, ((M : ℝ) - (f x : ℝ)) = (#S : ℝ) * (M : ℝ) - ∑ x ∈ S, (f x : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsub] at hlowR
  linarith

/-- For any finite simple graph `H` and subsets `T ⊆ S`, the degree sum over `T` is at most
twice the number of edges incident to `S`. -/
theorem sum_degree_le_two_mul_card_incidentEdgeFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {S T : Finset W} (hTS : T ⊆ S) :
    ∑ v ∈ T, H.degree v ≤ 2 * #(H.incidentEdgeFinset S) := by
  classical
  have hstep1 : ∑ v ∈ T, H.degree v =
      ∑ v ∈ T, ∑ e ∈ H.incidentEdgeFinset S, if v ∈ e then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← H.card_incidenceFinset_eq_degree v]
    have hfilt : (H.incidentEdgeFinset S).filter (fun e ↦ v ∈ e) = H.incidenceFinset v := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_incidentEdgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset]
      exact ⟨fun ⟨⟨he, _⟩, hve⟩ ↦ ⟨he, hve⟩, fun ⟨he, hve⟩ ↦ ⟨⟨he, v, hTS hv, hve⟩, hve⟩⟩
    rw [← hfilt, Finset.sum_boole, Nat.cast_id]
  rw [hstep1, Finset.sum_comm]
  calc ∑ e ∈ H.incidentEdgeFinset S, ∑ v ∈ T, (if v ∈ e then 1 else 0)
      ≤ ∑ _ ∈ H.incidentEdgeFinset S, 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
        induction e using Sym2.ind with
        | _ a b =>
          have hsub : T.filter (fun v ↦ v ∈ s(a, b)) ⊆ {a, b} := by
            intro v hv
            rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    _ = 2 * #(H.incidentEdgeFinset S) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

end CountingHelpers

/-! ### 2. Claim 4.1: `Δ ≥ n + √n` -/

section ClaimMaxDegree

/-- **Claim 4.1 (`arXiv:2605.03825`, Section 4)**: under `β ≤ n`, `|V| = 2n + 1`, and
`e(G) ≥ n^2 + n`, the maximum degree satisfies `Δ ≥ n + √n` (for every `n ≥ 2`). -/
theorem claim_maxDegree_ge_add_sqrt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hn : 2 ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hβ : maxDupDegree G ≤ n) :
    (n : ℝ) + Real.sqrt (n : ℝ) ≤ (G.maxDegree : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hS_low : 2 * n ^ 2 + 2 * n ≤ ∑ v : V, G.degree v := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    omega
  have hdup := (exists_two_eq_maxDupDegree (G := G) (by omega : 1 ≤ n) hV).2
  have hfib : ∀ k : ℕ, n < k → k ≤ G.maxDegree →
      (Finset.univ.filter fun v : V ↦ G.degree v = k).card ≤ 1 := fun k hk _ ↦
    hdup k (lt_of_le_of_lt hβ hk)
  have hsum_le := sum_le_of_card_fiber_le Finset.univ (fun v ↦ G.degree v)
    (t := n) (M := G.maxDegree) (m := 1) (fun v _ ↦ G.degree_le_maxDegree v) hfib
  rw [Finset.card_univ, hV, one_mul] at hsum_le
  have h2sum : 2 * ∑ v : V, G.degree v ≤
      2 * (n * (2 * n + 1)) + (G.maxDegree - n) * (G.maxDegree - n + 1) := by
    have hIoc := two_mul_sum_Ioc_sub n G.maxDegree
    omega
  by_cases hΔn : G.maxDegree ≤ n
  · have hsub0 : G.maxDegree - n = 0 := by omega
    rw [hsub0] at h2sum
    have hlin : 2 * (2 * n ^ 2 + 2 * n) ≤ 2 * (n * (2 * n + 1)) + 0 * (0 + 1) :=
      (Nat.mul_le_mul_left 2 hS_low).trans h2sum
    nlinarith
  · push Not at hΔn
    have hdiff_lt : ((G.maxDegree - n : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
      rw [Nat.cast_sub hΔn.le]
      linarith
    have hdiff_nonneg : (0 : ℝ) ≤ ((G.maxDegree - n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod_le : ((G.maxDegree - n : ℕ) : ℝ) * (((G.maxDegree - n : ℕ) : ℝ) + 1) ≤
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + 1) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h2sumR : (2 : ℝ) * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) ≤
        2 * ((n : ℝ) * (2 * (n : ℝ) + 1)) +
          ((G.maxDegree - n : ℕ) : ℝ) * (((G.maxDegree - n : ℕ) : ℝ) + 1) := by
      have hNat : 2 * (2 * n ^ 2 + 2 * n) ≤
          2 * (n * (2 * n + 1)) + (G.maxDegree - n) * (G.maxDegree - n + 1) :=
        (Nat.mul_le_mul_left 2 hS_low).trans h2sum
      exact_mod_cast hNat
    have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
    have hn_sq : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) := by
      have h1 : (n : ℝ) * (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_self_le_mul_self (Nat.cast_nonneg n) hn_le_sqrt
      linarith
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

end ClaimMaxDegree

/-! ### 3. Vertex partition around a maximum-degree vertex `u` -/

section BetaPartitionBasic

variable {V : Type*} [Fintype V]

/-- `S₁ = N(u)`, the neighbor finset of the maximum-degree vertex `u`. -/
def betaS1 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  G.neighborFinset u

/-- Definitional expansion of `betaS1`. -/
theorem betaS1_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    betaS1 G u = G.neighborFinset u := by
  dsimp [betaS1]

/-- Membership characterization of `betaS1`. -/
@[simp]
theorem mem_betaS1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    v ∈ betaS1 G u ↔ G.Adj u v := by
  simp [betaS1]

/-- `A₁ = { v ∈ S₁ | d(v) ≤ 2n - Δ + 2ℓ }`. -/
def betaA1 (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) : Finset V :=
  (betaS1 G u).filter fun v ↦ G.degree v ≤ 2 * n - G.maxDegree + 2 * ℓ

/-- Membership characterization of `betaA1`. -/
@[simp]
theorem mem_betaA1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V} :
    v ∈ betaA1 G ℓ n u ↔ v ∈ betaS1 G u ∧ G.degree v ≤ 2 * n - G.maxDegree + 2 * ℓ := by
  simp [betaA1]

/-- `#S₁ = Δ` when `G.degree u = G.maxDegree`. -/
theorem card_betaS1 {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (hu : G.degree u = G.maxDegree) :
    #(betaS1 G u) = G.maxDegree := by
  rw [betaS1_def, SimpleGraph.card_neighborFinset_eq_degree, hu]

/-- `Δ ≤ 2n` on a graph with `2n + 1` vertices. -/
theorem maxDegree_le_two_mul {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hV : Fintype.card V = 2 * n + 1) :
    G.maxDegree ≤ 2 * n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  have hlt := G.degree_lt_card_verts w
  omega

end BetaPartitionBasic

section BetaPartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S₂ = V \ N[u]`, the non-neighbors of `u` distinct from `u`. -/
def betaS2 (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset V :=
  (Finset.univ.erase u) \ betaS1 G u

/-- Definitional expansion of `betaS2`. -/
theorem betaS2_def (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    betaS2 G u = (Finset.univ.erase u) \ betaS1 G u := by
  dsimp [betaS2]

/-- Membership characterization of `betaS2`. -/
@[simp]
theorem mem_betaS2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    v ∈ betaS2 G u ↔ v ≠ u ∧ ¬ G.Adj u v := by
  simp [betaS2]

/-- `A₂ = { v ∈ S₂ | d(v) ≤ 2n - Δ + 2ℓ - 1 }`. -/
def betaA2 (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) : Finset V :=
  (betaS2 G u).filter fun v ↦ G.degree v ≤ 2 * n - G.maxDegree + 2 * ℓ - 1

/-- Membership characterization of `betaA2`. -/
@[simp]
theorem mem_betaA2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V} :
    v ∈ betaA2 G ℓ n u ↔ v ∈ betaS2 G u ∧ G.degree v ≤ 2 * n - G.maxDegree + 2 * ℓ - 1 := by
  simp [betaA2]

/-- `A = A₁ ∪ A₂`, the low-degree vertices outside `{u}`. -/
def betaA (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) : Finset V :=
  betaA1 G ℓ n u ∪ betaA2 G ℓ n u

/-- Membership characterization of `betaA`. -/
@[simp]
theorem mem_betaA_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V} :
    v ∈ betaA G ℓ n u ↔ v ∈ betaA1 G ℓ n u ∨ v ∈ betaA2 G ℓ n u := by
  simp [betaA]

/-- `V₁ = V \ (A ∪ {u})`, the vertex set of `G₁ = G[V \ (A ∪ {u})]`. -/
def betaV1 (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) : Finset V :=
  Finset.univ \ (betaA G ℓ n u ∪ {u})

/-- Membership characterization of `betaV1`. -/
@[simp]
theorem mem_betaV1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V} :
    v ∈ betaV1 G ℓ n u ↔ v ∉ betaA G ℓ n u ∧ v ≠ u := by
  simp only [betaV1, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, not_or]

/-- The `2ℓ`-core vertex finset of `G₁ = G[V₁]` as a finset of `↥(betaV1 G ℓ n u : Set V)`. -/
def betaCore1 (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    Finset ↥(betaV1 G ℓ n u : Set V) :=
  (G.induce (betaV1 G ℓ n u : Set V)).kCoreVerts (2 * ℓ)

/-- Definitional expansion of `betaCore1`. -/
theorem betaCore1_def (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    betaCore1 G ℓ n u = (G.induce (betaV1 G ℓ n u : Set V)).kCoreVerts (2 * ℓ) := by
  dsimp [betaCore1]

/-- `C`, the `2ℓ`-core vertex set embedded in `V`. -/
def betaC (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) : Finset V :=
  (betaCore1 G ℓ n u).map (Function.Embedding.subtype _)

/-- Membership characterization of `betaC`. -/
@[simp]
theorem mem_betaC_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V} :
    v ∈ betaC G ℓ n u ↔ ∃ hv : v ∈ betaV1 G ℓ n u, ⟨v, hv⟩ ∈ betaCore1 G ℓ n u := by
  simp only [betaC, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨w, hw, hcore, hEq⟩ ↦ hEq ▸ ⟨hw, hcore⟩, fun ⟨hv, hcore⟩ ↦ ⟨v, hv, hcore, rfl⟩⟩

/-- `B₁ = V(G₁) \ C₁`, the vertices peeled during `2ℓ`-core extraction inside `V₁`. -/
def betaB1 (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    Finset ↥(betaV1 G ℓ n u : Set V) :=
  Finset.univ \ betaCore1 G ℓ n u

/-- Definitional expansion of `betaB1`. -/
theorem betaB1_def (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    betaB1 G ℓ n u = Finset.univ \ betaCore1 G ℓ n u := by
  dsimp [betaB1]

/-- Membership characterization of `betaB1`. -/
@[simp]
theorem mem_betaB1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    {v : ↥(betaV1 G ℓ n u : Set V)} :
    v ∈ betaB1 G ℓ n u ↔ v ∉ betaCore1 G ℓ n u := by
  simp [betaB1]

/-- `B = V₁ \ C`, the peeled vertex set embedded in `V`. -/
def betaB (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) : Finset V :=
  (betaB1 G ℓ n u).map (Function.Embedding.subtype _)

/-- Membership characterization of `betaB`. -/
@[simp]
theorem mem_betaB_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V} :
    v ∈ betaB G ℓ n u ↔ ∃ hv : v ∈ betaV1 G ℓ n u, ⟨v, hv⟩ ∈ betaB1 G ℓ n u := by
  simp only [betaB, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨w, hw, hb, hEq⟩ ↦ hEq ▸ ⟨hw, hb⟩, fun ⟨hv, hb⟩ ↦ ⟨v, hv, hb, rfl⟩⟩

/-- `Z = { v ∈ B₁ | d_{G₁}(v) ≥ b^{0.9} }`, the high-`G₁`-degree vertices of `B`. -/
noncomputable def betaZ1 (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    Finset ↥(betaV1 G ℓ n u : Set V) := by
  classical
  exact (betaB1 G ℓ n u).filter fun v ↦
    (#(betaB1 G ℓ n u) : ℝ) ^ ((18 : ℝ) / 20) ≤
      ((G.induce (betaV1 G ℓ n u : Set V)).degree v : ℝ)

/-- Membership characterization of `betaZ1`. -/
@[simp]
theorem mem_betaZ1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    {v : ↥(betaV1 G ℓ n u : Set V)} :
    v ∈ betaZ1 G ℓ n u ↔ v ∈ betaB1 G ℓ n u ∧
      (#(betaB1 G ℓ n u) : ℝ) ^ ((18 : ℝ) / 20) ≤
        ((G.induce (betaV1 G ℓ n u : Set V)).degree v : ℝ) := by
  classical
  simp [betaZ1]

/-- `#S₂ = 2n - Δ` when `|V| = 2n + 1` and `G.degree u = Δ`. -/
theorem card_betaS2 {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {u : V}
    (hV : Fintype.card V = 2 * n + 1) (hu : G.degree u = G.maxDegree) :
    #(betaS2 G u) = 2 * n - G.maxDegree := by
  have hsub : betaS1 G u ⊆ Finset.univ.erase u := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(mem_betaS1_iff.mp hv).ne', Finset.mem_univ v⟩
  rw [betaS2_def, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, hV, card_betaS1 hu]
  omega

/-- `u ∉ betaA G ℓ n u`. -/
theorem u_notMem_betaA (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    u ∉ betaA G ℓ n u := by
  simp only [mem_betaA_iff, mem_betaA1_iff, mem_betaA2_iff, mem_betaS1_iff, mem_betaS2_iff,
    not_or, not_and]
  exact ⟨fun h _ ↦ h.ne rfl, fun h _ ↦ h.1 rfl⟩

/-- `u ∉ betaC G ℓ n u`. -/
theorem u_notMem_betaC (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    u ∉ betaC G ℓ n u := by
  simp only [mem_betaC_iff, mem_betaV1_iff, not_exists]
  intro h _
  exact h.2 rfl

/-- `u ∉ betaB G ℓ n u`. -/
theorem u_notMem_betaB (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    u ∉ betaB G ℓ n u := by
  simp only [mem_betaB_iff, mem_betaV1_iff, not_exists]
  intro h _
  exact h.2 rfl

/-- `#(betaC G ℓ n u) = #(betaCore1 G ℓ n u)`. -/
theorem card_betaC_eq (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    #(betaC G ℓ n u) = #(betaCore1 G ℓ n u) := by
  dsimp [betaC]
  exact Finset.card_map _

/-- `#(betaB G ℓ n u) = #(betaB1 G ℓ n u)`. -/
theorem card_betaB_eq (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    #(betaB G ℓ n u) = #(betaB1 G ℓ n u) := by
  dsimp [betaB]
  exact Finset.card_map _

/-- Degree-sum transfer between `betaB G ℓ n u` and `betaB1 G ℓ n u`. -/
theorem sum_degree_betaB_eq (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    ∑ v ∈ betaB G ℓ n u, G.degree v = ∑ v ∈ betaB1 G ℓ n u, G.degree v.1 := by
  dsimp [betaB]
  exact Finset.sum_map _ _ _

/-- Every vertex in `betaA G ℓ n u` has degree at most `2n - Δ + 2ℓ`. -/
theorem degree_le_of_mem_betaA {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V}
    (hv : v ∈ betaA G ℓ n u) :
    G.degree v ≤ 2 * n - G.maxDegree + 2 * ℓ := by
  rcases mem_betaA_iff.mp hv with h1 | h2
  · exact (mem_betaA1_iff.mp h1).2
  · have h := (mem_betaA2_iff.mp h2).2
    omega

/-- Disjointness of `insert u (betaC G ℓ n u)`, `betaA G ℓ n u`, and `betaB G ℓ n u`, and exact
cover of `Finset.univ`. -/
theorem partition_beta_sets (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    Disjoint (insert u (betaC G ℓ n u)) (betaA G ℓ n u) ∧
      Disjoint (insert u (betaC G ℓ n u)) (betaB G ℓ n u) ∧
      Disjoint (betaA G ℓ n u) (betaB G ℓ n u) ∧
      insert u (betaC G ℓ n u) ∪ betaA G ℓ n u ∪ betaB G ℓ n u = Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases Finset.mem_insert.mp hv1 with hv | hvC
    · rw [hv] at hv2
      exact u_notMem_betaA G ℓ n u hv2
    · exact (mem_betaV1_iff.mp (mem_betaC_iff.mp hvC).1).1 hv2
  · refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    rcases Finset.mem_insert.mp hv1 with hv | hvC
    · rw [hv] at hv2
      exact u_notMem_betaB G ℓ n u hv2
    · rcases mem_betaC_iff.mp hvC with ⟨hv1', hcore⟩
      rcases mem_betaB_iff.mp hv2 with ⟨_, hb⟩
      exact (mem_betaB1_iff.mp hb) hcore
  · refine Finset.disjoint_left.mpr fun v hvA hvB ↦ ?_
    exact (mem_betaV1_iff.mp (mem_betaB_iff.mp hvB).1).1 hvA
  · ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hvu : v = u
    · exact Or.inl (Or.inl (Or.inl hvu))
    · by_cases hvA : v ∈ betaA G ℓ n u
      · exact Or.inl (Or.inr hvA)
      · have hv1 : v ∈ betaV1 G ℓ n u := mem_betaV1_iff.mpr ⟨hvA, hvu⟩
        by_cases hc : ⟨v, hv1⟩ ∈ betaCore1 G ℓ n u
        · exact Or.inl (Or.inl (Or.inr (mem_betaC_iff.mpr ⟨hv1, hc⟩)))
        · exact Or.inr (mem_betaB_iff.mpr ⟨hv1, mem_betaB1_iff.mpr hc⟩)

/-- Exact partition identity `a + b + c = 2n`. -/
theorem card_betaA_add_betaB_add_betaC {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    (hV : Fintype.card V = 2 * n + 1) :
    #(betaA G ℓ n u) + #(betaB G ℓ n u) + #(betaC G ℓ n u) = 2 * n := by
  obtain ⟨h1, h2, h3, huniv⟩ := partition_beta_sets G ℓ n u
  have h12 : Disjoint (insert u (betaC G ℓ n u) ∪ betaA G ℓ n u) (betaB G ℓ n u) :=
    Finset.disjoint_union_left.mpr ⟨h2, h3⟩
  have hcard : #(insert u (betaC G ℓ n u) ∪ betaA G ℓ n u ∪ betaB G ℓ n u) = 2 * n + 1 := by
    rw [huniv, Finset.card_univ, hV]
  rw [Finset.card_union_of_disjoint h12, Finset.card_union_of_disjoint h1,
    Finset.card_insert_of_notMem (u_notMem_betaC G ℓ n u)] at hcard
  omega

/-- Exact degree-sum decomposition across `insert u C`, `A`, and `B`. -/
theorem sum_degrees_eq_parts (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ n : ℕ) (u : V) :
    ∑ v : V, G.degree v =
      ∑ v ∈ insert u (betaC G ℓ n u), G.degree v +
      ∑ v ∈ betaA G ℓ n u, G.degree v +
      ∑ v ∈ betaB G ℓ n u, G.degree v := by
  obtain ⟨h1, h2, h3, huniv⟩ := partition_beta_sets G ℓ n u
  have h12 : Disjoint (insert u (betaC G ℓ n u) ∪ betaA G ℓ n u) (betaB G ℓ n u) :=
    Finset.disjoint_union_left.mpr ⟨h2, h3⟩
  calc ∑ v : V, G.degree v
      = ∑ v ∈ insert u (betaC G ℓ n u) ∪ betaA G ℓ n u ∪ betaB G ℓ n u, G.degree v := by
          rw [huniv]
    _ = ∑ v ∈ insert u (betaC G ℓ n u) ∪ betaA G ℓ n u, G.degree v +
          ∑ v ∈ betaB G ℓ n u, G.degree v := Finset.sum_union h12
    _ = ∑ v ∈ insert u (betaC G ℓ n u), G.degree v +
          ∑ v ∈ betaA G ℓ n u, G.degree v +
          ∑ v ∈ betaB G ℓ n u, G.degree v := by rw [Finset.sum_union h1]

/-- Every vertex in `V₁ = V \ (A ∪ {u})` has at least `2ℓ` neighbors in `S₁ = N(u)`. -/
theorem le_card_filter_adj_betaS1 {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u v : V}
    (hV : Fintype.card V = 2 * n + 1) (hu : G.degree u = G.maxDegree)
    (hv : v ∈ betaV1 G ℓ n u) :
    2 * ℓ ≤ #((betaS1 G u).filter (G.Adj v)) := by
  rcases mem_betaV1_iff.mp hv with ⟨hvA, hvu⟩
  have hS2 := card_betaS2 hV hu
  by_cases hvS1 : v ∈ betaS1 G u
  · have hdeg : 2 * n - G.maxDegree + 2 * ℓ < G.degree v := by
      by_contra hle
      exact hvA (mem_betaA_iff.mpr (Or.inl (mem_betaA1_iff.mpr ⟨hvS1, not_lt.mp hle⟩)))
    have hsub : G.neighborFinset v ⊆ (betaS1 G u).filter (G.Adj v) ∪ betaS2 G u ∪ {u} := by
      intro w hw
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      by_cases hwu : w = u
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwu)
      · by_cases hwS1 : w ∈ betaS1 G u
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hwS1, hvw⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_betaS2_iff.mpr ⟨hwu, fun hadj ↦ hwS1 (mem_betaS1_iff.mpr hadj)⟩))
    have hcard : G.degree v ≤ #((betaS1 G u).filter (G.Adj v)) + #(betaS2 G u) + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc #(G.neighborFinset v)
          ≤ #((betaS1 G u).filter (G.Adj v) ∪ betaS2 G u ∪ {u}) := Finset.card_le_card hsub
        _ ≤ #((betaS1 G u).filter (G.Adj v) ∪ betaS2 G u) + #({u} : Finset V) :=
            Finset.card_union_le _ _
        _ ≤ #((betaS1 G u).filter (G.Adj v)) + #(betaS2 G u) + 1 := by
            have := Finset.card_union_le ((betaS1 G u).filter (G.Adj v)) (betaS2 G u)
            simp only [Finset.card_singleton] at *
            omega
    omega
  · have hvS2 : v ∈ betaS2 G u :=
      mem_betaS2_iff.mpr ⟨hvu, fun hadj ↦ hvS1 (mem_betaS1_iff.mpr hadj)⟩
    have hdeg : 2 * n - G.maxDegree + 2 * ℓ - 1 < G.degree v := by
      by_contra hle
      exact hvA (mem_betaA_iff.mpr (Or.inr (mem_betaA2_iff.mpr ⟨hvS2, not_lt.mp hle⟩)))
    have hsub : G.neighborFinset v ⊆ (betaS1 G u).filter (G.Adj v) ∪ betaS2 G u := by
      intro w hw
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have hwu : w ≠ u := by
        rintro rfl
        exact (mem_betaS2_iff.mp hvS2).2 hvw.symm
      by_cases hwS1 : w ∈ betaS1 G u
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwS1, hvw⟩)
      · exact Finset.mem_union_right _
          (mem_betaS2_iff.mpr ⟨hwu, fun hadj ↦ hwS1 (mem_betaS1_iff.mpr hadj)⟩)
    have hcard : G.degree v ≤ #((betaS1 G u).filter (G.Adj v)) + #(betaS2 G u) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega

/-- For every `v ∈ V₁`, `G.degree v ≤ d_{G₁}(v) + |A| + 1`. -/
theorem degree_le_induce_degree_add {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    (v : ↥(betaV1 G ℓ n u : Set V)) :
    G.degree v.1 ≤ (G.induce (betaV1 G ℓ n u : Set V)).degree v + #(betaA G ℓ n u) + 1 := by
  let S : Finset V :=
    ((G.induce (betaV1 G ℓ n u : Set V)).neighborFinset v).map (Function.Embedding.subtype _)
  have hsub : G.neighborFinset v.1 ⊆ S ∪ betaA G ℓ n u ∪ {u} := by
    intro w hw
    have hvw : G.Adj v.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    by_cases hwu : w = u
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwu)
    · by_cases hwA : w ∈ betaA G ℓ n u
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwA)
      · have hw1 : w ∈ betaV1 G ℓ n u := mem_betaV1_iff.mpr ⟨hwA, hwu⟩
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        refine Finset.mem_map.mpr ⟨⟨w, hw1⟩, ?_, rfl⟩
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
  have hS : #S = (G.induce (betaV1 G ℓ n u : Set V)).degree v := by
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc #(G.neighborFinset v.1)
      ≤ #(S ∪ betaA G ℓ n u ∪ {u}) := Finset.card_le_card hsub
    _ ≤ #(S ∪ betaA G ℓ n u) + #({u} : Finset V) := Finset.card_union_le _ _
    _ ≤ #S + #(betaA G ℓ n u) + 1 := by
        have := Finset.card_union_le S (betaA G ℓ n u)
        simp only [Finset.card_singleton] at *
        omega
    _ = (G.induce (betaV1 G ℓ n u : Set V)).degree v + #(betaA G ℓ n u) + 1 := by rw [hS]

end BetaPartition

/-! ### 4. Claim 4.2: pairwise distinct degrees in `C ∪ {u}` -/

section ClaimDistinctC

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma not_degree_eq_u_of_mem_betaC {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ}
    {u v₁ : V} (hℓ : 3 ≤ ℓ) (hV : Fintype.card V = 2 * n + 1) (hu : G.degree u = G.maxDegree)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) (hv₁ : v₁ ∈ betaC G ℓ n u)
    (hdeg : G.degree v₁ = G.degree u) : False := by
  rcases mem_betaC_iff.mp hv₁ with ⟨hv₁_mem, hv₁_core⟩
  rw [betaCore1_def] at hv₁_core
  obtain ⟨y', p₁, hp₁, hlen₁, hsupp₁⟩ :=
    SimpleGraph.exists_isPath_in_kCoreVerts_avoiding (G := G.induce (betaV1 G ℓ n u : Set V))
      (k := 2 * ℓ) (L := 2 * ℓ - 1) (F := ∅) hv₁_core (by simp) (by simp)
  obtain ⟨q, hq, hq_len, hq_supp⟩ := exists_walk_in_graph_of_induce_walk p₁ hp₁
  have hq_len' : q.length = 2 * ℓ - 1 := hq_len.trans hlen₁
  let forb : Finset V := q.support.toFinset.erase y'.1
  have hforb_card : #forb = 2 * ℓ - 1 := by
    have hnodup := hq.support_nodup
    have hlen_supp : q.support.length = 2 * ℓ := by
      rw [SimpleGraph.Walk.length_support, hq_len']
      omega
    have htofin : q.support.toFinset.card = 2 * ℓ := by
      rw [List.toFinset_card_of_nodup hnodup, hlen_supp]
    have hy_mem : y'.1 ∈ q.support.toFinset := List.mem_toFinset.mpr q.end_mem_support
    rw [Finset.card_erase_of_mem hy_mem, htofin]
  have hy_nbr : 2 * ℓ ≤ #((betaS1 G u).filter (G.Adj y'.1)) :=
    le_card_filter_adj_betaS1 hV hu y'.2
  have hlt : #forb < #((betaS1 G u).filter (G.Adj y'.1)) := by omega
  obtain ⟨w₁, hw₁_filt, hw₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_filter.mp hw₁_filt with ⟨hw₁_S1, hyw₁⟩
  have hw₁_u : G.Adj w₁ u := (mem_betaS1_iff.mp hw₁_S1).symm
  have hw₁_not_supp : w₁ ∉ q.support := fun h ↦
    hw₁_not (Finset.mem_erase.mpr ⟨hyw₁.ne', List.mem_toFinset.mpr h⟩)
  have hu_not_supp : u ∉ q.support := fun h ↦
    (mem_betaV1_iff.mp (hq_supp u h)).2 rfl
  let q₁ : G.Walk v₁ w₁ := q.concat hyw₁
  have hq₁ : q₁.IsPath := hq.concat hw₁_not_supp hyw₁
  have hu_not_q₁ : u ∉ q₁.support := by
    simp only [q₁, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hu_not_supp, hw₁_u.ne'⟩
  let q₂ : G.Walk v₁ u := q₁.concat hw₁_u
  have hq₂ : q₂.IsPath := hq₁.concat hu_not_q₁ hw₁_u
  have hq₂_len : q₂.length = 2 * ℓ + 1 := by
    simp only [q₂, q₁, SimpleGraph.Walk.length_concat, hq_len']
    omega
  have hv₁_ne_u : v₁ ≠ u := (mem_betaV1_iff.mp hv₁_mem).2
  exact (isEqualDegreePathFree_def G (2 * ℓ + 1)).mp hfree hv₁_ne_u hdeg q₂ hq₂ hq₂_len

private lemma not_degree_eq_of_mem_betaC {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ}
    {u v₁ v₂ : V} (hℓ : 3 ≤ ℓ) (hV : Fintype.card V = 2 * n + 1) (hu : G.degree u = G.maxDegree)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) (hv₁ : v₁ ∈ betaC G ℓ n u)
    (hv₂ : v₂ ∈ betaC G ℓ n u) (hne : v₁ ≠ v₂) (hdeg : G.degree v₁ = G.degree v₂) : False := by
  rcases mem_betaC_iff.mp hv₁ with ⟨hv₁_mem, hv₁_core⟩
  rcases mem_betaC_iff.mp hv₂ with ⟨hv₂_mem, hv₂_core⟩
  rw [betaCore1_def] at hv₁_core hv₂_core
  have hne' : (⟨v₁, hv₁_mem⟩ : ↥(betaV1 G ℓ n u : Set V)) ∉ ({⟨v₂, hv₂_mem⟩} : Finset _) := by
    simp [hne]
  obtain ⟨y', p₁, hp₁, hlen₁, hsupp₁⟩ :=
    SimpleGraph.exists_isPath_in_kCoreVerts_avoiding (G := G.induce (betaV1 G ℓ n u : Set V))
      (k := 2 * ℓ) (L := 2 * ℓ - 3) (F := {⟨v₂, hv₂_mem⟩}) hv₁_core hne' (by simp; omega)
  let q : G.Walk v₁ y'.1 := p₁.map (SimpleGraph.Embedding.induce (betaV1 G ℓ n u : Set V)).toHom
  have hq : q.IsPath := hp₁.map Subtype.val_injective
  have hq_len : q.length = 2 * ℓ - 3 := (SimpleGraph.Walk.length_map _ _).trans hlen₁
  have hq_supp_V1 : ∀ z ∈ q.support, z ∈ betaV1 G ℓ n u := by
    intro z hz
    change z ∈ (p₁.map (SimpleGraph.Embedding.induce (betaV1 G ℓ n u : Set V)).toHom).support at hz
    rw [SimpleGraph.Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
    exact w.2
  have hv₂_not_supp : v₂ ∉ q.support := by
    intro hv₂_q
    change v₂ ∈ (p₁.map (SimpleGraph.Embedding.induce (betaV1 G ℓ n u : Set V)).toHom).support
      at hv₂_q
    rw [SimpleGraph.Walk.support_map] at hv₂_q
    rcases List.mem_map.mp hv₂_q with ⟨w, hw, heq⟩
    exact (hsupp₁ w hw).2 (Finset.mem_singleton.mpr (Subtype.ext heq))
  have hu_not_supp : u ∉ q.support := fun h ↦
    (mem_betaV1_iff.mp (hq_supp_V1 u h)).2 rfl
  have htofin : q.support.toFinset.card = 2 * ℓ - 2 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support, hq_len]
    omega
  let forb₁ : Finset V := (q.support.toFinset.erase y'.1) ∪ {v₂}
  have hforb₁_card : #forb₁ ≤ 2 * ℓ - 2 := by
    have hy_mem : y'.1 ∈ q.support.toFinset := List.mem_toFinset.mpr q.end_mem_support
    have herase : (q.support.toFinset.erase y'.1).card = 2 * ℓ - 3 := by
      rw [Finset.card_erase_of_mem hy_mem, htofin]
      omega
    calc #forb₁
        ≤ (q.support.toFinset.erase y'.1).card + #({v₂} : Finset V) := Finset.card_union_le _ _
      _ = 2 * ℓ - 3 + 1 := by rw [herase, Finset.card_singleton]
      _ = 2 * ℓ - 2 := by omega
  have hy_nbr : 2 * ℓ ≤ #((betaS1 G u).filter (G.Adj y'.1)) :=
    le_card_filter_adj_betaS1 hV hu y'.2
  obtain ⟨w₁, hw₁_filt, hw₁_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (by omega : #forb₁ < #((betaS1 G u).filter (G.Adj y'.1)))
  rcases Finset.mem_filter.mp hw₁_filt with ⟨hw₁_S1, hyw₁⟩
  have hw₁_u : G.Adj w₁ u := (mem_betaS1_iff.mp hw₁_S1).symm
  have hw₁_not_supp : w₁ ∉ q.support := fun h ↦
    hw₁_not (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyw₁.ne', List.mem_toFinset.mpr h⟩))
  have hw₁_ne_v₂ : w₁ ≠ v₂ := fun h ↦
    hw₁_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  let forb₂ : Finset V := q.support.toFinset ∪ {w₁}
  have hforb₂_card : #forb₂ ≤ 2 * ℓ - 1 := by
    calc #forb₂
        ≤ q.support.toFinset.card + #({w₁} : Finset V) := Finset.card_union_le _ _
      _ = 2 * ℓ - 2 + 1 := by rw [htofin, Finset.card_singleton]
      _ = 2 * ℓ - 1 := by omega
  have hv₂_nbr : 2 * ℓ ≤ #((betaS1 G u).filter (G.Adj v₂)) :=
    le_card_filter_adj_betaS1 hV hu hv₂_mem
  obtain ⟨w₂, hw₂_filt, hw₂_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card
      (by omega : #forb₂ < #((betaS1 G u).filter (G.Adj v₂)))
  rcases Finset.mem_filter.mp hw₂_filt with ⟨hw₂_S1, hv₂w₂⟩
  have hu_w₂ : G.Adj u w₂ := mem_betaS1_iff.mp hw₂_S1
  have hw₂_v₂ : G.Adj w₂ v₂ := hv₂w₂.symm
  have hw₂_not_supp : w₂ ∉ q.support := fun h ↦
    hw₂_not (Finset.mem_union_left _ (List.mem_toFinset.mpr h))
  have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h ↦
    hw₂_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hv₂_ne_u : v₂ ≠ u := (mem_betaV1_iff.mp hv₂_mem).2
  let q₁ : G.Walk v₁ w₁ := q.concat hyw₁
  have hq₁ : q₁.IsPath := hq.concat hw₁_not_supp hyw₁
  have hu_not_q₁ : u ∉ q₁.support := by
    simp only [q₁, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hu_not_supp, hw₁_u.ne'⟩
  let q₂ : G.Walk v₁ u := q₁.concat hw₁_u
  have hq₂ : q₂.IsPath := hq₁.concat hu_not_q₁ hw₁_u
  have hw₂_not_q₂ : w₂ ∉ q₂.support := by
    simp only [q₂, q₁, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
      not_or]
    exact ⟨⟨hw₂_not_supp, hw₂_ne_w₁⟩, hu_w₂.ne'⟩
  let q₃ : G.Walk v₁ w₂ := q₂.concat hu_w₂
  have hq₃ : q₃.IsPath := hq₂.concat hw₂_not_q₂ hu_w₂
  have hv₂_not_q₃ : v₂ ∉ q₃.support := by
    simp only [q₃, q₂, q₁, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton,
      not_or]
    exact ⟨⟨⟨hv₂_not_supp, hw₁_ne_v₂.symm⟩, hv₂_ne_u⟩, hv₂w₂.ne⟩
  let q₄ : G.Walk v₁ v₂ := q₃.concat hw₂_v₂
  have hq₄ : q₄.IsPath := hq₃.concat hv₂_not_q₃ hw₂_v₂
  have hq₄_len : q₄.length = 2 * ℓ + 1 := by
    simp only [q₄, q₃, q₂, q₁, SimpleGraph.Walk.length_concat, hq_len]
    omega
  exact (isEqualDegreePathFree_def G (2 * ℓ + 1)).mp hfree hne hdeg q₄ hq₄ hq₄_len

/-- **Claim 4.2 (`arXiv:2605.03825`, Section 4)**: all vertices in `C ∪ {u}` have pairwise
distinct degrees in `G`. -/
theorem claim_pairwise_distinct_deg_kCore_insert {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ n : ℕ} {u : V} (hℓ : 3 ≤ ℓ) (hV : Fintype.card V = 2 * n + 1)
    (hu : G.degree u = G.maxDegree) (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    Set.InjOn (fun v ↦ G.degree v) ((insert u (betaC G ℓ n u) : Finset V) : Set V) := by
  intro v₁ hv₁ v₂ hv₂ hdeg
  by_contra hne
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv₁) with rfl | hv₁C
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv₂) with rfl | hv₂C
    · exact hne rfl
    · exact not_degree_eq_u_of_mem_betaC hℓ hV hu hfree hv₂C hdeg.symm
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv₂) with rfl | hv₂C
    · exact not_degree_eq_u_of_mem_betaC hℓ hV hu hfree hv₁C hdeg
    · exact not_degree_eq_of_mem_betaC hℓ hV hu hfree hv₁C hv₂C hne hdeg

end ClaimDistinctC

/-! ### 5. Peeling degree-sum bound and `|Z| ≤ 4ℓ b^{0.1}` -/

section PeelingAndZ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every subset `T ⊆ B₁`, the `G₁`-degree sum over `T` is at most `4ℓ b`. -/
theorem sum_induce_degree_le_of_subset_betaB1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ n : ℕ} {u : V} {T : Finset ↥(betaV1 G ℓ n u : Set V)} (hTB : T ⊆ betaB1 G ℓ n u) :
    ∑ v ∈ T, (G.induce (betaV1 G ℓ n u : Set V)).degree v ≤ 4 * ℓ * #(betaB1 G ℓ n u) := by
  have h1 := sum_degree_le_two_mul_card_incidentEdgeFinset
    (G.induce (betaV1 G ℓ n u : Set V)) hTB
  have h2 := (G.induce (betaV1 G ℓ n u : Set V)).card_incidentEdgeFinset_compl_kCoreVerts_le (2 * ℓ)
  rw [← betaCore1_def, ← betaB1_def] at h2
  calc ∑ v ∈ T, (G.induce (betaV1 G ℓ n u : Set V)).degree v
      ≤ 2 * #((G.induce (betaV1 G ℓ n u : Set V)).incidentEdgeFinset (betaB1 G ℓ n u)) := h1
    _ ≤ 2 * (2 * ℓ * #(betaB1 G ℓ n u)) := Nat.mul_le_mul_left 2 h2
    _ = 4 * ℓ * #(betaB1 G ℓ n u) := by ring

/-- High-`G₁`-degree peeled vertices bound (`main.tex` L736–738): `|Z| ≤ 4ℓ b^{0.1}`. -/
theorem card_betaZ1_le {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V} :
    (#(betaZ1 G ℓ n u) : ℝ) ≤
      4 * (ℓ : ℝ) * (#(betaB1 G ℓ n u) : ℝ) ^ ((2 : ℝ) / 20) := by
  set b : ℕ := #(betaB1 G ℓ n u)
  by_cases hb : b = 0
  · have hB_emp : betaB1 G ℓ n u = ∅ := Finset.card_eq_zero.mp hb
    have hZ_emp : betaZ1 G ℓ n u = ∅ := by
      ext v
      simp only [mem_betaZ1_iff, hB_emp, Finset.notMem_empty, false_and]
    rw [hZ_emp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have hZ_sub : betaZ1 G ℓ n u ⊆ betaB1 G ℓ n u := fun v hv ↦ (mem_betaZ1_iff.mp hv).1
    have hsum_low :
        (#(betaZ1 G ℓ n u) : ℝ) * (b : ℝ) ^ ((18 : ℝ) / 20) ≤
          ∑ v ∈ betaZ1 G ℓ n u, ((G.induce (betaV1 G ℓ n u : Set V)).degree v : ℝ) := by
      calc (#(betaZ1 G ℓ n u) : ℝ) * (b : ℝ) ^ ((18 : ℝ) / 20)
          = ∑ _ ∈ betaZ1 G ℓ n u, (b : ℝ) ^ ((18 : ℝ) / 20) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ betaZ1 G ℓ n u, ((G.induce (betaV1 G ℓ n u : Set V)).degree v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ (mem_betaZ1_iff.mp hv).2
    have hsum_hi :
        ∑ v ∈ betaZ1 G ℓ n u, ((G.induce (betaV1 G ℓ n u : Set V)).degree v : ℝ) ≤
          4 * (ℓ : ℝ) * (b : ℝ) := by
      have hNat := sum_induce_degree_le_of_subset_betaB1 hZ_sub
      have hR : ((∑ v ∈ betaZ1 G ℓ n u,
          (G.induce (betaV1 G ℓ n u : Set V)).degree v : ℕ) : ℝ) ≤
          ((4 * ℓ * b : ℕ) : ℝ) := by exact_mod_cast hNat
      simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hR
    have hmul : (b : ℝ) ^ ((2 : ℝ) / 20) * (b : ℝ) ^ ((18 : ℝ) / 20) = (b : ℝ) := by
      have h := rpow_div_twenty_mul (n := b) 2 18
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, show ((18 : ℕ) : ℝ) = (18 : ℝ) by norm_num,
        show (((2 + 18 : ℕ) : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hpow_pos : (0 : ℝ) < (b : ℝ) ^ ((18 : ℝ) / 20) := Real.rpow_pos_of_pos hb_pos _
    have hineq : (#(betaZ1 G ℓ n u) : ℝ) * (b : ℝ) ^ ((18 : ℝ) / 20) ≤
        (4 * (ℓ : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 20)) * (b : ℝ) ^ ((18 : ℝ) / 20) := by
      calc (#(betaZ1 G ℓ n u) : ℝ) * (b : ℝ) ^ ((18 : ℝ) / 20)
          ≤ 4 * (ℓ : ℝ) * (b : ℝ) := hsum_low.trans hsum_hi
        _ = 4 * (ℓ : ℝ) * ((b : ℝ) ^ ((2 : ℝ) / 20) * (b : ℝ) ^ ((18 : ℝ) / 20)) := by
            rw [hmul]
        _ = (4 * (ℓ : ℝ) * (b : ℝ) ^ ((2 : ℝ) / 20)) * (b : ℝ) ^ ((18 : ℝ) / 20) := by ring
    exact le_of_mul_le_mul_right hineq hpow_pos

end PeelingAndZ

/-! ### 6. Claim 4.3: `a ≤ n + n^{0.6}` -/

section ClaimUpperBoundA

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Claim 4.3 (`arXiv:2605.03825`, Section 4)**: under `β ≤ n` and `n ≥ thresholdPoly ℓ`,
the low-degree set satisfies `|A| ≤ n + n^{0.6}`. -/
theorem claim_a_le {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hβ : maxDupDegree G ≤ n) :
    (#(betaA G ℓ n u) : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ ((12 : ℝ) / 20) := by
  by_contra hgt
  push Not at hgt
  rw [thresholdPoly_eq] at hn
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  set t : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  have ht_ge : 500 * (ℓ : ℝ) ≤ t := by
    have h := nat_le_rpow_inv_twenty hn
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have ht_ge1500 : (1500 : ℝ) ≤ t := by linarith
  have ht_pos : 0 < t := by linarith
  have hn_eq : (n : ℝ) = t ^ 20 := by
    have h := rpow_div_twenty_eq (n := n) 20
    rw [show ((20 : ℕ) : ℝ) / 20 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hsqrt_eq : Real.sqrt (n : ℝ) = t ^ 10 := by
    rw [sqrt_eq_rpow_ten_div_twenty]
    have h := rpow_div_twenty_eq (n := n) 10
    rw [show ((10 : ℕ) : ℝ) = (10 : ℝ) by norm_num] at h
    exact h
  have h12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = t ^ 12 := by
    have h := rpow_div_twenty_eq (n := n) 12
    rw [show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num] at h
    exact h
  have hn2 : 2 ≤ n := by
    have h1 : 1500 ≤ 500 * ℓ := by omega
    have h2 : 2 ≤ (500 * ℓ) ^ 20 := by
      have : 2 ≤ 500 * ℓ := by omega
      exact this.trans (Nat.le_self_pow (by decide) _)
    exact h2.trans hn
  have hΔ_ge : (n : ℝ) + Real.sqrt (n : ℝ) ≤ (G.maxDegree : ℝ) :=
    claim_maxDegree_ge_add_sqrt hn2 hV hE hβ
  have hΔ_le : G.maxDegree ≤ 2 * n := maxDegree_le_two_mul hV
  have hS_low : (2 : ℝ) * (n : ℝ) ^ 2 + 2 * (n : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hNat : 2 * n ^ 2 + 2 * n ≤ ∑ v : V, G.degree v := by omega
    have hR : ((2 * n ^ 2 + 2 * n : ℕ) : ℝ) ≤ ((∑ v : V, G.degree v : ℕ) : ℝ) := by
      exact_mod_cast hNat
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
  set a : ℕ := #(betaA G ℓ n u)
  set b : ℕ := #(betaB G ℓ n u)
  set c : ℕ := #(betaC G ℓ n u)
  set Δ : ℕ := G.maxDegree
  have habc : a + b + c = 2 * n := card_betaA_add_betaB_add_betaC hV
  have hsum_parts := sum_degrees_eq_parts G ℓ n u
  have hsum_uC : ∑ v ∈ insert u (betaC G ℓ n u), G.degree v ≤ Δ * (c + 1) := by
    calc ∑ v ∈ insert u (betaC G ℓ n u), G.degree v
        ≤ ∑ _ ∈ insert u (betaC G ℓ n u), Δ :=
            Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
      _ = Δ * (c + 1) := by
            rw [Finset.sum_const, Finset.card_insert_of_notMem (u_notMem_betaC G ℓ n u),
              smul_eq_mul, mul_comm]
  have hsum_B : ∑ v ∈ betaB G ℓ n u, G.degree v ≤ Δ * b := by
    calc ∑ v ∈ betaB G ℓ n u, G.degree v
        ≤ ∑ _ ∈ betaB G ℓ n u, Δ := Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
      _ = Δ * b := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_A : ∑ v ∈ betaA G ℓ n u, G.degree v ≤ (2 * n - Δ + 2 * ℓ) * a := by
    calc ∑ v ∈ betaA G ℓ n u, G.degree v
        ≤ ∑ _ ∈ betaA G ℓ n u, (2 * n - Δ + 2 * ℓ) :=
            Finset.sum_le_sum fun v hv ↦ degree_le_of_mem_betaA hv
      _ = (2 * n - Δ + 2 * ℓ) * a := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_up_nat : ∑ v : V, G.degree v ≤ Δ * (c + 1) + (2 * n - Δ + 2 * ℓ) * a + Δ * b := by
    omega
  have hS_up : ∑ v : V, (G.degree v : ℝ) ≤
      (Δ : ℝ) * (2 * (n : ℝ) + 1) + (a : ℝ) * (2 * (n : ℝ) - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ)) := by
    have hR : ((∑ v : V, G.degree v : ℕ) : ℝ) ≤
        ((Δ * (c + 1) + (2 * n - Δ + 2 * ℓ) * a + Δ * b : ℕ) : ℝ) := by
      exact_mod_cast hS_up_nat
    have habcR : (a : ℝ) + (b : ℝ) + (c : ℝ) = 2 * (n : ℝ) := by exact_mod_cast habc
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub hΔ_le] at hR
    have hbc : (b : ℝ) + (c : ℝ) = 2 * (n : ℝ) - (a : ℝ) := by linarith
    have hid : (Δ : ℝ) * ((c : ℝ) + 1) + (2 * (n : ℝ) - (Δ : ℝ) + 2 * (ℓ : ℝ)) * (a : ℝ) +
        (Δ : ℝ) * (b : ℝ) =
        (Δ : ℝ) * (2 * (n : ℝ) + 1) + (a : ℝ) * (2 * (n : ℝ) - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ)) := by
      have : (Δ : ℝ) * ((c : ℝ) + 1) + (Δ : ℝ) * (b : ℝ) = (Δ : ℝ) * ((b : ℝ) + (c : ℝ) + 1) := by
        ring
      rw [hbc] at this
      linarith
    linarith
  have hcoef_a : 2 * (n : ℝ) - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ) ≤ 0 := by
    have h1 : (ℓ : ℝ) ≤ t ^ 10 := by
      have ht1 : (1 : ℝ) ≤ t := by linarith
      have ht10 : t ≤ t ^ 10 := le_self_pow₀ ht1 (by decide)
      linarith
    rw [hsqrt_eq] at hΔ_ge
    linarith
  have hstep1 : ∑ v : V, (G.degree v : ℝ) ≤
      (Δ : ℝ) * (2 * (n : ℝ) + 1) +
        ((n : ℝ) + (n : ℝ) ^ ((12 : ℝ) / 20)) * (2 * (n : ℝ) - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ)) := by
    have hmul : (a : ℝ) * (2 * (n : ℝ) - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ)) ≤
        ((n : ℝ) + (n : ℝ) ^ ((12 : ℝ) / 20)) * (2 * (n : ℝ) - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ)) :=
      mul_le_mul_of_nonpos_right hgt.le hcoef_a
    linarith
  have hcoef_Δ : 1 - 2 * t ^ 12 ≤ 0 := by
    have : (1 : ℝ) ≤ t ^ 12 := one_le_pow₀ (by linarith)
    linarith
  have hstep2 : ∑ v : V, (G.degree v : ℝ) ≤
      (t ^ 20 + t ^ 10) * (1 - 2 * t ^ 12) +
        (t ^ 20 + t ^ 12) * (2 * t ^ 20 + 2 * (ℓ : ℝ)) := by
    rw [h12_eq, hn_eq] at hstep1
    rw [hsqrt_eq, hn_eq] at hΔ_ge
    have hrearr :
        (Δ : ℝ) * (2 * t ^ 20 + 1) +
          (t ^ 20 + t ^ 12) * (2 * t ^ 20 - 2 * (Δ : ℝ) + 2 * (ℓ : ℝ)) =
        (Δ : ℝ) * (1 - 2 * t ^ 12) + (t ^ 20 + t ^ 12) * (2 * t ^ 20 + 2 * (ℓ : ℝ)) := by ring
    rw [hrearr] at hstep1
    have hmul := mul_le_mul_of_nonpos_right hΔ_ge hcoef_Δ
    linarith
  have herr : 2 * (ℓ : ℝ) * t ^ 20 + 2 * (ℓ : ℝ) * t ^ 12 + t ^ 10 ≤ 2 * t ^ 22 := by
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have h2ℓ : 2 * (ℓ : ℝ) ≤ t := by linarith
    have h1 : 2 * (ℓ : ℝ) * t ^ 20 ≤ t ^ 21 := by
      calc 2 * (ℓ : ℝ) * t ^ 20 ≤ t * t ^ 20 := by nlinarith [pow_nonneg ht_pos.le 20]
        _ = t ^ 21 := by ring
    have h2 : 2 * (ℓ : ℝ) * t ^ 12 ≤ t ^ 21 := by
      have : t ^ 12 ≤ t ^ 20 := pow_le_pow_right₀ ht1 (by decide)
      calc 2 * (ℓ : ℝ) * t ^ 12 ≤ t * t ^ 20 := by nlinarith [pow_nonneg ht_pos.le 12]
        _ = t ^ 21 := by ring
    have h3 : t ^ 10 ≤ t ^ 21 := pow_le_pow_right₀ ht1 (by decide)
    have h4 : 3 * t ^ 21 ≤ 2 * t ^ 22 := by
      have : 3 ≤ 2 * t := by linarith
      calc 3 * t ^ 21 ≤ (2 * t) * t ^ 21 := by nlinarith [pow_nonneg ht_pos.le 21]
        _ = 2 * t ^ 22 := by ring
    linarith
  have hS_up_final : ∑ v : V, (G.degree v : ℝ) ≤ 2 * (t ^ 20) ^ 2 + t ^ 20 := by
    have hid :
        (t ^ 20 + t ^ 10) * (1 - 2 * t ^ 12) + (t ^ 20 + t ^ 12) * (2 * t ^ 20 + 2 * (ℓ : ℝ)) =
        2 * (t ^ 20) ^ 2 + t ^ 20 - 2 * t ^ 22 +
          (2 * (ℓ : ℝ) * t ^ 20 + 2 * (ℓ : ℝ) * t ^ 12 + t ^ 10) := by ring
    linarith
  rw [hn_eq] at hS_low
  have ht20_pos : 0 < t ^ 20 := pow_pos ht_pos 20
  linarith

end ClaimUpperBoundA

end Papers.arxiv_2605_03825

