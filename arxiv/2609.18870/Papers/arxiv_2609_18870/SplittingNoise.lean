module

/-
Source paper attribution (adapted work):
- Title: A non-trivial bound for 3AP-intersecting families
- Author: Peter Keevash
- Source: arXiv:2609.18870v1, https://arxiv.org/abs/2609.18870
- Copyright: Copyright © 2026 Peter Keevash (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as is", without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the source preprint above.
- Non-endorsement: Nothing in this formalization constitutes or implies endorsement by the
  licensor or original author.
-/

public import Papers.arxiv_2609_18870.Preliminaries

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Incidence-Forest $2$-Coloring and Spectral Noise Bound for Sumsets of Independent Sets

Combinatorial and spectral proof of the Bernoulli percolation sumset bound for $3$-uniform
hypergraphs with bounded pair codegrees in Peter Keevash, *A non-trivial bound for
3AP-intersecting families* (`arXiv:2609.18870v1`):

1. **Closed Berge walks, greedy $2$-coloring, and shortest $2\ell$-vertex cycles**:
   `Papers.arxiv_2609_18870.IsClosedBergeWalk`,
   `Papers.arxiv_2609_18870.IsDisjointThreeGraphCycle`, greedy $2$-colorability of induced
   $3$-graphs with no closed Berge walk
   (`Papers.arxiv_2609_18870.exists_isStrongIndep_union_of_not_exists_closedBergeWalk`), and
   extraction of a shortest Berge cycle with $2\ell$ pairwise distinct vertices
   (`Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_exists_closedBergeWalk`,
   `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_boolToZModTwo_notMem`).
2. **Symmetric splitting matrix and spectral trace bounds**:
   `Papers.arxiv_2609_18870.splittingMatrix`, symmetry
   (`Papers.arxiv_2609_18870.isSymm_splittingMatrix`), Frobenius trace estimate
   $\mathrm{tr}(M^2) \le \Delta^2 K^2$ via pair-codegree bounds and Cauchy--Schwarz
   (`Papers.arxiv_2609_18870.trace_splittingMatrix_sq_le`), and eigenvalue power trace bound
   $\mathrm{tr}(M^\ell) \le (\Delta K)^\ell$ for $\ell \ge 2$
   (`Papers.arxiv_2609_18870.trace_splittingMatrix_pow_le`).
3. **Bernoulli percolation union bound for $\mathcal{I}(H) + \mathcal{I}(H)$**:
   superset marginal law `Papers.arxiv_2609_18870.bernoulliProdMeasure_real_subset_boolToFinset`,
   fixed-length cycle probability bound
   `Papers.arxiv_2609_18870.bernoulliProdMeasure_real_exists_isDisjointThreeGraphCycle_le`,
   the main splitting noise estimate `Papers.arxiv_2609_18870.splitting_prob_notMem_le` and its
   symmetric-difference companion `Papers.arxiv_2609_18870.splitting_prob_boolToFinset_le`, and
   a non-vacuity witness on `complete 3 (Fin 5)`
   (`Papers.arxiv_2609_18870.exists_nontrivial_splitting_prob_witness`).

## Main declarations

- `Papers.arxiv_2609_18870.IsClosedBergeWalk`,
  `Papers.arxiv_2609_18870.IsDisjointThreeGraphCycle`,
  `Papers.arxiv_2609_18870.exists_isStrongIndep_union_of_not_exists_closedBergeWalk`,
  `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_exists_closedBergeWalk`,
  `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_not_union_isStrongIndep`,
  `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_boolToZModTwo_notMem`
- `Papers.arxiv_2609_18870.splittingMatrix`,
  `Papers.arxiv_2609_18870.isSymm_splittingMatrix`,
  `Papers.arxiv_2609_18870.trace_splittingMatrix_sq_le`,
  `Papers.arxiv_2609_18870.trace_splittingMatrix_pow_le`
- `Papers.arxiv_2609_18870.bernoulliProdMeasure_real_subset_boolToFinset`,
  `Papers.arxiv_2609_18870.bernoulliProdMeasure_real_exists_isDisjointThreeGraphCycle_le`,
  `Papers.arxiv_2609_18870.splitting_prob_notMem_le`,
  `Papers.arxiv_2609_18870.splitting_prob_boolToFinset_le`,
  `Papers.arxiv_2609_18870.exists_nontrivial_splitting_prob_witness`

## Source correspondence

All source citations refer to `3APint.tex` (`arXiv:2609.18870v1`):

- Splitting probability bound for $\mathbb{P}(Y_P \notin \mathcal{I}(H) + \mathcal{I}(H))$
  (Lemma 2.3):
  `Papers.arxiv_2609_18870.splitting_prob_notMem_le`,
  `Papers.arxiv_2609_18870.splitting_prob_boolToFinset_le`,
  `Papers.arxiv_2609_18870.exists_nontrivial_splitting_prob_witness`.
- Incidence-forest greedy $2$-coloring, shortest $2\ell$-vertex Berge cycle, and spectral trace
  argument (Section 3):
  `Papers.arxiv_2609_18870.IsClosedBergeWalk`,
  `Papers.arxiv_2609_18870.IsDisjointThreeGraphCycle`,
  `Papers.arxiv_2609_18870.exists_isStrongIndep_union_of_not_exists_closedBergeWalk`,
  `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_exists_closedBergeWalk`,
  `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_not_union_isStrongIndep`,
  `Papers.arxiv_2609_18870.exists_isDisjointThreeGraphCycle_of_boolToZModTwo_notMem`,
  `Papers.arxiv_2609_18870.splittingMatrix`,
  `Papers.arxiv_2609_18870.isSymm_splittingMatrix`,
  `Papers.arxiv_2609_18870.trace_splittingMatrix_sq_le`,
  `Papers.arxiv_2609_18870.trace_splittingMatrix_pow_le`,
  `Papers.arxiv_2609_18870.bernoulliProdMeasure_real_subset_boolToFinset`,
  `Papers.arxiv_2609_18870.bernoulliProdMeasure_real_exists_isDisjointThreeGraphCycle_le`.
-/

public section

namespace Papers.arxiv_2609_18870

open Finset ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped Pointwise symmDiff ENNReal

/-! ### Closed Berge walks, greedy $2$-coloring, and shortest $2\ell$-vertex cycles -/

section BergeCycles

private def cycNext {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩

private lemma cycNext_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : i ≠ cycNext i := by
  intro hEq
  have hval : i.val = (i.val + 1) % ℓ := congrArg Fin.val hEq
  by_cases hlt : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hi : i.val + 1 = ℓ := by omega
    rw [hi, Nat.mod_self] at hval; omega

private def cycNextEquiv (ℓ : ℕ) : Fin ℓ ≃ Fin ℓ where
  toFun := cycNext
  invFun i := ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    ext
    dsimp only [cycNext]
    by_cases hlt : i.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + ℓ - 1 = i.val + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi : i.val + 1 = ℓ := by omega
      have hm : (ℓ - 1) % ℓ = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hi, Nat.mod_self, zero_add, hm]; omega
  right_inv i := by
    ext
    dsimp only [cycNext]
    by_cases hi0 : i.val = 0
    · have hpos : 1 ≤ ℓ := i.pos
      have hm : (ℓ - 1) % ℓ = ℓ - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hi0, zero_add, hm, Nat.sub_add_cancel hpos, Nat.mod_self]
    · have hlt : i.val - 1 < ℓ := by omega
      have hm : (i.val - 1) % ℓ = i.val - 1 := Nat.mod_eq_of_lt hlt
      rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right, hm,
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private lemma eq_of_add_mod_eq {a k₁ k₂ ℓ : ℕ} (hk₁ : k₁ < ℓ) (hk₂ : k₂ < ℓ)
    (h : (a + k₁) % ℓ = (a + k₂) % ℓ) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : ((a + k₁) + (k₂ - k₁)) % ℓ = (a + k₁) % ℓ := by
      rw [show (a + k₁) + (k₂ - k₁) = a + k₂ by omega, h]
    have hdiv := Nat.ModEq.add_left_cancel' (a + k₁)
      (show (a + k₁) + (k₂ - k₁) ≡ (a + k₁) + 0 [MOD ℓ] by simpa [Nat.ModEq] using hdiff)
    have h0 : (k₂ - k₁) % ℓ = 0 := by simpa [Nat.ModEq] using hdiv
    rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  · have hdiff : ((a + k₂) + (k₁ - k₂)) % ℓ = (a + k₂) % ℓ := by
      rw [show (a + k₂) + (k₁ - k₂) = a + k₁ by omega, ← h]
    have hdiv := Nat.ModEq.add_left_cancel' (a + k₂)
      (show (a + k₂) + (k₁ - k₂) ≡ (a + k₂) + 0 [MOD ℓ] by simpa [Nat.ModEq] using hdiff)
    have h0 : (k₁ - k₂) % ℓ = 0 := by simpa [Nat.ModEq] using hdiv
    rw [Nat.mod_eq_of_lt (by omega)] at h0; omega

/-- A **closed Berge walk** of length `ℓ` in the induced `3`-uniform subhypergraph `H.induce S`:
`2 ≤ ℓ` together with cyclic sequences `x : Fin ℓ → V` of vertices and `e : Fin ℓ → Finset V` of
hyperedges of `H.induce S` such that `x_i, x_{i+1} ∈ e_i`, `x_i ≠ x_{i+1}`, and `e_i ≠ e_{i+1}`
for all `i` modulo `ℓ`. -/
def IsClosedBergeWalk {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) (ℓ : ℕ) (x : Fin ℓ → V) (e : Fin ℓ → Finset V) : Prop :=
  2 ≤ ℓ ∧ ∀ i : Fin ℓ,
    e i ∈ (H.induce S).edges ∧
    x i ∈ e i ∧
    x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ ∈ e i ∧
    x i ≠ x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ ∧
    e i ≠ e ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩

/-- Definitional unfolding of `IsClosedBergeWalk H S ℓ x e`. -/
lemma isClosedBergeWalk_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) (ℓ : ℕ) (x : Fin ℓ → V) (e : Fin ℓ → Finset V) :
    IsClosedBergeWalk H S ℓ x e =
      (2 ≤ ℓ ∧ ∀ i : Fin ℓ,
        e i ∈ (H.induce S).edges ∧
        x i ∈ e i ∧
        x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ ∈ e i ∧
        x i ≠ x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ ∧
        e i ≠ e ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩) := by
  rfl

/-- Characterization of `IsClosedBergeWalk H S ℓ x e`. -/
@[simp, grind =]
lemma isClosedBergeWalk_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {S : Finset V} {ℓ : ℕ} {x : Fin ℓ → V} {e : Fin ℓ → Finset V} :
    IsClosedBergeWalk H S ℓ x e ↔
      2 ≤ ℓ ∧ ∀ i : Fin ℓ,
        e i ∈ (H.induce S).edges ∧
        x i ∈ e i ∧
        x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ ∈ e i ∧
        x i ≠ x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ ∧
        e i ≠ e ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩ :=
  Iff.rfl

/-- Enlarging the induced vertex set `T ⊆ S` preserves closed Berge walks. -/
lemma IsClosedBergeWalk.mono {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {T S : Finset V} {ℓ : ℕ} {x : Fin ℓ → V} {e : Fin ℓ → Finset V}
    (hw : IsClosedBergeWalk H T ℓ x e) (hTS : T ⊆ S) :
    IsClosedBergeWalk H S ℓ x e := by
  refine ⟨hw.1, fun i ↦ ?_⟩
  rcases hw.2 i with ⟨he, hx1, hx2, hne_x, hne_e⟩
  rcases mem_induce_edges_iff.mp he with ⟨heH, heT⟩
  exact ⟨mem_induce_edges_iff.mpr ⟨heH, heT.trans hTS⟩, hx1, hx2, hne_x, hne_e⟩

/-- A **`3`-graph cycle on `2 * ℓ` pairwise distinct vertices** in `H.induce S`: `2 ≤ ℓ`,
injective sequences `x z : Fin ℓ → V` with disjoint images, and hyperedges
`{x_i, z_i, x_{i+1}} ∈ (H.induce S).edges` for all `i` modulo `ℓ`. -/
def IsDisjointThreeGraphCycle {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) (ℓ : ℕ) (x z : Fin ℓ → V) : Prop :=
  2 ≤ ℓ ∧ Function.Injective x ∧ Function.Injective z ∧ (∀ i j, x i ≠ z j) ∧
    ∀ i : Fin ℓ,
      {x i, z i, x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩} ∈ (H.induce S).edges

/-- Definitional unfolding of `IsDisjointThreeGraphCycle H S ℓ x z`. -/
lemma isDisjointThreeGraphCycle_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (S : Finset V) (ℓ : ℕ) (x z : Fin ℓ → V) :
    IsDisjointThreeGraphCycle H S ℓ x z =
      (2 ≤ ℓ ∧ Function.Injective x ∧ Function.Injective z ∧ (∀ i j, x i ≠ z j) ∧
        ∀ i : Fin ℓ,
          {x i, z i, x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩} ∈ (H.induce S).edges) := by
  rfl

/-- Characterization of `IsDisjointThreeGraphCycle H S ℓ x z`. -/
@[simp, grind =]
lemma isDisjointThreeGraphCycle_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {S : Finset V} {ℓ : ℕ} {x z : Fin ℓ → V} :
    IsDisjointThreeGraphCycle H S ℓ x z ↔
      2 ≤ ℓ ∧ Function.Injective x ∧ Function.Injective z ∧ (∀ i j, x i ≠ z j) ∧
        ∀ i : Fin ℓ,
          {x i, z i, x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩} ∈ (H.induce S).edges :=
  Iff.rfl

/-- Every `IsDisjointThreeGraphCycle` defines a closed Berge walk via
`e i = {x i, z i, x (cycNext i)}`. -/
lemma IsDisjointThreeGraphCycle.isClosedBergeWalk {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {ℓ : ℕ} {x z : Fin ℓ → V}
    (hc : IsDisjointThreeGraphCycle H S ℓ x z) :
    IsClosedBergeWalk H S ℓ x
      (fun i ↦ {x i, z i, x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩}) := by
  rcases hc with ⟨hℓ, hxi, hzi, hxz, hedge⟩
  refine ⟨hℓ, fun i ↦ ⟨hedge i, by simp, by simp, fun hEq ↦ cycNext_ne_self hℓ i (hxi hEq), ?_⟩⟩
  intro hEq
  change {x i, z i, x (cycNext i)} =
    {x (cycNext i), z (cycNext i), x (cycNext (cycNext i))} at hEq
  have hmem : z i ∈
      ({x (cycNext i), z (cycNext i), x (cycNext (cycNext i))} : Finset V) := by
    rw [← hEq]; simp
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h1 | h2 | h3
  · exact hxz (cycNext i) i h1.symm
  · exact cycNext_ne_self hℓ i (hzi h2)
  · exact hxz (cycNext (cycNext i)) i h3.symm

/-- Closing a contiguous sub-arc `[a, a + m)` (`2 ≤ m`) of a non-backtracking step sequence
`(X, E)` when its wraparound incidences and distinctness hold. -/
private lemma isClosedBergeWalk_of_subarc {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {X : ℕ → V} {E : ℕ → Finset V}
    (hE_mem : ∀ k, E k ∈ (H.induce S).edges)
    (hX_in : ∀ k, X k ∈ E k)
    (hX_next_in : ∀ k, X (k + 1) ∈ E k)
    (hX_ne : ∀ k, X k ≠ X (k + 1))
    (hE_ne : ∀ k, E k ≠ E (k + 1))
    (a m : ℕ) (hm : 2 ≤ m)
    (hwrap_in : X a ∈ E (a + m - 1))
    (hwrap_x_ne : X (a + m - 1) ≠ X a)
    (hwrap_e_ne : E (a + m - 1) ≠ E a) :
    IsClosedBergeWalk H S m (fun t ↦ X (a + t.val)) (fun t ↦ E (a + t.val)) := by
  refine ⟨hm, fun t ↦ ⟨hE_mem _, hX_in _, ?_, ?_, ?_⟩⟩
  · dsimp only
    by_cases hlt : t.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, show a + (t.val + 1) = a + t.val + 1 by omega]
      exact hX_next_in _
    · have ht_last : t.val + 1 = m := by omega
      have hidx : a + t.val = a + m - 1 := by omega
      rw [ht_last, Nat.mod_self, add_zero, hidx]
      exact hwrap_in
  · dsimp only
    by_cases hlt : t.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, show a + (t.val + 1) = a + t.val + 1 by omega]
      exact hX_ne _
    · have ht_last : t.val + 1 = m := by omega
      have hidx : a + t.val = a + m - 1 := by omega
      rw [ht_last, Nat.mod_self, add_zero, hidx]
      exact hwrap_x_ne
  · dsimp only
    by_cases hlt : t.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, show a + (t.val + 1) = a + t.val + 1 by omega]
      exact hE_ne _
    · have ht_last : t.val + 1 = m := by omega
      have hidx : a + t.val = a + m - 1 := by omega
      rw [ht_last, Nat.mod_self, add_zero, hidx]
      exact hwrap_e_ne

/-- From a non-backtracking step sequence `(X, E)` in `H.induce S` that repeats a vertex after
`1 ≤ d` steps (`X i₀ = X (i₀ + d)`), extract a closed Berge walk of length `m ≤ d`. -/
private lemma exists_isClosedBergeWalk_of_step_seq {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {X : ℕ → V} {E : ℕ → Finset V}
    (hE_mem : ∀ k, E k ∈ (H.induce S).edges)
    (hX_in : ∀ k, X k ∈ E k)
    (hX_next_in : ∀ k, X (k + 1) ∈ E k)
    (hX_ne : ∀ k, X k ≠ X (k + 1))
    (hE_ne : ∀ k, E k ≠ E (k + 1))
    {i₀ d : ℕ} (hd : 1 ≤ d) (hrep : X i₀ = X (i₀ + d)) :
    ∃ m : ℕ, m ≤ d ∧ ∃ (x' : Fin m → V) (e' : Fin m → Finset V),
      IsClosedBergeWalk H S m x' e' := by
  classical
  have hex : ∃ d' : ℕ, 1 ≤ d' ∧ ∃ i : ℕ, X i = X (i + d') := ⟨d, hd, i₀, hrep⟩
  let d₁ := Nat.find hex
  have hd₁_le : d₁ ≤ d := Nat.find_min' hex ⟨hd, i₀, hrep⟩
  rcases Nat.find_spec hex with ⟨hd₁_pos, i, hXi⟩
  have hd₁_ge2 : 2 ≤ d₁ := by
    by_contra hlt
    have hd1 : d₁ = 1 := by omega
    exact hX_ne i (hd1 ▸ hXi)
  by_cases hE_wrap : E (i + d₁ - 1) = E i
  · have hd₁_ge3 : 3 ≤ d₁ := by
      by_contra hlt
      have hidx : i + d₁ - 1 = i + 1 := by omega
      exact hE_ne i (hidx ▸ hE_wrap).symm
    have hidx_end : (i + 1) + (d₁ - 1) - 1 = i + d₁ - 1 := by omega
    refine ⟨d₁ - 1, by omega, _, _,
      isClosedBergeWalk_of_subarc hE_mem hX_in hX_next_in hX_ne hE_ne (i + 1) (d₁ - 1)
        (by omega) ?_ ?_ ?_⟩
    · rw [hidx_end, hE_wrap]; exact hX_next_in i
    · rw [show (i + 1) + (d₁ - 1) - 1 = (i + 1) + (d₁ - 2) by omega]
      intro hEq
      exact Nat.find_min hex (show d₁ - 2 < d₁ by omega) ⟨by omega, i + 1, hEq.symm⟩
    · rw [hidx_end, hE_wrap]; exact hE_ne i
  · have hidx_succ : (i + d₁ - 1) + 1 = i + d₁ := by omega
    refine ⟨d₁, hd₁_le, _, _,
      isClosedBergeWalk_of_subarc hE_mem hX_in hX_next_in hX_ne hE_ne i d₁ hd₁_ge2 ?_ ?_ hE_wrap⟩
    · rw [hXi, ← hidx_succ]; exact hX_next_in _
    · rw [hXi, ← hidx_succ]; exact hX_ne _

/-- If a nonempty induced `3`-uniform hypergraph `H.induce S` has no closed Berge walk, then `S`
contains a vertex incident to at most one hyperedge of `H.induce S`. -/
private lemma exists_vertex_inc_le_one_of_not_closedBergeWalk {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} (hne : (H.induce S).edges.Nonempty)
    (hwalk : ¬ ∃ (ℓ : ℕ) (x : Fin ℓ → V) (e : Fin ℓ → Finset V),
      IsClosedBergeWalk H S ℓ x e) :
    ∃ v ∈ S, #((H.induce S).edges.filter (v ∈ ·)) ≤ 1 := by
  classical
  let E' := (H.induce S).edges
  by_contra! hdeg
  rcases hne with ⟨e₀, he₀⟩
  have he₀_card : #e₀ = 3 := (H.induce S).edge_card e₀ he₀
  rcases card_pos.mp (by omega : 0 < #e₀) with ⟨v₀, hv₀⟩
  let State := { p : V × Finset V // p.2 ∈ E' ∧ p.1 ∈ p.2 }
  have hnext_v : ∀ s : State, (s.1.2.erase s.1.1).Nonempty := fun s ↦ by
    rw [← card_pos, card_erase_of_mem s.2.2, (H.induce S).edge_card s.1.2 s.2.1]; omega
  let pickV (s : State) : V := (hnext_v s).choose
  have hpickV_mem : ∀ s : State, pickV s ∈ s.1.2.erase s.1.1 := fun s ↦ (hnext_v s).choose_spec
  have hpickV_S : ∀ s : State, pickV s ∈ S := fun s ↦
    (mem_induce_edges_iff.mp s.2.1).2 (mem_of_mem_erase (hpickV_mem s))
  have hnext_e : ∀ s : State, ((E'.filter (pickV s ∈ ·)).erase s.1.2).Nonempty := fun s ↦ by
    have hf_mem : s.1.2 ∈ E'.filter (pickV s ∈ ·) :=
      mem_filter.mpr ⟨s.2.1, mem_of_mem_erase (hpickV_mem s)⟩
    have hge2 : 2 ≤ #(E'.filter (pickV s ∈ ·)) := hdeg (pickV s) (hpickV_S s)
    rw [← card_pos, card_erase_of_mem hf_mem]; omega
  let step (s : State) : State :=
    ⟨(pickV s, (hnext_e s).choose),
      (mem_filter.mp (mem_of_mem_erase (hnext_e s).choose_spec)).1,
      (mem_filter.mp (mem_of_mem_erase (hnext_e s).choose_spec)).2⟩
  let seq (k : ℕ) : State := step^[k] ⟨(v₀, e₀), he₀, hv₀⟩
  let X (k : ℕ) : V := (seq k).1.1
  let E (k : ℕ) : Finset V := (seq k).1.2
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) :=
    fun k ↦ Function.iterate_succ_apply' step k _
  have hE_mem : ∀ k, E k ∈ E' := fun k ↦ (seq k).2.1
  have hX_in : ∀ k, X k ∈ E k := fun k ↦ (seq k).2.2
  have hX_next_in : ∀ k, X (k + 1) ∈ E k := fun k ↦ by
    change (seq (k + 1)).1.1 ∈ E k; rw [hseq_succ]
    exact mem_of_mem_erase (hpickV_mem (seq k))
  have hX_ne : ∀ k, X k ≠ X (k + 1) := fun k ↦ by
    change X k ≠ (seq (k + 1)).1.1; rw [hseq_succ]
    exact (ne_of_mem_erase (hpickV_mem (seq k))).symm
  have hE_ne : ∀ k, E k ≠ E (k + 1) := fun k ↦ by
    change E k ≠ (seq (k + 1)).1.2; rw [hseq_succ]
    exact (ne_of_mem_erase (hnext_e (seq k)).choose_spec).symm
  have hX_S : ∀ k, X k ∈ S := fun k ↦ (mem_induce_edges_iff.mp (hE_mem k)).2 (hX_in k)
  have hlt_card : Fintype.card ↥S < Fintype.card (Fin (#S + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (#S + 1) ↦ (⟨X k.val, hX_S k.val⟩ : ↥S)) hlt_card with ⟨a, b, hab, hEqSub⟩
  have hEq : X a.val = X b.val := congrArg Subtype.val hEqSub
  rcases lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h)) with hlt | hgt
  · rcases exists_isClosedBergeWalk_of_step_seq hE_mem hX_in hX_next_in hX_ne hE_ne
        (d := b.val - a.val) (by omega) (by rw [Nat.add_sub_of_le hlt.le]; exact hEq) with
      ⟨m, _, x', e', hw⟩
    exact hwalk ⟨m, x', e', hw⟩
  · rcases exists_isClosedBergeWalk_of_step_seq hE_mem hX_in hX_next_in hX_ne hE_ne
        (d := a.val - b.val) (by omega) (by rw [Nat.add_sub_of_le hgt.le]; exact hEq.symm) with
      ⟨m, _, x', e', hw⟩
    exact hwalk ⟨m, x', e', hw⟩

/-- **Greedy incidence-forest $2$-coloring**: if the induced `3`-uniform subhypergraph `H.induce S`
admits no closed Berge walk, then `S` is the union of two strong independent sets of `H`. -/
theorem exists_isStrongIndep_union_of_not_exists_closedBergeWalk {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V)
    (hwalk : ¬ ∃ (ℓ : ℕ) (x : Fin ℓ → V) (e : Fin ℓ → Finset V),
      IsClosedBergeWalk H S ℓ x e) :
    ∃ I₁ I₂ : Finset V, H.IsStrongIndep I₁ ∧ H.IsStrongIndep I₂ ∧ S = I₁ ∪ I₂ := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hEmpty : (H.induce S).edges = ∅
    · exact ⟨S, ∅, isStrongIndep_induce_edges_eq_empty_iff.mp hEmpty,
        H.isStrongIndep_empty (by omega), (union_empty S).symm⟩
    · have hne : (H.induce S).edges.Nonempty := nonempty_iff_ne_empty.mpr hEmpty
      rcases exists_vertex_inc_le_one_of_not_closedBergeWalk hne hwalk with ⟨v, hvS, hleaf⟩
      let T := S.erase v
      have hwalkT : ¬ ∃ (ℓ : ℕ) (x : Fin ℓ → V) (e : Fin ℓ → Finset V),
          IsClosedBergeWalk H T ℓ x e :=
        fun ⟨ℓ, x, e, hw⟩ ↦ hwalk ⟨ℓ, x, e, hw.mono (erase_subset v S)⟩
      rcases ih T (erase_ssubset hvS) hwalkT with ⟨I₁', I₂', hI₁', hI₂', hT_eq⟩
      let A := I₁'
      let B := I₂' \ I₁'
      have hA_indep : H.IsStrongIndep A := hI₁'
      have hB_indep : H.IsStrongIndep B := hI₂'.subset sdiff_subset
      have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
      have hAB_union : A ∪ B = T := by rw [union_sdiff_self_eq_union, ← hT_eq]
      have hins_T : insert v T = S := insert_erase hvS
      by_cases hsubA : ∃ e₀ ∈ (H.induce S).edges.filter (v ∈ ·), e₀.erase v ⊆ A
      · rcases hsubA with ⟨e₀, he₀_filt, he₀A⟩
        refine ⟨A, insert v B, hA_indep, ?_, ?_⟩
        · rw [isStrongIndep_iff]
          intro e heH heSub
          by_cases hve : v ∈ e
          · have heS : e ⊆ S :=
              heSub.trans (insert_subset_insert v (subset_union_right.trans hAB_union.subset)
                |>.trans hins_T.subset)
            have he_filt : e ∈ (H.induce S).edges.filter (v ∈ ·) :=
              mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨heH, heS⟩, hve⟩
            have he_eq : e = e₀ := card_le_one.mp hleaf e he_filt e₀ he₀_filt
            subst he_eq
            have hcard_er : 0 < #(e.erase v) := by
              rw [card_erase_of_mem hve, H.edge_card e heH]; omega
            rcases card_pos.mp hcard_er with ⟨u, hu_er⟩
            have huA : u ∈ A := he₀A hu_er
            have huB : u ∈ B :=
              (mem_insert.mp (heSub (mem_of_mem_erase hu_er))).resolve_left (ne_of_mem_erase hu_er)
            exact disjoint_left.mp hAB_disj huA huB
          · exact (isStrongIndep_iff.mp hB_indep) e heH (fun w hw ↦
              (mem_insert.mp (heSub hw)).resolve_left (fun hwv ↦ hve (hwv ▸ hw)))
        · rw [union_insert, hAB_union, hins_T]
      · refine ⟨insert v A, B, ?_, hB_indep, ?_⟩
        · rw [isStrongIndep_iff]
          intro e heH heSub
          by_cases hve : v ∈ e
          · have heS : e ⊆ S :=
              heSub.trans (insert_subset_insert v (subset_union_left.trans hAB_union.subset)
                |>.trans hins_T.subset)
            have he_filt : e ∈ (H.induce S).edges.filter (v ∈ ·) :=
              mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨heH, heS⟩, hve⟩
            exact hsubA ⟨e, he_filt, fun w hw ↦
              (mem_insert.mp (heSub (mem_of_mem_erase hw))).resolve_left (ne_of_mem_erase hw)⟩
          · exact (isStrongIndep_iff.mp hA_indep) e heH (fun w hw ↦
              (mem_insert.mp (heSub hw)).resolve_left (fun hwv ↦ hve (hwv ▸ hw)))
        · rw [insert_union, hAB_union, hins_T]

private def cycIdx {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) : Fin ℓ :=
  ⟨k % ℓ, Nat.mod_lt k hℓ⟩

private lemma cycIdx_self {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) : cycIdx hℓ i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

private lemma cycNext_cycIdx {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℕ) :
    cycNext (cycIdx hℓ k) = cycIdx hℓ (k + 1) := by
  ext; simp [cycNext, cycIdx, Nat.add_mod]

private lemma IsClosedBergeWalk.periodic_step {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {ℓ : ℕ} {x : Fin ℓ → V} {e : Fin ℓ → Finset V}
    (hw : IsClosedBergeWalk H S ℓ x e) (hℓ : 0 < ℓ) :
    (∀ k, e (cycIdx hℓ k) ∈ (H.induce S).edges) ∧
    (∀ k, x (cycIdx hℓ k) ∈ e (cycIdx hℓ k)) ∧
    (∀ k, x (cycIdx hℓ (k + 1)) ∈ e (cycIdx hℓ k)) ∧
    (∀ k, x (cycIdx hℓ k) ≠ x (cycIdx hℓ (k + 1))) ∧
    (∀ k, e (cycIdx hℓ k) ≠ e (cycIdx hℓ (k + 1))) :=
  ⟨fun k ↦ (hw.2 (cycIdx hℓ k)).1,
   fun k ↦ (hw.2 (cycIdx hℓ k)).2.1,
   fun k ↦ by rw [← cycNext_cycIdx hℓ k]; exact (hw.2 (cycIdx hℓ k)).2.2.1,
   fun k ↦ by rw [← cycNext_cycIdx hℓ k]; exact (hw.2 (cycIdx hℓ k)).2.2.2.1,
   fun k ↦ by rw [← cycNext_cycIdx hℓ k]; exact (hw.2 (cycIdx hℓ k)).2.2.2.2⟩

/-- In a closed Berge walk `(x, e)` of minimum length `ℓ` in `H.induce S`, both `x` and `e` are
injective. -/
private lemma injective_x_and_e_of_min_closedBergeWalk {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {ℓ : ℕ} {x : Fin ℓ → V} {e : Fin ℓ → Finset V}
    (hw : IsClosedBergeWalk H S ℓ x e)
    (hmin : ∀ m < ℓ, ¬ ∃ (x' : Fin m → V) (e' : Fin m → Finset V),
      IsClosedBergeWalk H S m x' e') :
    Function.Injective x ∧ Function.Injective e := by
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by omega) hw.1
  rcases hw.periodic_step hℓ_pos with ⟨hE_mem, hX_in, hX_next_in, hX_ne, hE_ne⟩
  have hx_inj : Function.Injective x := by
    intro a b hab
    by_contra hne
    have hXab : x (cycIdx hℓ_pos a.val) = x (cycIdx hℓ_pos b.val) := by
      simp [cycIdx_self, hab]
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · rcases exists_isClosedBergeWalk_of_step_seq hE_mem hX_in hX_next_in hX_ne hE_ne
          (d := b.val - a.val) (by omega) (by rw [Nat.add_sub_of_le hlt.le]; exact hXab) with
        ⟨m, _, x', e', hw'⟩
      exact hmin m (by omega) ⟨x', e', hw'⟩
    · rcases exists_isClosedBergeWalk_of_step_seq hE_mem hX_in hX_next_in hX_ne hE_ne
          (d := a.val - b.val) (by omega) (by rw [Nat.add_sub_of_le hgt.le]; exact hXab.symm) with
        ⟨m, _, x', e', hw'⟩
      exact hmin m (by omega) ⟨x', e', hw'⟩
  refine ⟨hx_inj, ?_⟩
  have h_lt : ∀ {a b : Fin ℓ}, a.val < b.val → e a ≠ e b := by
    intro a b hlt hab
    let d := b.val - a.val
    have hd_ne1 : d ≠ 1 := fun hd1 ↦ by
      have hb : b.val = a.val + 1 := by omega
      exact hE_ne a.val (by simp [← hb, cycIdx_self, hab])
    have heq_end : (a.val + 1) + d - 1 = b.val := by omega
    have hEb : e (cycIdx hℓ_pos b.val) = e (cycIdx hℓ_pos a.val) := by simp [cycIdx_self, hab]
    refine hmin d (by omega) ⟨_, _,
      isClosedBergeWalk_of_subarc hE_mem hX_in hX_next_in hX_ne hE_ne (a.val + 1) d
        (by omega) ?_ ?_ ?_⟩
    · rw [heq_end, hEb]; exact hX_next_in a.val
    · rw [heq_end]
      intro hEq
      have ha1_lt : a.val + 1 < ℓ := by omega
      have hval_eq : b.val = a.val + 1 := by
        simpa [cycIdx, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt ha1_lt] using
          congrArg Fin.val (hx_inj hEq)
      omega
    · rw [heq_end, hEb]; exact hE_ne a.val
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · exact h_lt hlt hab
  · exact h_lt hgt hab.symm

/-- In a closed Berge walk `(x, e)` of minimum length `ℓ` in `H.induce S`, no third vertex
`w ∈ e i \ {x i, x (cycNext i)}` belongs to the range of `x`. -/
private lemma x_ne_of_mem_sdiff_min_closedBergeWalk {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} {ℓ : ℕ} {x : Fin ℓ → V} {e : Fin ℓ → Finset V}
    (hw : IsClosedBergeWalk H S ℓ x e)
    (hmin : ∀ m < ℓ, ¬ ∃ (x' : Fin m → V) (e' : Fin m → Finset V),
      IsClosedBergeWalk H S m x' e')
    (hx_inj : Function.Injective x) (he_inj : Function.Injective e)
    {i j : Fin ℓ} {w : V} (hw_mem : w ∈ e i \ {x i, x (cycNext i)}) :
    x j ≠ w := by
  intro hxj
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by omega) hw.1
  rcases hw.periodic_step hℓ_pos with ⟨hE_mem, hX_in, hX_next_in, _, _⟩
  have hw_in : w ∈ e i := (mem_sdiff.mp hw_mem).1
  have hw_not_pair : w ∉ ({x i, x (cycNext i)} : Finset V) := (mem_sdiff.mp hw_mem).2
  have hji : j ≠ i := fun h ↦ hw_not_pair (by rw [← hxj, h]; simp)
  have hj_next : j ≠ cycNext i := fun h ↦ hw_not_pair (by rw [← hxj, h]; simp)
  let d := (j.val + ℓ - i.val) % ℓ
  have hd_lt : d < ℓ := Nat.mod_lt _ hℓ_pos
  have hid_mod : (i.val + d) % ℓ = j.val := by
    calc (i.val + (j.val + ℓ - i.val) % ℓ) % ℓ
        = (i.val + (j.val + ℓ - i.val)) % ℓ := Nat.add_mod_mod _ _ _
      _ = (j.val + ℓ) % ℓ := by congr 1; omega
      _ = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hidx_id : cycIdx hℓ_pos (i.val + d) = j := Fin.ext hid_mod
  have hd_ne0 : d ≠ 0 := fun hd0 ↦ hji (by rw [← hidx_id, hd0, add_zero, cycIdx_self])
  have hd_ne1 : d ≠ 1 :=
    fun hd1 ↦ hj_next (by rw [← hidx_id, hd1, ← cycNext_cycIdx, cycIdx_self])
  have hd_ge2 : 2 ≤ d := by omega
  let x' (t : Fin d) : V := x (cycIdx hℓ_pos (i.val + 1 + t.val))
  let e' (t : Fin d) : Finset V :=
    if t.val + 1 < d then e (cycIdx hℓ_pos (i.val + 1 + t.val)) else e (cycIdx hℓ_pos i.val)
  have hx'_inj : Function.Injective x' := fun t₁ t₂ hEq ↦
    Fin.ext (eq_of_add_mod_eq (t₁.isLt.trans hd_lt) (t₂.isLt.trans hd_lt)
      (congrArg Fin.val (hx_inj hEq)))
  have he'_eq_shift : ∀ t : Fin d, e' t = e (cycIdx hℓ_pos (i.val + (t.val + 1) % d)) :=
    fun t ↦ by
      dsimp only [e']
      by_cases ht : t.val + 1 < d
      · simp only [ht, ↓reduceIte, Nat.mod_eq_of_lt ht]; congr 2; omega
      · have ht_last : t.val + 1 = d := by omega
        simp only [ht, ↓reduceIte]
        rw [ht_last, Nat.mod_self, add_zero]
  have he'_inj : Function.Injective e' := fun t₁ t₂ hEq ↦ by
    rw [he'_eq_shift, he'_eq_shift] at hEq
    have hr_eq := eq_of_add_mod_eq
      ((Nat.mod_lt (t₁.val + 1) (by omega)).trans hd_lt)
      ((Nat.mod_lt (t₂.val + 1) (by omega)).trans hd_lt)
      (congrArg Fin.val (he_inj hEq))
    exact (cycNextEquiv d).injective (Fin.ext hr_eq)
  refine hmin d hd_lt ⟨x', e', hd_ge2, fun t ↦ ⟨?_, ?_, ?_,
    fun hEq ↦ cycNext_ne_self hd_ge2 t (hx'_inj hEq),
    fun hEq ↦ cycNext_ne_self hd_ge2 t (he'_inj hEq)⟩⟩
  · rw [he'_eq_shift]; exact hE_mem _
  · dsimp only [x', e']
    split_ifs with ht
    · exact hX_in _
    · rw [show i.val + 1 + t.val = i.val + d by omega, hidx_id, cycIdx_self, hxj]
      exact hw_in
  · dsimp only [x', e']
    split_ifs with ht
    · rw [Nat.mod_eq_of_lt ht, show i.val + 1 + (t.val + 1) = i.val + 1 + t.val + 1 by omega]
      exact hX_next_in _
    · have ht_last : t.val + 1 = d := by omega
      rw [ht_last, Nat.mod_self, add_zero]; exact hX_next_in i.val

/-- **Shortest Berge cycle extraction**: if `H.induce S` admits a closed Berge walk, then choosing
a closed Berge walk of minimum length `ℓ ≥ 2` yields a cycle `(x, z)` in `H.induce S` with all
`2 * ℓ` vertices `x_0, ..., x_{ℓ-1}, z_0, ..., z_{ℓ-1}` pairwise distinct. -/
theorem exists_isDisjointThreeGraphCycle_of_exists_closedBergeWalk {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V}
    (hex : ∃ (ℓ : ℕ) (x : Fin ℓ → V) (e : Fin ℓ → Finset V),
      IsClosedBergeWalk H S ℓ x e) :
    ∃ (ℓ : ℕ) (x z : Fin ℓ → V), IsDisjointThreeGraphCycle H S ℓ x z := by
  classical
  obtain ⟨ℓ, ⟨x, e, hw⟩, hmin⟩ :
      ∃ ℓ, (∃ (x : Fin ℓ → V) (e : Fin ℓ → Finset V), IsClosedBergeWalk H S ℓ x e) ∧
        ∀ m < ℓ, ¬ ∃ (x' : Fin m → V) (e' : Fin m → Finset V),
          IsClosedBergeWalk H S m x' e' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  rcases injective_x_and_e_of_min_closedBergeWalk hw hmin with ⟨hx_inj, he_inj⟩
  have hℓ : 2 ≤ ℓ := hw.1
  have hℓ_pos : 0 < ℓ := by omega
  rcases hw.periodic_step hℓ_pos with ⟨hE_mem, hX_in, hX_next_in, _, _⟩
  have hsdiff_card : ∀ i : Fin ℓ, #(e i \ {x i, x (cycNext i)}) = 1 := fun i ↦ by
    have hsub : {x i, x (cycNext i)} ⊆ e i :=
      insert_subset (hw.2 i).2.1 (singleton_subset_iff.mpr (hw.2 i).2.2.1)
    have hne_xi : x i ≠ x (cycNext i) := (hw.2 i).2.2.2.1
    rw [card_sdiff_of_subset hsub, (H.induce S).edge_card (e i) (hw.2 i).1, card_pair hne_xi]
  have hsdiff_pos : ∀ i : Fin ℓ, 0 < #(e i \ {x i, x (cycNext i)}) :=
    fun i ↦ by rw [hsdiff_card i]; omega
  let z (i : Fin ℓ) : V := (card_pos.mp (hsdiff_pos i)).choose
  have hz_mem : ∀ i : Fin ℓ, z i ∈ e i \ {x i, x (cycNext i)} :=
    fun i ↦ (card_pos.mp (hsdiff_pos i)).choose_spec
  have hz_in_e : ∀ i : Fin ℓ, z i ∈ e i := fun i ↦ (mem_sdiff.mp (hz_mem i)).1
  have he_eq : ∀ i : Fin ℓ, {x i, z i, x (cycNext i)} = e i := fun i ↦ by
    have hsub : {x i, x (cycNext i)} ⊆ e i :=
      insert_subset (hw.2 i).2.1 (singleton_subset_iff.mpr (hw.2 i).2.2.1)
    have hsing : e i \ {x i, x (cycNext i)} = {z i} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hz_mem i))
        (by rw [hsdiff_card i, card_singleton])).symm
    calc ({x i, z i, x (cycNext i)} : Finset V)
        = {x i, x (cycNext i)} ∪ {z i} := by ext w; simp; tauto
      _ = {x i, x (cycNext i)} ∪ (e i \ {x i, x (cycNext i)}) := by rw [← hsing]
      _ = e i := union_sdiff_of_subset hsub
  have hxz_ne : ∀ j i : Fin ℓ, x j ≠ z i :=
    fun j i ↦ x_ne_of_mem_sdiff_min_closedBergeWalk hw hmin hx_inj he_inj (hz_mem i)
  have hz_arc : ∀ {i j : Fin ℓ} {d : ℕ}, 3 ≤ ℓ → 1 ≤ d → 2 * d ≤ ℓ →
      cycIdx hℓ_pos (i.val + d) = j → z i ≠ z j := by
    intro i j d hℓ3 hd1 hd2 hidx_ij hzij
    let m := d + 1
    have hm_ge2 : 2 ≤ m := by omega
    have hm_lt : m < ℓ := by omega
    let x' (t : Fin m) : V := if t.val = 0 then z i else x (cycIdx hℓ_pos (i.val + t.val))
    let e' (t : Fin m) : Finset V := e (cycIdx hℓ_pos (i.val + t.val))
    have hx'_inj : Function.Injective x' := fun t₁ t₂ hEq ↦ by
      dsimp only [x'] at hEq
      split_ifs at hEq with h1 h2 h2
      · exact Fin.ext (h1.trans h2.symm)
      · exact absurd hEq.symm (hxz_ne _ i)
      · exact absurd hEq (hxz_ne _ i)
      · exact Fin.ext (eq_of_add_mod_eq (t₁.isLt.trans hm_lt) (t₂.isLt.trans hm_lt)
          (congrArg Fin.val (hx_inj hEq)))
    have he'_inj : Function.Injective e' := fun t₁ t₂ hEq ↦
      Fin.ext (eq_of_add_mod_eq (t₁.isLt.trans hm_lt) (t₂.isLt.trans hm_lt)
        (congrArg Fin.val (he_inj hEq)))
    refine hmin m hm_lt ⟨x', e', hm_ge2, fun t ↦ ⟨hE_mem _, ?_, ?_,
      fun hEq ↦ cycNext_ne_self hm_ge2 t (hx'_inj hEq),
      fun hEq ↦ cycNext_ne_self hm_ge2 t (he'_inj hEq)⟩⟩
    · dsimp only [x', e']
      split_ifs with ht0
      · rw [ht0, add_zero, cycIdx_self]; exact hz_in_e i
      · exact hX_in _
    · dsimp only [x', e']
      by_cases ht : t.val + 1 < m
      · simp only [Nat.mod_eq_of_lt ht, Nat.add_one_ne_zero, ↓reduceIte,
          show i.val + (t.val + 1) = i.val + t.val + 1 by omega]
        exact hX_next_in _
      · have ht_last : t.val + 1 = m := by omega
        have htd : t.val = d := by omega
        simp only [ht_last, Nat.mod_self, ↓reduceIte]
        rw [htd, hzij, hidx_ij]; exact hz_in_e j
  have hz_inj : Function.Injective z := by
    intro i j hzij
    by_contra hne
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have h01 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
        fin_cases i <;> fin_cases j <;> simp_all
      have he01 : e 0 = e 1 := by
        have hz01 : z 0 = z 1 := by
          rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hzij, hzij.symm]
        have hc0 : cycNext (0 : Fin 2) = 1 := by decide
        have hc1 : cycNext (1 : Fin 2) = 0 := by decide
        rw [← he_eq 0, ← he_eq 1, hc0, hc1, hz01]
        ext w; simp; tauto
      exact (by decide : (0 : Fin 2) ≠ 1) (he_inj he01)
    · have hℓ3 : 3 ≤ ℓ := by omega
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · let d₁ := j.val - i.val
        let d₂ := ℓ + i.val - j.val
        by_cases hd₁_half : 2 * d₁ ≤ ℓ
        · exact hz_arc hℓ3 (by omega) hd₁_half
            (Fin.ext (by simp [cycIdx, d₁, Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt j.isLt])) hzij
        · exact hz_arc hℓ3 (d := d₂) (by omega) (by omega)
            (Fin.ext (by
              simp only [cycIdx, d₂]
              rw [show j.val + (ℓ + i.val - j.val) = i.val + ℓ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])) hzij.symm
      · let d₁ := i.val - j.val
        let d₂ := ℓ + j.val - i.val
        by_cases hd₁_half : 2 * d₁ ≤ ℓ
        · exact hz_arc hℓ3 (by omega) hd₁_half
            (Fin.ext (by simp [cycIdx, d₁, Nat.add_sub_of_le hgt.le, Nat.mod_eq_of_lt i.isLt]))
            hzij.symm
        · exact hz_arc hℓ3 (d := d₂) (by omega) (by omega)
            (Fin.ext (by
              simp only [cycIdx, d₂]
              rw [show i.val + (ℓ + j.val - i.val) = j.val + ℓ by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])) hzij
  refine ⟨ℓ, x, z, hℓ, hx_inj, hz_inj, hxz_ne, fun i ↦ ?_⟩
  change {x i, z i, x (cycNext i)} ∈ (H.induce S).edges
  rw [he_eq i]; exact (hw.2 i).1

/-- If `S` cannot be covered by two strong independent sets of `H`, then `H.induce S` contains a
`3`-graph cycle with `2 * ℓ` pairwise distinct vertices (`2 ≤ ℓ`). -/
theorem exists_isDisjointThreeGraphCycle_of_not_union_isStrongIndep {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V}
    (hnot : ¬ ∃ I₁ I₂ : Finset V, H.IsStrongIndep I₁ ∧ H.IsStrongIndep I₂ ∧ S = I₁ ∪ I₂) :
    ∃ (ℓ : ℕ) (x z : Fin ℓ → V), IsDisjointThreeGraphCycle H S ℓ x z := by
  refine exists_isDisjointThreeGraphCycle_of_exists_closedBergeWalk ?_
  by_contra hwalk
  exact hnot (exists_isStrongIndep_union_of_not_exists_closedBergeWalk H S hwalk)

/-- If a Boolean configuration `ω : V → Bool` satisfies
`boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H`, then `H.induce (boolToFinset ω)` contains
a `3`-graph cycle with `2 * ℓ` pairwise distinct vertices (`2 ≤ ℓ`). -/
theorem exists_isDisjointThreeGraphCycle_of_boolToZModTwo_notMem {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} {ω : V → Bool}
    (hω : boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H) :
    ∃ (ℓ : ℕ) (x z : Fin ℓ → V),
      IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z :=
  exists_isDisjointThreeGraphCycle_of_not_union_isStrongIndep fun ⟨_, _, h₁, h₂, hunion⟩ ↦
    hω (boolToZModTwo_mem_indepVecFinset_add_self_of_union h₁ h₂ hunion)

end BergeCycles

/-! ### Symmetric splitting matrix and spectral trace bounds -/

section SplittingMatrix

/-- The symmetric real matrix `M` associated with a `3`-uniform hypergraph `H` and vertex retention
probabilities `p : V → unitInterval`, having zero diagonal and off-diagonal entries
`M x y = √(p_x p_y) ∑_{z : {x, y, z} ∈ H.edges} p_z`. -/
noncomputable def splittingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) : Matrix V V ℝ :=
  fun x y ↦
    if x = y then 0
    else Real.sqrt ((p x : ℝ) * (p y : ℝ)) * ∑ z : V with {x, y, z} ∈ H.edges, (p z : ℝ)

/-- Definitional unfolding of `splittingMatrix H p`. -/
lemma splittingMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) :
    splittingMatrix H p =
      fun x y ↦
        if x = y then 0
        else Real.sqrt ((p x : ℝ) * (p y : ℝ)) * ∑ z : V with {x, y, z} ∈ H.edges, (p z : ℝ) := by
  rfl

/-- Diagonal entries of `splittingMatrix H p` vanish. -/
@[simp, grind =]
lemma splittingMatrix_diag {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) (x : V) :
    splittingMatrix H p x x = 0 := by
  simp [splittingMatrix_def]

/-- Off-diagonal entries of `splittingMatrix H p` for `x ≠ y`. -/
lemma splittingMatrix_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) {x y : V} (hxy : x ≠ y) :
    splittingMatrix H p x y =
      Real.sqrt ((p x : ℝ) * (p y : ℝ)) * ∑ z : V with {x, y, z} ∈ H.edges, (p z : ℝ) := by
  simp [splittingMatrix_def, hxy]

/-- Every entry of `splittingMatrix H p` is nonnegative. -/
lemma splittingMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) (x y : V) :
    0 ≤ splittingMatrix H p x y := by
  rw [splittingMatrix_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun _ _ ↦ unitInterval.nonneg _)

/-- `splittingMatrix H p` is a symmetric real matrix. -/
theorem isSymm_splittingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) :
    (splittingMatrix H p).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, splittingMatrix_def]
  dsimp only
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hyx, hxy, ↓reduceIte]
    rw [mul_comm (p y : ℝ) (p x : ℝ)]
    congr 2
    ext z
    simp [Finset.insert_comm]

private lemma isHermitian_splittingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) :
    (splittingMatrix H p).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_splittingMatrix H p

private lemma triple_mem_edges_ne {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {x y z : V} (he : ({x, y, z} : Finset V) ∈ H.edges) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hcard : #({x, y, z} : Finset V) = 3 := H.edge_card _ he
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have hle : #({x, x, z} : Finset V) ≤ 2 := by
      rw [insert_idem]; exact (card_insert_le x {z}).trans (by simp)
    omega
  · subst h
    have hle : #({x, y, x} : Finset V) ≤ 2 := by
      have : ({x, y, x} : Finset V) = {x, y} := by ext w; simp; tauto
      rw [this]; exact (card_insert_le x {y}).trans (by simp)
    omega
  · subst h
    have hle : #({x, y, y} : Finset V) ≤ 2 := by
      have : ({x, y, y} : Finset V) = {x, y} := by ext w; simp
      rw [this]; exact (card_insert_le x {y}).trans (by simp)
    omega

private lemma card_third_vertex_le_of_maxCodegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ) (x y : V) :
    #(Finset.univ.filter fun z : V ↦ ({x, y, z} : Finset V) ∈ H.edges) ≤ Δ := by
  by_cases hxy : x = y
  · subst hxy
    have hempty : (Finset.univ.filter fun z : V ↦ ({x, x, z} : Finset V) ∈ H.edges) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      exact fun z hz ↦ (triple_mem_edges_ne (mem_filter.mp hz).2).1 rfl
    rw [hempty, card_empty]; omega
  · have hle_codeg :
        #(Finset.univ.filter fun z : V ↦ ({x, y, z} : Finset V) ∈ H.edges) ≤
          H.codegree {x, y} := by
      rw [codegree_def]
      refine card_le_card_of_injOn (fun z ↦ ({x, y, z} : Finset V))
        (fun z hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).2, fun w hw ↦ by simp at hw ⊢; tauto⟩) ?_
      intro z₁ hz₁ z₂ _ hEq
      dsimp only at hEq
      rcases triple_mem_edges_ne (mem_filter.mp hz₁).2 with ⟨_, hxz₁, hyz₁⟩
      have hmem : z₁ ∈ ({x, y, z₂} : Finset V) := by rw [← hEq]; simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hxz₁.symm
      · exact absurd rfl hyz₁.symm
      · rfl
    exact hle_codeg.trans ((maxCodegree_two_le_iff.mp hΔ) hxy)

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (#s : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have hnonneg : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        2 * ((#s : ℝ) * (∑ a ∈ s, f a ^ 2) - (∑ a ∈ s, f a) ^ 2) := by
    have hinner : ∀ a ∈ s,
        ∑ b ∈ s, (f a - f b) ^ 2 =
          (#s : ℝ) * f a ^ 2 - 2 * f a * (∑ b ∈ s, f b) + ∑ b ∈ s, f b ^ 2 := fun a _ ↦ by
      have h1 : ∑ b ∈ s, (f a - f b) ^ 2 =
          ∑ b ∈ s, ((f a ^ 2 - 2 * f a * f b) + f b ^ 2) :=
        sum_congr rfl fun b _ ↦ by ring
      rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
      have h2 : ∑ b ∈ s, 2 * f a * f b = 2 * f a * ∑ b ∈ s, f b := by
        simp_rw [mul_assoc, ← mul_sum]
      rw [h2]
    rw [sum_congr rfl hinner, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]
    have hmid : ∑ a ∈ s, 2 * f a * (∑ b ∈ s, f b) = 2 * (∑ a ∈ s, f a) * (∑ b ∈ s, f b) := by
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul]
    rw [hmid]; ring
  linarith

/-- **Frobenius trace bound**: if `H.maxCodegree 2 ≤ Δ`, then
`((splittingMatrix H p) ^ 2).trace ≤ Δ ^ 2 * (∑ v : V, (p v : ℝ) ^ 2) ^ 2`. -/
theorem trace_splittingMatrix_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    (p : V → unitInterval) :
    ((splittingMatrix H p) ^ 2).trace ≤ (Δ : ℝ) ^ 2 * (∑ v : V, (p v : ℝ) ^ 2) ^ 2 := by
  have hsymm : ∀ x y, splittingMatrix H p y x = splittingMatrix H p x y :=
    fun x y ↦ congrFun (congrFun (isSymm_splittingMatrix H p) x) y
  have htr_sq : ((splittingMatrix H p) ^ 2).trace =
      ∑ x : V, ∑ y : V, (splittingMatrix H p x y) ^ 2 := by
    rw [sq, Matrix.trace]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun y _ ↦ by rw [hsymm x y, sq]
  have hentry_le : ∀ x y : V,
      (splittingMatrix H p x y) ^ 2 ≤
        (Δ : ℝ) * ∑ z : V,
          if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) * (p y : ℝ) * (p z : ℝ) ^ 2
          else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hzero : ∀ z : V,
          (if ({x, x, z} : Finset V) ∈ H.edges then (p x : ℝ) * (p x : ℝ) * (p z : ℝ) ^ 2
            else 0) = 0 := fun z ↦ by
        have hnot : ({x, x, z} : Finset V) ∉ H.edges := fun he ↦ (triple_mem_edges_ne he).1 rfl
        simp only [hnot, ↓reduceIte]
      rw [splittingMatrix_diag H p x, sq, zero_mul, sum_eq_zero fun z _ ↦ hzero z, mul_zero]
    · rw [splittingMatrix_of_ne H p hxy, mul_pow,
        Real.sq_sqrt (mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _))]
      let s := Finset.univ.filter fun z : V ↦ ({x, y, z} : Finset V) ∈ H.edges
      have hcs : (∑ z ∈ s, (p z : ℝ)) ^ 2 ≤ (Δ : ℝ) * ∑ z ∈ s, (p z : ℝ) ^ 2 :=
        (sq_sum_le_card_mul_sum_sq s _).trans <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_third_vertex_le_of_maxCodegree_le hΔ x y)
            (sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc (p x : ℝ) * (p y : ℝ) * (∑ z ∈ s, (p z : ℝ)) ^ 2
          ≤ (p x : ℝ) * (p y : ℝ) * ((Δ : ℝ) * ∑ z ∈ s, (p z : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs
              (mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _))
        _ = (Δ : ℝ) * ((p x : ℝ) * (p y : ℝ) * ∑ z ∈ s, (p z : ℝ) ^ 2) := by ring
        _ = (Δ : ℝ) * ∑ z ∈ s, (p x : ℝ) * (p y : ℝ) * (p z : ℝ) ^ 2 := by rw [mul_sum]
        _ = (Δ : ℝ) * ∑ z : V,
              if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) * (p y : ℝ) * (p z : ℝ) ^ 2
              else 0 := by rw [sum_filter]
  have hamgm : ∀ x y z : V,
      (if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) * (p y : ℝ) * (p z : ℝ) ^ 2 else 0) ≤
        (p z : ℝ) ^ 2 *
          (if ({x, y, z} : Finset V) ∈ H.edges then ((p x : ℝ) ^ 2 + (p y : ℝ) ^ 2) / 2
            else 0) := by
    intro x y z
    split_ifs with he
    · nlinarith [sq_nonneg ((p x : ℝ) - (p y : ℝ)), sq_nonneg (p z : ℝ)]
    · simp
  have hinner_z : ∀ z : V,
      (∑ x : V, ∑ y : V,
          if ({x, y, z} : Finset V) ∈ H.edges then ((p x : ℝ) ^ 2 + (p y : ℝ) ^ 2) / 2
          else 0) ≤
        (Δ : ℝ) * ∑ x : V, (p x : ℝ) ^ 2 := by
    intro z
    have hsplit :
        (∑ x : V, ∑ y : V,
            if ({x, y, z} : Finset V) ∈ H.edges then ((p x : ℝ) ^ 2 + (p y : ℝ) ^ 2) / 2
            else 0) =
          (1 / 2 : ℝ) * (∑ x : V, ∑ y : V,
              if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) ^ 2 else 0) +
            (1 / 2 : ℝ) * (∑ x : V, ∑ y : V,
              if ({x, y, z} : Finset V) ∈ H.edges then (p y : ℝ) ^ 2 else 0) := by
      have hpt : ∀ x y : V,
          (if ({x, y, z} : Finset V) ∈ H.edges then ((p x : ℝ) ^ 2 + (p y : ℝ) ^ 2) / 2
            else 0) =
            (1 / 2 : ℝ) * (if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) ^ 2 else 0) +
              (1 / 2 : ℝ) * (if ({x, y, z} : Finset V) ∈ H.edges then (p y : ℝ) ^ 2 else 0) := by
        intro x y; split_ifs <;> ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
    have hsymm_sum :
        (∑ x : V, ∑ y : V, if ({x, y, z} : Finset V) ∈ H.edges then (p y : ℝ) ^ 2 else 0) =
          ∑ x : V, ∑ y : V, if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) ^ 2 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [Finset.insert_comm]
    have hdeg_bound :
        (∑ x : V, ∑ y : V, if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) ^ 2 else 0) ≤
          (Δ : ℝ) * ∑ x : V, (p x : ℝ) ^ 2 := by
      have hfactor : ∀ x : V,
          (∑ y : V, if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) ^ 2 else 0) ≤
            (p x : ℝ) ^ 2 * (Δ : ℝ) := fun x ↦ by
        have hpair : ∀ y : V, ({x, y, z} : Finset V) = {x, z, y} :=
          fun y ↦ by rw [Finset.pair_comm y z]
        simp_rw [hpair, ← sum_filter, sum_const, nsmul_eq_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast card_third_vertex_le_of_maxCodegree_le hΔ x z) (sq_nonneg _)
      exact (sum_le_sum fun x _ ↦ hfactor x).trans_eq (by rw [← sum_mul, mul_comm])
    rw [hsplit, hsymm_sum]; linarith
  rw [htr_sq]
  calc ∑ x : V, ∑ y : V, (splittingMatrix H p x y) ^ 2
      ≤ ∑ x : V, ∑ y : V,
          (Δ : ℝ) * ∑ z : V,
            if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) * (p y : ℝ) * (p z : ℝ) ^ 2
            else 0 := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hentry_le x y
    _ = (Δ : ℝ) * ∑ z : V, ∑ x : V, ∑ y : V,
          if ({x, y, z} : Finset V) ∈ H.edges then (p x : ℝ) * (p y : ℝ) * (p z : ℝ) ^ 2
          else 0 := by
        simp_rw [← mul_sum]
        congr 1
        rw [sum_congr rfl fun x _ ↦ sum_comm, sum_comm]
    _ ≤ (Δ : ℝ) * ∑ z : V, (p z : ℝ) ^ 2 *
          (∑ x : V, ∑ y : V,
            if ({x, y, z} : Finset V) ∈ H.edges then ((p x : ℝ) ^ 2 + (p y : ℝ) ^ 2) / 2
            else 0) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) (Nat.cast_nonneg _)
        simp_rw [mul_sum]
        exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hamgm x y z
    _ ≤ (Δ : ℝ) * ∑ z : V, (p z : ℝ) ^ 2 * ((Δ : ℝ) * ∑ x : V, (p x : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hinner_z z) (sq_nonneg _))
          (Nat.cast_nonneg _)
    _ = (Δ : ℝ) ^ 2 * (∑ v : V, (p v : ℝ) ^ 2) ^ 2 := by rw [← sum_mul]; ring

private lemma trace_pow_eq_sum_eigenvalues_pow {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (m : ℕ) :
    (A ^ m).trace = ∑ j : V, (hA.eigenvalues j) ^ m := by
  have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
  have hpow : A ^ m = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
      ((Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) ^ m) := by
    conv_lhs => rw [hspec]
    exact (map_pow (Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary) _ m).symm
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

/-- **Spectral power trace bound**: for `2 ≤ ℓ` and `H.maxCodegree 2 ≤ Δ`,
`((splittingMatrix H p) ^ ℓ).trace ≤ (Δ * ∑ v : V, (p v : ℝ) ^ 2) ^ ℓ`. -/
theorem trace_splittingMatrix_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    (p : V → unitInterval) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((splittingMatrix H p) ^ ℓ).trace ≤
      ((Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2)) ^ ℓ := by
  have hM : (splittingMatrix H p).IsHermitian := isHermitian_splittingMatrix H p
  let B : ℝ := (Δ : ℝ) * ∑ v : V, (p v : ℝ) ^ 2
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_sq : ∑ j : V, (hM.eigenvalues j) ^ 2 ≤ B ^ 2 := by
    rw [← trace_pow_eq_sum_eigenvalues_pow hM 2]
    exact (trace_splittingMatrix_sq_le H hΔ p).trans_eq (by dsimp [B]; ring)
  have heig_abs : ∀ j : V, |hM.eigenvalues j| ≤ B := fun j ↦ by
    have hsq_le : (hM.eigenvalues j) ^ 2 ≤ B ^ 2 :=
      (single_le_sum (f := fun i : V ↦ (hM.eigenvalues i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ j)).trans hsum_sq
    rwa [sq_le_sq, abs_of_nonneg hB_nonneg] at hsq_le
  rw [trace_pow_eq_sum_eigenvalues_pow hM ℓ]
  calc ∑ j : V, (hM.eigenvalues j) ^ ℓ
      ≤ ∑ j : V, |(hM.eigenvalues j) ^ ℓ| := sum_le_sum fun j _ ↦ le_abs_self _
    _ = ∑ j : V, (hM.eigenvalues j) ^ 2 * |hM.eigenvalues j| ^ (ℓ - 2) :=
        sum_congr rfl fun j _ ↦ by rw [abs_pow, ← sq_abs, ← pow_add, Nat.add_sub_of_le hℓ]
    _ ≤ ∑ j : V, (hM.eigenvalues j) ^ 2 * B ^ (ℓ - 2) :=
        sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (heig_abs j) _) (sq_nonneg _)
    _ = (∑ j : V, (hM.eigenvalues j) ^ 2) * B ^ (ℓ - 2) := (sum_mul _ _ _).symm
    _ ≤ B ^ 2 * B ^ (ℓ - 2) := mul_le_mul_of_nonneg_right hsum_sq (pow_nonneg hB_nonneg _)
    _ = B ^ ℓ := by rw [← pow_add, Nat.add_sub_of_le hℓ]

end SplittingMatrix

/-! ### Bernoulli superset marginals and splitting probability bound -/

section BernoulliSuperset

open MeasureTheory

/-- Under `bernoulliProdMeasure p` on a finite vertex set `V`, the real probability that a fixed
subset `T : Finset V` is contained in `boolToFinset ω` equals `∏ v ∈ T, (p v : ℝ)`. -/
theorem bernoulliProdMeasure_real_subset_boolToFinset {V : Type*} [Fintype V]
    (p : V → unitInterval) (T : Finset V) :
    (bernoulliProdMeasure p).real {ω : V → Bool | T ⊆ boolToFinset ω} =
      ∏ v ∈ T, (p v : ℝ) := by
  have hset : {ω : V → Bool | T ⊆ boolToFinset ω} =
      ⋂ v ∈ T, {ω : V → Bool | ω v = true} := by ext ω; simp [Finset.subset_iff]
  have hmeas : ∀ v ∈ T,
      MeasurableSet[MeasurableSpace.comap (fun ω : V → Bool ↦ ω v) inferInstance]
        {ω : V → Bool | ω v = true} :=
    fun v _ ↦ ⟨{true}, measurableSet_singleton true, rfl⟩
  rw [hset, measureReal_def, (iIndepFun_eval_bernoulliProdMeasure p).meas_biInter hmeas,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← measureReal_def, bernoulliProdMeasure_real_eval_true]

end BernoulliSuperset

section SplittingBound

private def matWalkWeight {V : Type*} (A : Matrix V V ℝ) :
    ∀ (m : ℕ), V → V → (Fin m → V) → ℝ
  | 0, u, v, _ => A u v
  | m + 1, u, v, y => A u (y 0) * matWalkWeight A m (y 0) v (fun j ↦ y j.succ)

private lemma sum_matWalkWeight_eq_pow_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (m : ℕ) (u v : V) :
    (∑ y : Fin m → V, matWalkWeight A m u v y) = (A ^ (m + 1)) u v := by
  induction m generalizing u with
  | zero => simp [matWalkWeight]
  | succ m ih =>
    let splitEquiv : (Fin (m + 1) → V) ≃ V × (Fin m → V) :=
      { toFun := fun y ↦ (y 0, fun j ↦ y j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ Fin.cons_self_tail y
        right_inv := fun p ↦ by ext <;> simp }
    have hsum :
        (∑ y : Fin (m + 1) → V, matWalkWeight A (m + 1) u v y) =
          ∑ p : V × (Fin m → V), A u p.1 * matWalkWeight A m p.1 v p.2 :=
      Fintype.sum_equiv splitEquiv _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [← mul_sum, ih]
    rw [pow_succ' A (m + 1), Matrix.mul_apply]

private lemma matWalkWeight_eq_prod_nat {V : Type*} (A : Matrix V V ℝ) :
    ∀ (m : ℕ) (f : ℕ → V),
      matWalkWeight A m (f 0) (f (m + 1)) (fun j : Fin m ↦ f (j.val + 1)) =
        ∏ i : Fin (m + 1), A (f i.val) (f (i.val + 1))
  | 0, f => by simp [matWalkWeight]
  | m + 1, f => by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ, matWalkWeight]
    exact congrArg (A (f 0) (f 1) * ·) (matWalkWeight_eq_prod_nat A m (fun k ↦ f (k + 1)))

private lemma trace_pow_eq_sum_cyclic_prod {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (A ^ ℓ).trace =
      ∑ x : Fin ℓ → V, ∏ i : Fin ℓ, A (x i) (x (cycNext i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  let splitEquiv : (Fin (m + 1) → V) ≃ V × (Fin m → V) :=
    { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun x ↦ Fin.cons_self_tail x
      right_inv := fun p ↦ by ext <;> simp }
  have hprod_eq : ∀ x : Fin (m + 1) → V,
      (∏ i : Fin (m + 1), A (x i) (x (cycNext i))) =
        matWalkWeight A m (x 0) (x 0) (fun j ↦ x j.succ) := fun x ↦ by
    let f (k : ℕ) : V := x ⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩
    have hf0 : f 0 = x 0 := by simp [f]
    have hfm : f (m + 1) = x 0 := by simp [f]
    have hftail : (fun j : Fin m ↦ f (j.val + 1)) = fun j : Fin m ↦ x j.succ :=
      funext fun j ↦ congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega)))
    have hfrhs : (∏ i : Fin (m + 1), A (f i.val) (f (i.val + 1))) =
        ∏ i : Fin (m + 1), A (x i) (x (cycNext i)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hi : f i.val = x i := congrArg x (Fin.ext (Nat.mod_eq_of_lt i.isLt))
        rw [hi]; rfl
    rw [← hfrhs, ← matWalkWeight_eq_prod_nat A m f, hf0, hfm, hftail]
  simp_rw [hprod_eq]
  have hsum :
      (∑ x : Fin (m + 1) → V, matWalkWeight A m (x 0) (x 0) (fun j ↦ x j.succ)) =
        ∑ p : V × (Fin m → V), matWalkWeight A m p.1 p.1 p.2 :=
    Fintype.sum_equiv splitEquiv _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [sum_matWalkWeight_eq_pow_apply]; rfl

private lemma prod_sqrt_mul_cycNext {ℓ : ℕ} (a : Fin ℓ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∏ i : Fin ℓ, Real.sqrt (a i * a (cycNext i))) = ∏ i : Fin ℓ, a i := by
  have h_lhs_nonneg : 0 ≤ ∏ i : Fin ℓ, Real.sqrt (a i * a (cycNext i)) :=
    prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h_rhs_nonneg : 0 ≤ ∏ i : Fin ℓ, a i := prod_nonneg fun i _ ↦ ha i
  rw [← sq_eq_sq₀ h_lhs_nonneg h_rhs_nonneg, ← prod_pow]
  have hsq : (∏ i : Fin ℓ, (Real.sqrt (a i * a (cycNext i))) ^ 2) =
      ∏ i : Fin ℓ, (a i * a (cycNextEquiv ℓ i)) :=
    prod_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (ha i) (ha _))
  rw [hsq, prod_mul_distrib, Equiv.prod_comp (cycNextEquiv ℓ) a, ← sq]

/-- **Fixed-length cycle probability bound**: for `2 ≤ ℓ`, the real probability under
`bernoulliProdMeasure p` that `H.induce (boolToFinset ω)` contains a `3`-graph cycle of length `ℓ`
with `2 * ℓ` distinct vertices is at most `((splittingMatrix H p) ^ ℓ).trace`. -/
theorem bernoulliProdMeasure_real_exists_isDisjointThreeGraphCycle_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (p : V → unitInterval) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (bernoulliProdMeasure p).real
      {ω : V → Bool | ∃ x z : Fin ℓ → V,
        IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z} ≤
      ((splittingMatrix H p) ^ ℓ).trace := by
  classical
  let validCycles : Finset ((Fin ℓ → V) × (Fin ℓ → V)) :=
    Finset.univ.filter fun q ↦
      Function.Injective q.1 ∧ Function.Injective q.2 ∧ (∀ i j, q.1 i ≠ q.2 j) ∧
        ∀ i : Fin ℓ, {q.1 i, q.2 i, q.1 (cycNext i)} ∈ H.edges
  have hcov :
      {ω : V → Bool | ∃ x z : Fin ℓ → V,
        IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z} ⊆
        ⋃ q ∈ validCycles,
          {ω : V → Bool |
            Finset.univ.image q.1 ∪ Finset.univ.image q.2 ⊆
              boolToFinset ω} := by
    intro ω ⟨x, z, _, hx, hz, hxz, hedge⟩
    refine Set.mem_iUnion₂.mpr ⟨(x, z),
      mem_filter.mpr ⟨mem_univ _, hx, hz, hxz, fun i ↦ (mem_induce_edges_iff.mp (hedge i)).1⟩, ?_⟩
    intro v hv
    rcases mem_union.mp hv with hvx | hvz
    · rcases mem_image.mp hvx with ⟨i, _, rfl⟩
      exact (mem_induce_edges_iff.mp (hedge i)).2 (by simp)
    · rcases mem_image.mp hvz with ⟨i, _, rfl⟩
      exact (mem_induce_edges_iff.mp (hedge i)).2 (by simp)
  let term (x : Fin ℓ → V) (i : Fin ℓ) (w : V) : ℝ :=
    if x i ≠ x (cycNext i) ∧ {x i, x (cycNext i), w} ∈ H.edges then
      Real.sqrt ((p (x i) : ℝ) * (p (x (cycNext i)) : ℝ)) * (p w : ℝ)
    else 0
  let W (x z : Fin ℓ → V) : ℝ := ∏ i : Fin ℓ, term x i (z i)
  have hW_nonneg : ∀ q : (Fin ℓ → V) × (Fin ℓ → V), 0 ≤ W q.1 q.2 := fun q ↦
    prod_nonneg fun i _ ↦ by
      dsimp only [term]
      split_ifs
      · exact mul_nonneg (Real.sqrt_nonneg _) (unitInterval.nonneg _)
      · exact le_rfl
  have hvalid_eq : ∀ q ∈ validCycles,
      (∏ v ∈ Finset.univ.image q.1 ∪ Finset.univ.image q.2, (p v : ℝ)) = W q.1 q.2 := by
    intro ⟨x, z⟩ hq
    rcases (mem_filter.mp hq).2 with ⟨hx_inj, hz_inj, hxz, hedge⟩
    have hdisj : Disjoint (Finset.univ.image x) (Finset.univ.image z) := by
      rw [disjoint_left]
      intro v hvx hvz
      rcases mem_image.mp hvx with ⟨i, _, rfl⟩
      rcases mem_image.mp hvz with ⟨j, _, hzx⟩
      exact hxz i j hzx.symm
    rw [prod_union hdisj, prod_image fun _ _ _ _ h ↦ hx_inj h,
      prod_image fun _ _ _ _ h ↦ hz_inj h,
      ← prod_sqrt_mul_cycNext (fun i ↦ (p (x i) : ℝ)) (fun i ↦ unitInterval.nonneg _),
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hne : x i ≠ x (cycNext i) := fun hEq ↦ cycNext_ne_self hℓ i (hx_inj hEq)
    have he' : {x i, x (cycNext i), z i} ∈ H.edges := by
      rw [Finset.pair_comm (x (cycNext i)) (z i)]; exact hedge i
    dsimp only [term]
    simp only [ne_eq, hne, not_false_eq_true, he', and_self, ↓reduceIte]
  have hsum_W : (∑ q : (Fin ℓ → V) × (Fin ℓ → V), W q.1 q.2) =
      ((splittingMatrix H p) ^ ℓ).trace := by
    rw [Fintype.sum_prod_type, trace_pow_eq_sum_cyclic_prod (splittingMatrix H p) (by omega)]
    refine sum_congr rfl fun x _ ↦ ?_
    dsimp only [W]
    rw [← Fintype.prod_sum (f := term x)]
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases hne : x i = x (cycNext i)
    · simp [term, hne]
    · rw [splittingMatrix_of_ne H p hne, mul_sum, sum_filter]
      exact sum_congr rfl fun w _ ↦ by simp [term, hne]
  calc (bernoulliProdMeasure p).real
          {ω : V → Bool | ∃ x z : Fin ℓ → V,
            IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z}
      ≤ (bernoulliProdMeasure p).real
          (⋃ q ∈ validCycles,
            {ω : V → Bool |
              Finset.univ.image q.1 ∪ Finset.univ.image q.2 ⊆
                boolToFinset ω}) :=
        MeasureTheory.measureReal_mono hcov (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ q ∈ validCycles,
          (bernoulliProdMeasure p).real
            {ω : V → Bool |
              Finset.univ.image q.1 ∪ Finset.univ.image q.2 ⊆
                boolToFinset ω} :=
        MeasureTheory.measureReal_biUnion_finset_le validCycles _
    _ = ∑ q ∈ validCycles, W q.1 q.2 :=
        sum_congr rfl fun q hq ↦ by
          rw [bernoulliProdMeasure_real_subset_boolToFinset, hvalid_eq q hq]
    _ ≤ ∑ q : (Fin ℓ → V) × (Fin ℓ → V), W q.1 q.2 := sum_le_univ_sum_of_nonneg hW_nonneg
    _ = ((splittingMatrix H p) ^ ℓ).trace := hsum_W

private lemma sum_Icc_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ ℓ ∈ Finset.Icc 2 N, r ^ ℓ) ≤ r ^ 2 / (1 - r) := by
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hrange : ∀ m : ℕ, ∑ k ∈ Finset.range m, r ^ (k + 2) = (r ^ 2 - r ^ (m + 2)) / (1 - r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp [h1mr_pos.ne']; ring
  by_cases hN : N < 2
  · rw [Finset.Icc_eq_empty (by omega), sum_empty]
    exact div_nonneg (sq_nonneg r) h1mr_pos.le
  · have hbij : (∑ ℓ ∈ Finset.Icc 2 N, r ^ ℓ) = ∑ k ∈ Finset.range (N - 1), r ^ (k + 2) :=
      sum_bij (fun ℓ _ ↦ ℓ - 2)
        (fun ℓ hℓ ↦ mem_range.mpr (by have := mem_Icc.mp hℓ; omega))
        (fun _ hℓ₁ _ hℓ₂ _ ↦ by have := mem_Icc.mp hℓ₁; have := mem_Icc.mp hℓ₂; omega)
        (fun k hk ↦ ⟨k + 2, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩, by omega⟩)
        (fun ℓ hℓ ↦ by rw [Nat.sub_add_cancel (mem_Icc.mp hℓ).1])
    rw [hbij, hrange (N - 1)]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (N - 1 + 2)]) h1mr_pos.le

/-- **Bernoulli sumset splitting probability bound**: for a finite `3`-uniform hypergraph `H` with
`H.maxCodegree 2 ≤ Δ` and independent vertex retention probabilities `p : V → unitInterval`
satisfying `Δ * ∑ v : V, (p v : ℝ) ^ 2 < 1`, the probability that the retained indicator vector
`boolToZModTwo ω` falls outside `indepVecFinset H + indepVecFinset H` is at most
`(Δ * K) ^ 2 / (1 - Δ * K)` where `K = ∑ v : V, (p v : ℝ) ^ 2`. -/
theorem splitting_prob_notMem_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    (p : V → unitInterval) (hK : (Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2) < 1) :
    (bernoulliProdMeasure p).real
      {ω : V → Bool | boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H} ≤
      ((Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2)) ^ 2 /
        (1 - (Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2)) := by
  let r : ℝ := (Δ : ℝ) * ∑ v : V, (p v : ℝ) ^ 2
  have hr0 : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcov :
      {ω : V → Bool | boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H} ⊆
        ⋃ ℓ ∈ Finset.Icc 2 (Fintype.card V),
          {ω : V → Bool | ∃ x z : Fin ℓ → V,
            IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z} := by
    intro ω hω
    rcases exists_isDisjointThreeGraphCycle_of_boolToZModTwo_notMem hω with ⟨ℓ, x, z, hc⟩
    have hℓ_le : ℓ ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective x hc.2.1
    exact Set.mem_iUnion₂.mpr ⟨ℓ, mem_Icc.mpr ⟨hc.1, hℓ_le⟩, x, z, hc⟩
  calc (bernoulliProdMeasure p).real
          {ω : V → Bool |
            boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H}
      ≤ (bernoulliProdMeasure p).real
          (⋃ ℓ ∈ Finset.Icc 2 (Fintype.card V),
            {ω : V → Bool | ∃ x z : Fin ℓ → V,
              IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z}) :=
        MeasureTheory.measureReal_mono hcov (MeasureTheory.measure_ne_top _ _)
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 (Fintype.card V),
          (bernoulliProdMeasure p).real
            {ω : V → Bool | ∃ x z : Fin ℓ → V,
              IsDisjointThreeGraphCycle H (boolToFinset ω) ℓ x z} :=
        MeasureTheory.measureReal_biUnion_finset_le _ _
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 (Fintype.card V), ((splittingMatrix H p) ^ ℓ).trace :=
        sum_le_sum fun ℓ hℓ ↦
          bernoulliProdMeasure_real_exists_isDisjointThreeGraphCycle_le H p (mem_Icc.mp hℓ).1
    _ ≤ ∑ ℓ ∈ Finset.Icc 2 (Fintype.card V), r ^ ℓ :=
        sum_le_sum fun ℓ hℓ ↦ trace_splittingMatrix_pow_le H hΔ p (mem_Icc.mp hℓ).1
    _ ≤ r ^ 2 / (1 - r) := sum_Icc_two_pow_le hr0 hK (Fintype.card V)

/-- Symmetric-difference subset formulation of `splitting_prob_notMem_le` for `boolToFinset ω`. -/
theorem splitting_prob_boolToFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {Δ : ℕ} (hΔ : H.maxCodegree 2 ≤ Δ)
    (p : V → unitInterval) (hK : (Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2) < 1) :
    (bernoulliProdMeasure p).real
      {ω : V → Bool | ¬ ∃ I₁ ∈ indepFinset H, ∃ I₂ ∈ indepFinset H,
        boolToFinset ω = I₁ ∆ I₂} ≤
      ((Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2)) ^ 2 /
        (1 - (Δ : ℝ) * (∑ v : V, (p v : ℝ) ^ 2)) := by
  have hev :
      {ω : V → Bool | ¬ ∃ I₁ ∈ indepFinset H, ∃ I₂ ∈ indepFinset H,
        boolToFinset ω = I₁ ∆ I₂} =
        {ω : V → Bool |
          boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H} := by
    ext ω; simp [boolToZModTwo_mem_indepVecFinset_add_self_iff]
  rw [hev]; exact splitting_prob_notMem_le H hΔ p hK

/-- Non-vacuity benchmark for `splitting_prob_notMem_le` on `complete 3 (Fin 5)`: with `Δ = 3` and
uniform retention probability `p = 1 / 4`, all hypotheses of `splitting_prob_notMem_le` hold
(`Δ * K = 15 / 16 < 1`) while the bad event
`{ω | boolToZModTwo ω ∉ indepVecFinset H + indepVecFinset H}` has strictly positive probability
`≥ (1 / 4) ^ 5` (attained at the all-`true` configuration) and is bounded above by `225 / 16`. -/
theorem exists_nontrivial_splitting_prob_witness :
    ∃ (p : Fin 5 → unitInterval),
      (complete 3 (Fin 5)).maxCodegree 2 ≤ 3 ∧
      (3 : ℝ) * (∑ v : Fin 5, (p v : ℝ) ^ 2) = 15 / 16 ∧
      (1 / 4 : ℝ) ^ 5 ≤
        (bernoulliProdMeasure p).real
          {ω : Fin 5 → Bool |
            boolToZModTwo ω ∉
              indepVecFinset (complete 3 (Fin 5)) + indepVecFinset (complete 3 (Fin 5))} ∧
      (bernoulliProdMeasure p).real
          {ω : Fin 5 → Bool |
            boolToZModTwo ω ∉
              indepVecFinset (complete 3 (Fin 5)) + indepVecFinset (complete 3 (Fin 5))} ≤
        225 / 16 := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p : Fin 5 → unitInterval := fun _ ↦ q
  have hΔ : (complete 3 (Fin 5)).maxCodegree 2 ≤ 3 := by
    rw [maxCodegree_two_le_iff]
    intro x y hxy
    rw [codegree_complete (by omega) (card_pair hxy), Fintype.card_fin]
    decide
  have hK_eq : (3 : ℝ) * (∑ v : Fin 5, (p v : ℝ) ^ 2) = 15 / 16 := by
    simp [p, q]; norm_num
  have hall_notMem :
      boolToZModTwo (fun _ : Fin 5 ↦ true) ∉
        indepVecFinset (complete 3 (Fin 5)) + indepVecFinset (complete 3 (Fin 5)) := by
    rw [boolToZModTwo_mem_indepVecFinset_add_self_iff]
    rintro ⟨I₁, hI₁, I₂, hI₂, hEq⟩
    have hcard_indep : ∀ {I : Finset (Fin 5)},
        I ∈ indepFinset (complete 3 (Fin 5)) → #I ≤ 2 := fun {I} hI ↦ by
      by_contra! hge3
      rcases exists_subset_card_eq hge3 with ⟨e, heI, he3⟩
      exact (isStrongIndep_iff.mp (mem_indepFinset_iff.mp hI)) e (mem_edges_complete.mpr he3) heI
    have huniv : boolToFinset (fun _ : Fin 5 ↦ true) = Finset.univ := by
      ext v; simp
    have h5 : 5 ≤ #(I₁ ∆ I₂) := by rw [← hEq, huniv, card_univ, Fintype.card_fin]
    have hle4 : #(I₁ ∆ I₂) ≤ 4 := by
      have hc1 := hcard_indep hI₁
      have hc2 := hcard_indep hI₂
      have hcu : #(I₁ ∪ I₂) ≤ #I₁ + #I₂ := card_union_le I₁ I₂
      have hcs : #(I₁ ∆ I₂) ≤ #(I₁ ∪ I₂) := card_le_card symmDiff_subset_union
      omega
    omega
  have hlow :
      (1 / 4 : ℝ) ^ 5 ≤
        (bernoulliProdMeasure p).real
          {ω : Fin 5 → Bool |
            boolToZModTwo ω ∉
              indepVecFinset (complete 3 (Fin 5)) + indepVecFinset (complete 3 (Fin 5))} := by
    have hsub : ({fun _ : Fin 5 ↦ true} : Set (Fin 5 → Bool)) ⊆
        {ω : Fin 5 → Bool |
          boolToZModTwo ω ∉
            indepVecFinset (complete 3 (Fin 5)) + indepVecFinset (complete 3 (Fin 5))} :=
      Set.singleton_subset_iff.mpr hall_notMem
    have hsing :
        (bernoulliProdMeasure p).real ({fun _ : Fin 5 ↦ true} : Set _) =
          (1 / 4 : ℝ) ^ 5 := by
      rw [bernoulliProdMeasure_real_singleton]; simp [p, q]
    rw [← hsing]
    exact MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
  have hup := splitting_prob_notMem_le (complete 3 (Fin 5)) hΔ p
    (by push_cast; rw [hK_eq]; norm_num)
  refine ⟨p, hΔ, hK_eq, hlow, hup.trans_eq ?_⟩
  push_cast; rw [hK_eq]; norm_num

end SplittingBound

end Papers.arxiv_2609_18870
