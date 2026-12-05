module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks", arXiv:2609.06897,
https://arxiv.org/abs/2609.06897. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2609_06897.Gramians

/-!
# Discrete-Time Directed Line Networks: Powers, Controllability Gramians, and Impulse Benchmark

This module formalizes the discrete-time directed line network analysis (powers, Schur stability,
finite- and infinite-horizon controllability Gramians, Lyapunov equation, impulse flow
propagation, and the 7-node discrete impulse benchmark) from Sections IV-A and V-A of Prasad Vilas
Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, "Gramian-Informed Framework for Edge Flow
Network Analysis Against Nodal Attacks" (`arXiv:2609.06897`), reusing the canonical carriers
`discreteLineMatrix`, `linePathProd`, `discImpulseState`, `discImpulseFlow`, `discGramian`, and
`discInfGramian` from `Defs` and `Gramians`.

## Main declarations

- Matrix powers, nilpotency, Schur stability, and canonical basis action:
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_apply`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_eq_zero_of_ge`,
  `Papers.arxiv_2609_06897.isNilpotent_discreteLineMatrix`,
  `Papers.arxiv_2609_06897.isSchurStable_discreteLineMatrix`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_mulVec_single_apply`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_mulVec_single_eq_single`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_mulVec_single_eq_zero`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_transpose_mulVec_single_apply`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_transpose_mulVec_single_eq_single`,
  `Papers.arxiv_2609_06897.discreteLineMatrix_pow_transpose_mulVec_single_eq_zero`.
- Closed-form discrete-time impulse evolution and controllability Gramians:
  `Papers.arxiv_2609_06897.discImpulseState_discreteLine_succ_eq_single`,
  `Papers.arxiv_2609_06897.discImpulseState_discreteLine_succ_eq_zero`,
  `Papers.arxiv_2609_06897.discImpulseFlow_discreteLine_apply`,
  `Papers.arxiv_2609_06897.discGramian_discreteLine_apply`,
  `Papers.arxiv_2609_06897.discGramian_discreteLine_eq_diagonal`,
  `Papers.arxiv_2609_06897.discGramian_discreteLine_eq_inf`,
  `Papers.arxiv_2609_06897.discInfGramian_discreteLine_apply`,
  `Papers.arxiv_2609_06897.discInfGramian_discreteLine_eq_diagonal`,
  `Papers.arxiv_2609_06897.lyapunov_discInfGramian_discreteLine`,
  `Papers.arxiv_2609_06897.discInfGramian_discreteLine_posDef_zero`,
  `Papers.arxiv_2609_06897.discInfGramian_discreteLine_edge_quad`.
- Section V-A 7-node discrete-time impulse benchmark:
  `Papers.arxiv_2609_06897.sevenNodeLineWeights`,
  `Papers.arxiv_2609_06897.sevenNodeLineWeights_pos`,
  `Papers.arxiv_2609_06897.sevenNodeLine_isSchurStable`,
  `Papers.arxiv_2609_06897.sevenNodeLine_infGramian_0_2`,
  `Papers.arxiv_2609_06897.sevenNodeLine_gramian_stabilizes`,
  `Papers.arxiv_2609_06897.sevenNodeLine_impulse_vm_0_edge01`,
  `Papers.arxiv_2609_06897.sevenNodeLine_impulse_vm_0_edge12`,
  `Papers.arxiv_2609_06897.sevenNodeLine_impulse_vm_1_edge01`,
  `Papers.arxiv_2609_06897.sevenNodeLine_impulse_vm_2_edge01`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2609.06897`):
- Section IV-A unit-vector power identities: `discreteLineMatrix_pow_apply`,
  `discreteLineMatrix_pow_mulVec_single_apply`, `discreteLineMatrix_pow_mulVec_single_eq_single`,
  `discreteLineMatrix_pow_mulVec_single_eq_zero`,
  `discreteLineMatrix_pow_transpose_mulVec_single_apply`,
  `discreteLineMatrix_pow_transpose_mulVec_single_eq_single`,
  `discreteLineMatrix_pow_transpose_mulVec_single_eq_zero`.
- `\label{IFT-gramian-discrete-line}`: `discInfGramian_discreteLine_apply`,
  `discInfGramian_discreteLine_eq_diagonal`, `discGramian_discreteLine_eq_inf`.
- `\label{FT-gramian-discrete-line}`: `discGramian_discreteLine_apply`,
  `discGramian_discreteLine_eq_diagonal`.
- `\label{eq-Lyapunov-discrete}`: `lyapunov_discInfGramian_discreteLine`.
- `\label{example-7-node}`, `\label{table:VM-discrete-impulse}`: `sevenNodeLineWeights`,
  `sevenNodeLine_isSchurStable`, `sevenNodeLine_infGramian_0_2`,
  `sevenNodeLine_gramian_stabilizes`, `sevenNodeLine_impulse_vm_0_edge01`,
  `sevenNodeLine_impulse_vm_0_edge12`, `sevenNodeLine_impulse_vm_1_edge01`,
  `sevenNodeLine_impulse_vm_2_edge01`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06897

open scoped Matrix

/-! ### Matrix powers, nilpotency, Schur stability, and canonical basis action -/

section DiscreteLinePowers

/-- Exact entry formula for powers of the discrete-time directed line adjacency matrix:
$(A^p)_{i, j} = \rho_{j, i}$ if $i = j + p$ and $0$ otherwise. -/
theorem discreteLineMatrix_pow_apply (n : ℕ) (w : ℕ → ℝ) (p : ℕ) (i j : Fin n) :
    (discreteLineMatrix n w ^ p) i j =
      if i.val = j.val + p then linePathProd w j.val i.val else 0 := by
  induction p generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
      simp [h, hv]
  | succ p ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.val = j.val + (p + 1)
    · have hm_lt : j.val + 1 < n := by omega
      let m₀ : Fin n := ⟨j.val + 1, hm_lt⟩
      have heq : (if i.val = j.val + (p + 1) then linePathProd w j.val i.val else 0) =
          linePathProd w j.val i.val := by simp [h]
      rw [heq, Finset.sum_eq_single m₀]
      · rw [ih i m₀, discreteLineMatrix_apply]
        have hi : i.val = m₀.val + p := by simp [m₀]; omega
        have hm : m₀.val = j.val + 1 := rfl
        simp only [hi, hm, ↓reduceIte]
        rw [mul_comm, ← linePathProd_succ_left w (by omega)]
      · intro m _ hne
        rw [discreteLineMatrix_apply]
        have hmv : m.val ≠ j.val + 1 := fun hv ↦ hne (Fin.ext hv)
        simp [hmv]
      · intro hm; exact (hm (Finset.mem_univ m₀)).elim
    · have hzero : ∑ m : Fin n,
          (discreteLineMatrix n w ^ p) i m * discreteLineMatrix n w m j = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [ih i m, discreteLineMatrix_apply]
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · simp
      rw [hzero]
      simp [h]

/-- Every power $A^p$ of the $n$-node discrete-time directed line matrix vanishes for
$p \ge n$. -/
theorem discreteLineMatrix_pow_eq_zero_of_ge (n : ℕ) (w : ℕ → ℝ) {p : ℕ} (hp : n ≤ p) :
    discreteLineMatrix n w ^ p = 0 := by
  ext i j
  have hne : i.val ≠ j.val + p := by omega
  simp [discreteLineMatrix_pow_apply, hne]

/-- The discrete-time directed line adjacency matrix is nilpotent (of index at most $n$). -/
theorem isNilpotent_discreteLineMatrix (n : ℕ) (w : ℕ → ℝ) :
    IsNilpotent (discreteLineMatrix n w) :=
  ⟨n, discreteLineMatrix_pow_eq_zero_of_ge n w le_rfl⟩

/-- The discrete-time directed line adjacency matrix is Schur stable (`A ^ p → 0`). -/
theorem isSchurStable_discreteLineMatrix (n : ℕ) (w : ℕ → ℝ) :
    (discreteLineMatrix n w).IsSchurStable :=
  (isNilpotent_discreteLineMatrix n w).isSchurStable

/-- Entrywise evaluation of $A^p e_s$ for a canonical unit vector `Pi.single s 1`. -/
theorem discreteLineMatrix_pow_mulVec_single_apply (n : ℕ) (w : ℕ → ℝ) (p : ℕ)
    (s i : Fin n) :
    ((discreteLineMatrix n w ^ p) *ᵥ Pi.single s (1 : ℝ)) i =
      if i.val = s.val + p then linePathProd w s.val i.val else 0 := by
  simp [discreteLineMatrix_pow_apply]

/-- For $s + p < n$, $A^p e_s$ is supported at the single coordinate $s + p$ with value
$\rho_{s, s + p}$. -/
theorem discreteLineMatrix_pow_mulVec_single_eq_single (n : ℕ) (w : ℕ → ℝ) (p : ℕ) (s : Fin n)
    (h : s.val + p < n) :
    (discreteLineMatrix n w ^ p) *ᵥ Pi.single s (1 : ℝ) =
      Pi.single ⟨s.val + p, h⟩ (linePathProd w s.val (s.val + p)) := by
  ext i
  rw [discreteLineMatrix_pow_mulVec_single_apply, Pi.single_apply]
  by_cases hi : i = ⟨s.val + p, h⟩
  · subst hi; simp
  · have hiv : i.val ≠ s.val + p := fun hv ↦ hi (Fin.ext hv)
    simp [hi, hiv]

/-- For $p \ge n - s$, $A^p e_s = 0$. -/
theorem discreteLineMatrix_pow_mulVec_single_eq_zero (n : ℕ) (w : ℕ → ℝ) {p : ℕ} {s : Fin n}
    (h : n - s.val ≤ p) :
    (discreteLineMatrix n w ^ p) *ᵥ Pi.single s (1 : ℝ) = 0 := by
  ext i
  have hne : i.val ≠ s.val + p := by omega
  simp [discreteLineMatrix_pow_mulVec_single_apply, hne]

/-- Entrywise evaluation of $(A^p)^\top e_s$ for a canonical unit vector `Pi.single s 1`. -/
theorem discreteLineMatrix_pow_transpose_mulVec_single_apply (n : ℕ) (w : ℕ → ℝ) (p : ℕ)
    (s i : Fin n) :
    ((discreteLineMatrix n w ^ p)ᵀ *ᵥ Pi.single s (1 : ℝ)) i =
      if s.val = i.val + p then linePathProd w i.val s.val else 0 := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
    discreteLineMatrix_pow_apply]

/-- For $p \le s$, $(A^p)^\top e_s$ is supported at the single coordinate $s - p$ with value
$\rho_{s - p, s}$. -/
theorem discreteLineMatrix_pow_transpose_mulVec_single_eq_single (n : ℕ) (w : ℕ → ℝ) (p : ℕ)
    (s : Fin n) (h : p ≤ s.val) :
    (discreteLineMatrix n w ^ p)ᵀ *ᵥ Pi.single s (1 : ℝ) =
      Pi.single ⟨s.val - p, by omega⟩ (linePathProd w (s.val - p) s.val) := by
  ext i
  rw [discreteLineMatrix_pow_transpose_mulVec_single_apply, Pi.single_apply]
  let i₀ : Fin n := ⟨s.val - p, by omega⟩
  change (if s.val = i.val + p then linePathProd w i.val s.val else 0) =
    if i = i₀ then linePathProd w (s.val - p) s.val else 0
  by_cases hi : i = i₀
  · subst hi
    have hs : s.val = i₀.val + p := by simp [i₀]; omega
    simp [hs]
  · have hiv : s.val ≠ i.val + p := fun hv ↦ hi (Fin.ext (by simp [i₀]; omega))
    simp [hi, hiv]

/-- For $p > s$, $(A^p)^\top e_s = 0$. -/
theorem discreteLineMatrix_pow_transpose_mulVec_single_eq_zero (n : ℕ) (w : ℕ → ℝ) {p : ℕ}
    {s : Fin n} (h : s.val < p) :
    (discreteLineMatrix n w ^ p)ᵀ *ᵥ Pi.single s (1 : ℝ) = 0 := by
  ext i
  have hne : s.val ≠ i.val + p := by omega
  rw [discreteLineMatrix_pow_transpose_mulVec_single_apply]
  simp [hne]

/-- For zero initial state, the discrete-time impulse trajectory at step $t + 1$ with $k + t < n$
is supported at node $k + t$ with value $u\,\rho_{k, k + t}$. -/
theorem discImpulseState_discreteLine_succ_eq_single (n : ℕ) (w : ℕ → ℝ) (k : Fin n)
    (u : ℝ) {t : ℕ} (ht : k.val + t < n) :
    discImpulseState (discreteLineMatrix n w) k 0 u (t + 1) =
      Pi.single ⟨k.val + t, ht⟩ (u * linePathProd w k.val (k.val + t)) := by
  rw [discImpulseState_succ, Matrix.mulVec_zero, zero_add, Matrix.mulVec_smul,
    discreteLineMatrix_pow_mulVec_single_eq_single n w t k ht]
  ext i
  simp [Pi.single_apply]

/-- For zero initial state, the discrete-time impulse trajectory vanishes once $t \ge n - k$. -/
theorem discImpulseState_discreteLine_succ_eq_zero (n : ℕ) (w : ℕ → ℝ) (k : Fin n)
    (u : ℝ) {t : ℕ} (ht : n - k.val ≤ t) :
    discImpulseState (discreteLineMatrix n w) k 0 u (t + 1) = 0 := by
  rw [discImpulseState_succ, Matrix.mulVec_zero, zero_add, Matrix.mulVec_smul,
    discreteLineMatrix_pow_mulVec_single_eq_zero n w ht, smul_zero]

/-- Closed-form discrete-time impulse edge flow along $i \to j$ at time $t + 1$ starting from zero
initial state: $F_{ij}(t + 1)\vert^k = \alpha u (\mathbf{1}_{i = k + t}\rho_{k i} -
\mathbf{1}_{j = k + t}\rho_{k j})$. -/
theorem discImpulseFlow_discreteLine_apply (n : ℕ) (w : ℕ → ℝ) (α : ℝ) (i j k : Fin n)
    (u : ℝ) (t : ℕ) :
    discImpulseFlow (discreteLineMatrix n w) α i j k 0 u (t + 1) =
      α * u * ((if i.val = k.val + t then linePathProd w k.val i.val else 0) -
        (if j.val = k.val + t then linePathProd w k.val j.val else 0)) := by
  rw [discImpulseFlow_def, edgeFlow_def, discImpulseState_succ, Matrix.mulVec_zero, zero_add,
    Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    discreteLineMatrix_pow_mulVec_single_apply, discreteLineMatrix_pow_mulVec_single_apply]
  ring

end DiscreteLinePowers

/-! ### Finite-time and infinite-time discrete controllability Gramians -/

section DiscreteLineGramians

/-- Closed-form entry formula for the finite-time discrete controllability Gramian $P^k_t$:
it is diagonal with $[P^k_t]_{ii} = \rho_{ki}^2$ for $k \le i < k + t$ and $0$ otherwise. -/
theorem discGramian_discreteLine_apply (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (t : ℕ)
    (i j : Fin n) :
    discGramian (discreteLineMatrix n w) k t i j =
      if i = j ∧ k.val ≤ i.val ∧ i.val < k.val + t then
        (linePathProd w k.val i.val) ^ 2
      else 0 := by
  rw [discGramian_apply]
  simp_rw [discreteLineMatrix_pow_apply]
  by_cases h : i = j ∧ k.val ≤ i.val ∧ i.val < k.val + t
  · rcases h with ⟨rfl, hki, hit⟩
    rw [Finset.sum_eq_single (i.val - k.val)]
    · have hi : k.val + (i.val - k.val) = i.val := by omega
      simp [hki, hit, hi, sq]
    · intro p _ hp
      have hne : i.val ≠ k.val + p := by omega
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by omega))).elim
  · have hzero : ∑ p ∈ Finset.range t,
        (if i.val = k.val + p then linePathProd w k.val i.val else 0) *
          (if j.val = k.val + p then linePathProd w k.val j.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      split_ifs with h1 h2
      · exfalso; exact h ⟨Fin.ext (h1.trans h2.symm), by omega, by omega⟩
      · simp
      · simp
      · simp
    rw [hzero]
    simp only [h, ↓reduceIte]

/-- The finite-time discrete controllability Gramian $P^k_t$ of a directed line network is
diagonal. -/
theorem discGramian_discreteLine_eq_diagonal (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (t : ℕ) :
    discGramian (discreteLineMatrix n w) k t =
      Matrix.diagonal fun r ↦
        if k.val ≤ r.val ∧ r.val < k.val + t then (linePathProd w k.val r.val) ^ 2 else 0 := by
  ext i j
  rw [discGramian_discreteLine_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Finite-horizon stabilization of the discrete controllability Gramian: $P^k_t = W^k_c$ for
every $t \ge n - k$. -/
theorem discGramian_discreteLine_eq_inf (n : ℕ) (w : ℕ → ℝ) (k : Fin n) {t : ℕ}
    (ht : n - k.val ≤ t) :
    discGramian (discreteLineMatrix n w) k t = discInfGramian (discreteLineMatrix n w) k := by
  ext i j
  rw [discGramian_apply, discInfGramian_apply (isSchurStable_discreteLineMatrix n w) k i j]
  symm
  refine tsum_eq_sum (s := Finset.range t) fun p hp ↦ ?_
  rw [Finset.mem_range, not_lt] at hp
  have hne : i.val ≠ k.val + p := by omega
  simp [discreteLineMatrix_pow_apply, hne]

/-- Closed-form entry formula for the infinite-time discrete controllability Gramian $W^k_c$:
it is diagonal with $[W^k_c]_{ii} = \rho_{ki}^2$ for $k \le i$ and $0$ otherwise. -/
theorem discInfGramian_discreteLine_apply (n : ℕ) (w : ℕ → ℝ) (k i j : Fin n) :
    discInfGramian (discreteLineMatrix n w) k i j =
      if i = j ∧ k.val ≤ i.val then (linePathProd w k.val i.val) ^ 2 else 0 := by
  rw [← discGramian_discreteLine_eq_inf n w k (t := n - k.val) le_rfl,
    discGramian_discreteLine_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hki : k.val ≤ i.val <;> simp [hki]
  · simp [hij]

/-- The infinite-time discrete controllability Gramian $W^k_c$ of a directed line network is
diagonal. -/
theorem discInfGramian_discreteLine_eq_diagonal (n : ℕ) (w : ℕ → ℝ) (k : Fin n) :
    discInfGramian (discreteLineMatrix n w) k =
      Matrix.diagonal fun r ↦
        if k.val ≤ r.val then (linePathProd w k.val r.val) ^ 2 else 0 := by
  ext i j
  rw [discInfGramian_discreteLine_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The infinite-time discrete controllability Gramian $W^k_c$ satisfies the discrete-time
Lyapunov equation $A W^k_c A^\top - W^k_c = -e_k e_k^\top$. -/
theorem lyapunov_discInfGramian_discreteLine (n : ℕ) (w : ℕ → ℝ) (k : Fin n) :
    discreteLineMatrix n w * discInfGramian (discreteLineMatrix n w) k *
        (discreteLineMatrix n w)ᵀ -
      discInfGramian (discreteLineMatrix n w) k =
      -Matrix.vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1) :=
  lyapunov_discInfGramian (isSchurStable_discreteLineMatrix n w) k

/-- Action of the finite-time discrete Gramian $P^k_t$ on a canonical basis vector
`Pi.single s 1`. -/
theorem discGramian_discreteLine_mulVec_single (n : ℕ) (w : ℕ → ℝ) (k : Fin n) (t : ℕ)
    (s : Fin n) :
    discGramian (discreteLineMatrix n w) k t *ᵥ Pi.single s (1 : ℝ) =
      Pi.single s (if k.val ≤ s.val ∧ s.val < k.val + t then
        (linePathProd w k.val s.val) ^ 2 else 0) := by
  rw [discGramian_discreteLine_eq_diagonal, Matrix.diagonal_mulVec_single, mul_one]

/-- Action of the infinite-time discrete Gramian $W^k_c$ on a canonical basis vector
`Pi.single s 1`. -/
theorem discInfGramian_discreteLine_mulVec_single (n : ℕ) (w : ℕ → ℝ) (k s : Fin n) :
    discInfGramian (discreteLineMatrix n w) k *ᵥ Pi.single s (1 : ℝ) =
      Pi.single s (if k.val ≤ s.val then (linePathProd w k.val s.val) ^ 2 else 0) := by
  rw [discInfGramian_discreteLine_eq_diagonal, Matrix.diagonal_mulVec_single, mul_one]

/-- When every directed edge weight is nonzero, injecting the input at node $0$ makes the
infinite-time discrete controllability Gramian $W^0_c$ positive definite. -/
theorem discInfGramian_discreteLine_posDef_zero {n : ℕ} (hn : 0 < n) (w : ℕ → ℝ)
    (hw : ∀ r : ℕ, r + 1 < n → w r ≠ 0) :
    (discInfGramian (discreteLineMatrix n w) ⟨0, hn⟩).PosDef := by
  rw [discInfGramian_discreteLine_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro i
  simp only [Nat.zero_le, ↓reduceIte]
  refine sq_pos_of_ne_zero (linePathProd_ne_zero w fun r hr ↦ ?_)
  rw [Finset.mem_Ico] at hr
  exact hw r (by omega)

/-- If the input is injected at an interior node $k > 0$, then $W^k_c$ fails to be positive
definite because upstream nodes $i < k$ are unreachable. -/
theorem discInfGramian_discreteLine_not_posDef_of_pos {n : ℕ} (w : ℕ → ℝ) {k : Fin n}
    (hk : 0 < k.val) :
    ¬ (discInfGramian (discreteLineMatrix n w) k).PosDef := by
  rw [discInfGramian_discreteLine_eq_diagonal, Matrix.posDef_diagonal_iff]
  intro hpos
  have h0 := hpos ⟨0, by omega⟩
  have hnot : ¬ k.val ≤ (⟨0, by omega⟩ : Fin n).val := by simp; omega
  simp [hnot] at h0

/-- Closed-form Gramian quadratic form governing the discrete-time impulse vulnerability entry on
a directed edge $i \to j$ ($j = i + 1$) with input at node $k$. -/
theorem discInfGramian_discreteLine_edge_quad (n : ℕ) (w : ℕ → ℝ) (k : Fin n) {i j : Fin n}
    (hj : j.val = i.val + 1) :
    (w i.val) ^ 2 *
      (discInfGramian (discreteLineMatrix n w) k i i +
        discInfGramian (discreteLineMatrix n w) k j j -
        2 * discInfGramian (discreteLineMatrix n w) k i j) =
      if i.val + 1 < k.val then 0
      else if i.val + 1 = k.val then (w i.val) ^ 2
      else (w i.val) ^ 2 * (linePathProd w k.val i.val) ^ 2 * (1 + (w i.val) ^ 2) := by
  have hij : i ≠ j := fun h ↦ by subst h; omega
  rw [discInfGramian_discreteLine_apply, discInfGramian_discreteLine_apply,
    discInfGramian_discreteLine_apply]
  simp only [hij, false_and, ↓reduceIte, mul_zero, sub_zero, true_and]
  by_cases h1 : i.val + 1 < k.val
  · have hki : ¬ k.val ≤ i.val := by omega
    have hkj : ¬ k.val ≤ j.val := by omega
    simp only [h1, hki, hkj, ↓reduceIte, add_zero, mul_zero]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.val + 1 = k.val
    · have hki : ¬ k.val ≤ i.val := by omega
      have hjk : j.val = k.val := by omega
      simp only [h2, hki, hjk, le_rfl, ↓reduceIte, linePathProd_self, one_pow, zero_add, mul_one]
    · have hki : k.val ≤ i.val := by omega
      have hkj : k.val ≤ j.val := by omega
      simp only [h2, hki, hkj, ↓reduceIte]
      rw [hj, linePathProd_succ w hki]
      ring

/-- Finite-horizon counterpart of `discInfGramian_discreteLine_edge_quad` once $t \ge n - k$. -/
theorem discGramian_discreteLine_edge_quad_of_le (n : ℕ) (w : ℕ → ℝ) (k : Fin n) {t : ℕ}
    (ht : n - k.val ≤ t) {i j : Fin n} (hj : j.val = i.val + 1) :
    (w i.val) ^ 2 *
      (discGramian (discreteLineMatrix n w) k t i i +
        discGramian (discreteLineMatrix n w) k t j j -
        2 * discGramian (discreteLineMatrix n w) k t i j) =
      if i.val + 1 < k.val then 0
      else if i.val + 1 = k.val then (w i.val) ^ 2
      else (w i.val) ^ 2 * (linePathProd w k.val i.val) ^ 2 * (1 + (w i.val) ^ 2) := by
  rw [discGramian_discreteLine_eq_inf n w k ht]
  exact discInfGramian_discreteLine_edge_quad n w k hj

end DiscreteLineGramians

/-! ### Section V-A 7-node discrete-time directed line benchmark -/

section SevenNodeVerification

/-- Edge weights $a_{21} = 0.7, a_{32} = 0.8, a_{43} = 0.9, a_{54} = 0.6, a_{65} = 0.7,
a_{76} = 0.5$ of the 7-node directed line benchmark network. -/
noncomputable def sevenNodeLineWeights (r : ℕ) : ℝ :=
  if h : r < 6 then
    (![(7 : ℝ) / 10, 8 / 10, 9 / 10, 6 / 10, 7 / 10, 5 / 10] : Fin 6 → ℝ) ⟨r, h⟩
  else 0

/-- Definitional unfolding of `sevenNodeLineWeights`. -/
theorem sevenNodeLineWeights_def (r : ℕ) :
    sevenNodeLineWeights r =
      if h : r < 6 then
        (![(7 : ℝ) / 10, 8 / 10, 9 / 10, 6 / 10, 7 / 10, 5 / 10] : Fin 6 → ℝ) ⟨r, h⟩
      else 0 := by rfl

/-- All six directed edge weights of the 7-node benchmark network are strictly positive. -/
theorem sevenNodeLineWeights_pos {r : ℕ} (hr : r < 6) : 0 < sevenNodeLineWeights r := by
  rcases r with _ | _ | _ | _ | _ | _ | r
  · rw [sevenNodeLineWeights_def]; norm_num
  · rw [sevenNodeLineWeights_def]; norm_num
  · rw [sevenNodeLineWeights_def]; norm_num
  · rw [sevenNodeLineWeights_def]; norm_num
  · rw [sevenNodeLineWeights_def]; norm_num
  · rw [sevenNodeLineWeights_def]; norm_num
  · omega

/-- The 7-node discrete-time directed line adjacency matrix is Schur stable. -/
theorem sevenNodeLine_isSchurStable :
    (discreteLineMatrix 7 sevenNodeLineWeights).IsSchurStable :=
  isSchurStable_discreteLineMatrix 7 sevenNodeLineWeights

/-- Infinite-time controllability Gramian entry $[W^0_c]_{2, 2} = (0.7 \cdot 0.8)^2 = 0.3136$
for the 7-node benchmark network. -/
theorem sevenNodeLine_infGramian_0_2 :
    discInfGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 2 2 = 3136 / 10000 := by
  rw [discInfGramian_discreteLine_apply]
  have hcond : (2 : Fin 7) = 2 ∧ (0 : Fin 7).val ≤ (2 : Fin 7).val := ⟨rfl, by decide⟩
  simp only [hcond]
  norm_num [linePathProd_succ, linePathProd_succ_self, sevenNodeLineWeights_def]

/-- Finite-horizon Gramian stabilization at $t = 7$ for the 7-node benchmark network. -/
theorem sevenNodeLine_gramian_stabilizes :
    discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 7 =
      discInfGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 :=
  discGramian_discreteLine_eq_inf 7 sevenNodeLineWeights 0 le_rfl

/-- At simulation horizon $T = 30$, the finite-time Gramian equals the infinite-time Gramian for
every input node $k$ of the 7-node benchmark network. -/
theorem sevenNodeLine_discGramian_30_eq_inf (k : Fin 7) :
    discGramian (discreteLineMatrix 7 sevenNodeLineWeights) k 30 =
      discInfGramian (discreteLineMatrix 7 sevenNodeLineWeights) k :=
  discGramian_discreteLine_eq_inf 7 sevenNodeLineWeights k (by omega)

/-- Exact symbolic Table I discrete impulse VM entry $\gamma_{12}$ for input at node $1$ (`k = 0`)
at $T = 30$: $0.7^2 (1 + 0.7^2) = 0.7301 \approx 0.73$. -/
theorem sevenNodeLine_impulse_vm_0_edge01 :
    (sevenNodeLineWeights 0) ^ 2 *
      (discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 30 0 0 +
        discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 30 1 1 -
        2 * discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 30 0 1) =
      7301 / 10000 := by
  have hq := discGramian_discreteLine_edge_quad_of_le 7 sevenNodeLineWeights 0 (t := 30)
    (by omega) (i := 0) (j := 1) rfl
  simp only [Fin.val_zero, Nat.zero_add] at hq
  rw [hq]
  norm_num [linePathProd_self, sevenNodeLineWeights_def]

/-- Exact symbolic Table I discrete impulse VM entry $\gamma_{23}$ for input at node $1$ (`k = 0`)
at $T = 30$: $0.8^2 (0.7^2 + (0.7 \cdot 0.8)^2) = 0.514304 \approx 0.51$. -/
theorem sevenNodeLine_impulse_vm_0_edge12 :
    (sevenNodeLineWeights 1) ^ 2 *
      (discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 30 1 1 +
        discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 30 2 2 -
        2 * discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 0 30 1 2) =
      514304 / 1000000 := by
  have hq := discGramian_discreteLine_edge_quad_of_le 7 sevenNodeLineWeights 0 (t := 30)
    (by omega) (i := 1) (j := 2) rfl
  simp only [Fin.val_zero, Fin.val_one] at hq
  rw [hq]
  norm_num [linePathProd_succ_self, sevenNodeLineWeights_def]

/-- Exact symbolic Table I discrete impulse VM entry $\gamma_{12}$ for input at node $2$ (`k = 1`)
at $T = 30$: $0.7^2 = 0.49$. -/
theorem sevenNodeLine_impulse_vm_1_edge01 :
    (sevenNodeLineWeights 0) ^ 2 *
      (discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 1 30 0 0 +
        discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 1 30 1 1 -
        2 * discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 1 30 0 1) =
      49 / 100 := by
  have hq := discGramian_discreteLine_edge_quad_of_le 7 sevenNodeLineWeights 1 (t := 30)
    (by omega) (i := 0) (j := 1) rfl
  simp only [Fin.val_zero, Nat.zero_add] at hq
  rw [hq]
  norm_num [sevenNodeLineWeights_def]

/-- Exact symbolic Table I discrete impulse VM entry $\gamma_{12}$ for input at node $3$ (`k = 2`)
at $T = 30$: the upstream edge flow effect is `0`. -/
theorem sevenNodeLine_impulse_vm_2_edge01 :
    (sevenNodeLineWeights 0) ^ 2 *
      (discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 2 30 0 0 +
        discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 2 30 1 1 -
        2 * discGramian (discreteLineMatrix 7 sevenNodeLineWeights) 2 30 0 1) =
      0 := by
  have hq := discGramian_discreteLine_edge_quad_of_le 7 sevenNodeLineWeights 2 (t := 30)
    (by omega) (i := 0) (j := 1) rfl
  simp only [Fin.val_zero, Nat.zero_add] at hq
  rw [hq]
  simp

end SevenNodeVerification

end Papers.arxiv_2609_06897
