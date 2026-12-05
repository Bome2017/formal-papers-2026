module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.GraphCheapRelocators

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Sequential Cheap Fixed-Point Relocator and Joint Non-Vacuity Witness

Formalization of the sequential spanning-tree case (Corollary `\label{p:graph-FPR-cheap}` item
`\ref{p:sequential}`, `\eqref{e:seq-FPR}`, `\eqref{e:recycle}`, Remark `\label{rema:cheap-Qname}`
item (iii)) in Section 5.1 of Atenas, Dao, and Tam (`arXiv:2601.15531v2`,
*Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
Iterations*), together with a joint `n = 3` non-vacuity witness across all three spanning-tree
relocators:

1. **Sequential subgraph (`\label{p:sequential}`, `\eqref{e:seq-FPR}`)**:
   `sequentialDigraph`, `sequentialEdgeEquiv`, `sequentialPinv`,
   `pinv_digraphIncMatrix_sequential`, `graphFBResolvent_zero_sequential`, `sequentialRelocator`,
   `sequentialRelocator_apply_zero`, `sequentialRelocator_apply_succ`, `sequentialLipConst`,
   `sequentialRelocator_norm_sub_le`, `sequentialRelocator_isFixedPointRelocator`,
   `sequentialRelocator_recycle`, `sequentialIter_convergence`, and `sequentialIter_recycle_step`.
2. **Joint non-vacuity witness**: `completeOrderedDigraph` and
   `cheapRelocators_nonempty_witness_three` verifying all convergence hypotheses simultaneously for
   all three spanning trees on `Fin 3`.

## Main declarations

- `sequentialDigraph`, `sequentialEdgeEquiv`, `sequentialPinv`, `pinv_digraphIncMatrix_sequential`,
  `graphFBResolvent_zero_sequential`, `sequentialRelocator`, `sequentialRelocator_apply_zero`,
  `sequentialRelocator_apply_succ`, `sequentialLipConst`, `sequentialRelocator_norm_sub_le`,
  `sequentialRelocator_isFixedPointRelocator`, `sequentialRelocator_recycle`,
  `sequentialIter_convergence`, `sequentialIter_recycle_step`
- `completeOrderedDigraph`, `cheapRelocators_nonempty_witness_three`

## Source correspondence

- Section 5.1: Corollary `\label{p:graph-FPR-cheap}` item
  `\ref{p:sequential}`, `\eqref{e:recycle}`, and Remark `\label{rema:cheap-Qname}` item (iii).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### Sequential Subgraph -/

section Sequential

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma sum_fin_sub_one_ite_seq (f : Fin (n - 1) → ℝ) (k : ℕ) :
    (∑ j : Fin (n - 1), if (j : ℕ) = k then f j else 0) =
      if hk : k < n - 1 then f ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext h) hj) (fun habs ↦ absurd (Finset.mem_univ _) habs)]; simp
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hk

private lemma sum_fin_sub_one_succ_ite_seq (f : Fin (n - 1) → ℝ) (k : ℕ) :
    (∑ j : Fin (n - 1), if (j : ℕ) + 1 = k then f j else 0) =
      if hk : 0 < k ∧ k < n then f ⟨k - 1, by omega⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩ (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Fin.ext (by dsimp; omega)) hj) (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    simp [Nat.sub_add_cancel hk.1]
  · exact Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨by omega, by have := j.isLt; omega⟩ hk

/-- Sequential spanning tree $\bar{G}$ with arcs `{(i, i + 1) : i + 1 < n}` (0-indexed). -/
@[expose] def sequentialDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := (j : ℕ) = (i : ℕ) + 1

/-- Definitional unfolding of `sequentialDigraph`. -/
theorem sequentialDigraph_def (n : ℕ) :
    sequentialDigraph n = ⟨fun i j : Fin n ↦ (j : ℕ) = (i : ℕ) + 1⟩ := rfl

/-- Adjacency characterization for `sequentialDigraph`. -/
@[simp, grind =] theorem sequentialDigraph_adj (n : ℕ) (i j : Fin n) :
    (sequentialDigraph n).Adj i j ↔ (j : ℕ) = (i : ℕ) + 1 := Iff.rfl

/-- `sequentialDigraph n` satisfies the topological ordering `\eqref{e:diG-a1}`. -/
theorem sequentialDigraph_isOrderedDigraph (n : ℕ) : IsOrderedDigraph (sequentialDigraph n) :=
  fun _ _ hij ↦ Fin.lt_def.mpr (by have := (sequentialDigraph_adj n _ _).mp hij; omega)

/-- For `n ≥ 2`, `sequentialDigraph n` is connected. -/
theorem sequentialDigraph_connected (hn : 2 ≤ n) :
    (sequentialDigraph n).toSimpleGraphInclusive.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach : ∀ v : Fin n,
      (sequentialDigraph n).toSimpleGraphInclusive.Reachable ⟨0, by omega⟩ v := by
    have hnat : ∀ k : ℕ, (hk : k < n) →
        (sequentialDigraph n).toSimpleGraphInclusive.Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega),
          .inl ((sequentialDigraph_adj n ⟨m, by omega⟩ ⟨m + 1, hm⟩).mpr rfl)⟩
    intro v; simpa using hnat v.1 v.isLt
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Arc enumeration of `sequentialDigraph n`. -/
@[expose] def sequentialEdgeEquiv (n : ℕ) :
    Fin (n - 1) ≃ {p : Fin n × Fin n // (sequentialDigraph n).Adj p.1 p.2} where
  toFun j := ⟨(Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)),
    ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩), (sequentialDigraph_adj n _ _).mpr rfl⟩
  invFun p := ⟨p.1.1.1,
    Nat.lt_sub_of_add_lt (((sequentialDigraph_adj n _ _).mp p.2) ▸ p.1.2.isLt)⟩
  left_inv _ := Fin.ext rfl
  right_inv p := by
    have hp := (sequentialDigraph_adj n _ _).mp p.2
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hp.symm))

/-- Endpoint projection of `sequentialEdgeEquiv`. -/
@[simp, grind =] theorem sequentialEdgeEquiv_apply (n : ℕ) (j : Fin (n - 1)) :
    (sequentialEdgeEquiv n j).1 = (Fin.castLE (Nat.sub_le n 1) j,
      ⟨(j : ℕ) + 1, Nat.add_lt_of_lt_sub j.isLt⟩) := rfl

/-- Explicit Moore–Penrose pseudoinverse of `digraphIncMatrix (sequentialDigraph n)`. -/
@[expose] noncomputable def sequentialPinv (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) ≤ (i : ℕ) then 1 - ((i : ℝ) + 1) / (n : ℝ) else -((i : ℝ) + 1) / (n : ℝ)

/-- Definitional unfolding of `sequentialPinv`. -/
theorem sequentialPinv_def (n : ℕ) : sequentialPinv n = Matrix.of (fun (i : Fin (n - 1))
    (j : Fin n) ↦ if (j : ℕ) ≤ (i : ℕ) then 1 - ((i : ℝ) + 1) / (n : ℝ)
    else -((i : ℝ) + 1) / (n : ℝ)) := rfl

/-- Entrywise evaluation of `sequentialPinv`. -/
@[simp, grind =] theorem sequentialPinv_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    sequentialPinv n i j =
      if (j : ℕ) ≤ (i : ℕ) then 1 - ((i : ℝ) + 1) / (n : ℝ) else -((i : ℝ) + 1) / (n : ℝ) := rfl

/-- Exact Moore–Penrose pseudoinverse identity for the sequential incidence matrix. -/
theorem pinv_digraphIncMatrix_sequential (hn : 2 ≤ n) :
    (digraphIncMatrix (sequentialDigraph n) (sequentialEdgeEquiv n)).pinv = sequentialPinv n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine pinv_eq_of_mul_eq_one_of_mul_eq_sub_mean ?_ ?_
  · ext j₁ j₂
    rw [Matrix.one_apply, pinv_mul_digraphIncMatrix_apply
      (sequentialDigraph_isOrderedDigraph n).isLoopless]
    simp only [sequentialEdgeEquiv_apply, sequentialPinv_apply, Fin.val_castLE]
    rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq | hgt
    · simp [Fin.ne_of_val_ne hlt.ne, show ¬ (j₂ : ℕ) ≤ (j₁ : ℕ) by omega,
        show ¬ (j₂ : ℕ) + 1 ≤ (j₁ : ℕ) by omega]
    · have h : j₁ = j₂ := Fin.ext heq; subst h
      simp [show ¬ (j₁ : ℕ) + 1 ≤ (j₁ : ℕ) by omega]; ring
    · simp [Fin.ne_of_val_ne hgt.ne', show (j₂ : ℕ) ≤ (j₁ : ℕ) by omega,
        show (j₂ : ℕ) + 1 ≤ (j₁ : ℕ) by omega]
  · ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    have hM_eq : ∀ j : Fin (n - 1), digraphIncMatrix (sequentialDigraph n) (sequentialEdgeEquiv n)
        i₁ j * sequentialPinv n j i₂ =
        (if (j : ℕ) = (i₁ : ℕ) then sequentialPinv n j i₂ else 0) -
          (if (j : ℕ) + 1 = (i₁ : ℕ) then sequentialPinv n j i₂ else 0) := fun j ↦ by
      simp only [digraphIncMatrix_apply, sequentialEdgeEquiv_apply, Fin.ext_iff, Fin.val_castLE]
      by_cases hv1 : (j : ℕ) = (i₁ : ℕ)
      · simp [hv1]
      · by_cases hv2 : (j : ℕ) + 1 = (i₁ : ℕ)
        · simp [hv1, hv2]; split_ifs <;> ring
        · simp [hv1, hv2]
    simp_rw [hM_eq, Finset.sum_sub_distrib, sum_fin_sub_one_ite_seq, sum_fin_sub_one_succ_ite_seq]
    by_cases hi₁_lt : (i₁ : ℕ) < n - 1
    · by_cases hi₁_pos : 0 < (i₁ : ℕ)
      · have hpos_and : 0 < (i₁ : ℕ) ∧ (i₁ : ℕ) < n := ⟨hi₁_pos, i₁.isLt⟩
        simp only [hi₁_lt, hpos_and, ↓reduceDIte, sequentialPinv_apply,
          Nat.cast_sub (by omega : 1 ≤ (i₁ : ℕ)), Nat.cast_one]
        rcases lt_trichotomy (i₂ : ℕ) (i₁ : ℕ) with h21 | h21 | h21
        · simp [Fin.ne_of_val_ne h21.ne', show (i₂ : ℕ) ≤ (i₁ : ℕ) by omega,
            show (i₂ : ℕ) ≤ (i₁ : ℕ) - 1 by omega]; ring
        · have heq : i₁ = i₂ := Fin.ext h21.symm; subst heq
          simp [show ¬ (i₁ : ℕ) ≤ (i₁ : ℕ) - 1 by omega]; ring
        · simp [Fin.ne_of_val_ne h21.ne, show ¬ (i₂ : ℕ) ≤ (i₁ : ℕ) by omega,
            show ¬ (i₂ : ℕ) ≤ (i₁ : ℕ) - 1 by omega]; ring
      · have hi₁0 : (i₁ : ℕ) = 0 := by omega
        have hnot_and : ¬ (0 < (i₁ : ℕ) ∧ (i₁ : ℕ) < n) := fun h ↦ hi₁_pos h.1
        simp only [hi₁_lt, hnot_and, ↓reduceDIte, sub_zero, sequentialPinv_apply]
        rw [hi₁0, Nat.cast_zero, zero_add]
        by_cases hi₂0 : (i₂ : ℕ) = 0
        · simp [Fin.ext (hi₁0.trans hi₂0.symm), hi₂0]
        · simp [Fin.ne_of_val_ne (by omega : (i₁ : ℕ) ≠ (i₂ : ℕ)),
            show ¬ (i₂ : ℕ) ≤ 0 by omega]; ring
    · have hi₁_last : (i₁ : ℕ) = n - 1 := by omega
      have hpos_and : 0 < (i₁ : ℕ) ∧ (i₁ : ℕ) < n := ⟨by omega, i₁.isLt⟩
      simp only [hi₁_lt, hpos_and, ↓reduceDIte, zero_sub, sequentialPinv_apply]
      rw [hi₁_last, Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one]
      by_cases hi₂_last : (i₂ : ℕ) = n - 1
      · simp [Fin.ext (hi₁_last.trans hi₂_last.symm), hi₂_last,
          show ¬ n - 1 ≤ n - 1 - 1 by omega]; field_simp [hn0]; ring
      · simp [Fin.ne_of_val_ne (by omega : (i₁ : ℕ) ≠ (i₂ : ℕ)),
          show (i₂ : ℕ) ≤ n - 1 - 1 by omega]; field_simp [hn0]; ring

private lemma inc_zero_sequential (hn : 2 ≤ n) (j : Fin (n - 1)) :
    digraphIncMatrix (sequentialDigraph n) (sequentialEdgeEquiv n) ⟨0, by omega⟩ j =
      if (j : ℕ) = 0 then 1 else 0 := by
  simp only [digraphIncMatrix_apply, sequentialEdgeEquiv_apply, Fin.ext_iff, Fin.val_castLE]
  by_cases hj : (j : ℕ) = 0 <;> simp [hj]

/-- Closed-form first-node resolvent $\mathbf{x}_0^\gamma(\mathbf{z})$ for `sequentialDigraph`. -/
theorem graphFBResolvent_zero_sequential (hn : 2 ≤ n) {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z ⟨0, by omega⟩ =
      resolvent (A ⟨0, by omega⟩) (γ / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • z ⟨0, by omega⟩) :=
  graphFBResolvent_zero_of_inc_zero hn hG _ hh (inc_zero_sequential hn) A B γ z

/-- Cheap sequential fixed-point relocator `\eqref{e:seq-FPR}` recycling $\mathbf{x}_0$. -/
@[expose] noncomputable def sequentialRelocator (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  WithLp.toLp 2 fun i : Fin (n - 1) ↦ (δ / γ) • z i + (1 - δ / γ) •
    ((∑ j ∈ Finset.Iic (Fin.castLE (Nat.sub_le n 1) i),
      (digraphDegree G j - 2 * (G.inDegree j : ℝ))) • graphFBResolvent G
      (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z
      ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub i.isLt)⟩)

/-- Definitional unfolding of `sequentialRelocator`. -/
theorem sequentialRelocator_def (G : Digraph (Fin n)) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (δ γ : ℝ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    sequentialRelocator G h A B δ γ z = WithLp.toLp 2 fun i : Fin (n - 1) ↦
      (δ / γ) • z i + (1 - δ / γ) • ((∑ j ∈ Finset.Iic (Fin.castLE (Nat.sub_le n 1) i),
        (digraphDegree G j - 2 * (G.inDegree j : ℝ))) • graphFBResolvent G
        (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z
        ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub i.isLt)⟩) := rfl

/-- Coordinatewise evaluation of `sequentialRelocator`. -/
@[simp, grind =] theorem sequentialRelocator_apply (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (i : Fin (n - 1)) :
    sequentialRelocator G h A B δ γ z i = (δ / γ) • z i + (1 - δ / γ) •
      ((∑ j ∈ Finset.Iic (Fin.castLE (Nat.sub_le n 1) i),
        (digraphDegree G j - 2 * (G.inDegree j : ℝ))) • graphFBResolvent G
        (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z
        ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub i.isLt)⟩) := rfl

/-- Initial coordinate evaluation of `sequentialRelocator` (`\label{rema:cheap-Qname}` item
(iii)). -/
theorem sequentialRelocator_apply_zero (hn : 2 ≤ n) {G : Digraph (Fin n)} (hG : IsOrderedDigraph G)
    (h : Fin n → Fin n) (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    sequentialRelocator G h A B δ γ z ⟨0, by omega⟩ =
      (δ / γ) • z ⟨0, by omega⟩ + (1 - δ / γ) • (digraphDegree G ⟨0, by omega⟩ •
        graphFBResolvent G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z
          ⟨0, by omega⟩) := by
  have : NeZero n := ⟨by omega⟩
  rw [sequentialRelocator_apply]
  have hIic : Finset.Iic (Fin.castLE (Nat.sub_le n 1) ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff,
      Fin.val_castLE]; omega
  have hin : G.inDegree (0 : Fin n) = 0 := hG.inDegree_zero
  rw [hIic, Finset.sum_singleton]
  simp only [show (⟨0, by omega⟩ : Fin n) = 0 from rfl, hin, Nat.cast_zero, mul_zero, sub_zero]

/-- Recursive coordinate evaluation of `sequentialRelocator` (`\label{rema:cheap-Qname}` item
(iii)). -/
theorem sequentialRelocator_apply_succ (G : Digraph (Fin n)) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) {i : Fin (n - 1)} (hi : (i : ℕ) + 1 < n - 1) :
    sequentialRelocator G h A B δ γ z ⟨(i : ℕ) + 1, hi⟩ =
      sequentialRelocator G h A B δ γ z i + (δ / γ) • (z ⟨(i : ℕ) + 1, hi⟩ - z i) +
        (1 - δ / γ) • ((digraphDegree G ⟨(i : ℕ) + 1, Nat.lt_of_lt_of_le hi (Nat.sub_le n 1)⟩ -
            2 * (G.inDegree ⟨(i : ℕ) + 1, Nat.lt_of_lt_of_le hi (Nat.sub_le n 1)⟩ : ℝ)) •
          graphFBResolvent G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z
            ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub hi)⟩) := by
  rw [sequentialRelocator_apply, sequentialRelocator_apply]
  let c : Fin n → ℝ := fun j ↦ digraphDegree G j - 2 * (G.inDegree j : ℝ)
  have hIic : Finset.Iic (Fin.castLE (Nat.sub_le n 1) ⟨(i : ℕ) + 1, hi⟩) =
      insert (⟨(i : ℕ) + 1, Nat.lt_of_lt_of_le hi (Nat.sub_le n 1)⟩ : Fin n)
        (Finset.Iic (Fin.castLE (Nat.sub_le n 1) i)) := by
    ext t; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff,
      Fin.val_castLE]; omega
  have hnot : (⟨(i : ℕ) + 1, Nat.lt_of_lt_of_le hi (Nat.sub_le n 1)⟩ : Fin n) ∉
      Finset.Iic (Fin.castLE (Nat.sub_le n 1) i) := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_castLE]; omega
  rw [show (⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub hi)⟩ : Fin n) =
      ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub i.isLt)⟩ from rfl]
  change (δ / γ) • z ⟨(i : ℕ) + 1, hi⟩ + (1 - δ / γ) • ((∑ j ∈ Finset.Iic _, c j) • _) = _
  rw [hIic, Finset.sum_insert hnot, add_comm (c _), add_smul, smul_add, smul_sub]; abel

/-- Lipschitz constant for `sequentialRelocator`. -/
@[expose]
noncomputable def sequentialLipConst {n : ℕ} [NeZero n] (G : Digraph (Fin n)) (δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| * (digraphDegree G 0)⁻¹ * Real.sqrt (∑ i : Fin (n - 1),
    (∑ j ∈ Finset.Iic (Fin.castLE (Nat.sub_le n 1) i),
      (digraphDegree G j - 2 * (G.inDegree j : ℝ))) ^ 2))

/-- Definitional unfolding of `sequentialLipConst`. -/
theorem sequentialLipConst_def {n : ℕ} [NeZero n] (G : Digraph (Fin n)) (δ γ : ℝ) :
    sequentialLipConst G δ γ = max 1 (δ / γ + |1 - δ / γ| * (digraphDegree G 0)⁻¹ *
      Real.sqrt (∑ i : Fin (n - 1), (∑ j ∈ Finset.Iic (Fin.castLE (Nat.sub_le n 1) i),
        (digraphDegree G j - 2 * (G.inDegree j : ℝ))) ^ 2)) := rfl

/-- Global Lipschitz bound for `sequentialRelocator`. -/
theorem sequentialRelocator_norm_sub_le [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : sequentialDigraph n ≤ G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} (hA₀ : IsMaximalMonotone (A 0)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖sequentialRelocator G h A B δ γ z - sequentialRelocator G h A B δ γ w‖ ≤
      sequentialLipConst G δ γ * ‖z - w‖ := by
  rw [sequentialRelocator_def, sequentialLipConst_def]
  exact norm_sub_le_of_inc_zero hn hG hG'_le (sequentialDigraph_connected hn) _ hh hA₀ B
    (inc_zero_sequential hn) _ hδ hγ z w

/-- **Corollary `\label{p:graph-FPR-cheap}` item `\ref{p:sequential}`**: `sequentialRelocator`
defines fixed-point relocators for `graphFBOp` on `sequentialDigraph n`. -/
theorem sequentialRelocator_isFixedPointRelocator [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : sequentialDigraph n ≤ G)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ
      (fun γ ↦ graphFBOp G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B θ γ)
      (sequentialRelocator G h A B) (sequentialLipConst G) := by
  refine isFixedPointRelocator_of_pinv hn hG hG'_le (sequentialDigraph_connected hn) _ hh hA hβ hB
    hθ hΓ (pinv_digraphIncMatrix_sequential hn) (fun i ↦ ?_)
    (fun δ γ z i ↦ sequentialRelocator_apply G h A B δ γ z i)
    (fun _ _ _ _ ↦ by rw [sequentialLipConst_def]; exact le_max_left _ _)
    (fun γ hγ δ hδ z w ↦ sequentialRelocator_norm_sub_le hn hG hG'_le hh (hA 0) B (hΓ hδ) (hΓ hγ)
      z w)
  let c : Fin n → ℝ := fun j ↦ digraphDegree G j - 2 * (G.inDegree j : ℝ)
  have hr : ∑ j : Fin n, sequentialPinv n i j * c j =
      (∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then c j else 0) -
        (((i : ℝ) + 1) / (n : ℝ)) * ∑ j : Fin n, c j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [sequentialPinv_apply]; split_ifs <;> ring
  rw [hr, sum_digraphDegree_sub_two_inDegree G, mul_zero, sub_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_Iic, Fin.le_def, Fin.val_castLE]) fun _ _ ↦ rfl

/-- **Resolvent recycling identity `\eqref{e:recycle}`** for `sequentialRelocator`. -/
theorem sequentialRelocator_recycle (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : sequentialDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A ⟨0, by omega⟩)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolvent G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B δ
        (sequentialRelocator G h A B δ γ z) ⟨0, by omega⟩ =
      graphFBResolvent G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B γ z
        ⟨0, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hκ₀ := digraphDegree_zero_pos_of_le_connected hn hG'_le (sequentialDigraph_connected hn)
  rw [graphFBResolvent_zero_sequential hn hG hh, sequentialRelocator_apply_zero hn hG,
    graphFBResolvent_zero_sequential hn hG hh]
  exact resolvent_recycle_aux hA₀ hδ hγ hκ₀ (z ⟨0, by omega⟩)

/-- **Weak convergence** for relocated graph-based forward-backward
iterations using `sequentialRelocator`. -/
theorem sequentialIter_convergence (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : sequentialDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    {B : Fin (n - 1) → X → X} {β : ℝ} (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β)
    (hB : ∀ j, IsCocoercive β⁻¹ (B j)) (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty) {Γ : Set ℝ}
    (hΓ_pos : ∀ γ ∈ Γ, 0 < γ) (hΓ_upper : ∀ γ ∈ Γ,
      γ * graphCocoConstant (sequentialDigraph n) (sequentialEdgeEquiv n) h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf (fun k ↦ ((4 - γ k * graphCocoConstant
      (sequentialDigraph n) (sequentialEdgeEquiv n) h β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X), (∀ θBar > 0, zBar ∈ Function.fixedPoints
        (graphFBOp G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (graphIterZ G
        (sequentialDigraph n) (sequentialEdgeEquiv n) h A B (sequentialRelocator G h A B)
        θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (graphIterW G
        (sequentialDigraph n) (sequentialEdgeEquiv n) h A B (sequentialRelocator G h A B)
        θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ • kroneckerActLp
            (digraphIncMatrix (sequentialDigraph n) (sequentialEdgeEquiv n)) zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X)) (graphIterX G
          (sequentialDigraph n) (sequentialEdgeEquiv n) h A B (sequentialRelocator G h A B)
          θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have : NeZero n := ⟨by omega⟩
  let C : ℝ := (digraphDegree G 0)⁻¹ * Real.sqrt (∑ i : Fin (n - 1),
    (∑ j ∈ Finset.Iic (Fin.castLE (Nat.sub_le n 1) i),
      (digraphDegree G j - 2 * (G.inDegree j : ℝ))) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; rw [digraphDegree_def]; positivity
  have hL_eq : (fun δ γ' ↦ max 1 (δ / γ' + |1 - δ / γ'| * C)) = sequentialLipConst G := by
    ext δ γ'; rw [sequentialLipConst_def, mul_assoc]
  have hL_sum : Summable (fun k ↦ sequentialLipConst G (γ (k + 1)) (γ k) - 1) := by
    rw [← hL_eq]
    exact summable_affineRelocatorLip_sub_one hC (fun k ↦ hΓ_pos (γ k) (hγ_mem k))
      (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  exact graphIter_convergence_of_relocator hn hG hG'_le (sequentialDigraph_connected hn)
    (sequentialEdgeEquiv n) hh hA hβ hB hzer hΓ_pos hΓ_upper z₀ hθMin hθ_bounds hlamMin
    hlam_ge hγ_mem hγBar_mem hγ_lim (sequentialRelocator_isFixedPointRelocator hn hG hG'_le hh hA
      hβ hB hθMin hΓ_pos) hL_sum hliminf

/-- **Sequential resolvent recycling step (`\label{rema:cheap-Qname}` item (iii))**: the next
iteration's first resolvent equals `resolvent (A 0) (γ k / κ₀) (κ₀⁻¹ • w_k 0)`, and `z_{k+1}`
updates sequentially from `w_k` and `x_{k+1, 0}`. -/
theorem sequentialIter_recycle_step (hn : 2 ≤ n) [CompleteSpace X] {G : Digraph (Fin n)}
    (hG : IsOrderedDigraph G) (hG'_le : sequentialDigraph n ≤ G) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) {A : Fin n → X → Set X}
    (hA₀ : IsMaximalMonotone (A ⟨0, by omega⟩)) (B : Fin (n - 1) → X → X) {θ γ lam : ℕ → ℝ}
    (hγ : ∀ k, 0 < γ k) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    let w := graphIterW G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B
      (sequentialRelocator G h A B) θ γ lam z₀ k
    let zNext := graphIterZ G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B
      (sequentialRelocator G h A B) θ γ lam z₀ (k + 1)
    let xNext0 := graphIterX G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B
      (sequentialRelocator G h A B) θ γ lam z₀ (k + 1) ⟨0, by omega⟩
    xNext0 = resolvent (A ⟨0, by omega⟩) (γ k / digraphDegree G ⟨0, by omega⟩)
        ((digraphDegree G ⟨0, by omega⟩)⁻¹ • w ⟨0, by omega⟩) ∧
      zNext ⟨0, by omega⟩ = (γ (k + 1) / γ k) • w ⟨0, by omega⟩ +
        (1 - γ (k + 1) / γ k) • (digraphDegree G ⟨0, by omega⟩ • xNext0) ∧
      ∀ (j : Fin (n - 1)) (hj : (j : ℕ) + 1 < n - 1),
        zNext ⟨(j : ℕ) + 1, hj⟩ = zNext j + (γ (k + 1) / γ k) • (w ⟨(j : ℕ) + 1, hj⟩ - w j) +
          (1 - γ (k + 1) / γ k) • ((digraphDegree G ⟨(j : ℕ) + 1, Nat.lt_of_lt_of_le hj
            (Nat.sub_le n 1)⟩ - 2 * (G.inDegree ⟨(j : ℕ) + 1, Nat.lt_of_lt_of_le hj
            (Nat.sub_le n 1)⟩ : ℝ)) • xNext0) := by
  intro w zNext xNext0
  have hx : xNext0 = graphFBResolvent G (sequentialDigraph n) (sequentialEdgeEquiv n) h A B
      (γ k) w ⟨0, by omega⟩ := graphIterX_succ_zero_of_recycle hn _ h A B _ θ γ lam z₀ k
    (fun z ↦ sequentialRelocator_recycle hn hG hG'_le hh hA₀ B (hγ (k + 1)) (hγ k) z)
  refine ⟨by rw [hx, graphFBResolvent_zero_sequential hn hG hh], ?_, fun j hj ↦ ?_⟩
  · dsimp only [zNext]; rw [graphIterZ_succ, ← graphIterW_def, sequentialRelocator_apply_zero hn hG]
    change _ = (γ (k + 1) / γ k) • w ⟨0, by omega⟩ + _; rw [hx]
  · dsimp only [zNext]
    rw [graphIterZ_succ, ← graphIterW_def, sequentialRelocator_apply_succ _ _ _ _ _ _ _ hj,
      show (⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub hj)⟩ : Fin n) = ⟨0, by omega⟩ from rfl]
    change _ = _ + (γ (k + 1) / γ k) • (w ⟨(j : ℕ) + 1, hj⟩ - w j) + _; rw [hx]

end Sequential

/-! ### Joint `n = 3` Non-Vacuity Witness -/

section JointWitness

/-- Complete topologically ordered digraph on `Fin n` with `Adj i j ↔ i < j`. -/
@[expose] def completeOrderedDigraph (n : ℕ) : Digraph (Fin n) where Adj i j := i < j

/-- Definitional unfolding of `completeOrderedDigraph`. -/
theorem completeOrderedDigraph_def (n : ℕ) :
    completeOrderedDigraph n = ⟨fun i j : Fin n ↦ i < j⟩ := rfl

/-- Adjacency characterization for `completeOrderedDigraph`. -/
@[simp, grind =] theorem completeOrderedDigraph_adj (n : ℕ) (i j : Fin n) :
    (completeOrderedDigraph n).Adj i j ↔ i < j := Iff.rfl

/-- `completeOrderedDigraph n` is topologically ordered (`\eqref{e:diG-a1}`). -/
theorem completeOrderedDigraph_isOrderedDigraph (n : ℕ) :
    IsOrderedDigraph (completeOrderedDigraph n) := fun _ _ h ↦ h

/-- `inwardStarDigraph n` is a spanning subdigraph of `completeOrderedDigraph n`. -/
theorem inwardStarDigraph_le_completeOrderedDigraph (n : ℕ) :
    inwardStarDigraph n ≤ completeOrderedDigraph n := inwardStarDigraph_isOrderedDigraph n

/-- `outwardStarDigraph n` is a spanning subdigraph of `completeOrderedDigraph n`. -/
theorem outwardStarDigraph_le_completeOrderedDigraph (n : ℕ) :
    outwardStarDigraph n ≤ completeOrderedDigraph n := outwardStarDigraph_isOrderedDigraph n

/-- `sequentialDigraph n` is a spanning subdigraph of `completeOrderedDigraph n`. -/
theorem sequentialDigraph_le_completeOrderedDigraph (n : ℕ) :
    sequentialDigraph n ≤ completeOrderedDigraph n := sequentialDigraph_isOrderedDigraph n

/-- **Joint `n = 3` non-vacuity witness**: on `completeOrderedDigraph 3` over `ℝ` with `A_i = {0}`,
`B_j = id` (`1`-cocoercive), causal `h i = i - 1`, strictly varying increasing stepsizes `γ k`, and
nonzero initial point `z₀ = ![1, -1]`, all three spanning trees simultaneously satisfy every
convergence hypothesis and conclude weak convergence for `inwardStarIter_convergence`,
`outwardStarIter_convergence`, and `sequentialIter_convergence`. -/
theorem cheapRelocators_nonempty_witness_three :
    let G : Digraph (Fin 3) := completeOrderedDigraph 3
    let h : Fin 3 → Fin 3 := fun i ↦ ⟨(i : ℕ) - 1, by omega⟩
    let A : Fin 3 → ℝ → Set ℝ := fun _ ↦ ofFun (0 : ℝ → ℝ)
    let B : Fin 2 → ℝ → ℝ := fun _ ↦ id
    let β : ℝ := 1
    let μStar : ℝ := 1 +
      graphCocoConstant (inwardStarDigraph 3) (inwardStarEdgeEquiv 3) h β +
      graphCocoConstant (outwardStarDigraph 3) (outwardStarEdgeEquiv 3) h β +
      graphCocoConstant (sequentialDigraph 3) (sequentialEdgeEquiv 3) h β
    let γBar : ℝ := 1 / μStar
    let Γ : Set ℝ := Set.Ioo 0 (2 / μStar)
    let γ : ℕ → ℝ := fun k ↦ γBar * (1 - (1 / 2 : ℝ) ^ (k + 2))
    let θ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let lam : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let z₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, -1]
    IsOrderedDigraph G ∧
      inwardStarDigraph 3 ≤ G ∧ outwardStarDigraph 3 ≤ G ∧ sequentialDigraph 3 ≤ G ∧
      (inwardStarDigraph 3).toSimpleGraphInclusive.Connected ∧
      (outwardStarDigraph 3).toSimpleGraphInclusive.Connected ∧
      (sequentialDigraph 3).toSimpleGraphInclusive.Connected ∧
      (∀ i : Fin 3, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) ∧
      (∀ i : Fin 3, IsMaximalMonotone (A i)) ∧ (0 < β ∧ ∀ j : Fin 2, IsCocoercive β⁻¹ (B j)) ∧
      (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin 2, B j x))).Nonempty ∧
      (∀ δ ∈ Γ, 0 < δ ∧
        δ * graphCocoConstant (inwardStarDigraph 3) (inwardStarEdgeEquiv 3) h β < 4 ∧
        δ * graphCocoConstant (outwardStarDigraph 3) (outwardStarEdgeEquiv 3) h β < 4 ∧
        δ * graphCocoConstant (sequentialDigraph 3) (sequentialEdgeEquiv 3) h β < 4) ∧
      (∀ k, γ k ∈ Γ) ∧ γBar ∈ Γ ∧ Tendsto γ atTop (𝓝 γBar) ∧
      Summable (fun k ↦ max (γ (k + 1) - γ k) 0) ∧
      (∃ zBar1, (∀ θBar > 0, zBar1 ∈ Function.fixedPoints (graphFBOp G (inwardStarDigraph 3)
        (inwardStarEdgeEquiv 3) h A B θBar γBar)) ∧ Tendsto (fun k ↦ toWeakSpace ℝ
        (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (graphIterZ G (inwardStarDigraph 3) (inwardStarEdgeEquiv 3)
        h A B (inwardStarRelocator G h A B) θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ
        (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) zBar1))) ∧
      (∃ zBar2, (∀ θBar > 0, zBar2 ∈ Function.fixedPoints (graphFBOp G (outwardStarDigraph 3)
        (outwardStarEdgeEquiv 3) h A B θBar γBar)) ∧ Tendsto (fun k ↦ toWeakSpace ℝ
        (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (graphIterZ G (outwardStarDigraph 3) (outwardStarEdgeEquiv 3)
        h A B (outwardStarRelocator G h A B) θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ
        (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) zBar2))) ∧
      (∃ zBar3, (∀ θBar > 0, zBar3 ∈ Function.fixedPoints (graphFBOp G (sequentialDigraph 3)
        (sequentialEdgeEquiv 3) h A B θBar γBar)) ∧ Tendsto (fun k ↦ toWeakSpace ℝ
        (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (graphIterZ G (sequentialDigraph 3) (sequentialEdgeEquiv 3)
        h A B (sequentialRelocator G h A B) θ γ lam z₀ k)) atTop (𝓝 (toWeakSpace ℝ
        (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) zBar3))) := by
  intro G h A B β μStar γBar Γ γ θ lam z₀
  have hG := completeOrderedDigraph_isOrderedDigraph 3
  have h1_le := inwardStarDigraph_le_completeOrderedDigraph 3
  have h2_le := outwardStarDigraph_le_completeOrderedDigraph 3
  have h3_le := sequentialDigraph_le_completeOrderedDigraph 3
  have hh : ∀ i : Fin 3, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ) := fun i hi ↦ by dsimp [h]; omega
  have hA : ∀ i : Fin 3, IsMaximalMonotone (A i) := fun _ ↦ isMaximalMonotone_zero
  have hB : ∀ j : Fin 2, IsCocoercive β⁻¹ (B j) := fun _ x y ↦ by
    simp only [B, β, inv_one, one_mul, id_eq, real_inner_self_eq_norm_sq, le_refl]
  have hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin 2, B j x))).Nonempty :=
    ⟨0, 0, ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simp⟩, 0, by simp [B], by simp⟩
  have hμ1 := graphCocoConstant_nonneg (inwardStarDigraph 3) (inwardStarEdgeEquiv 3) h
    (by norm_num : (0 : ℝ) ≤ β)
  have hμ2 := graphCocoConstant_nonneg (outwardStarDigraph 3) (outwardStarEdgeEquiv 3) h
    (by norm_num : (0 : ℝ) ≤ β)
  have hμ3 := graphCocoConstant_nonneg (sequentialDigraph 3) (sequentialEdgeEquiv 3) h
    (by norm_num : (0 : ℝ) ≤ β)
  have hμStar_pos : 0 < μStar := by dsimp only [μStar]; linarith
  have hγBar_pos : 0 < γBar := div_pos one_pos hμStar_pos
  have hΓ_props : ∀ δ ∈ Γ, 0 < δ ∧
      δ * graphCocoConstant (inwardStarDigraph 3) (inwardStarEdgeEquiv 3) h β < 4 ∧
      δ * graphCocoConstant (outwardStarDigraph 3) (outwardStarEdgeEquiv 3) h β < 4 ∧
      δ * graphCocoConstant (sequentialDigraph 3) (sequentialEdgeEquiv 3) h β < 4 := by
    intro δ hδ
    have hbd : ∀ μ : ℝ, 0 ≤ μ → μ ≤ μStar → δ * μ < 4 := fun μ hμ0 hμle ↦ by
      calc δ * μ ≤ δ * μStar := mul_le_mul_of_nonneg_left hμle hδ.1.le
        _ < (2 / μStar) * μStar := mul_lt_mul_of_pos_right hδ.2 hμStar_pos
        _ = 2 := div_mul_cancel₀ 2 hμStar_pos.ne'
        _ < 4 := by norm_num
    exact ⟨hδ.1, hbd _ hμ1 (by dsimp only [μStar]; linarith),
      hbd _ hμ2 (by dsimp only [μStar]; linarith), hbd _ hμ3 (by dsimp only [μStar]; linarith)⟩
  have hγ_mem : ∀ k, γ k ∈ Γ := fun k ↦ by
    have hp_pos : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    have hp_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      rw [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k by ring]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    exact ⟨mul_pos hγBar_pos (by linarith), by
      calc γ k = γBar * (1 - (1 / 2 : ℝ) ^ (k + 2)) := rfl
        _ < γBar * 1 := mul_lt_mul_of_pos_left (by linarith) hγBar_pos
        _ = 1 / μStar := mul_one _
        _ < 2 / μStar := div_lt_div_of_pos_right (by norm_num) hμStar_pos⟩
  have hγBar_mem : γBar ∈ Γ := ⟨hγBar_pos, div_lt_div_of_pos_right (by norm_num) hμStar_pos⟩
  have hγ_lim : Tendsto γ atTop (𝓝 γBar) := by
    have h1 : Tendsto (fun k : ℕ ↦ γBar * (1 - (1 / 2 : ℝ) ^ (k + 2)))
        atTop (𝓝 (γBar * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)))
    simpa only [sub_zero, mul_one] using h1
  have hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0) := by
    rw [show (fun k ↦ max (γ (k + 1) - γ k) 0) = fun k ↦ (γBar / 8) * (1 / 2 : ℝ) ^ k by
      ext k; rw [show γ (k + 1) - γ k = (γBar / 8) * (1 / 2 : ℝ) ^ k by dsimp only [γ]; ring]
      exact max_eq_left (by positivity)]
    exact summable_geometric_two.mul_left (γBar / 8)
  have hliminf_gen : ∀ μ : ℝ, 0 ≤ μ → μ ≤ μStar →
      (0 : EReal) < Filter.liminf (fun k ↦ ((4 - γ k * μ - 2 * lam k * θ k : ℝ) : EReal))
        atTop := fun μ hμ0 hμle ↦ by
    refine lt_of_lt_of_le (EReal.coe_pos.mpr zero_lt_two)
      (Filter.le_liminf_of_le ⟨⊤, by simp⟩ (Eventually.of_forall fun k ↦ ?_))
    rw [EReal.coe_le_coe_iff]
    have hgk_le : γ k ≤ γBar := mul_le_of_le_one_right hγBar_pos.le
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 2)])
    have hmul_le : γ k * μ ≤ 1 :=
      (mul_le_mul hgk_le hμle hμ0 hγBar_pos.le).trans_eq (div_mul_cancel₀ 1 hμStar_pos.ne')
    dsimp only [lam, θ]; linarith
  obtain ⟨zBar1, hzBar1, hz1_weak, _⟩ := inwardStarIter_convergence (n := 3) (by decide) hG h1_le hh
    hA one_pos hB hzer (fun δ hδ ↦ (hΓ_props δ hδ).1) (fun δ hδ ↦ (hΓ_props δ hδ).2.1) z₀
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ ↦ ⟨le_rfl, le_rfl⟩) one_pos (fun _ ↦ le_rfl)
    hγ_mem hγBar_mem hγ_lim hγ_posPart (hliminf_gen _ hμ1 (by dsimp only [μStar]; linarith))
  obtain ⟨zBar2, hzBar2, hz2_weak, _⟩ := outwardStarIter_convergence (n := 3) (by decide) hG h2_le
    hh hA one_pos hB hzer (fun δ hδ ↦ (hΓ_props δ hδ).1) (fun δ hδ ↦ (hΓ_props δ hδ).2.2.1) z₀
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ ↦ ⟨le_rfl, le_rfl⟩) one_pos (fun _ ↦ le_rfl)
    hγ_mem hγBar_mem hγ_lim hγ_posPart (hliminf_gen _ hμ2 (by dsimp only [μStar]; linarith))
  obtain ⟨zBar3, hzBar3, hz3_weak, _⟩ := sequentialIter_convergence (n := 3) (by decide) hG h3_le hh
    hA one_pos hB hzer (fun δ hδ ↦ (hΓ_props δ hδ).1) (fun δ hδ ↦ (hΓ_props δ hδ).2.2.2) z₀
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ ↦ ⟨le_rfl, le_rfl⟩) one_pos (fun _ ↦ le_rfl)
    hγ_mem hγBar_mem hγ_lim hγ_posPart (hliminf_gen _ hμ3 (by dsimp only [μStar]; linarith))
  exact ⟨hG, h1_le, h2_le, h3_le, inwardStarDigraph_connected (by decide),
    outwardStarDigraph_connected (by decide), sequentialDigraph_connected (by decide), hh, hA,
    ⟨one_pos, hB⟩, hzer, hΓ_props, hγ_mem, hγBar_mem, hγ_lim, hγ_posPart, ⟨zBar1, hzBar1, hz1_weak⟩,
    ⟨zBar2, hzBar2, hz2_weak⟩, ⟨zBar3, hzBar3, hz3_weak⟩⟩

end JointWitness

end Papers.arxiv_2601_15531
