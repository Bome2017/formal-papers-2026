module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Torsten Hoefler, Dan Alistarh,
   "GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding", arXiv:2607.27042,
   https://arxiv.org/abs/2607.27042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27042.Algorithms
public import Papers.arxiv_2607_27042.OrderInvariance

/-!
# Trajectory Equivalence Across All Two-Sided Adaptive Rounding Algorithms (`thm:equiv`)

This module formalizes Theorem 2 (`thm:equiv`, `main.tex:469–499`) and the equivalence proofs for
Blocked GPTQ-2D (`sec:blocked`, `alg:blocked`), the Nested Column-Major form (`app:nested`,
`alg:nested`), the Implicit-`Y` anti-diagonal form and its right-buffer mirror (`app:implicit`,
`alg:implicit`), the one-sided special case (`B = I`, `sec:intro`), and transpose symmetry
(`sec:skew`, `main.tex:677`) from *GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding*
(`arXiv:2607.27042`).

## Main results

* `algDense_equiv_alg1D`, `algParallel_equiv_alg1D`, `trajectory_equivalence`:
  **Theorem 2 (`thm:equiv`)** — Algorithms 2 and 3 produce the exact same rounded matrix `Z` (and
  identical rounding-time corrected values and local errors) as 1D adaptive rounding of `vec(X)`
  under `Uᵀ ⊗ L`.
* `gptq2dOfBases_equiv`: end-to-end equivalence from nonsingular basis matrices `A, B` using the
  inverse-Gram LDL factorization `LDL.lower` of `(H ⊗ G)⁻¹`.
* `algBlocked_eq_algParallel`, `algBlocked_equiv_alg1D`: Blocked GPTQ-2D (`alg:blocked`) matches
  `algParallel` state-for-state for every block width `w > 0`.
* `algNested_equiv_alg1D`: the nested column-major sweep (`alg:nested`) reproduces the exact 1D
  vectorized trajectory.
* `algImplicit_equiv_alg1D`, `algImplicitRight_equiv_alg1D`: both implicit-`Y` realizations
  (`C = L E` and `D = E U`) reproduce the exact 1D vectorized trajectory.
* `algParallel_one_right_col`, `gptq2dOfBases_one_right_col`: one-sided GPTQ is the special case
  `B = I` (`U = I`).
* `algParallel_transpose`, `gptq2dOfBases_transpose`: transpose symmetry under `(Xᵀ, Bᵀ, Aᵀ)`.
-/

public section

namespace Papers.arxiv_2607_27042

open Matrix
open scoped Kronecker

/-! ### Anti-Diagonal Sum Reduction Helpers -/

section AntiDiagHelpers

variable {m n : ℕ}

/-- Collapse an anti-diagonal sum restricted to a fixed column `q` to a sum over rows `i`. -/
private theorem sum_antiDiag_col (s : ℕ) (q : Fin n) (P : Fin m → Prop) [DecidablePred P]
    (f : Fin m → Fin n → ℝ) :
    (∑ a ∈ antiDiag m n s, if a.2 = q ∧ P a.1 then f a.1 a.2 else 0) =
      ∑ i : Fin m, if i.val + q.val = s ∧ P i then f i q else 0 := by
  rw [antiDiag_eq_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single q]
  · by_cases h1 : i.val + q.val = s <;> by_cases h2 : P i <;> simp [h1, h2]
  · intro j _ hjq
    simp [hjq]
  · intro hq; exact absurd (Finset.mem_univ q) hq

/-- Collapse an anti-diagonal sum restricted to a fixed row `p` to a sum over columns `j`. -/
private theorem sum_antiDiag_row (s : ℕ) (p : Fin m) (P : Fin n → Prop) [DecidablePred P]
    (f : Fin m → Fin n → ℝ) :
    (∑ a ∈ antiDiag m n s, if a.1 = p ∧ P a.2 then f a.1 a.2 else 0) =
      ∑ j : Fin n, if p.val + j.val = s ∧ P j then f p j else 0 := by
  rw [antiDiag_eq_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single p]
  · by_cases h1 : p.val + j.val = s <;> by_cases h2 : P j <;> simp [h1, h2]
  · intro i _ hip
    simp [hip]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Entrywise expansion of `(L * E * U) p q` as a double sum over `Fin m × Fin n`. -/
private theorem mul_mul_apply_prod (L : Matrix (Fin m) (Fin m) ℝ) (E : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (p : Fin m) (q : Fin n) :
    (L * E * U) p q = ∑ a : Fin m × Fin n, L p a.1 * E a.1 a.2 * U a.2 q := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]

/-- Updating `C = L * E` by folding errors on anti-diagonal `k` preserves `C = L * E` whenever `L`
is lower triangular and `E` vanishes on `i + j ≥ k`. -/
private theorem fold_preserves_left_buffer {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L.IsLowerTriangular) {E E' C : Matrix (Fin m) (Fin n) ℝ} {k : ℕ}
    (hE0 : ∀ i j, k ≤ i.val + j.val → E i j = 0)
    (hE' : ∀ i j, i.val + j.val ≠ k → E' i j = E i j)
    (hC : C = L * E) (p : Fin m) (q : Fin n) :
    C p q + (∑ a ∈ antiDiag m n k, if a.2 = q ∧ a.1 ≤ p then L p a.1 * E' a.1 a.2 else 0) =
      (L * E') p q := by
  classical
  rw [hC, sum_antiDiag_col k q (fun i ↦ i ≤ p) (fun i j ↦ L p i * E' i j),
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i.val + q.val = k
  · have hE0' : E i q = 0 := hE0 i q (le_of_eq hik.symm)
    by_cases hip : i ≤ p
    · simp [hik, hip, hE0']
    · have hpi : p < i := lt_of_not_ge hip
      simp [hik, hip, hE0', hL hpi]
  · simp [hik, hE' i q hik]

/-- Shared anti-diagonal prefix invariant: entries with `i + j ≥ k` have zero error, while entries
with `i + j < k` satisfy the rounding equations and strict anti-diagonal feedback recurrence. -/
def AntiDiagPrefixInv (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ)
    (YAt : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin m) (Fin n) ℤ)
    (E : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Prop :=
  (∀ i j, k ≤ i.val + j.val → E i j = 0) ∧
  (∀ i j, i.val + j.val < k →
    Z i j = rnd (YAt i j) ∧ E i j = (Z i j : ℝ) - YAt i j) ∧
  (∀ i j, i.val + j.val < k →
    YAt i j = X i j +
      ∑ a : Fin m × Fin n,
        if a.1.val + a.2.val < i.val + j.val then L i a.1 * E a.1 a.2 * U a.2 j else 0)

/-- Unvisited entries (`i + j ≥ k`) under `AntiDiagPrefixInv` carry zero local error. -/
theorem AntiDiagPrefixInv.error_eq_zero {X : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {rnd : ℝ → ℤ}
    {YAt E : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℤ} {k : ℕ}
    (h : AntiDiagPrefixInv X L U rnd YAt Z E k) {i : Fin m} {j : Fin n} (hij : k ≤ i.val + j.val) :
    E i j = 0 :=
  h.1 i j hij

/-- Visited entries (`i + j < k`) under `AntiDiagPrefixInv` satisfy `Z = rnd YAt` and
`E = Z - YAt`. -/
theorem AntiDiagPrefixInv.round_eq {X : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {rnd : ℝ → ℤ}
    {YAt E : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℤ} {k : ℕ}
    (h : AntiDiagPrefixInv X L U rnd YAt Z E k) {i : Fin m} {j : Fin n} (hij : i.val + j.val < k) :
    Z i j = rnd (YAt i j) ∧ E i j = (Z i j : ℝ) - YAt i j :=
  h.2.1 i j hij

/-- Visited entries (`i + j < k`) under `AntiDiagPrefixInv` satisfy the strict anti-diagonal
feedback recurrence. -/
theorem AntiDiagPrefixInv.yAtRound_eq {X : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {rnd : ℝ → ℤ}
    {YAt E : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℤ} {k : ℕ}
    (h : AntiDiagPrefixInv X L U rnd YAt Z E k) {i : Fin m} {j : Fin n} (hij : i.val + j.val < k) :
    YAt i j = X i j +
      ∑ a : Fin m × Fin n,
        if a.1.val + a.2.val < i.val + j.val then L i a.1 * E a.1 a.2 * U a.2 j else 0 :=
  h.2.2 i j hij

/-- Base case `k = 0` for `AntiDiagPrefixInv`. -/
private theorem antiDiagPrefixInv_zero (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ)
    {YAt : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℤ}
    {E : Matrix (Fin m) (Fin n) ℝ} (hE0 : ∀ i j, E i j = 0) :
    AntiDiagPrefixInv X L U rnd YAt Z E 0 :=
  ⟨fun i j _ ↦ hE0 i j, fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- Inductive step `k → k + 1` for `AntiDiagPrefixInv`, shared across Algorithms 2, 3, 6, and the
right-buffer mirror: any stage that rounds `antiDiag m n k` at `Yval i j = X i j + (L * E * U) i j`
preserves the anti-diagonal prefix invariant. -/
private theorem antiDiagPrefixInv_step {X : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {rnd : ℝ → ℤ}
    {YAt YAt' E E' Yval : Matrix (Fin m) (Fin n) ℝ} {Z Z' : Matrix (Fin m) (Fin n) ℤ} {k : ℕ}
    (hinv : AntiDiagPrefixInv X L U rnd YAt Z E k)
    (hZ' : ∀ i j, Z' i j = if i.val + j.val = k then rnd (Yval i j) else Z i j)
    (hE' : ∀ i j, E' i j = if i.val + j.val = k then (rnd (Yval i j) : ℝ) - Yval i j else E i j)
    (hYAt' : ∀ i j, YAt' i j = if i.val + j.val = k then Yval i j else YAt i j)
    (hYval : ∀ i j, i.val + j.val = k → Yval i j = X i j + (L * E * U) i j) :
    AntiDiagPrefixInv X L U rnd YAt' Z' E' (k + 1) := by
  obtain ⟨hE0, hZE, hYAt⟩ := hinv
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hE' i j, ite_eq_right (by omega)]
    exact hE0 i j (Nat.le_of_succ_le hij)
  · intro i j hij
    rw [hZ' i j, hE' i j, hYAt' i j]
    by_cases hik : i.val + j.val = k
    · simp [hik]
    · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hik]
      exact hZE i j (by omega)
  · intro i j hij
    rw [hYAt' i j]
    by_cases hik : i.val + j.val = k
    · rw [ite_eq_left hik, hYval i j hik, mul_mul_apply_prod]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hlt : a.1.val + a.2.val < i.val + j.val
      · rw [ite_eq_left hlt, hE' a.1 a.2, ite_eq_right (by omega)]
      · rw [ite_eq_right hlt, hE0 a.1 a.2 (by omega), mul_zero, zero_mul]
    · rw [ite_eq_right hik, hYAt i j (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hlt : a.1.val + a.2.val < i.val + j.val
      · rw [ite_eq_left hlt, ite_eq_left hlt, hE' a.1 a.2, ite_eq_right (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right hlt]

end AntiDiagHelpers

/-! ### Algorithm 2: Direct Anti-Diagonal Dense Updates (`alg:dense`) -/

section AlgDenseEquiv

/-- Loop invariant of `algDenseRun` after `k` stages: `Y = X + L * E * U` (`eq:Y-LEU`) and
all entries with `i + j < k` satisfy the anti-diagonal recurrence. -/
theorem algDenseRun_invariant {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ) :
    ∀ k : ℕ,
      let st := algDenseRun X L U rnd k
      st.Y = X + L * st.E * U ∧ AntiDiagPrefixInv X L U rnd st.YAtRound st.Z st.E k := by
  intro k
  induction k with
  | zero =>
    exact ⟨by simp, antiDiagPrefixInv_zero X L U rnd (fun _ _ ↦ by simp)⟩
  | succ k ih =>
    obtain ⟨hY, hinv⟩ := ih
    set st := algDenseRun X L U rnd k
    rw [algDenseRun_succ]
    set st' := algDenseStage L U rnd st k
    have hinv' : AntiDiagPrefixInv X L U rnd st'.YAtRound st'.Z st'.E (k + 1) :=
      antiDiagPrefixInv_step hinv
        (algDenseStage_Z L U rnd st k) (algDenseStage_E L U rnd st k)
        (algDenseStage_YAtRound L U rnd st k)
        (fun i j _ ↦ by rw [hY, Matrix.add_apply])
    refine ⟨?_, hinv'⟩
    ext p q
    rw [algDenseStage_Y, hY, Matrix.add_apply, Matrix.add_apply, mul_mul_apply_prod,
      mul_mul_apply_prod, add_assoc]
    congr 1
    rw [antiDiag_eq_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a.1.val + a.2.val = k
    · have h0 : st.E a.1 a.2 = 0 := hinv.1 a.1 a.2 (le_of_eq ha.symm)
      simp [ha, h0, st']
    · have heq : st'.E a.1 a.2 = st.E a.1 a.2 := by
        rw [algDenseStage_E, ite_eq_right ha]
      simp [ha, heq]

/-- Algorithm 2 (`alg:dense`) reproduces the exact trajectory (rounding-time corrected values,
rounded integer matrix, and local errors) of 1D adaptive rounding of `colMajorVec X` under
`kronColMajor Uᵀ L`. -/
theorem algDense_equiv_alg1D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    colMajorVec (algDense X L U rnd).YAtRound =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).yAtRound ∧
    colMajorVec (algDense X L U rnd).Z =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    colMajorVec (algDense X L U rnd).E =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).e := by
  have ⟨_, hinv⟩ := algDenseRun_invariant X L U rnd (antiDiagDepth m n)
  rw [← algDense_eq_run] at hinv
  exact twoSided_eq_alg1D_of_antiDiag_recurrence X hL hU rnd
    (fun i j ↦ hinv.yAtRound_eq (add_lt_antiDiagDepth i j))
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).1)
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).2)

end AlgDenseEquiv

/-! ### Algorithm 3: GPTQ-2D (`alg:parallel`) and Theorem 2 (`thm:equiv`) -/

section AlgParallelEquiv

/-- Loop invariant of `algParallelRun` after `k` stages: `C = L * E`, global push formula
(`eq:parallel-pushes`), and the anti-diagonal recurrence for all entries with `i + j < k`. -/
theorem algParallelRun_invariant {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    ∀ k : ℕ,
      let st := algParallelRun X L U rnd k
      st.C = L * st.E ∧
      (∀ p q, st.Y p q = X p q +
        (∑ j' : Fin n, if j' < q ∧ p.val + j'.val < k then st.C p j' * U j' q else 0) +
        (∑ i' : Fin m, if i' < p ∧ i'.val + q.val < k then L p i' * st.E i' q else 0)) ∧
      AntiDiagPrefixInv X L U rnd st.YAtRound st.Z st.E k := by
  classical
  intro k
  induction k with
  | zero =>
    exact ⟨by simp, fun p q ↦ by simp, antiDiagPrefixInv_zero X L U rnd (fun _ _ ↦ by simp)⟩
  | succ k ih =>
    obtain ⟨hC, hY, hinv⟩ := ih
    set st := algParallelRun X L U rnd k
    rw [algParallelRun_succ]
    set st' := algParallelStage L U rnd st k
    have hE' : ∀ i j, st'.E i j =
        if i.val + j.val = k then (rnd (st.Y i j) : ℝ) - st.Y i j else st.E i j :=
      fun i j ↦ algParallelStage_E L U rnd st k i j
    have hC' : st'.C = L * st'.E := by
      ext p q
      rw [algParallelStage_C]
      exact fold_preserves_left_buffer hL.isLowerTriangular hinv.1
        (fun i j hij ↦ by rw [hE' i j, ite_eq_right hij]) hC p q
    have hC_stable : ∀ p j', p.val + j'.val < k → st'.C p j' = st.C p j' := by
      intro p j' hlt
      rw [algParallelStage_C,
        sum_antiDiag_col k j' (fun i' ↦ i' ≤ p) (fun i' c ↦ L p i' * st'.E i' c)]
      have hzero :
          (∑ i' : Fin m, if i'.val + j'.val = k ∧ i' ≤ p then L p i' * st'.E i' j' else 0) = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by
          rw [ite_eq_right]
          rintro ⟨heq, hle⟩
          have : i'.val ≤ p.val := hle
          omega
      rw [hzero, add_zero]
    have hYval : ∀ i j, i.val + j.val = k → st.Y i j = X i j + (L * st.E * U) i j := by
      intro i j hik
      rw [hY i j]
      have hdown :
          (∑ i' : Fin m, if i' < i ∧ i'.val + j.val < k then L i i' * st.E i' j else 0) =
            st.C i j * U j j := by
        rw [hC, hU.apply_diag j, mul_one, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        by_cases hi' : i' < i
        · have hlt : i'.val + j.val < k := by have : i'.val < i.val := hi'; omega
          simp [hi', hlt]
        · rw [ite_eq_right (by tauto)]
          rcases eq_or_lt_of_le (le_of_not_gt hi') with rfl | hgt
          · rw [hinv.1 i j (le_of_eq hik.symm), mul_zero]
          · rw [hL.apply_of_lt hgt, zero_mul]
      have hcomb :
          (∑ j' : Fin n, if j' < j ∧ i.val + j'.val < k then st.C i j' * U j' j else 0) +
            st.C i j * U j j = (L * st.E * U) i j := by
        rw [← hC, Matrix.mul_apply]
        have hLsplit :
            (∑ j' : Fin n, if j' < j ∧ i.val + j'.val < k then st.C i j' * U j' j else 0) =
              ∑ j' ∈ Finset.univ.erase j,
                if j' < j ∧ i.val + j'.val < k then st.C i j' * U j' j else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          simp
        have hRsplit :
            (∑ j' : Fin n, st.C i j' * U j' j) =
              st.C i j * U j j + ∑ j' ∈ Finset.univ.erase j, st.C i j' * U j' j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        rw [hLsplit, hRsplit, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        by_cases hlt : j' < j
        · have hsum : i.val + j'.val < k := by have : j'.val < j.val := hlt; omega
          simp [hlt, hsum]
        · have hgt : j < j' := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          rw [ite_eq_right (by tauto), hU.isUpperTriangular hgt, mul_zero]
      rw [hdown, add_assoc, hcomb]
    refine ⟨hC', ?_, antiDiagPrefixInv_step hinv
      (algParallelStage_Z L U rnd st k) (algParallelStage_E L U rnd st k)
      (algParallelStage_YAtRound L U rnd st k) hYval⟩
    intro p q
    rw [algParallelStage_Y, hY p q,
      sum_antiDiag_col k q (fun i' ↦ i' < p) (fun i' c ↦ L p i' * st'.E i' c),
      sum_antiDiag_row k p (fun j' ↦ j' < q) (fun r j' ↦ st'.C r j' * U j' q)]
    have hR :
        (∑ j' : Fin n, if j' < q ∧ p.val + j'.val < k then st.C p j' * U j' q else 0) +
        (∑ j' : Fin n, if p.val + j'.val = k ∧ j' < q then st'.C p j' * U j' q else 0) =
        ∑ j' : Fin n, if j' < q ∧ p.val + j'.val < k + 1 then st'.C p j' * U j' q else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hj : j' < q
      · by_cases hlt : p.val + j'.val < k
        · have hlt1 : p.val + j'.val < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : p.val + j'.val ≠ k := ne_of_lt hlt
          simp [hj, hlt, hlt1, hne, hC_stable p j' hlt]
        · by_cases heq : p.val + j'.val = k
          · have hlt1 : p.val + j'.val < k + 1 := by omega
            rw [ite_eq_right (by tauto), ite_eq_left ⟨heq, hj⟩, ite_eq_left ⟨hj, hlt1⟩, zero_add]
          · have hlt1 : ¬ p.val + j'.val < k + 1 := by omega
            rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto),
              add_zero]
      · simp [hj]
    have hD :
        (∑ i' : Fin m, if i' < p ∧ i'.val + q.val < k then L p i' * st.E i' q else 0) +
        (∑ i' : Fin m, if i'.val + q.val = k ∧ i' < p then L p i' * st'.E i' q else 0) =
        ∑ i' : Fin m, if i' < p ∧ i'.val + q.val < k + 1 then L p i' * st'.E i' q else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      by_cases hi : i' < p
      · by_cases hlt : i'.val + q.val < k
        · have hlt1 : i'.val + q.val < k + 1 := Nat.lt_succ_of_lt hlt
          have hne : i'.val + q.val ≠ k := ne_of_lt hlt
          have heqE : st'.E i' q = st.E i' q := by rw [hE' i' q, ite_eq_right hne]
          simp [hi, hlt, hlt1, hne, heqE]
        · by_cases heq : i'.val + q.val = k
          · have hlt1 : i'.val + q.val < k + 1 := by omega
            rw [ite_eq_right (by tauto), ite_eq_left ⟨heq, hi⟩, ite_eq_left ⟨hi, hlt1⟩, zero_add]
          · have hlt1 : ¬ i'.val + q.val < k + 1 := by omega
            rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto),
              add_zero]
      · simp [hi]
    linarith

/-- Algorithm 3 (`alg:parallel`, GPTQ-2D) reproduces the exact trajectory (rounding-time corrected
values, rounded integer matrix, and local errors) of 1D adaptive rounding of `colMajorVec X` under
`kronColMajor Uᵀ L`. -/
theorem algParallel_equiv_alg1D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    colMajorVec (algParallel X L U rnd).YAtRound =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).yAtRound ∧
    colMajorVec (algParallel X L U rnd).Z =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    colMajorVec (algParallel X L U rnd).E =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).e := by
  have ⟨_, _, hinv⟩ := algParallelRun_invariant X hL hU rnd (antiDiagDepth m n)
  rw [← algParallel_eq_run] at hinv
  exact twoSided_eq_alg1D_of_antiDiag_recurrence X hL hU rnd
    (fun i j ↦ hinv.yAtRound_eq (add_lt_antiDiagDepth i j))
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).1)
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).2)

/-- **Theorem 2 (Trajectory equivalence, `thm:equiv`, `main.tex:469–473`)**:
Fix `X`, unit lower triangular `L`, upper unitriangular `U`, and a deterministic rounding rule
`rnd : ℝ → ℤ`. Algorithms 2 (`alg:dense`) and 3 (`alg:parallel`, GPTQ-2D) produce the exact same
rounded matrix `Z` as one-dimensional adaptive rounding (`alg:1d`) of `colMajorVec X` under
`kronColMajor Uᵀ L`. -/
theorem trajectory_equivalence {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    (algDense X L U rnd).Z =
      colMajorUnvec (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    (algParallel X L U rnd).Z =
      colMajorUnvec (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z := by
  have hd := (algDense_equiv_alg1D X hL hU rnd).2.1
  have hp := (algParallel_equiv_alg1D X hL hU rnd).2.1
  exact ⟨by rw [← hd, colMajorUnvec_colMajorVec], by rw [← hp, colMajorUnvec_colMajorVec]⟩

/-- Direct equality of `algDense` and `algParallel` rounded matrices (`thm:equiv`). -/
theorem algParallel_Z_eq_algDense_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    (algParallel X L U rnd).Z = (algDense X L U rnd).Z := by
  have ⟨hd, hp⟩ := trajectory_equivalence X hL hU rnd
  exact hp.trans hd.symm

/-- End-to-end equivalence from nonsingular basis matrices `A` and `B` (`sec:feedback` +
`thm:equiv`): `gptq2dOfBases X hA hB rnd` produces the identical rounded matrix as 1D adaptive
rounding of `colMajorVec X` under `LDL.lower` of the inverse Kronecker Gram `(H ⊗ G)⁻¹`. -/
theorem gptq2dOfBases_equiv {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) (rnd : ℝ → ℤ) :
    let hHGinv : (kronColMajor (colGram B) (rowGram A))⁻¹.PosDef :=
      (kronColMajor_posDef (colGram_posDef hB) (rowGram_posDef hA)).inv
    gptq2dOfBases X hA hB rnd =
      colMajorUnvec (alg1D (colMajorVec X) (LDL.lower hHGinv) rnd).z := by
  intro hHGinv
  rw [gptq2dOfBases_eq, (kronColMajor_ldl_eq hA hB).1]
  exact (trajectory_equivalence X (rowFeedback_isUnitLowerTriangular hA)
    (colFeedback_isUpperUnitriangular hB) rnd).2

end AlgParallelEquiv

/-! ### Algorithm 4: Blocked GPTQ-2D (`sec:blocked`, `alg:blocked`) -/

section AlgBlockedEquiv

/-- Inner-loop relation between `t` clipped stages of `algBlockedInnerStage` and `t` unclipped
stages of `algParallelRun` starting from `algParallelRun X L U rnd s0`. -/
private theorem algBlockedInner_relation {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ)
    (s0 s1 : ℕ) :
    ∀ t : ℕ, s0 + t ≤ s1 + 1 →
      let st₀ := algParallelRun X L U rnd s0
      let stB := ((List.range t).map (s0 + ·)).foldl (algBlockedInnerStage L U rnd s1) st₀
      let stP := algParallelRun X L U rnd (s0 + t)
      stB.Z = stP.Z ∧ stB.E = stP.E ∧ stB.YAtRound = stP.YAtRound ∧
      (∀ p q, p.val + q.val ≤ s1 → stB.C p q = stP.C p q ∧ stB.Y p q = stP.Y p q) ∧
      (∀ p q, s1 < p.val + q.val → stB.C p q = st₀.C p q ∧ stB.Y p q = st₀.Y p q) ∧
      (∀ p q, s1 < p.val + q.val →
        stP.C p q = st₀.C p q +
          (∑ i' : Fin m,
            if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + t then L p i' * stP.E i' q else 0) ∧
        stP.Y p q = (st₀.Y p q +
          (∑ i' : Fin m,
            if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + t then L p i' * stP.E i' q else 0)) +
          (∑ j' : Fin n,
            if s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 + t then stP.C p j' * U j' q
            else 0)) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨rfl, rfl, rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩, fun p q _ ↦ ?_⟩
    have h0i :
        (∑ i' : Fin m,
          if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 then
            L p i' * (algParallelRun X L U rnd s0).E i' q
          else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
    have h0j :
        (∑ j' : Fin n,
          if s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 then
            (algParallelRun X L U rnd s0).C p j' * U j' q
          else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)
    simp only [h0i, h0j, add_zero, and_self]
  | succ t ih =>
    intro ht
    obtain ⟨hZ, hE, hYAt, hle, hgtB, hgtP⟩ := ih (by omega)
    dsimp only
    set s := s0 + t
    have hs_le : s ≤ s1 := by omega
    set st₀ := algParallelRun X L U rnd s0
    set stB := ((List.range t).map (s0 + ·)).foldl (algBlockedInnerStage L U rnd s1) st₀
    set stP := algParallelRun X L U rnd s
    have hfold :
        ((List.range (t + 1)).map (s0 + ·)).foldl (algBlockedInnerStage L U rnd s1) st₀ =
          algBlockedInnerStage L U rnd s1 stB s := by
      simp [List.range_succ, stB, s]
    have hrun : algParallelRun X L U rnd (s0 + (t + 1)) = algParallelStage L U rnd stP s := by
      rw [show s0 + (t + 1) = s + 1 by omega, algParallelRun_succ]
    rw [hfold, hrun]
    set stB' := algBlockedInnerStage L U rnd s1 stB s
    set stP' := algParallelStage L U rnd stP s
    have hY_on_s : ∀ i j, i.val + j.val = s → stB.Y i j = stP.Y i j :=
      fun i j hij ↦ (hle i j (by omega)).2
    have hZ' : stB'.Z = stP'.Z := by
      ext i j
      rw [algBlockedInnerStage_Z, algParallelStage_Z]
      by_cases hij : i.val + j.val = s
      · simp [hij, hY_on_s i j hij]
      · simp [hij, hZ]
    have hE' : stB'.E = stP'.E := by
      ext i j
      rw [algBlockedInnerStage_E, algParallelStage_E]
      by_cases hij : i.val + j.val = s
      · simp [hij, hY_on_s i j hij]
      · simp [hij, hE]
    have hE'_raw :
        (algBlockedInnerStage L U rnd s1 stB s).E = (algParallelStage L U rnd stP s).E := hE'
    have hYAt' : stB'.YAtRound = stP'.YAtRound := by
      ext i j
      rw [algBlockedInnerStage_YAtRound, algParallelStage_YAtRound]
      by_cases hij : i.val + j.val = s
      · simp [hij, hY_on_s i j hij]
      · simp [hij, hYAt]
    have hle' : ∀ p q, p.val + q.val ≤ s1 → stB'.C p q = stP'.C p q ∧ stB'.Y p q = stP'.Y p q := by
      intro p q hpq
      have hC_eq : stB'.C p q = stP'.C p q := by
        rw [algBlockedInnerStage_C, algParallelStage_C, (hle p q hpq).1]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [hpq, and_true, hE'_raw]
      refine ⟨hC_eq, ?_⟩
      rw [algBlockedInnerStage_Y, algParallelStage_Y, (hle p q hpq).2]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [hpq, and_true, hE'_raw]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [mem_antiDiag] at ha
        have hCa : (algBlockedInnerStage L U rnd s1 stB s).C a.1 a.2 =
            (algParallelStage L U rnd stP s).C a.1 a.2 := by
          have hap : a.1.val + a.2.val ≤ s1 := by omega
          rw [algBlockedInnerStage_C, algParallelStage_C, (hle a.1 a.2 hap).1]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [hap, and_true, hE'_raw]
        simp only [hpq, and_true, hCa]
    have hgtB' : ∀ p q, s1 < p.val + q.val → stB'.C p q = st₀.C p q ∧ stB'.Y p q = st₀.Y p q := by
      intro p q hpq
      have hnot : ¬ p.val + q.val ≤ s1 := not_le.mpr hpq
      constructor
      · rw [algBlockedInnerStage_C, (hgtB p q hpq).1]
        simp [hnot]
      · rw [algBlockedInnerStage_Y, (hgtB p q hpq).2]
        simp [hnot]
    have hC_stable_P : ∀ p j', p.val + j'.val < s → stP'.C p j' = stP.C p j' := by
      intro p j' hlt
      rw [algParallelStage_C,
        sum_antiDiag_col s j' (fun i' ↦ i' ≤ p) (fun i' c ↦ L p i' * stP'.E i' c)]
      have h0 :
          (∑ i' : Fin m, if i'.val + j'.val = s ∧ i' ≤ p then L p i' * stP'.E i' j' else 0) = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by
          rw [ite_eq_right]
          rintro ⟨heq, hle'⟩
          have : i'.val ≤ p.val := hle'
          omega
      rw [h0, add_zero]
    have hgtP' : ∀ p q, s1 < p.val + q.val →
        stP'.C p q = st₀.C p q +
          (∑ i' : Fin m,
            if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + (t + 1) then L p i' * stP'.E i' q
            else 0) ∧
        stP'.Y p q = (st₀.Y p q +
          (∑ i' : Fin m,
            if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + (t + 1) then L p i' * stP'.E i' q
            else 0)) +
          (∑ j' : Fin n,
            if s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 + (t + 1) then stP'.C p j' * U j' q
            else 0) := by
      intro p q hpq
      obtain ⟨hCp, hYp⟩ := hgtP p q hpq
      have hstep_i :
          (∑ i' : Fin m,
            if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s then L p i' * stP.E i' q else 0) +
          (∑ i' : Fin m, if i'.val + q.val = s ∧ i' < p then L p i' * stP'.E i' q else 0) =
          ∑ i' : Fin m,
            if s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + (t + 1) then L p i' * stP'.E i' q
            else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        by_cases hlt : s0 ≤ i'.val + q.val ∧ i'.val + q.val < s
        · have hne : i'.val + q.val ≠ s := ne_of_lt hlt.2
          have hlt1 : s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + (t + 1) :=
            ⟨hlt.1, by omega⟩
          have hEq : stP'.E i' q = stP.E i' q := by rw [algParallelStage_E, ite_eq_right hne]
          simp [hlt, hne, hlt1, hEq]
        · by_cases heq : i'.val + q.val = s
          · have hip : i' < p := Fin.lt_def.2 (by omega)
            have hlt1 : s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + (t + 1) := by omega
            rw [ite_eq_right hlt, ite_eq_left ⟨heq, hip⟩, ite_eq_left hlt1, zero_add]
          · have hlt1 : ¬ (s0 ≤ i'.val + q.val ∧ i'.val + q.val < s0 + (t + 1)) := by omega
            rw [ite_eq_right hlt, ite_eq_right (by tauto), ite_eq_right hlt1, add_zero]
      have hstep_i_le :
          (∑ i' : Fin m, if i'.val + q.val = s ∧ i' ≤ p then L p i' * stP'.E i' q else 0) =
          (∑ i' : Fin m, if i'.val + q.val = s ∧ i' < p then L p i' * stP'.E i' q else 0) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        by_cases heq : i'.val + q.val = s
        · have hip : i' < p := Fin.lt_def.2 (by omega)
          simp [heq, hip, le_of_lt hip]
        · simp [heq]
      have hstep_j :
          (∑ j' : Fin n,
            if s0 ≤ p.val + j'.val ∧ p.val + j'.val < s then stP.C p j' * U j' q else 0) +
          (∑ j' : Fin n, if p.val + j'.val = s ∧ j' < q then stP'.C p j' * U j' q else 0) =
          ∑ j' : Fin n,
            if s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 + (t + 1) then stP'.C p j' * U j' q
            else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        by_cases hlt : s0 ≤ p.val + j'.val ∧ p.val + j'.val < s
        · have hne : p.val + j'.val ≠ s := ne_of_lt hlt.2
          have hlt1 : s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 + (t + 1) :=
            ⟨hlt.1, by omega⟩
          simp [hlt, hne, hlt1, hC_stable_P p j' hlt.2]
        · by_cases heq : p.val + j'.val = s
          · have hjq : j' < q := Fin.lt_def.2 (by omega)
            have hlt1 : s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 + (t + 1) := by omega
            rw [ite_eq_right hlt, ite_eq_left ⟨heq, hjq⟩, ite_eq_left hlt1, zero_add]
          · have hlt1 : ¬ (s0 ≤ p.val + j'.val ∧ p.val + j'.val < s0 + (t + 1)) := by omega
            rw [ite_eq_right hlt, ite_eq_right (by tauto), ite_eq_right hlt1, add_zero]
      constructor
      · rw [algParallelStage_C, hCp,
          sum_antiDiag_col s q (fun i' ↦ i' ≤ p) (fun i' c ↦ L p i' * stP'.E i' c),
          hstep_i_le, add_assoc, hstep_i]
      · rw [algParallelStage_Y, hYp,
          sum_antiDiag_col s q (fun i' ↦ i' < p) (fun i' c ↦ L p i' * stP'.E i' c),
          sum_antiDiag_row s p (fun j' ↦ j' < q) (fun r j' ↦ stP'.C r j' * U j' q)]
        linarith
    exact ⟨hZ', hE', hYAt', hle', hgtB', hgtP'⟩

/-- Processing one block `[s0, s1]` (clipped inner loop + down/right flushes) in Algorithm 4
transforms `algParallelRun X L U rnd s0` into `algParallelRun X L U rnd (s1 + 1)`. -/
theorem algBlockedBlock_eq_algParallelRun {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ)
    {s0 s1 : ℕ} (hs : s0 ≤ s1) :
    algBlockedBlock L U rnd s0 s1 (algParallelRun X L U rnd s0) =
      algParallelRun X L U rnd (s1 + 1) := by
  have hrel := algBlockedInner_relation X L U rnd s0 s1 (s1 + 1 - s0) (by omega)
  have hsum : s0 + (s1 + 1 - s0) = s1 + 1 := by omega
  rw [hsum] at hrel
  obtain ⟨hZ, hE, hYAt, hle, hgtB, hgtP⟩ := hrel
  set inner :=
    ((List.range (s1 + 1 - s0)).map (s0 + ·)).foldl
      (algBlockedInnerStage L U rnd s1) (algParallelRun X L U rnd s0)
  rw [algBlockedBlock_eq]
  have hC_eq : (algBlockedFlush L U s0 s1 inner).C = (algParallelRun X L U rnd (s1 + 1)).C := by
    ext p q
    rw [algBlockedFlush_C]
    by_cases hpq : s1 < p.val + q.val
    · rw [ite_eq_left hpq, (hgtB p q hpq).1, (hgtP p q hpq).1, hE]
      congr 1
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hiff : (s0 ≤ i'.val + q.val ∧ i'.val + q.val ≤ s1) ↔
          (s0 ≤ i'.val + q.val ∧ i'.val + q.val < s1 + 1) := by omega
      simp [hiff]
    · rw [ite_eq_right hpq]
      exact (hle p q (le_of_not_gt hpq)).1
  have hY_eq : (algBlockedFlush L U s0 s1 inner).Y = (algParallelRun X L U rnd (s1 + 1)).Y := by
    ext p q
    rw [algBlockedFlush_Y]
    by_cases hpq : s1 < p.val + q.val
    · rw [ite_eq_left hpq, (hgtB p q hpq).2, (hgtP p q hpq).2, hE, hC_eq]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        have hiff : (s0 ≤ i'.val + q.val ∧ i'.val + q.val ≤ s1) ↔
            (s0 ≤ i'.val + q.val ∧ i'.val + q.val < s1 + 1) := by omega
        simp [hiff]
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hiff : (s0 ≤ p.val + j'.val ∧ p.val + j'.val ≤ s1) ↔
            (s0 ≤ p.val + j'.val ∧ p.val + j'.val < s1 + 1) := by omega
        simp [hiff]
    · rw [ite_eq_right hpq]
      exact (hle p q (le_of_not_gt hpq)).2
  exact ParallelState.ext hY_eq hC_eq (by simpa using hYAt) (by simpa using hZ) (by simpa using hE)

/-- Exact state-for-state equivalence between Blocked GPTQ-2D (`alg:blocked`) and GPTQ-2D
(`alg:parallel`) for every positive block width `w > 0` (`sec:blocked`, `main.tex:564–565`). -/
theorem algBlocked_eq_algParallel {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) (rnd : ℝ → ℤ)
    {w : ℕ} (hw : 0 < w) :
    algBlocked X L U rnd w = algParallel X L U rnd := by
  by_cases hdepth : antiDiagDepth m n = 0
  · have hnum : algBlockedNumBlocks m n w = 0 := by
      rw [algBlockedNumBlocks_eq]
      rw [antiDiagDepth_eq] at hdepth
      rw [hdepth, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    rw [algBlocked_eq_run, hnum, algBlockedRun_zero, algParallel_eq_run, hdepth,
      algParallelRun_zero]
  · have hpos : 0 < antiDiagDepth m n := Nat.pos_of_ne_zero hdepth
    have hrun : ∀ k : ℕ, k ≤ algBlockedNumBlocks m n w →
        algBlockedRun X L U rnd w k =
          algParallelRun X L U rnd (min (k * w) (antiDiagDepth m n)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hkw_lt : k * w < antiDiagDepth m n := by
          have hk' : k + 1 ≤ (m + n - 1 + w - 1) / w := by
            rwa [algBlockedNumBlocks_eq] at hk
          have hmul : (k + 1) * w ≤ m + n - 1 + w - 1 :=
            (Nat.le_div_iff_mul_le hw).1 hk'
          have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
          rw [antiDiagDepth_eq]
          omega
        have hmink : min (k * w) (antiDiagDepth m n) = k * w := Nat.min_eq_left (le_of_lt hkw_lt)
        rw [algBlockedRun_succ, ih (Nat.le_of_succ_le hk), hmink]
        have hs : k * w ≤ min (k * w + w - 1) (m + n - 2) := by
          rw [antiDiagDepth_eq] at hkw_lt hpos
          omega
        rw [algBlockedBlock_eq_algParallelRun X L U rnd hs]
        congr 1
        have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
        rw [antiDiagDepth_eq] at hpos ⊢
        omega
    have hcover : antiDiagDepth m n ≤ algBlockedNumBlocks m n w * w := by
      rw [algBlockedNumBlocks_eq, antiDiagDepth_eq]
      have hdiv := Nat.div_add_mod (m + n - 1 + w - 1) w
      have hmod : (m + n - 1 + w - 1) % w < w := Nat.mod_lt _ hw
      have hmul : (m + n - 1 + w - 1) / w * w = w * ((m + n - 1 + w - 1) / w) := Nat.mul_comm _ _
      omega
    rw [algBlocked_eq_run, hrun _ (le_refl _), Nat.min_eq_right hcover, ← algParallel_eq_run]

/-- Blocked GPTQ-2D (`alg:blocked`) reproduces the exact 1D vectorized adaptive rounding
trajectory for every positive block width `w > 0`. -/
theorem algBlocked_equiv_alg1D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ)
    {w : ℕ} (hw : 0 < w) :
    (algBlocked X L U rnd w).Z =
      colMajorUnvec (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z := by
  rw [algBlocked_eq_algParallel X L U rnd hw]
  exact (trajectory_equivalence X hL hU rnd).2

end AlgBlockedEquiv

/-! ### Algorithm 5: Nested Column-Major Form (`app:nested`, `alg:nested`) -/

section AlgNestedEquiv

/-- Loop invariant of `algNestedPrefix` after `t ≤ n` columns: `Y = X + L * E * U` and the first
`t` columns satisfy the column-major 1D recurrence under `kronColMajor Uᵀ L`. -/
theorem algNestedPrefix_invariant {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    ∀ t : ℕ, t ≤ n →
      let st := algNestedPrefix X L U rnd t
      (∀ i q, t ≤ q.val → st.E i q = 0) ∧
      st.Y = X + L * st.E * U ∧
      (∀ i q, q.val < t →
        st.Z i q = rnd (st.YAtRound i q) ∧ st.E i q = (st.Z i q : ℝ) - st.YAtRound i q) ∧
      (∀ i q, q.val < t →
        st.YAtRound i q = X i q +
          ∑ k' : Fin (n * m),
            if k' < finProdFinEquiv (q, i) then
              kronColMajor Uᵀ L (finProdFinEquiv (q, i)) k' * colMajorVec st.E k'
            else 0) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ _ _ ↦ by simp, by simp, fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro htn
    have ht : t < n := Nat.lt_of_succ_le htn
    obtain ⟨hE0, hY, hZE, hYAt⟩ := ih (Nat.le_of_lt ht)
    set st := algNestedPrefix X L U rnd t
    set j : Fin n := ⟨t, ht⟩
    rw [algNestedPrefix_succ X L U rnd ht]
    set st' := algNestedCol L U rnd st j
    set res := alg1D (fun i ↦ st.Y i j) L rnd
    have hres_y : res.y = (fun i ↦ st.Y i j) + L *ᵥ res.e :=
      alg1D_y_eq_feedback (fun i ↦ st.Y i j) hL.isLowerTriangular rnd
    have hres_inv := adaptiveRound1DPrefix_invariant (fun i ↦ st.Y i j) L rnd (Equiv.refl (Fin m))
      m (le_refl m)
    rw [adaptiveRound1DPrefix_full, ← alg1D_eq_adaptiveRound1DByOrder_refl _ hL.isLowerTriangular]
      at hres_inv
    have hres_yAt : ∀ i : Fin m, res.yAtRound i =
        st.Y i j + ∑ i' : Fin m, if i' < i then L i i' * res.e i' else 0 := by
      intro i
      have h := adaptiveRound1DByOrder_yAtRound_eq_sum_lt (fun i ↦ st.Y i j)
        hL.isLowerTriangular rnd (isAdmissibleOrder_refl hL.isLowerTriangular) i
      rwa [← alg1D_eq_adaptiveRound1DByOrder_refl _ hL.isLowerTriangular] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i q hq
      have hne : q ≠ j := by
        intro heq; rw [heq] at hq; exact absurd hq (by simp [j])
      rw [algNestedCol_E, ite_eq_right hne]
      exact hE0 i q (Nat.le_of_succ_le hq)
    · -- `Y' = X + L * E' * U` via `res.y - st.Y · j = L *ᵥ res.e` (`eq:nested-update`).
      ext p q
      have hdiff : (alg1D (fun i ↦ st.Y i j) L rnd).y p - st.Y p j =
          ∑ i' : Fin m, L p i' * res.e i' := by
        have hp := congrFun hres_y p
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hp
        linarith
      rw [algNestedCol_Y, hdiff, hY, Matrix.add_apply, Matrix.add_apply, mul_mul_apply_prod,
        mul_mul_apply_prod, add_assoc]
      congr 1
      rw [Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [← Finset.add_sum_erase _ (fun c ↦ L p i' * st.E i' c * U c q) (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun c ↦ L p i' * st'.E i' c * U c q) (Finset.mem_univ j)]
      have hEj0 : st.E i' j = 0 := hE0 i' j (le_refl t)
      have hEj' : st'.E i' j = res.e i' := by simp [st', algNestedCol_E, res]
      have hrest :
          (∑ x ∈ Finset.univ.erase j, L p i' * st.E i' x * U x q) =
          (∑ x ∈ Finset.univ.erase j, L p i' * st'.E i' x * U x q) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ j := (Finset.mem_erase.mp hx).1
          simp [st', algNestedCol_E, hne]
      rw [hEj0, hEj', mul_zero, zero_mul, zero_add, hrest]
      ring
    · intro i q hq
      rw [algNestedCol_Z, algNestedCol_E, algNestedCol_YAtRound]
      by_cases hqj : q = j
      · subst hqj
        simp only [↓reduceIte]
        exact hres_inv.2.2.1 i i.isLt
      · rw [ite_eq_right hqj, ite_eq_right hqj, ite_eq_right hqj]
        have hlt : q.val < t := by
          have hne : q.val ≠ t := fun h ↦ hqj (Fin.ext h)
          omega
        exact hZE i q hlt
    · -- Column-major recurrence for `st'.YAtRound i q`.
      intro i q hq
      rw [algNestedCol_YAtRound]
      by_cases hqj : q = j
      · subst hqj
        rw [ite_eq_left rfl]
        change res.yAtRound i = _
        rw [hres_yAt i, hY, Matrix.add_apply, mul_mul_apply_prod, add_assoc]
        congr 1
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_comm]
        have hLsplit :
            (∑ c : Fin n, ∑ i' : Fin m, L i i' * st.E i' c * U c j) =
              (∑ i' : Fin m, L i i' * st.E i' j * U j j) +
              ∑ c ∈ Finset.univ.erase j, ∑ i' : Fin m, L i i' * st.E i' c * U c j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        have hRsplit :
            (∑ c : Fin n, ∑ i' : Fin m,
              if finProdFinEquiv (c, i') < finProdFinEquiv (j, i) then
                kronColMajor Uᵀ L (finProdFinEquiv (j, i)) (finProdFinEquiv (c, i')) *
                  colMajorVec st'.E (finProdFinEquiv (c, i'))
              else 0) =
            (∑ i' : Fin m,
              if finProdFinEquiv (j, i') < finProdFinEquiv (j, i) then
                kronColMajor Uᵀ L (finProdFinEquiv (j, i)) (finProdFinEquiv (j, i')) *
                  colMajorVec st'.E (finProdFinEquiv (j, i'))
              else 0) +
            ∑ c ∈ Finset.univ.erase j, ∑ i' : Fin m,
              if finProdFinEquiv (c, i') < finProdFinEquiv (j, i) then
                kronColMajor Uᵀ L (finProdFinEquiv (j, i)) (finProdFinEquiv (c, i')) *
                  colMajorVec st'.E (finProdFinEquiv (c, i'))
              else 0 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        rw [hLsplit, hRsplit]
        have hdiag_col :
            (∑ i' : Fin m, if finProdFinEquiv (j, i') < finProdFinEquiv (j, i) then
              kronColMajor Uᵀ L (finProdFinEquiv (j, i)) (finProdFinEquiv (j, i')) *
                colMajorVec st'.E (finProdFinEquiv (j, i'))
            else 0) =
            ∑ i' : Fin m, if i' < i then L i i' * res.e i' else 0 := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          have hiff : finProdFinEquiv (j, i') < finProdFinEquiv (j, i) ↔ i' < i := by
            rw [finProdFinEquiv_lt_iff]; simp
          by_cases hi' : i' < i
          · rw [ite_eq_left (hiff.2 hi'), ite_eq_left hi', kronColMajor_apply_finProdFinEquiv,
              transpose_apply, hU.apply_diag j, one_mul, colMajorVec_finProdFinEquiv]
            simp [st', algNestedCol_E, res]
          · rw [ite_eq_right (mt hiff.1 hi'), ite_eq_right hi']
        have hEj_sum : (∑ i' : Fin m, L i i' * st.E i' j * U j j) = 0 :=
          Finset.sum_eq_zero fun i' _ ↦ by rw [hE0 i' j (le_refl t), mul_zero, zero_mul]
        have hoff :
            (∑ c ∈ Finset.univ.erase j, ∑ i' : Fin m, L i i' * st.E i' c * U c j) =
            (∑ c ∈ Finset.univ.erase j, ∑ i' : Fin m,
              if finProdFinEquiv (c, i') < finProdFinEquiv (j, i) then
                kronColMajor Uᵀ L (finProdFinEquiv (j, i)) (finProdFinEquiv (c, i')) *
                  colMajorVec st'.E (finProdFinEquiv (c, i'))
              else 0) := by
          refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
          have hne : c ≠ j := (Finset.mem_erase.mp hc).1
          have hEc : st'.E i' c = st.E i' c := by simp [st', algNestedCol_E, hne]
          by_cases hcj : c < j
          · have hlt : finProdFinEquiv (c, i') < finProdFinEquiv (j, i) :=
              (finProdFinEquiv_lt_iff (c, i') (j, i)).2 (Or.inl hcj)
            rw [ite_eq_left hlt, kronColMajor_apply_finProdFinEquiv, transpose_apply,
              colMajorVec_finProdFinEquiv, hEc]
            ring
          · have hgt : j < c := lt_of_le_of_ne (le_of_not_gt hcj) hne.symm
            have hnot : ¬ finProdFinEquiv (c, i') < finProdFinEquiv (j, i) := by
              rw [finProdFinEquiv_lt_iff]
              dsimp only
              rintro (h1 | ⟨rfl, _⟩)
              · exact lt_asymm hgt h1
              · exact hne rfl
            rw [ite_eq_right hnot, hU.isUpperTriangular hgt, mul_zero]
        rw [hdiag_col, hEj_sum, zero_add, hoff, add_comm]
      · rw [ite_eq_right hqj]
        have hlt : q.val < t := by
          have hne : q.val ≠ t := fun h ↦ hqj (Fin.ext h)
          omega
        rw [hYAt i q hlt]
        congr 1
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        obtain ⟨⟨c, i'⟩, rfl⟩ := finProdFinEquiv.surjective k'
        by_cases hk' : finProdFinEquiv (c, i') < finProdFinEquiv (q, i)
        · have hc_le : c ≤ q := by
            rcases (finProdFinEquiv_lt_iff (c, i') (q, i)).1 hk' with hcl | ⟨rfl, _⟩
            · exact le_of_lt hcl
            · exact le_refl c
          have hcj : c ≠ j := by
            intro heq; rw [heq] at hc_le; have : t ≤ q.val := hc_le; omega
          rw [ite_eq_left hk', ite_eq_left hk', colMajorVec_finProdFinEquiv,
            colMajorVec_finProdFinEquiv]
          simp [st', algNestedCol_E, hcj]
        · rw [ite_eq_right hk', ite_eq_right hk']

/-- Algorithm 5 (`alg:nested`, Nested column-major form) reproduces the exact trajectory of 1D
adaptive rounding of `colMajorVec X` under `kronColMajor Uᵀ L` (`app:nested`, `main.tex:717`). -/
theorem algNested_equiv_alg1D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    colMajorVec (algNested X L U rnd).YAtRound =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).yAtRound ∧
    colMajorVec (algNested X L U rnd).Z =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    colMajorVec (algNested X L U rnd).E =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).e := by
  have ⟨_, _, hZE, hYAt⟩ := algNestedPrefix_invariant X hL hU rnd n (le_refl n)
  rw [algNestedPrefix_full] at hZE hYAt
  have hF := (kronColMajor_isUnitLowerTriangular hL hU).isLowerTriangular
  refine adaptiveRound1D_unique_of_recurrence (colMajorVec X) hF rnd ?_ ?_ ?_
  · intro k
    obtain ⟨⟨q, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [colMajorVec_finProdFinEquiv, colMajorVec_finProdFinEquiv]
    exact hYAt i q q.isLt
  · intro k
    obtain ⟨⟨q, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [colMajorVec_finProdFinEquiv, colMajorVec_finProdFinEquiv]
    exact (hZE i q q.isLt).1
  · intro k
    obtain ⟨⟨q, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [colMajorVec_finProdFinEquiv, colMajorVec_finProdFinEquiv, colMajorVec_finProdFinEquiv]
    exact (hZE i q q.isLt).2

/-- Direct equality of rounded matrices between Algorithm 5 (`alg:nested`) and GPTQ-2D
(`alg:parallel`). -/
theorem algNested_Z_eq_algParallel_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    (algNested X L U rnd).Z = (algParallel X L U rnd).Z := by
  apply colMajorVec_injective
  exact (algNested_equiv_alg1D X hL hU rnd).2.1.trans
    (algParallel_equiv_alg1D X hL hU rnd).2.1.symm

end AlgNestedEquiv

/-! ### Algorithm 6: Implicit-`Y` Realizations (`app:implicit`, `alg:implicit`) -/

section AlgImplicitEquiv

/-- Loop invariant of `algImplicitRun` after `k` stages: `C = L * E` and all entries with
`i + j < k` satisfy the anti-diagonal recurrence (`eq:Yij-C`, `eq:C-update`). -/
theorem algImplicitRun_invariant {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (rnd : ℝ → ℤ) :
    ∀ k : ℕ,
      let st := algImplicitRun X L U rnd k
      st.C = L * st.E ∧ AntiDiagPrefixInv X L U rnd st.YAtRound st.Z st.E k := by
  intro k
  induction k with
  | zero =>
    exact ⟨by simp, antiDiagPrefixInv_zero X L U rnd (fun _ _ ↦ by simp)⟩
  | succ k ih =>
    obtain ⟨hC, hinv⟩ := ih
    set st := algImplicitRun X L U rnd k
    rw [algImplicitRun_succ]
    set st' := algImplicitStage X L U rnd st k
    let yVal : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ X i j + ∑ q : Fin n, if q ≤ j then st.C i q * U q j else 0
    have hC' : st'.C = L * st'.E := by
      ext p q
      rw [algImplicitStage_C]
      exact fold_preserves_left_buffer hL hinv.1
        (fun i j hij ↦ by rw [algImplicitStage_E, ite_eq_right hij]) hC p q
    have hYval : ∀ i j, i.val + j.val = k → yVal i j = X i j + (L * st.E * U) i j := by
      intro i j _
      simp only [yVal, Matrix.of_apply]
      congr 1
      rw [hC, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hqj : q ≤ j
      · simp [hqj]
      · rw [ite_eq_right hqj, hU (lt_of_not_ge hqj), mul_zero]
    exact ⟨hC', antiDiagPrefixInv_step hinv
      (algImplicitStage_Z X L U rnd st k) (algImplicitStage_E X L U rnd st k)
      (algImplicitStage_YAtRound X L U rnd st k) hYval⟩

/-- Algorithm 6 (`alg:implicit`, left-buffer implicit-`Y`) reproduces the exact trajectory of 1D
adaptive rounding of `colMajorVec X` under `kronColMajor Uᵀ L` (`app:implicit`, `main.tex:766`).
-/
theorem algImplicit_equiv_alg1D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    colMajorVec (algImplicit X L U rnd).YAtRound =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).yAtRound ∧
    colMajorVec (algImplicit X L U rnd).Z =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    colMajorVec (algImplicit X L U rnd).E =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).e := by
  have ⟨_, hinv⟩ :=
    algImplicitRun_invariant X hL.isLowerTriangular hU.isUpperTriangular rnd (antiDiagDepth m n)
  rw [← algImplicit_eq_run] at hinv
  exact twoSided_eq_alg1D_of_antiDiag_recurrence X hL hU rnd
    (fun i j ↦ hinv.yAtRound_eq (add_lt_antiDiagDepth i j))
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).1)
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).2)

/-- Direct equality of rounded matrices between Algorithm 6 (`alg:implicit`) and GPTQ-2D
(`alg:parallel`). -/
theorem algImplicit_Z_eq_algParallel_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    (algImplicit X L U rnd).Z = (algParallel X L U rnd).Z := by
  apply colMajorVec_injective
  exact (algImplicit_equiv_alg1D X hL hU rnd).2.1.trans
    (algParallel_equiv_alg1D X hL hU rnd).2.1.symm

/-- Loop invariant of the symmetric right-buffer implicit-`Y` realization (`D = E U`,
`app:implicit`). -/
theorem algImplicitRightRun_invariant {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (rnd : ℝ → ℤ) :
    ∀ k : ℕ,
      let st := algImplicitRightRun X L U rnd k
      st.D = st.E * U ∧ AntiDiagPrefixInv X L U rnd st.YAtRound st.Z st.E k := by
  classical
  intro k
  induction k with
  | zero =>
    exact ⟨by simp, antiDiagPrefixInv_zero X L U rnd (fun _ _ ↦ by simp)⟩
  | succ k ih =>
    obtain ⟨hD, hinv⟩ := ih
    set st := algImplicitRightRun X L U rnd k
    rw [algImplicitRightRun_succ]
    set st' := algImplicitRightStage X L U rnd st k
    let yVal : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ X i j + ∑ p : Fin m, if p ≤ i then L i p * st.D p j else 0
    have hD' : st'.D = st'.E * U := by
      ext p q
      rw [algImplicitRightStage_D, hD,
        sum_antiDiag_row k p (fun j' ↦ j' ≤ q) (fun r j' ↦ st'.E r j' * U j' q),
        Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases hjk : p.val + j'.val = k
      · have hE0' : st.E p j' = 0 := hinv.1 p j' (le_of_eq hjk.symm)
        by_cases hjq : j' ≤ q
        · simp [hjk, hjq, hE0']
        · have hqj : q < j' := lt_of_not_ge hjq
          simp [hjk, hjq, hE0', hU hqj]
      · simp [hjk, st', algImplicitRightStage_E]
    have hYval : ∀ i j, i.val + j.val = k → yVal i j = X i j + (L * st.E * U) i j := by
      intro i j _
      simp only [yVal, Matrix.of_apply]
      congr 1
      rw [hD, Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hpi : p ≤ i
      · simp [hpi]
      · rw [ite_eq_right hpi, hL (lt_of_not_ge hpi), zero_mul]
    exact ⟨hD', antiDiagPrefixInv_step hinv
      (algImplicitRightStage_Z X L U rnd st k) (algImplicitRightStage_E X L U rnd st k)
      (algImplicitRightStage_YAtRound X L U rnd st k) hYval⟩

/-- The symmetric right-buffer implicit-`Y` realization (`D = E U`, `app:implicit`, `main.tex:765`)
reproduces the exact trajectory of 1D adaptive rounding of `colMajorVec X` under
`kronColMajor Uᵀ L`. -/
theorem algImplicitRight_equiv_alg1D {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    colMajorVec (algImplicitRight X L U rnd).YAtRound =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).yAtRound ∧
    colMajorVec (algImplicitRight X L U rnd).Z =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    colMajorVec (algImplicitRight X L U rnd).E =
      (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).e := by
  have ⟨_, hinv⟩ :=
    algImplicitRightRun_invariant X hL.isLowerTriangular hU.isUpperTriangular rnd
      (antiDiagDepth m n)
  rw [← algImplicitRight_eq_run] at hinv
  exact twoSided_eq_alg1D_of_antiDiag_recurrence X hL hU rnd
    (fun i j ↦ hinv.yAtRound_eq (add_lt_antiDiagDepth i j))
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).1)
    (fun i j ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).2)

/-- Direct equality of rounded matrices between the right-buffer implicit-`Y` realization and
GPTQ-2D (`alg:parallel`). -/
theorem algImplicitRight_Z_eq_algParallel_Z {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    (algImplicitRight X L U rnd).Z = (algParallel X L U rnd).Z := by
  apply colMajorVec_injective
  exact (algImplicitRight_equiv_alg1D X hL hU rnd).2.1.trans
    (algParallel_equiv_alg1D X hL hU rnd).2.1.symm

end AlgImplicitEquiv

/-! ### One-Sided Special Case (`B = I`) and Transpose Symmetry (`sec:intro`, `sec:skew`) -/

section SpecialCases

/-- One-sided special case (`sec:intro`, `main.tex:158`): when `U = 1`, the columns decouple and
each column `j` of GPTQ-2D (`alg:parallel`) matches 1D adaptive rounding (`alg:1d`) of column `j`
under `L`. -/
theorem algParallel_one_right_col {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} (hL : IsUnitLowerTriangular L) (rnd : ℝ → ℤ) (j : Fin n) :
    (fun i ↦ (algParallel X L 1 rnd).YAtRound i j) = (alg1D (fun i ↦ X i j) L rnd).yAtRound ∧
    (fun i ↦ (algParallel X L 1 rnd).Z i j) = (alg1D (fun i ↦ X i j) L rnd).z ∧
    (fun i ↦ (algParallel X L 1 rnd).E i j) = (alg1D (fun i ↦ X i j) L rnd).e := by
  have ⟨_, _, hinv⟩ :=
    algParallelRun_invariant X hL Matrix.isUpperUnitriangular_one rnd (antiDiagDepth m n)
  rw [← algParallel_eq_run] at hinv
  refine adaptiveRound1D_unique_of_recurrence (fun i ↦ X i j) hL.isLowerTriangular rnd ?_
    (fun i ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).1)
    (fun i ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).2)
  intro i
  rw [hinv.yAtRound_eq (add_lt_antiDiagDepth i j), Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.one_apply_eq, mul_one]
    have hiff : i'.val + j.val < i.val + j.val ↔ i' < i := by
      rw [Fin.lt_def]; omega
    by_cases hi' : i' < i
    · simp [hiff, hi']
    · simp [hiff, hi']
  · intro q _ hqj
    simp [Matrix.one_apply_ne hqj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Basis-matrix version of the one-sided special case (`B = 1`): `gptq2dOfBases` with `B = 1`
rounds each column independently via `alg1D` under `rowFeedback hA`. -/
theorem gptq2dOfBases_one_right_col {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) (rnd : ℝ → ℤ) (j : Fin n) :
    (fun i ↦ gptq2dOfBases X hA (isUnit_one (M := Matrix (Fin n) (Fin n) ℝ)) rnd i j) =
      (alg1D (fun i ↦ X i j) (rowFeedback hA) rnd).z := by
  simp only [gptq2dOfBases_eq, colFeedback_one]
  exact (algParallel_one_right_col X (rowFeedback_isUnitLowerTriangular hA) rnd j).2.1

/-- Transpose symmetry (`sec:skew`, `main.tex:677`): running GPTQ-2D on `Xᵀ` under swapped feedback
factors `(Uᵀ, Lᵀ)` produces the transposed rounded matrix `Zᵀ` (and transposed `YAtRound`, `E`).
-/
theorem algParallel_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ) :
    (algParallel Xᵀ Uᵀ Lᵀ rnd).YAtRound = (algParallel X L U rnd).YAtRoundᵀ ∧
    (algParallel Xᵀ Uᵀ Lᵀ rnd).Z = (algParallel X L U rnd).Zᵀ ∧
    (algParallel Xᵀ Uᵀ Lᵀ rnd).E = (algParallel X L U rnd).Eᵀ := by
  have hUT : IsUnitLowerTriangular Uᵀ := (isUnitLowerTriangular_transpose_iff U).2 hU
  have hLT : Lᵀ.IsUpperUnitriangular := hL.transpose
  have ⟨_, _, hinv⟩ := algParallelRun_invariant X hL hU rnd (antiDiagDepth m n)
  rw [← algParallel_eq_run] at hinv
  have hrec :
      colMajorVec (algParallel X L U rnd).YAtRoundᵀ =
        (alg1D (colMajorVec Xᵀ) (kronColMajor Lᵀᵀ Uᵀ) rnd).yAtRound ∧
      colMajorVec (algParallel X L U rnd).Zᵀ =
        (alg1D (colMajorVec Xᵀ) (kronColMajor Lᵀᵀ Uᵀ) rnd).z ∧
      colMajorVec (algParallel X L U rnd).Eᵀ =
        (alg1D (colMajorVec Xᵀ) (kronColMajor Lᵀᵀ Uᵀ) rnd).e := by
    refine twoSided_eq_alg1D_of_antiDiag_recurrence Xᵀ hUT hLT rnd ?_
      (fun j i ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).1)
      (fun j i ↦ (hinv.round_eq (add_lt_antiDiagDepth i j)).2)
    intro j i
    rw [transpose_apply, transpose_apply, hinv.yAtRound_eq (add_lt_antiDiagDepth i j)]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [transpose_apply]
    split_ifs with h1 h2 h3
    · ring
    · omega
    · omega
    · rfl
  have hpar := algParallel_equiv_alg1D Xᵀ hUT hLT rnd
  exact ⟨colMajorVec_injective (hpar.1.trans hrec.1.symm),
         colMajorVec_injective (hpar.2.1.trans hrec.2.1.symm),
         colMajorVec_injective (hpar.2.2.trans hrec.2.2.symm)⟩

/-- Basis-matrix transpose symmetry (`sec:skew`, `main.tex:677`): rounding `Xᵀ` under swapped basis
matrices `(Bᵀ, Aᵀ)` produces `(gptq2dOfBases X hA hB rnd)ᵀ`. -/
theorem gptq2dOfBases_transpose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) (rnd : ℝ → ℤ) :
    have hBT : IsUnit Bᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det B).1 hB
    have hAT : IsUnit Aᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det A).1 hA
    gptq2dOfBases Xᵀ hBT hAT rnd = (gptq2dOfBases X hA hB rnd)ᵀ := by
  intro hBT hAT
  have hrow : rowFeedback hBT = (colFeedback hB)ᵀ := by
    have hgram : rowGram Bᵀ = colGram B := by
      rw [rowGram_eq_transpose_mul, colGram_eq_mul_transpose, transpose_transpose]
    have hfac :
        (colFeedback hB)ᵀ * LDL.diag (colGram_posDef hB).inv * (colFeedback hB)ᵀᵀ =
          (rowGram Bᵀ)⁻¹ := by
      rw [hgram, transpose_transpose]
      exact colFeedback_ldl hB
    rw [rowFeedback_eq_ldl_lower]
    have hU : IsUnitLowerTriangular (colFeedback hB)ᵀ :=
      (isUnitLowerTriangular_transpose_iff _).2 (colFeedback_isUpperUnitriangular hB)
    exact (ldl_unique (rowGram_posDef hBT).inv hU hfac).1.symm
  have hcol : colFeedback hAT = (rowFeedback hA)ᵀ := by
    have hgram : colGram Aᵀ = rowGram A := by
      rw [colGram_eq_mul_transpose, rowGram_eq_transpose_mul, transpose_transpose]
    have hfac :
        rowFeedback hA * LDL.diag (rowGram_posDef hA).inv * (rowFeedback hA)ᵀ =
          (colGram Aᵀ)⁻¹ := by
      rw [hgram]
      exact rowFeedback_ldl hA
    rw [colFeedback_eq_ldl_lower_transpose]
    have hldl := (ldl_unique (colGram_posDef hAT).inv (rowFeedback_isUnitLowerTriangular hA) hfac).1
    rw [← hldl]
  rw [gptq2dOfBases_eq, gptq2dOfBases_eq, hrow, hcol]
  exact (algParallel_transpose X (rowFeedback_isUnitLowerTriangular hA)
    (colFeedback_isUpperUnitriangular hB) rnd).2.1

end SpecialCases

end Papers.arxiv_2607_27042
