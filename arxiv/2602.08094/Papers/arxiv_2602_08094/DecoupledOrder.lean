module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.Definitions

/-!
# Partitioned Realization and Algebraic Order Conditions for the Decoupled α-Method

Formalization of the `2s`-stage partitioned Runge–Kutta realization of the decoupled `α`-method
$\Xi_\alpha$ and algebraic order-preservation theorems from Section 4.1 (`main.tex:680–683`) of
*Energy-Controllable Time Integration for Elastodynamic Contact* (`arXiv:2602.08094v1`):

1. `decoupledAlphaPRK T α`: `PartitionedButcherTableau (s + s)` pairing `pos` weights `[b, 0]` and
   `mom` weights `[(1 - α) b, α b]` on the block-diagonal coefficient matrix `diag(A, A†)`,
   reducing to `decoupledSymplecticPRK T` at `α = 1`, and realizing `decoupledStep α` on any
   phase space `P × Q` (`decoupledAlphaPRK_stage_iff`).
2. Symmetric adjoint order preservation (`symmAdjoint_isOrderOne`, `symmAdjoint_isOrderTwo`,
   `symmAdjoint_isOrderThree` under `T.IsNodeConsistent`).
3. Node consistency (`decoupledAlphaPRK_isNodeConsistent`) and classical order 1–3 preservation
   across all `α : ℝ` for both position and momentum components (`decoupledAlphaPRK_pos_isOrderOne`,
   `decoupledAlphaPRK_pos_isOrderTwo`, `decoupledAlphaPRK_pos_isOrderThree`,
   `decoupledAlphaPRK_mom_isOrderOne`, `decoupledAlphaPRK_mom_isOrderTwo`,
   `decoupledAlphaPRK_mom_isOrderThree`).

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 4.1 (`\label{eq:decoupled}`, L680–683): `decoupledAlphaPRK`,
    `decoupledAlphaPRK_one`, `decoupledAlphaPRK_stage_iff`, `symmAdjoint_isOrderOne`,
    `symmAdjoint_isOrderTwo`, `symmAdjoint_isOrderThree`, `decoupledAlphaPRK_isNodeConsistent`,
    `decoupledAlphaPRK_pos_isOrderOne`, `decoupledAlphaPRK_pos_isOrderTwo`,
    `decoupledAlphaPRK_pos_isOrderThree`, `decoupledAlphaPRK_mom_isOrderOne`,
    `decoupledAlphaPRK_mom_isOrderTwo`, `decoupledAlphaPRK_mom_isOrderThree`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open ButcherTableau NumericalAnalysis

/-! ### 1. Partitioned Runge–Kutta Realization of `decoupledStep α` -/

section DecoupledAlphaPRK

/-- Realization of the decoupled `α`-method $\Xi_\alpha$ on an `s`-stage tableau `T` as a
`2s`-stage partitioned Runge–Kutta tableau `PartitionedButcherTableau (s + s)` with
block-diagonal coefficient matrix `diag(A, A†)`, position weights `[b, 0]`, and momentum weights
`[(1 - α) b, α b]`. -/
def decoupledAlphaPRK {s : ℕ} (T : ButcherTableau s) (α : ℝ) :
    PartitionedButcherTableau (s + s) where
  pos :=
    { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
      weights := fun i ↦ if hi : i.1 < s then T.weights ⟨i.1, hi⟩ else 0
      nodes := fun i ↦
        if hi : i.1 < s then T.nodes ⟨i.1, hi⟩ else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ }
  mom :=
    { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
      weights := fun i ↦
        if hi : i.1 < s then (1 - α) * T.weights ⟨i.1, hi⟩
        else α * T.symmAdjoint.weights ⟨i.1 - s, by omega⟩
      nodes := fun i ↦
        if hi : i.1 < s then T.nodes ⟨i.1, hi⟩ else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ }

lemma decoupledAlphaPRK_def {s : ℕ} (T : ButcherTableau s) (α : ℝ) :
    decoupledAlphaPRK T α =
      { pos :=
          { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
            weights := fun i ↦ if hi : i.1 < s then T.weights ⟨i.1, hi⟩ else 0
            nodes := fun i ↦
              if hi : i.1 < s then T.nodes ⟨i.1, hi⟩
              else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ }
        mom :=
          { matrix := blockDiagMatrix T.matrix T.symmAdjoint.matrix
            weights := fun i ↦
              if hi : i.1 < s then (1 - α) * T.weights ⟨i.1, hi⟩
              else α * T.symmAdjoint.weights ⟨i.1 - s, by omega⟩
            nodes := fun i ↦
              if hi : i.1 < s then T.nodes ⟨i.1, hi⟩
              else T.symmAdjoint.nodes ⟨i.1 - s, by omega⟩ } } := by
  rw [decoupledAlphaPRK]

@[simp] lemma decoupledAlphaPRK_pos_matrix {s : ℕ} (T : ButcherTableau s) (α : ℝ) :
    (decoupledAlphaPRK T α).pos.matrix = blockDiagMatrix T.matrix T.symmAdjoint.matrix := by
  rw [decoupledAlphaPRK_def]

@[simp] lemma decoupledAlphaPRK_mom_matrix {s : ℕ} (T : ButcherTableau s) (α : ℝ) :
    (decoupledAlphaPRK T α).mom.matrix = blockDiagMatrix T.matrix T.symmAdjoint.matrix := by
  rw [decoupledAlphaPRK_def]

@[simp] lemma decoupledAlphaPRK_pos_weights_castAdd {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) : (decoupledAlphaPRK T α).pos.weights (Fin.castAdd s i) = T.weights i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.castAdd]

@[simp] lemma decoupledAlphaPRK_pos_weights_addNat {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) : (decoupledAlphaPRK T α).pos.weights (i.addNat s) = 0 := by
  rw [decoupledAlphaPRK_def]; simp [Fin.addNat]

@[simp] lemma decoupledAlphaPRK_mom_weights_castAdd {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) :
    (decoupledAlphaPRK T α).mom.weights (Fin.castAdd s i) = (1 - α) * T.weights i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.castAdd]

@[simp] lemma decoupledAlphaPRK_mom_weights_addNat {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) :
    (decoupledAlphaPRK T α).mom.weights (i.addNat s) = α * T.symmAdjoint.weights i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.addNat]

@[simp] lemma decoupledAlphaPRK_pos_nodes_castAdd {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) : (decoupledAlphaPRK T α).pos.nodes (Fin.castAdd s i) = T.nodes i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.castAdd]

@[simp] lemma decoupledAlphaPRK_pos_nodes_addNat {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) :
    (decoupledAlphaPRK T α).pos.nodes (i.addNat s) = T.symmAdjoint.nodes i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.addNat]

@[simp] lemma decoupledAlphaPRK_mom_nodes_castAdd {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) : (decoupledAlphaPRK T α).mom.nodes (Fin.castAdd s i) = T.nodes i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.castAdd]

@[simp] lemma decoupledAlphaPRK_mom_nodes_addNat {s : ℕ} (T : ButcherTableau s) (α : ℝ)
    (i : Fin s) :
    (decoupledAlphaPRK T α).mom.nodes (i.addNat s) = T.symmAdjoint.nodes i := by
  rw [decoupledAlphaPRK_def]; simp [Fin.addNat]

/-- At `α = 1`, `decoupledAlphaPRK T 1` coincides identically with `decoupledSymplecticPRK T`. -/
@[simp] theorem decoupledAlphaPRK_one {s : ℕ} (T : ButcherTableau s) :
    decoupledAlphaPRK T 1 = decoupledSymplecticPRK T := by
  have fin_split : ∀ i : Fin (s + s),
      (∃ k : Fin s, i = Fin.castAdd s k) ∨ (∃ k : Fin s, i = k.addNat s) := fun i ↦ by
    by_cases hi : i.1 < s
    · left; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · right; refine ⟨⟨i.1 - s, by omega⟩, Fin.ext ?_⟩; simp [Fin.addNat]; omega
  ext i
  · simp
  · rcases fin_split i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
  · rcases fin_split i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
  · simp
  · rcases fin_split i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
  · rcases fin_split i with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp

/-- Both components of `decoupledAlphaPRK T α` share the exact same Butcher matrix. -/
theorem decoupledAlphaPRK_pos_matrix_eq_mom {s : ℕ} (T : ButcherTableau s) (α : ℝ) :
    (decoupledAlphaPRK T α).pos.matrix = (decoupledAlphaPRK T α).mom.matrix := by
  rw [decoupledAlphaPRK_pos_matrix, decoupledAlphaPRK_mom_matrix]

/-- Both components of `decoupledAlphaPRK T α` share the exact same stage nodes. -/
theorem decoupledAlphaPRK_pos_nodes_eq_mom {s : ℕ} (T : ButcherTableau s) (α : ℝ) :
    (decoupledAlphaPRK T α).pos.nodes = (decoupledAlphaPRK T α).mom.nodes := by
  rw [decoupledAlphaPRK_def]

/-- Stage fixed-point equivalence and exact output agreement between `decoupledAlphaPRK T α` and
`decoupledStep α` on the independent stage runs of `T` and `T.symmAdjoint` on `Fin s`. -/
theorem decoupledAlphaPRK_stage_iff {s : ℕ} {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (T : ButcherTableau s) (α : ℝ) (F : P × Q → P × Q) (h : ℝ)
    (z₀ : P × Q) (Y : Fin (s + s) → P × Q) :
    ((decoupledAlphaPRK T α).IsStageSolution F h z₀ Y ↔
        T.IsStageSolution F h z₀ (fun i ↦ Y (Fin.castAdd s i)) ∧
        T.symmAdjoint.IsStageSolution F h z₀ (fun i ↦ Y (Fin.natAdd s i))) ∧
      (decoupledAlphaPRK T α).stageOut F h z₀ Y =
        decoupledStep α (T.stageOut F h z₀ (fun i ↦ Y (Fin.castAdd s i)))
          (T.symmAdjoint.stageOut F h z₀ (fun i ↦ Y (Fin.natAdd s i))) := by
  constructor
  · rw [PartitionedButcherTableau.isStageSolution_iff, Fin.forall_fin_add,
      isStageSolution_iff_forall, isStageSolution_iff_forall]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
    · rw [Prod.ext_iff, Prod.ext_iff]
      simp only [PartitionedButcherTableau.stageMap_fst, PartitionedButcherTableau.stageMap_snd,
        decoupledAlphaPRK_pos_matrix, decoupledAlphaPRK_mom_matrix, Fin.sum_univ_add,
        Fin.natAdd_eq_addNat, blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_addNat,
        zero_smul, Finset.sum_const_zero, add_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, eq_comm]
    · rw [Prod.ext_iff, Prod.ext_iff]
      simp only [PartitionedButcherTableau.stageMap_fst, PartitionedButcherTableau.stageMap_snd,
        decoupledAlphaPRK_pos_matrix, decoupledAlphaPRK_mom_matrix, Fin.sum_univ_add,
        Fin.natAdd_eq_addNat, blockDiagMatrix_addNat_castAdd, blockDiagMatrix_addNat_addNat,
        zero_smul, Finset.sum_const_zero, zero_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, symmAdjoint_matrix_apply, eq_comm]
  · ext
    · simp only [PartitionedButcherTableau.stageOut_fst, Fin.sum_univ_add, Fin.natAdd_eq_addNat,
        decoupledAlphaPRK_pos_weights_castAdd, decoupledAlphaPRK_pos_weights_addNat, zero_smul,
        Finset.sum_const_zero, add_zero, decoupledStep_fst, stageOut_apply, Prod.fst_add,
        Prod.smul_fst, Prod.fst_sum]
    · simp only [PartitionedButcherTableau.stageOut_snd, Fin.sum_univ_add, Fin.natAdd_eq_addNat,
        decoupledAlphaPRK_mom_weights_castAdd, decoupledAlphaPRK_mom_weights_addNat,
        decoupledStep_snd, stageOut_apply, Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
      simp only [← smul_smul, ← Finset.smul_sum, smul_add]
      rw [smul_comm h (1 - α), smul_comm h α]
      module

end DecoupledAlphaPRK

/-! ### 2. Classical Order Preservation under Symmetric Adjoint and `decoupledAlphaPRK` -/

section OrderPreservation

/-- Taking the symmetric adjoint preserves order-1 Butcher consistency unconditionally. -/
theorem symmAdjoint_isOrderOne {s : ℕ} {T : ButcherTableau s} (h1 : T.IsOrderOne) :
    T.symmAdjoint.IsOrderOne := by
  rw [isOrderOne_iff] at h1 ⊢
  simp only [symmAdjoint_weights_apply, h1]

/-- Taking the symmetric adjoint preserves order-2 Butcher conditions unconditionally. -/
theorem symmAdjoint_isOrderTwo {s : ℕ} {T : ButcherTableau s} (h2 : T.IsOrderTwo) :
    T.symmAdjoint.IsOrderTwo := by
  rw [isOrderTwo_iff] at h2 ⊢
  refine ⟨symmAdjoint_isOrderOne h2.1, ?_⟩
  have hsum : (∑ i : Fin s, T.weights i * (1 - T.nodes i)) =
      (∑ i : Fin s, T.weights i) - ∑ i : Fin s, T.weights i * T.nodes i := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  simp only [symmAdjoint_weights_apply, symmAdjoint_nodes_apply]
  rw [hsum, isOrderOne_iff.mp h2.1, h2.2]
  norm_num

/-- Taking the symmetric adjoint preserves order-3 Butcher conditions whenever `T` is
node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem symmAdjoint_isOrderThree {s : ℕ} {T : ButcherTableau s}
    (hnc : T.IsNodeConsistent) (h3 : T.IsOrderThree) : T.symmAdjoint.IsOrderThree := by
  rw [isOrderThree_iff] at h3 ⊢
  refine ⟨symmAdjoint_isOrderTwo h3.1, ?_, ?_⟩
  · have h1 := isOrderOne_iff.mp h3.1.1
    have h2 := (isOrderTwo_iff.mp h3.1).2
    have hsum : (∑ i : Fin s, T.weights i * (1 - T.nodes i) ^ 2) =
        (∑ i : Fin s, T.weights i) - 2 * (∑ i : Fin s, T.weights i * T.nodes i) +
          ∑ i : Fin s, T.weights i * T.nodes i ^ 2 := by
      have hterm : ∀ i : Fin s, T.weights i * (1 - T.nodes i) ^ 2 =
          T.weights i - 2 * (T.weights i * T.nodes i) + T.weights i * T.nodes i ^ 2 :=
        fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [symmAdjoint_weights_apply, symmAdjoint_nodes_apply]
    rw [hsum, h1, h2, h3.2.1]
    norm_num
  · have h1 := isOrderOne_iff.mp h3.1.1
    have h2 := (isOrderTwo_iff.mp h3.1).2
    have h2star : (∑ j : Fin s, T.weights j * (1 - T.nodes j)) = 1 / 2 := by
      have hsym2 := symmAdjoint_isOrderTwo h3.1
      simpa [symmAdjoint_weights_apply, symmAdjoint_nodes_apply] using (isOrderTwo_iff.mp hsym2).2
    have hterm : ∀ i j : Fin s, T.weights i * (T.weights j - T.matrix i j) * (1 - T.nodes j) =
        T.weights i * (T.weights j * (1 - T.nodes j)) - T.weights i * T.matrix i j +
          T.weights i * T.matrix i j * T.nodes j := fun i j ↦ by ring
    simp only [symmAdjoint_weights_apply, symmAdjoint_matrix_apply, symmAdjoint_nodes_apply]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hfirst : (∑ i : Fin s, T.weights i * ∑ j : Fin s, T.weights j * (1 - T.nodes j)) =
        1 / 2 := by
      rw [← Finset.sum_mul, h1, h2star, one_mul]
    have hrow : (∑ i : Fin s, T.weights i * ∑ j : Fin s, T.matrix i j) = 1 / 2 := by
      have hr : ∀ i : Fin s, T.weights i * ∑ j : Fin s, T.matrix i j =
          T.weights i * T.nodes i := fun i ↦ by rw [isNodeConsistent_iff.mp hnc i]
      simp_rw [hr, h2]
    rw [hfirst, hrow, h3.2.2]
    norm_num

/-- Node consistency of `decoupledAlphaPRK T α` on both position and momentum tableaus when `T`
is node-consistent and order-1 consistent. -/
theorem decoupledAlphaPRK_isNodeConsistent {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (hnc : T.IsNodeConsistent) (h1 : T.IsOrderOne) :
    (decoupledAlphaPRK T α).pos.IsNodeConsistent ∧
      (decoupledAlphaPRK T α).mom.IsNodeConsistent := by
  have hnc_adj := hnc.symmAdjoint h1
  have hpos : (decoupledAlphaPRK T α).pos.IsNodeConsistent := by
    rw [isNodeConsistent_iff, Fin.forall_fin_add]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [Fin.sum_univ_add, Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_nodes_castAdd,
        decoupledAlphaPRK_pos_matrix, blockDiagMatrix_castAdd_castAdd,
        blockDiagMatrix_castAdd_addNat, Finset.sum_const_zero, add_zero]
      exact isNodeConsistent_iff.mp hnc i
    · simp only [Fin.sum_univ_add, Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_nodes_addNat,
        decoupledAlphaPRK_pos_matrix, blockDiagMatrix_addNat_castAdd,
        blockDiagMatrix_addNat_addNat, Finset.sum_const_zero, zero_add]
      exact isNodeConsistent_iff.mp hnc_adj i
  refine ⟨hpos, ?_⟩
  rw [isNodeConsistent_iff]
  intro i
  rw [← decoupledAlphaPRK_pos_nodes_eq_mom, ← decoupledAlphaPRK_pos_matrix_eq_mom]
  exact isNodeConsistent_iff.mp hpos i

/-- Position component of `decoupledAlphaPRK T α` preserves order 1 for every `α : ℝ`. -/
theorem decoupledAlphaPRK_pos_isOrderOne {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (h1 : T.IsOrderOne) : (decoupledAlphaPRK T α).pos.IsOrderOne := by
  rw [isOrderOne_iff, Fin.sum_univ_add]
  simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_weights_castAdd,
    decoupledAlphaPRK_pos_weights_addNat, Finset.sum_const_zero, add_zero]
  exact isOrderOne_iff.mp h1

/-- Position component of `decoupledAlphaPRK T α` preserves order 2 for every `α : ℝ`. -/
theorem decoupledAlphaPRK_pos_isOrderTwo {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (h2 : T.IsOrderTwo) : (decoupledAlphaPRK T α).pos.IsOrderTwo := by
  rw [isOrderTwo_iff]
  refine ⟨decoupledAlphaPRK_pos_isOrderOne α h2.1, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_weights_castAdd,
    decoupledAlphaPRK_pos_nodes_castAdd, decoupledAlphaPRK_pos_weights_addNat, zero_mul,
    Finset.sum_const_zero, add_zero]
  exact (isOrderTwo_iff.mp h2).2

/-- Position component of `decoupledAlphaPRK T α` preserves order 3 for every `α : ℝ`. -/
theorem decoupledAlphaPRK_pos_isOrderThree {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (h3 : T.IsOrderThree) : (decoupledAlphaPRK T α).pos.IsOrderThree := by
  rw [isOrderThree_iff]
  refine ⟨decoupledAlphaPRK_pos_isOrderTwo α h3.1, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_weights_castAdd,
      decoupledAlphaPRK_pos_nodes_castAdd, decoupledAlphaPRK_pos_weights_addNat, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact (isOrderThree_iff.mp h3).2.1
  · rw [Fin.sum_univ_add]
    simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_weights_addNat, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hinner : ∀ i : Fin s,
        (∑ j : Fin (s + s), (decoupledAlphaPRK T α).pos.weights (Fin.castAdd s i) *
            (decoupledAlphaPRK T α).pos.matrix (Fin.castAdd s i) j *
            (decoupledAlphaPRK T α).pos.nodes j) =
          ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j := fun i ↦ by
      rw [Fin.sum_univ_add]
      simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_pos_weights_castAdd,
        decoupledAlphaPRK_pos_matrix, decoupledAlphaPRK_pos_nodes_castAdd,
        blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_addNat, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    simp_rw [hinner]
    exact (isOrderThree_iff.mp h3).2.2

/-- Momentum component of `decoupledAlphaPRK T α` preserves order 1 for every `α : ℝ`. -/
theorem decoupledAlphaPRK_mom_isOrderOne {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (h1 : T.IsOrderOne) : (decoupledAlphaPRK T α).mom.IsOrderOne := by
  rw [isOrderOne_iff, Fin.sum_univ_add]
  simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_mom_weights_castAdd,
    decoupledAlphaPRK_mom_weights_addNat, ← Finset.mul_sum, symmAdjoint_weights_apply,
    isOrderOne_iff.mp h1, mul_one]
  ring

/-- Momentum component of `decoupledAlphaPRK T α` preserves order 2 for every `α : ℝ`. -/
theorem decoupledAlphaPRK_mom_isOrderTwo {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (h2 : T.IsOrderTwo) : (decoupledAlphaPRK T α).mom.IsOrderTwo := by
  rw [isOrderTwo_iff]
  refine ⟨decoupledAlphaPRK_mom_isOrderOne α h2.1, ?_⟩
  have h2star := (isOrderTwo_iff.mp (symmAdjoint_isOrderTwo h2)).2
  rw [Fin.sum_univ_add]
  simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_mom_weights_castAdd,
    decoupledAlphaPRK_mom_nodes_castAdd, decoupledAlphaPRK_mom_weights_addNat,
    decoupledAlphaPRK_mom_nodes_addNat, mul_assoc, ← Finset.mul_sum]
  rw [(isOrderTwo_iff.mp h2).2, h2star]
  ring

/-- Momentum component of `decoupledAlphaPRK T α` preserves order 3 for every `α : ℝ` whenever `T`
is node-consistent. -/
theorem decoupledAlphaPRK_mom_isOrderThree {s : ℕ} {T : ButcherTableau s} (α : ℝ)
    (hnc : T.IsNodeConsistent) (h3 : T.IsOrderThree) :
    (decoupledAlphaPRK T α).mom.IsOrderThree := by
  rw [isOrderThree_iff]
  have h3star := symmAdjoint_isOrderThree hnc h3
  refine ⟨decoupledAlphaPRK_mom_isOrderTwo α h3.1, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_mom_weights_castAdd,
      decoupledAlphaPRK_mom_nodes_castAdd, decoupledAlphaPRK_mom_weights_addNat,
      decoupledAlphaPRK_mom_nodes_addNat, mul_assoc, ← Finset.mul_sum]
    rw [(isOrderThree_iff.mp h3).2.1, (isOrderThree_iff.mp h3star).2.1]
    ring
  · rw [Fin.sum_univ_add]
    have hc : ∀ i : Fin s,
        (∑ j : Fin (s + s), (decoupledAlphaPRK T α).mom.weights (Fin.castAdd s i) *
            (decoupledAlphaPRK T α).mom.matrix (Fin.castAdd s i) j *
            (decoupledAlphaPRK T α).mom.nodes j) =
          (1 - α) * ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j := fun i ↦ by
      rw [Fin.sum_univ_add]
      simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_mom_weights_castAdd,
        decoupledAlphaPRK_mom_matrix, decoupledAlphaPRK_mom_nodes_castAdd,
        blockDiagMatrix_castAdd_castAdd, blockDiagMatrix_castAdd_addNat, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, mul_assoc, ← Finset.mul_sum]
    have hn : ∀ i : Fin s,
        (∑ j : Fin (s + s), (decoupledAlphaPRK T α).mom.weights (i.addNat s) *
            (decoupledAlphaPRK T α).mom.matrix (i.addNat s) j *
            (decoupledAlphaPRK T α).mom.nodes j) =
          α * ∑ j : Fin s,
            T.symmAdjoint.weights i * T.symmAdjoint.matrix i j * T.symmAdjoint.nodes j :=
      fun i ↦ by
        rw [Fin.sum_univ_add]
        simp only [Fin.natAdd_eq_addNat, decoupledAlphaPRK_mom_weights_addNat,
          decoupledAlphaPRK_mom_matrix, decoupledAlphaPRK_mom_nodes_addNat,
          blockDiagMatrix_addNat_castAdd, blockDiagMatrix_addNat_addNat, mul_zero, zero_mul,
          Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum]
    simp_rw [Fin.natAdd_eq_addNat, hc, hn, ← Finset.mul_sum]
    rw [(isOrderThree_iff.mp h3).2.2, (isOrderThree_iff.mp h3star).2.2]
    ring

end OrderPreservation

end Papers.arxiv_2602_08094
