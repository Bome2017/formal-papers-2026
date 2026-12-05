module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.Defs
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Set Partitioning `(SP)`, `(MP)`/`(RMP)`/`(DRMP)` Duality, and Column Generation Optimality

Linear and binary integer programming formulations `(SP)`, `(MP)`, `(RMP)`, and `(DRMP)`,
upper-bound redundancy $\lambda_C \le 1$, strong LP duality, and the Column Generation Optimality
Theorem from Section 1, Section 2,
and Section 5 of Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, and Edward
Lam, *"A Numerically-safe Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition
Problem"*, `arXiv:2607.15837v1`, formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_15837.mpMatrix`, `rmpMatrix`, `cyclePartitionIndicator`,
  `IsSPBinaryFeasible`, `spBinarySupport`, `cyclePartitionEquivSPBinary`.
- `Papers.arxiv_2607_15837.le_one_of_isPrimalFeasible_rmpMatrix`,
  `le_one_of_isPrimalFeasible_mpMatrix`, `isPrimalFeasible_mpMatrix_and_le_one_iff`.
- `Papers.arxiv_2607_15837.dualSlack_mpMatrix_apply`, `dualSlack_rmpMatrix_apply`,
  `isDualFeasible_rmpMatrix_iff`, `isDualFeasible_mpMatrix_iff`,
  `dualObj_le_card_of_isCyclePartition`.
- `Papers.arxiv_2607_15837.exists_rmp_primal_dual_optimal`, `exists_mp_primal_dual_optimal`,
  `column_generation_optimality`, `column_generation_optimality_of_rmp_optimal`,
  `not_isDualFeasible_mpMatrix_of_neg_reducedCost`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- `\label{prob:imp}` (`(SP)`, lines 163–173): `mpMatrix`, `cyclePartitionIndicator`,
  `IsSPBinaryFeasible`, `spBinarySupport`, `cyclePartitionEquivSPBinary`.
- `\label{sec:labeling}`, `\label{prob:pp}` (lines 227–245): `rmpMatrix`,
  `le_one_of_isPrimalFeasible_mpMatrix`, `le_one_of_isPrimalFeasible_rmpMatrix`,
  `isPrimalFeasible_mpMatrix_and_le_one_iff`, `exists_mp_primal_dual_optimal`,
  `column_generation_optimality`, `column_generation_optimality_of_rmp_optimal`.
- `\label{prob:drmp}` (`(DRMP)`, lines 686–692): `isDualFeasible_rmpMatrix_iff`,
  `exists_rmp_primal_dual_optimal`.

## Formalization notes

None in the `(SP)` / `(MP)` / `(RMP)` / `(DRMP)` master problem formulations.
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix

/-! ### 1. Master / Restricted Master Matrices and Binary `(SP)` Equivalence -/

section MasterMatricesAndSP
variable {V : Type*} [DecidableEq V]

/-- Full master incidence matrix `mpMatrix G t q : Matrix V (FeasibleCycle G t q) ℝ`. -/
def mpMatrix (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) :
    Matrix V (FeasibleCycle G t q) ℝ := Matrix.of fun i C ↦ cycleIncidence i C.1

lemma mpMatrix_def (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) :
    mpMatrix G t q = Matrix.of (fun i C ↦ cycleIncidence i C.1) := by rfl

@[simp, grind =] lemma mpMatrix_apply (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ) (i : V)
    (C : FeasibleCycle G t q) : mpMatrix G t q i C = cycleIncidence i C.1 := by rfl

/-- Restricted master incidence matrix `rmpMatrix Ω' : Matrix V Ω' ℝ` on column subset `Ω'`. -/
def rmpMatrix {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) : Matrix V Ω' ℝ :=
  Matrix.of fun i C ↦ cycleIncidence i C.1.1

lemma rmpMatrix_def {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) :
    rmpMatrix Ω' = Matrix.of (fun i C ↦ cycleIncidence i C.1.1) := by rfl

@[simp, grind =] lemma rmpMatrix_apply {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (i : V) (C : Ω') :
    rmpMatrix Ω' i C = cycleIncidence i C.1.1 := by rfl

/-- Binary indicator vector $\lambda^P \in \{0, 1\}^\Omega$ of a finite cycle family `P`. -/
def cyclePartitionIndicator {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (P : Finset (FeasibleCycle G t q)) : FeasibleCycle G t q → ℝ :=
  fun C ↦ if C ∈ P then 1 else 0

lemma cyclePartitionIndicator_def {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (P : Finset (FeasibleCycle G t q)) :
    cyclePartitionIndicator P = fun C ↦ if C ∈ P then 1 else 0 := by rfl

@[simp, grind =] lemma cyclePartitionIndicator_apply {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (P : Finset (FeasibleCycle G t q)) (C : FeasibleCycle G t q) :
    cyclePartitionIndicator P C = if C ∈ P then 1 else 0 := by rfl

/-- Binary Set Partitioning `(SP)` feasibility on $\Omega$. -/
def IsSPBinaryFeasible [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (x : FeasibleCycle G t q → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
    ∀ C : FeasibleCycle G t q, x C = 0 ∨ x C = 1

lemma isSPBinaryFeasible_def [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (x : FeasibleCycle G t q → ℝ) : IsSPBinaryFeasible G t q x =
      (LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
        ∀ C : FeasibleCycle G t q, x C = 0 ∨ x C = 1) := by rfl

@[simp, grind =] lemma isSPBinaryFeasible_iff [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {x : FeasibleCycle G t q → ℝ} : IsSPBinaryFeasible G t q x ↔
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧
        ∀ C : FeasibleCycle G t q, x C = 0 ∨ x C = 1 := by rfl

/-- Active cycle set $\{C \in \Omega : x_C = 1\}$ of a binary `(SP)` vector `x`. -/
noncomputable def spBinarySupport [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (x : FeasibleCycle G t q → ℝ) : Finset (FeasibleCycle G t q) :=
  @Finset.filter _ (fun C ↦ x C = 1) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_spBinarySupport_iff [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {x : FeasibleCycle G t q → ℝ} {C : FeasibleCycle G t q} :
    C ∈ spBinarySupport x ↔ x C = 1 := by
  simp [spBinarySupport]

/-- The `(SP)` objective `(fun _ ↦ 1) ⬝ᵥ cyclePartitionIndicator P` equals `(P.card : ℝ)`. -/
theorem dotProduct_one_cyclePartitionIndicator [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} (P : Finset (FeasibleCycle G t q)) :
    (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ cyclePartitionIndicator P = (P.card : ℝ) := by
  simp [dotProduct, cyclePartitionIndicator_apply]

/-- Every combinatorial cycle partition `P` induces a binary `(SP)` feasible vector. -/
theorem isSPBinaryFeasible_cyclePartitionIndicator [Fintype V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P) :
    IsSPBinaryFeasible G t q (cyclePartitionIndicator P) := by
  rw [isSPBinaryFeasible_iff, LinearProgramming.isPrimalFeasible_iff]
  refine ⟨⟨funext fun i ↦ ?_, fun C ↦ ?_⟩, fun C ↦ ?_⟩
  · obtain ⟨C₀, ⟨hC₀P, hiC₀⟩, huniq⟩ := isCyclePartition_iff_existsUnique.mp hP i
    have hsum : (mpMatrix G t q *ᵥ cyclePartitionIndicator P) i =
        ∑ C : FeasibleCycle G t q, if C ∈ P ∧ i ∈ C.1.nodes then (1 : ℝ) else 0 := by
      simp only [Matrix.mulVec, dotProduct, mpMatrix_apply, cycleIncidence_apply,
        cyclePartitionIndicator_apply]
      refine Finset.sum_congr rfl fun C _ ↦ ?_; split_ifs <;> simp_all
    rw [hsum, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun C : FeasibleCycle G t q ↦ C ∈ P ∧ i ∈ C.1.nodes) =
        {C₀} := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hC ↦ huniq C hC, fun hC ↦ hC ▸ ⟨hC₀P, hiC₀⟩⟩
    rw [hcard, Finset.card_singleton, Nat.cast_one]
  · rw [cyclePartitionIndicator_apply]; split_ifs <;> norm_num
  · rw [cyclePartitionIndicator_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Every binary `(SP)` feasible vector `x` has a combinatorial cycle partition as its support,
with matching objective value `((spBinarySupport x).card : ℝ) = (fun _ ↦ 1) ⬝ᵥ x`. -/
theorem isCyclePartition_spBinarySupport [Fintype V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {x : FeasibleCycle G t q → ℝ} (hx : IsSPBinaryFeasible G t q x) :
    IsCyclePartition (spBinarySupport x) ∧
      cyclePartitionIndicator (spBinarySupport x) = x ∧
      ((spBinarySupport x).card : ℝ) = (fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by
  have hind : cyclePartitionIndicator (spBinarySupport x) = x := by
    obtain ⟨_, hbin⟩ := isSPBinaryFeasible_iff.mp hx
    ext C
    rw [cyclePartitionIndicator_apply]
    split_ifs with hmem
    · exact (mem_spBinarySupport_iff.mp hmem).symm
    · rcases hbin C with h0 | h1
      · exact h0.symm
      · exact absurd (mem_spBinarySupport_iff.mpr h1) hmem
  refine ⟨isCyclePartition_iff_existsUnique.mpr fun i ↦ ?_, hind, ?_⟩
  · obtain ⟨⟨hmul, _⟩, _⟩ := isSPBinaryFeasible_iff.mp hx
    have hi := congrFun hmul i; rw [← hind] at hi
    have hsum : (mpMatrix G t q *ᵥ cyclePartitionIndicator (spBinarySupport x)) i =
        ((Finset.univ.filter fun C : FeasibleCycle G t q ↦
            C ∈ spBinarySupport x ∧ i ∈ C.1.nodes).card : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, mpMatrix_apply, cycleIncidence_apply,
        cyclePartitionIndicator_apply]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun C _ ↦ ?_; split_ifs <;> simp_all
    rw [hsum] at hi
    obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp (by exact_mod_cast hi)
    have hmem0 : C₀ ∈ spBinarySupport x ∧ i ∈ C₀.1.nodes := by
      have hm : C₀ ∈ ({C₀} : Finset _) := Finset.mem_singleton_self C₀
      rw [← hC₀, Finset.mem_filter] at hm; exact hm.2
    refine ⟨C₀, hmem0, fun C hC ↦ ?_⟩
    have hm : C ∈ Finset.univ.filter (fun C' ↦ C' ∈ spBinarySupport x ∧ i ∈ C'.1.nodes) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩
    rwa [hC₀, Finset.mem_singleton] at hm
  · rw [← dotProduct_one_cyclePartitionIndicator, hind]

private lemma spBinarySupport_cyclePartitionIndicator [Fintype V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} (P : Finset (FeasibleCycle G t q)) :
    spBinarySupport (cyclePartitionIndicator P) = P := by
  ext C
  rw [mem_spBinarySupport_iff, cyclePartitionIndicator_apply]
  split_ifs with hC
  · simp [hC]
  · simp [hC]

private lemma cyclePartitionIndicator_spBinarySupport [Fintype V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {x : FeasibleCycle G t q → ℝ}
    (hx : IsSPBinaryFeasible G t q x) :
    cyclePartitionIndicator (spBinarySupport x) = x := by
  obtain ⟨_, hbin⟩ := isSPBinaryFeasible_iff.mp hx
  ext C
  rw [cyclePartitionIndicator_apply]
  split_ifs with hmem
  · exact (mem_spBinarySupport_iff.mp hmem).symm
  · rcases hbin C with h0 | h1
    · exact h0.symm
    · exact absurd (mem_spBinarySupport_iff.mpr h1) hmem

private lemma cyclePartitionEquivSPBinary_right_inv [Fintype V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ}
    (x : {x : FeasibleCycle G t q → ℝ // IsSPBinaryFeasible G t q x}) :
    (⟨cyclePartitionIndicator (spBinarySupport x.1),
        isSPBinaryFeasible_cyclePartitionIndicator (isCyclePartition_spBinarySupport x.2).1⟩ :
      {x : FeasibleCycle G t q → ℝ // IsSPBinaryFeasible G t q x}) = x := by
  cases x with
  | mk x hx =>
    congr 1
    exact cyclePartitionIndicator_spBinarySupport hx

/-- Exact bijection between combinatorial cycle partitions and binary `(SP)` feasible vectors. -/
noncomputable def cyclePartitionEquivSPBinary [Fintype V] (G : SimpleGraph V) (t : V → V → ℝ)
    (q : V → ℝ) :
    {P : Finset (FeasibleCycle G t q) // IsCyclePartition P} ≃
      {x : FeasibleCycle G t q → ℝ // IsSPBinaryFeasible G t q x} where
  toFun P := ⟨cyclePartitionIndicator P.1, isSPBinaryFeasible_cyclePartitionIndicator P.2⟩
  invFun x := ⟨spBinarySupport x.1, (isCyclePartition_spBinarySupport x.2).1⟩
  left_inv P := Subtype.ext (spBinarySupport_cyclePartitionIndicator P.1)
  right_inv x := cyclePartitionEquivSPBinary_right_inv x

end MasterMatricesAndSP

/-! ### 2. `(MP)`, `(RMP)`, `(DRMP)`, Upper-Bound Redundancy, Strong Duality & Column Generation -/

section RMPGeneral
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}

/-- **Upper-bound redundancy on `(RMP)`**: every primal-feasible vector `x : Ω' → ℝ` for
`rmpMatrix Ω'` automatically satisfies `x C ≤ 1` for every column `C : Ω'`. -/
theorem le_one_of_isPrimalFeasible_rmpMatrix {Ω' : Finset (FeasibleCycle G t q)} {x : Ω' → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x) (C : Ω') :
    x C ≤ 1 := by
  obtain ⟨i, hi⟩ := C.1.1.nodes_nonempty
  have hrow := congrFun hx.mulVec_eq i
  have hsingle : x C = rmpMatrix Ω' i C * x C := by
    rw [rmpMatrix_apply, cycleIncidence_of_mem hi, one_mul]
  rw [hsingle, ← hrow, Matrix.mulVec, dotProduct]
  exact Finset.single_le_sum
    (fun C' _ ↦ mul_nonneg (cycleIncidence_nonneg i C'.1.1) (hx.nonneg C')) (Finset.mem_univ C)

/-- Zero-extension of an `(RMP)` column vector `x : Ω' → ℝ` to all of `FeasibleCycle G t q`. -/
def extendColumns (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) :
    FeasibleCycle G t q → ℝ := fun C ↦ if h : C ∈ Ω' then x ⟨C, h⟩ else 0

lemma extendColumns_def (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) :
    extendColumns Ω' x = fun C ↦ if h : C ∈ Ω' then x ⟨C, h⟩ else 0 := by rfl

@[simp, grind =] lemma extendColumns_apply_of_mem (Ω' : Finset (FeasibleCycle G t q))
    (x : Ω' → ℝ) {C : FeasibleCycle G t q} (hC : C ∈ Ω') :
    extendColumns Ω' x C = x ⟨C, hC⟩ := by simp [extendColumns_def, hC]

@[simp, grind =] lemma extendColumns_apply_of_notMem (Ω' : Finset (FeasibleCycle G t q))
    (x : Ω' → ℝ) {C : FeasibleCycle G t q} (hC : C ∉ Ω') :
    extendColumns Ω' x C = 0 := by simp [extendColumns_def, hC]

end RMPGeneral

section MasterAndColumnGeneration
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t : V → V → ℝ} {q : V → ℝ}

/-- **Upper-bound redundancy on `(MP)`**: every primal-feasible vector `x` for `mpMatrix G t q`
automatically satisfies `x C ≤ 1` for every `C : FeasibleCycle G t q`. -/
theorem le_one_of_isPrimalFeasible_mpMatrix {x : FeasibleCycle G t q → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x)
    (C : FeasibleCycle G t q) : x C ≤ 1 := by
  obtain ⟨i, hi⟩ := C.1.nodes_nonempty
  have hrow := congrFun hx.mulVec_eq i
  have hsingle : x C = mpMatrix G t q i C * x C := by
    rw [mpMatrix_apply, cycleIncidence_of_mem hi, one_mul]
  rw [hsingle, ← hrow, Matrix.mulVec, dotProduct]
  exact Finset.single_le_sum
    (fun C' _ ↦ mul_nonneg (cycleIncidence_nonneg i C'.1) (hx.nonneg C')) (Finset.mem_univ C)

/-- Removing the explicit upper bounds `x C ≤ 1` leaves the `(MP)` feasible region unchanged. -/
theorem isPrimalFeasible_mpMatrix_and_le_one_iff {x : FeasibleCycle G t q → ℝ} :
    (LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x ∧ ∀ C, x C ≤ 1) ↔
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x :=
  ⟨And.left, fun hx ↦ ⟨hx, le_one_of_isPrimalFeasible_mpMatrix hx⟩⟩

/-- Dual slack of `(MP)` at column `C` equals `reducedCost π C.1`. -/
@[grind =] theorem dualSlack_mpMatrix_apply (π : V → ℝ) (C : FeasibleCycle G t q) :
    LinearProgramming.dualSlack (mpMatrix G t q) (fun _ ↦ 1) π C = reducedCost π C.1 := by
  rw [LinearProgramming.dualSlack_apply, reducedCost_eq_one_sub_sum_incidence]
  simp [Matrix.mulVec, dotProduct]

/-- Dual slack of `(RMP)` at column `C : Ω'` equals `reducedCost π C.1.1`. -/
@[grind =] theorem dualSlack_rmpMatrix_apply (Ω' : Finset (FeasibleCycle G t q))
    (π : V → ℝ) (C : Ω') :
    LinearProgramming.dualSlack (rmpMatrix Ω') (fun _ ↦ 1) π C = reducedCost π C.1.1 := by
  rw [LinearProgramming.dualSlack_apply, reducedCost_eq_one_sub_sum_incidence]
  simp [Matrix.mulVec, dotProduct]

/-- Dual feasibility for `(DRMP)` on `Ω'` iff `∑ i ∈ C.1.nodes, π i ≤ 1` for all `C ∈ Ω'`. -/
theorem isDualFeasible_rmpMatrix_iff {Ω' : Finset (FeasibleCycle G t q)} {π : V → ℝ} :
    LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π ↔
      ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π i ≤ 1 := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  refine ⟨fun h C hC ↦ ?_, fun h ⟨C, hC⟩ ↦ ?_⟩
  · have h0 := h ⟨C, hC⟩; rwa [dualSlack_rmpMatrix_apply, reducedCost_apply, sub_nonneg] at h0
  · rw [dualSlack_rmpMatrix_apply, reducedCost_apply, sub_nonneg]; exact h C hC

/-- Dual feasibility for `(DRMP)` on `Ω'` iff `0 ≤ reducedCost π C.1` for all `C ∈ Ω'`. -/
theorem isDualFeasible_rmpMatrix_iff_reducedCost_nonneg {Ω' : Finset (FeasibleCycle G t q)}
    {π : V → ℝ} :
    LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π ↔
      ∀ C ∈ Ω', 0 ≤ reducedCost π C.1 := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  refine ⟨fun h C hC ↦ ?_, fun h ⟨C, hC⟩ ↦ ?_⟩
  · have h0 := h ⟨C, hC⟩; rwa [dualSlack_rmpMatrix_apply] at h0
  · rw [dualSlack_rmpMatrix_apply]; exact h C hC

/-- Dual feasibility for `(MP)` iff `∑ i ∈ C.1.nodes, π i ≤ 1` for all `C ∈ Ω`. -/
theorem isDualFeasible_mpMatrix_iff {π : V → ℝ} :
    LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π ↔
      ∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π i ≤ 1 := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  exact forall_congr' fun C ↦ by rw [dualSlack_mpMatrix_apply, reducedCost_apply, sub_nonneg]

/-- Dual feasibility for `(MP)` iff `0 ≤ reducedCost π C.1` for all `C ∈ Ω`. -/
theorem isDualFeasible_mpMatrix_iff_reducedCost_nonneg {π : V → ℝ} :
    LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π ↔
      ∀ C : FeasibleCycle G t q, 0 ≤ reducedCost π C.1 := by
  rw [LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
  exact forall_congr' fun C ↦ by rw [dualSlack_mpMatrix_apply]

/-- Zero dual vector `π = 0` is dual-feasible for `(MP)` and for every `(DRMP)`. -/
theorem isDualFeasible_mpMatrix_zero :
    LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) 0 := by
  rw [isDualFeasible_mpMatrix_iff]; intro _; simp

theorem isDualFeasible_rmpMatrix_zero (Ω' : Finset (FeasibleCycle G t q)) :
    LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) 0 := by
  rw [isDualFeasible_rmpMatrix_iff]; intro _ _; simp

/-- Any `(MP)`-dual-feasible vector `π` satisfies `∑ i, π i ≤ P.card` for every cycle partition. -/
theorem dualObj_le_card_of_isCyclePartition {π : V → ℝ}
    (hπ : LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π)
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P) :
    (∑ i : V, π i) ≤ (P.card : ℝ) := by
  have hwd := LinearProgramming.weak_duality (isSPBinaryFeasible_cyclePartitionIndicator hP).1 hπ
  rw [dotProduct_one_cyclePartitionIndicator] at hwd
  simpa [dotProduct] using hwd

/-- **Strong LP Duality for `(RMP)`**: whenever `(RMP)` is primal-feasible, there exists a
primal-dual optimal pair `(x, π)` for `(RMP)` with equal primal and dual objectives. -/
theorem exists_rmp_primal_dual_optimal {Ω' : Finset (FeasibleCycle G t q)}
    (hfeas : ∃ x : Ω' → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x) :
    ∃ (x : Ω' → ℝ) (π : V → ℝ),
      LinearProgramming.IsPrimalOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) x ∧
        LinearProgramming.IsDualOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) π ∧
        (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = (fun _ ↦ (1 : ℝ)) ⬝ᵥ π :=
  LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hfeas
    ⟨0, isDualFeasible_rmpMatrix_zero Ω'⟩

/-- **Existence of Primal-Dual Optimal `(MP)` Solutions**: when `∀ i, 0 < q i`, `(MP)` admits a
primal-optimal `x` and dual-optimal `π` with equal objective values. -/
theorem exists_mp_primal_dual_optimal (hq : ∀ i : V, 0 < q i) :
    ∃ (x : FeasibleCycle G t q → ℝ) (π : V → ℝ),
      LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) x ∧
        LinearProgramming.IsDualOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) π ∧
        (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = (fun _ ↦ (1 : ℝ)) ⬝ᵥ π := by
  obtain ⟨P, hP⟩ := exists_isCyclePartition G t hq
  exact LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
    ⟨cyclePartitionIndicator P, (isSPBinaryFeasible_cyclePartitionIndicator hP).1⟩
    ⟨0, isDualFeasible_mpMatrix_zero⟩

private lemma sum_mul_extendColumns (Ω' : Finset (FeasibleCycle G t q))
    (f : FeasibleCycle G t q → ℝ) (x : Ω' → ℝ) :
    (∑ C : FeasibleCycle G t q, f C * extendColumns Ω' x C) = ∑ C : Ω', f C.1 * x C := by
  rw [← Finset.sum_subset (Finset.subset_univ Ω') (fun C _ hC ↦ by
    rw [extendColumns_apply_of_notMem Ω' x hC, mul_zero])]
  rw [← Finset.sum_attach Ω']
  have hcongr : (∑ C ∈ Ω'.attach, f C.1 * extendColumns Ω' x C.1) =
      ∑ C ∈ Ω'.attach, f C.1 * x C :=
    Finset.sum_congr rfl fun ⟨C, hC⟩ _ ↦ by rw [extendColumns_apply_of_mem Ω' x hC]
  rw [hcongr, ← Finset.univ_eq_attach]

/-- Zero-extension preserves the primal LP objective `(fun _ ↦ 1) ⬝ᵥ x`. -/
theorem dotProduct_one_extendColumns (Ω' : Finset (FeasibleCycle G t q)) (x : Ω' → ℝ) :
    (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ extendColumns Ω' x =
      (fun _ : Ω' ↦ (1 : ℝ)) ⬝ᵥ x := by
  simpa only [dotProduct] using sum_mul_extendColumns Ω' (fun _ ↦ 1) x

/-- Zero-extension maps any `(RMP)` primal-feasible vector to an `(MP)` primal-feasible vector. -/
theorem isPrimalFeasible_extendColumns {Ω' : Finset (FeasibleCycle G t q)} {x : Ω' → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x) :
    LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) (extendColumns Ω' x) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun i ↦ ?_, fun C ↦ ?_⟩
  · simpa only [Matrix.mulVec, dotProduct, mpMatrix_apply, rmpMatrix_apply] using
      (sum_mul_extendColumns Ω' (fun C ↦ cycleIncidence i C.1) x).trans (congrFun hx.mulVec_eq i)
  · by_cases hC : C ∈ Ω'
    · rw [extendColumns_apply_of_mem Ω' x hC]; exact hx.nonneg ⟨C, hC⟩
    · rw [extendColumns_apply_of_notMem Ω' x hC]

/-- **Column Generation Optimality Theorem (Duality-Gap Form)**: if `x` is primal-feasible for
`(RMP)`, `π` is `(DRMP)`-feasible with zero `(RMP)` duality gap, and every column outside `Ω'`
has nonnegative reduced cost, then `(extendColumns Ω' x, π)` is primal-dual optimal for `(MP)`. -/
theorem column_generation_optimality {Ω' : Finset (FeasibleCycle G t q)} {x : Ω' → ℝ} {π : V → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x)
    (hπ : LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π)
    (hgap : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = (fun _ ↦ (1 : ℝ)) ⬝ᵥ π)
    (hpricing : ∀ C : FeasibleCycle G t q, C ∉ Ω' → 0 ≤ reducedCost π C.1) :
    LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1)
        (extendColumns Ω' x) ∧
      LinearProgramming.IsDualOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) π := by
  have hxMP := isPrimalFeasible_extendColumns hx
  have hπMP : LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π :=
    isDualFeasible_mpMatrix_iff_reducedCost_nonneg.mpr fun C ↦
      if hC : C ∈ Ω' then isDualFeasible_rmpMatrix_iff_reducedCost_nonneg.mp hπ C hC
      else hpricing C hC
  have hcs := (LinearProgramming.complementary_slackness_iff hxMP hπMP).mp
    ((dotProduct_one_extendColumns Ω' x).trans hgap)
  exact ⟨LinearProgramming.isPrimalOptimal_of_complementary_slackness hxMP hπMP hcs,
    LinearProgramming.isDualOptimal_of_complementary_slackness hxMP hπMP hcs⟩

/-- **Column Generation Optimality Theorem (`(RMP)` Optimal Form)**: if `(x, π)` is primal-dual
optimal for `(RMP)` and `∀ C ∉ Ω', 0 ≤ reducedCost π C.1`, then `(extendColumns Ω' x, π)` is
primal-dual optimal for `(MP)`. -/
theorem column_generation_optimality_of_rmp_optimal {Ω' : Finset (FeasibleCycle G t q)}
    {x : Ω' → ℝ} {π : V → ℝ}
    (hx : LinearProgramming.IsPrimalOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) x)
    (hπ : LinearProgramming.IsDualOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) π)
    (hpricing : ∀ C : FeasibleCycle G t q, C ∉ Ω' → 0 ≤ reducedCost π C.1) :
    LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1)
        (extendColumns Ω' x) ∧
      LinearProgramming.IsDualOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) π := by
  obtain ⟨π', hπ', heq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal hx
  have hgap : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = (fun _ ↦ (1 : ℝ)) ⬝ᵥ π := by
    rw [← heq]
    exact le_antisymm (hπ.dotProduct_le hπ'.isDualFeasible) (hπ'.dotProduct_le hπ.isDualFeasible)
  exact column_generation_optimality hx.isPrimalFeasible hπ.isDualFeasible hgap hpricing

/-- Any feasible cycle `C ∈ Ω` with `reducedCost π C.1 < 0` certifies `(MP)` dual infeasibility. -/
theorem not_isDualFeasible_mpMatrix_of_neg_reducedCost {π : V → ℝ} {C : FeasibleCycle G t q}
    (hneg : reducedCost π C.1 < 0) :
    ¬ LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π := by
  rw [isDualFeasible_mpMatrix_iff_reducedCost_nonneg]; intro hall; linarith [hall C]

end MasterAndColumnGeneration

end Papers.arxiv_2607_15837
