module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald, Allison
   Klingler, Gloria Wu, Jonad Pulaj, Haoze Wu, "Solution Space Partitioning for Extremal Set
   Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432, DOI:
   https://doi.org/10.34727/2026/isbn.978-3-85448-093-8_75. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jesse Looney, Jonah McDonald,
Allison Klingler, Gloria Wu, Jonad Pulaj, and Haoze Wu, "Solution Space Partitioning
for Extremal Set Theory", arXiv:2608.06432, https://arxiv.org/abs/2608.06432
(DOI: 10.34727/2026/isbn.978-3-85448-093-8_75).
Original paper copyright (c) 2026 the authors, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2608_06432/README.md.
-/

public import PaperLib.Combinatorics.SetFamily.DownsetMatching
public import Papers.arxiv_2608_06432.Calculus

/-!
# Integer Linear Programming Encoding and Leaf-Certificate Soundness for Chvátal's Conjecture

This module formalizes the integer linear programming (ILP) node oracle and partitioned certificate
framework (§4.3, §5.1, §6.2–6.3) for Chvátal's Conjecture over `Fin n`, building on the reduced
formulation $P_{\mathrm{red}}(n)$ of Eifler, Gleixner, and Pulaj (2022) with the serial
symmetry-breaking constraint `(7h)` omitted to preserve isomorphism invariance:

1. **Binary integer vectors and set-family indicators**: `Papers.arxiv_2608_06432.IsBinaryVec`,
   its characterization by integer box bounds `0 ≤ v i ∧ v i ≤ 1`, and support extraction
   `Papers.arxiv_2608_06432.chvatalILPSupport`.
2. **Reduced Chvátal ILP (`P_red \ {(7h)}`) and attained optimal value**:
   `Papers.arxiv_2608_06432.ChvatalILPFeasible` encoding constraints `(7b)`–`(7g)` and `(7i)` over
   `(x, y : Finset (Fin n) → ℤ)` and `z : ℤ`, equivalence between full subset monotonicity and
   adjacent single-element cover steps (`Papers.arxiv_2608_06432.chvatalILP_downset_iff_insert`,
   `Papers.arxiv_2608_06432.chvatalILPFeasible_iff_insert`), unconditional primal feasibility at
   `z = 2` (`Papers.arxiv_2608_06432.exists_chvatalILPFeasible_two`), attained integer optimal
   value `Papers.arxiv_2608_06432.chvatalILPOptVal`, and the generated family predicate
   `Papers.arxiv_2608_06432.chvatalILPPred`.
3. **Pointwise equivalence, equisatisfiability, isomorphism invariance, and small-`n` values**:
   pointwise equivalence `Papers.arxiv_2608_06432.chvatalILPPred_iff_chvatalPred` and
   equisatisfiability `Papers.arxiv_2608_06432.isSatisfiable_chvatalILPPred_iff_chvatalPred`
   proved under standard Lean axioms via `Finset.three_le_card_of_mem_of_sup_star_lt` and
   `Finset.sup_star_union_singletons_lt_of_sup_star_lt`, bridge to `Finset.HasChvatalStarBoundOn`
   for `[NeZero n]`, coordinate-permutation equivariance and
   `Papers.arxiv_2608_06432.isIsoInvariant_chvatalILPPred`, and unconditional exact optimal values
   `chvatalILPOptVal 0 = 0` and `chvatalILPOptVal n = 2` for `1 ≤ n ≤ 3`.
4. **Node-restricted ILP subproblems, initial `4`-set branching (`(7h)` recovery), and partitioned
   leaf-certificate soundness**: `Papers.arxiv_2608_06432.ChvatalNodeILPFeasible`, extended node
   optimal value `Papers.arxiv_2608_06432.chvatalNodeILPOptVal : ℕ∞`, equivalence with
   node-restricted family satisfaction
   (`Papers.arxiv_2608_06432.exists_chvatalNodeILPFeasible_zero_iff`,
   `Papers.arxiv_2608_06432.exists_chvatalNodeILPFeasible_zero_iff_existsPred`), the serial `(7h)`
   system `Papers.arxiv_2608_06432.ChvatalILPSerialFeasible` and its non-invariance under
   permutations for `5 ≤ n`, recovery of `(7h)` on the left branch and exclusion of all `4`-element
   subsets on the right branch when branching on `{fourElemSet hn}`, and end-to-end soundness of
   partitioned leaf infeasibility certificates
   (`Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_leaf_chvatalNodeILP_infeasible`).

## Main declarations

- `Papers.arxiv_2608_06432.IsBinaryVec`, `Papers.arxiv_2608_06432.isBinaryVec_iff_bounds`,
  `Papers.arxiv_2608_06432.chvatalILPSupport`: `{0, 1}`-valued integer vectors and support
  families.
- `Papers.arxiv_2608_06432.chvatalILP_downset_iff_insert`,
  `Papers.arxiv_2608_06432.ChvatalILPFeasible`,
  `Papers.arxiv_2608_06432.chvatalILPFeasible_iff_insert`,
  `Papers.arxiv_2608_06432.exists_chvatalILPFeasible_two`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal_attained`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal_eq_zero_iff`,
  `Papers.arxiv_2608_06432.chvatalILPPred`: reduced Chvátal ILP formulation, attained minimum
  objective value, and generated predicate.
- `Papers.arxiv_2608_06432.chvatalILPPred_iff_chvatalPred`,
  `Papers.arxiv_2608_06432.isSatisfiable_chvatalILPPred_iff_chvatalPred`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal_pos_iff_hasChvatalStarBoundOn`,
  `Papers.arxiv_2608_06432.chvatalILPFeasible_comp_finsetCongr`,
  `Papers.arxiv_2608_06432.isIsoInvariant_chvatalILPPred`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal_eq_two_of_le_three`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal_pos_of_le_three`,
  `Papers.arxiv_2608_06432.not_isSatisfiable_chvatalILPPred_of_le_three`: equisatisfiability,
  isomorphism invariance, and unconditional `1 ≤ n ≤ 3` verification.
- `Papers.arxiv_2608_06432.ChvatalNodeILPFeasible`,
  `Papers.arxiv_2608_06432.chvatalNodeILPOptVal`,
  `Papers.arxiv_2608_06432.exists_chvatalNodeILPFeasible_zero_iff`,
  `Papers.arxiv_2608_06432.exists_chvatalNodeILPFeasible_zero_iff_existsPred`: node-restricted ILP
  subproblems and pruning equivalence.
- `Papers.arxiv_2608_06432.fourElemSet`, `Papers.arxiv_2608_06432.ChvatalILPSerialFeasible`,
  `Papers.arxiv_2608_06432.exists_not_perm_invariant_chvatalILPSerialFeasible`,
  `Papers.arxiv_2608_06432.canBranch_root_fourElemSet`,
  `Papers.arxiv_2608_06432.chvatalILPSerialFeasible_of_branchLeft_fourElemSet`,
  `Papers.arxiv_2608_06432.y_eq_zero_of_card_eq_four_of_branchRight_fourElemSet`: initial `{{1, 2,
  3, 4}}` symmetry-breaking branch and `(7h)` analysis.
- `Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred`,
  `Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_symbreakSteps_empty`,
  `Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_leaf_chvatalNodeILP_infeasible`: partitioned
  leaf-certificate soundness for `Finset.HasChvatalStarBoundOn`.

## Source correspondence

From `main.tex` (`arXiv:2608.06432`) and Eifler–Gleixner–Pulaj (ACM
TOMS 48(2), 2022, Eq. `(7a)`–`(7i)`):

- §4.3 (`main.tex` L415, L431–436) and §5.1 (`main.tex` L527–534):
  `Papers.arxiv_2608_06432.IsBinaryVec`, `Papers.arxiv_2608_06432.ChvatalILPFeasible`,
  `Papers.arxiv_2608_06432.chvatalILPOptVal`, `Papers.arxiv_2608_06432.chvatalILPPred`,
  `Papers.arxiv_2608_06432.isSatisfiable_chvatalILPPred_iff_chvatalPred`,
  `Papers.arxiv_2608_06432.isIsoInvariant_chvatalILPPred`,
  `Papers.arxiv_2608_06432.ChvatalNodeILPFeasible`,
  `Papers.arxiv_2608_06432.exists_chvatalNodeILPFeasible_zero_iff`,
  `Papers.arxiv_2608_06432.fourElemSet`, `Papers.arxiv_2608_06432.ChvatalILPSerialFeasible`,
  `Papers.arxiv_2608_06432.canBranch_root_fourElemSet`,
  `Papers.arxiv_2608_06432.chvatalILPSerialFeasible_of_branchLeft_fourElemSet`,
  `Papers.arxiv_2608_06432.y_eq_zero_of_card_eq_four_of_branchRight_fourElemSet`.
- §6.2–6.3 (`main.tex` L670–671, L698–703):
  `Papers.arxiv_2608_06432.exists_not_perm_invariant_chvatalILPSerialFeasible`,
  `Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred`,
  `Papers.arxiv_2608_06432.hasChvatalStarBoundOn_of_leaf_chvatalNodeILP_infeasible`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2608_06432

/-! ### 1. Binary integer vectors and set-family indicator correspondence -/

section BinaryVectors

/-- An integer-valued vector `v : ι → ℤ` is binary if every coordinate takes value `0` or `1`. -/
def IsBinaryVec {ι : Type*} (v : ι → ℤ) : Prop := ∀ i, v i = 0 ∨ v i = 1
theorem isBinaryVec_def {ι : Type*} (v : ι → ℤ) : IsBinaryVec v = ∀ i, v i = 0 ∨ v i = 1 := rfl
@[simp, grind =]
theorem isBinaryVec_iff {ι : Type*} {v : ι → ℤ} : IsBinaryVec v ↔ ∀ i, v i = 0 ∨ v i = 1 := Iff.rfl

/-- Over `ℤ`, a vector is `{0, 1}`-valued if and only if it satisfies `0 ≤ v i` and `v i ≤ 1` at
every coordinate. -/
theorem isBinaryVec_iff_bounds {ι : Type*} {v : ι → ℤ} :
    IsBinaryVec v ↔ ∀ i, 0 ≤ v i ∧ v i ≤ 1 := by
  rw [isBinaryVec_iff]
  exact forall_congr' fun i ↦ by omega

/-- Every coordinate of a binary integer vector is nonnegative. -/
theorem IsBinaryVec.nonneg {ι : Type*} {v : ι → ℤ} (hv : IsBinaryVec v) (i : ι) : 0 ≤ v i :=
  (isBinaryVec_iff_bounds.mp hv i).1

/-- Every coordinate of a binary integer vector is at most `1`. -/
theorem IsBinaryVec.le_one {ι : Type*} {v : ι → ℤ} (hv : IsBinaryVec v) (i : ι) : v i ≤ 1 :=
  (isBinaryVec_iff_bounds.mp hv i).2

/-- The constant zero vector is binary. -/
theorem isBinaryVec_zero {ι : Type*} : IsBinaryVec (0 : ι → ℤ) := fun _ ↦ Or.inl rfl

/-- Any `{0, 1}`-if-then-else indicator vector is binary. -/
theorem isBinaryVec_ite {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    IsBinaryVec (fun i ↦ if P i then (1 : ℤ) else 0) := fun i ↦ by
  by_cases h : P i <;> simp [h]

/-- Precomposing a binary integer vector with any map preserves `IsBinaryVec`. -/
theorem IsBinaryVec.comp {ι κ : Type*} {v : ι → ℤ} (hv : IsBinaryVec v) (f : κ → ι) :
    IsBinaryVec (v ∘ f) := fun k ↦ hv (f k)

/-- The finite set family `{s ∈ Finset.univ | v s = 1}` supported on the `1`-coordinates of an
integer vector `v : Finset (Fin n) → ℤ`. -/
def chvatalILPSupport {n : ℕ} (v : Finset (Fin n) → ℤ) : Finset (Finset (Fin n)) :=
  {s ∈ Finset.univ | v s = 1}
theorem chvatalILPSupport_def {n : ℕ} (v : Finset (Fin n) → ℤ) :
    chvatalILPSupport v = {s ∈ (Finset.univ : Finset (Finset (Fin n))) | v s = 1} := rfl
@[simp, grind =]
theorem mem_chvatalILPSupport {n : ℕ} {v : Finset (Fin n) → ℤ} {s : Finset (Fin n)} :
    s ∈ chvatalILPSupport v ↔ v s = 1 := by simp [chvatalILPSupport]

/-- Every binary vector `v : Finset (Fin n) → ℤ` equals the `{0, 1}`-indicator of its support
family `chvatalILPSupport v`. -/
theorem IsBinaryVec.eq_ite_chvatalILPSupport {n : ℕ} {v : Finset (Fin n) → ℤ}
    (hv : IsBinaryVec v) :
    v = fun s ↦ if s ∈ chvatalILPSupport v then 1 else 0 := by
  ext s
  rcases hv s with h0 | h1 <;> simp [*]

private lemma sum_univ_ite_mem {n : ℕ} (F : Finset (Finset (Fin n))) :
    (∑ s : Finset (Fin n), if s ∈ F then (1 : ℤ) else 0) = (#F : ℤ) := by
  rw [← Finset.sum_filter]
  have hEq : {s ∈ (Finset.univ : Finset (Finset (Fin n))) | s ∈ F} = F := by ext s; simp
  rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_star_ite_mem {n : ℕ} (F : Finset (Finset (Fin n))) (e : Fin n) :
    (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s},
      if s ∈ F then (1 : ℤ) else 0) = (#{s ∈ F | e ∈ s} : ℤ) := by
  rw [← Finset.sum_filter]
  have hEq :
      {s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s} | s ∈ F} =
        {s ∈ F | e ∈ s} := by
    ext s; simp [and_comm]
  rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_ite_le_card_sub_one_iff {n : ℕ} (b' Y : Finset (Finset (Fin n))) :
    (∑ s ∈ b', if s ∈ Y then (1 : ℤ) else 0) ≤ (#b' : ℤ) - 1 ↔ ¬ b' ⊆ Y := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hle : #{s ∈ b' | s ∈ Y} ≤ #b' := Finset.card_filter_le b' (· ∈ Y)
  have heq_iff : #{s ∈ b' | s ∈ Y} = #b' ↔ b' ⊆ Y := by
    refine ⟨fun hcard s hs ↦ ?_, fun hsub ↦ ?_⟩
    · have hEq : {s ∈ b' | s ∈ Y} = b' :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ b') hcard.ge
      exact (Finset.mem_filter.mp (hEq ▸ hs)).2
    · exact congrArg Finset.card (Finset.filter_eq_self.mpr fun s hs ↦ hsub hs)
  constructor
  · intro hsum hsub
    have hcard : #{s ∈ b' | s ∈ Y} = #b' := heq_iff.mpr hsub
    omega
  · intro hnot
    have hne : #{s ∈ b' | s ∈ Y} ≠ #b' := fun hcard ↦ hnot (heq_iff.mp hcard)
    omega

end BinaryVectors

/-! ### 2. Reduced Chvátal integer linear program `(7b)`–`(7g)`, `(7i)` and optimal value -/

section ReducedChvatalILP

/-- Equivalence between full subset antitone inequalities `x t - x s ≤ 0` (`s ⊆ t`) and single-step
cover inequalities `x (insert e s) - x s ≤ 0` (`e ∉ s`) on the Boolean cube `Finset (Fin n)`. -/
theorem chvatalILP_downset_iff_insert {n : ℕ} (x : Finset (Fin n) → ℤ) :
    (∀ s t : Finset (Fin n), s ⊆ t → x t - x s ≤ 0) ↔
      ∀ (s : Finset (Fin n)) (e : Fin n), e ∉ s → x (insert e s) - x s ≤ 0 := by
  refine ⟨fun h s e _ ↦ h s (insert e s) (Finset.subset_insert e s), fun hcov s t hst ↦ ?_⟩
  have hstep : ∀ d s : Finset (Fin n), Disjoint d s → x (d ∪ s) ≤ x s := by
    intro d
    induction d using Finset.induction_on with
    | empty => intro s _; simp
    | insert e d' hed' ih =>
      intro s hdisj
      obtain ⟨hes, hdisj'⟩ := Finset.disjoint_insert_left.mp hdisj
      have hed's : e ∉ d' ∪ s := Finset.notMem_union.mpr ⟨hed', hes⟩
      have hcov1 : x (insert e (d' ∪ s)) ≤ x (d' ∪ s) := by
        have h1 := hcov (d' ∪ s) e hed's; omega
      rw [Finset.insert_union]
      exact hcov1.trans (ih s hdisj')
  have hle : x t ≤ x s := by
    simpa [Finset.sdiff_union_of_subset hst] using hstep (t \ s) s Finset.sdiff_disjoint
  omega

/-- Primal feasibility of `(x, y, z)` in the isomorphism-invariant reduced Chvátal integer linear
program over `Fin n`:
- disjoint subsets satisfy `y s + y t ≤ 1`;
- `x` is antitone under subset inclusion (`s ⊆ t → x t - x s ≤ 0`);
- `y` is pointwise bounded above by `x` (`y s - x s ≤ 0`);
- every principal star sum of `x` minus the total sum of `y` plus `1` is at most `z`;
- `y s = 0` on subsets of cardinality `1` or `2`, and `x {e} = 1` on all singletons;
- `x` and `y` are `{0, 1}`-valued and `0 ≤ z`. -/
def ChvatalILPFeasible (n : ℕ) (x y : Finset (Fin n) → ℤ) (z : ℤ) : Prop :=
  (∀ s t : Finset (Fin n), Disjoint s t → y s + y t ≤ 1) ∧
    (∀ s t : Finset (Fin n), s ⊆ t → x t - x s ≤ 0) ∧
    (∀ s : Finset (Fin n), y s - x s ≤ 0) ∧
    (∀ e : Fin n,
      (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s}, x s) -
        (∑ s : Finset (Fin n), y s) + 1 ≤ z) ∧
    (∀ s : Finset (Fin n), (#s = 1 ∨ #s = 2) → y s = 0) ∧
    (∀ e : Fin n, x {e} = 1) ∧
    IsBinaryVec x ∧ IsBinaryVec y ∧ 0 ≤ z

theorem chvatalILPFeasible_def (n : ℕ) (x y : Finset (Fin n) → ℤ) (z : ℤ) :
    ChvatalILPFeasible n x y z =
      ((∀ s t : Finset (Fin n), Disjoint s t → y s + y t ≤ 1) ∧
        (∀ s t : Finset (Fin n), s ⊆ t → x t - x s ≤ 0) ∧
        (∀ s : Finset (Fin n), y s - x s ≤ 0) ∧
        (∀ e : Fin n,
          (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s}, x s) -
            (∑ s : Finset (Fin n), y s) + 1 ≤ z) ∧
        (∀ s : Finset (Fin n), (#s = 1 ∨ #s = 2) → y s = 0) ∧
        (∀ e : Fin n, x {e} = 1) ∧
        IsBinaryVec x ∧ IsBinaryVec y ∧ 0 ≤ z) := rfl

@[grind =]
theorem chvatalILPFeasible_iff {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ} :
    ChvatalILPFeasible n x y z ↔
      (∀ s t : Finset (Fin n), Disjoint s t → y s + y t ≤ 1) ∧
        (∀ s t : Finset (Fin n), s ⊆ t → x t - x s ≤ 0) ∧
        (∀ s : Finset (Fin n), y s - x s ≤ 0) ∧
        (∀ e : Fin n,
          (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s}, x s) -
            (∑ s : Finset (Fin n), y s) + 1 ≤ z) ∧
        (∀ s : Finset (Fin n), (#s = 1 ∨ #s = 2) → y s = 0) ∧
        (∀ e : Fin n, x {e} = 1) ∧
        IsBinaryVec x ∧ IsBinaryVec y ∧ 0 ≤ z := Iff.rfl

/-- Characterization of `ChvatalILPFeasible` using single-element cover steps
`x (insert e s) - x s ≤ 0` (`e ∉ s`) in place of arbitrary subset pairs `s ⊆ t`. -/
theorem chvatalILPFeasible_iff_insert {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ} :
    ChvatalILPFeasible n x y z ↔
      (∀ s t : Finset (Fin n), Disjoint s t → y s + y t ≤ 1) ∧
        (∀ (s : Finset (Fin n)) (e : Fin n), e ∉ s → x (insert e s) - x s ≤ 0) ∧
        (∀ s : Finset (Fin n), y s - x s ≤ 0) ∧
        (∀ e : Fin n,
          (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s}, x s) -
            (∑ s : Finset (Fin n), y s) + 1 ≤ z) ∧
        (∀ s : Finset (Fin n), (#s = 1 ∨ #s = 2) → y s = 0) ∧
        (∀ e : Fin n, x {e} = 1) ∧
        IsBinaryVec x ∧ IsBinaryVec y ∧ 0 ≤ z := by
  rw [chvatalILPFeasible_iff, chvatalILP_downset_iff_insert]

/-- In any feasible solution `(x, y, z)`, `x` is `{0, 1}`-valued. -/
theorem ChvatalILPFeasible.isBinaryVec_x {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) : IsBinaryVec x := h.2.2.2.2.2.2.1

/-- In any feasible solution `(x, y, z)`, `y` is `{0, 1}`-valued. -/
theorem ChvatalILPFeasible.isBinaryVec_y {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) : IsBinaryVec y := h.2.2.2.2.2.2.2.1

/-- In any feasible solution `(x, y, z)`, the objective variable `z` is nonnegative. -/
theorem ChvatalILPFeasible.z_nonneg {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) : 0 ≤ z := h.2.2.2.2.2.2.2.2

/-- In any feasible solution `(x, y, z)`, `y s ≤ x s` holds for every `s : Finset (Fin n)`. -/
theorem ChvatalILPFeasible.y_le_x {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) (s : Finset (Fin n)) : y s ≤ x s := by
  have hsub := h.2.2.1 s; omega

/-- In any feasible solution `(x, y, z)`, `x t ≤ x s` whenever `s ⊆ t`. -/
theorem ChvatalILPFeasible.subset_le {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) {s t : Finset (Fin n)} (hst : s ⊆ t) : x t ≤ x s := by
  have hsub := h.2.1 s t hst; omega

/-- In any feasible solution `(x, y, z)`, self-disjointness of `∅` forces `y ∅ = 0`. -/
theorem ChvatalILPFeasible.y_empty_eq_zero {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) : y ∅ = 0 := by
  have hdisj := h.1 ∅ ∅ (Finset.disjoint_empty_left ∅)
  have hbin := h.isBinaryVec_y ∅
  omega

/-- In any feasible solution `(x, y, z)`, `y s = 0` for every set `s` with `#s ≤ 2`. -/
theorem ChvatalILPFeasible.y_eq_zero_of_card_le_two {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (h : ChvatalILPFeasible n x y z) {s : Finset (Fin n)} (hs : #s ≤ 2) : y s = 0 := by
  rcases (by omega : #s = 0 ∨ (#s = 1 ∨ #s = 2)) with hs0 | hs12
  · rw [Finset.card_eq_zero.mp hs0]
    exact h.y_empty_eq_zero
  · exact h.2.2.2.2.1 s hs12

/-- Increasing the objective slack variable `z` preserves `ChvatalILPFeasible`. -/
theorem ChvatalILPFeasible.mono_z {n : ℕ} {x y : Finset (Fin n) → ℤ} {z z' : ℤ}
    (h : ChvatalILPFeasible n x y z) (hzz' : z ≤ z') : ChvatalILPFeasible n x y z' :=
  ⟨h.1, h.2.1, h.2.2.1, fun e ↦ (h.2.2.2.1 e).trans hzz', h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.isBinaryVec_x, h.isBinaryVec_y, h.z_nonneg.trans hzz'⟩

/-- Unconditional primal feasibility of the reduced Chvátal ILP at `z = 2` for every `n : ℕ`,
witnessed by `x s = if #s ≤ 1 then 1 else 0` and `y = 0`. -/
theorem exists_chvatalILPFeasible_two (n : ℕ) :
    ∃ x y : Finset (Fin n) → ℤ, ChvatalILPFeasible n x y 2 := by
  refine ⟨fun s ↦ if #s ≤ 1 then 1 else 0, 0, ?_⟩
  refine ⟨fun _ _ _ ↦ by simp, fun s t hst ↦ ?_, fun s ↦ ?_, fun e ↦ ?_,
    fun _ _ ↦ rfl, fun e ↦ by simp, isBinaryVec_ite _, isBinaryVec_zero, by omega⟩
  · have hcard : #s ≤ #t := Finset.card_le_card hst
    by_cases ht : #t ≤ 1
    · have hs : #s ≤ 1 := hcard.trans ht
      simp [hs, ht]
    · simp [ht]; split_ifs <;> omega
  · simp; split_ifs <;> omega
  · have hstar :
        (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s},
          if #s ≤ 1 then (1 : ℤ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      have hEq :
          {s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s} | #s ≤ 1} = {{e}} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hes, hle⟩ ↦ ?_, fun hEqs ↦ ?_⟩
        · exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hes)
            (by simpa using hle)).symm
        · subst hEqs; simp
      rw [hEq, Finset.sum_singleton]
    rw [hstar]
    simp

/-- The optimal objective value of the reduced Chvátal ILP over `Fin n`, defined as the least
natural number `k` admitting a primal feasible solution `(x, y)` at `z = (k : ℤ)`. -/
noncomputable def chvatalILPOptVal (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ x y : Finset (Fin n) → ℤ, ChvatalILPFeasible n x y (k : ℤ)}

theorem chvatalILPOptVal_def (n : ℕ) :
    chvatalILPOptVal n =
      sInf {k : ℕ | ∃ x y : Finset (Fin n) → ℤ, ChvatalILPFeasible n x y (k : ℤ)} := rfl

/-- The integer optimal value `chvatalILPOptVal n` is always attained by a feasible primal solution
`(x, y)` for every `n : ℕ`. -/
theorem chvatalILPOptVal_attained (n : ℕ) :
    ∃ x y : Finset (Fin n) → ℤ, ChvatalILPFeasible n x y (chvatalILPOptVal n : ℤ) :=
  Nat.sInf_mem (s := {k : ℕ | ∃ x y : Finset (Fin n) → ℤ, ChvatalILPFeasible n x y (k : ℤ)})
    ⟨2, exists_chvatalILPFeasible_two n⟩

/-- Any feasible solution at `z = (k : ℤ)` upper-bounds `chvatalILPOptVal n`. -/
theorem chvatalILPOptVal_le_of_feasible {n k : ℕ} {x y : Finset (Fin n) → ℤ}
    (h : ChvatalILPFeasible n x y (k : ℤ)) : chvatalILPOptVal n ≤ k :=
  Nat.sInf_le ⟨x, y, h⟩

/-- For every `n : ℕ`, the optimal objective value satisfies `chvatalILPOptVal n ≤ 2`. -/
theorem chvatalILPOptVal_le_two (n : ℕ) : chvatalILPOptVal n ≤ 2 :=
  let ⟨_, _, hfeas⟩ := exists_chvatalILPFeasible_two n
  chvatalILPOptVal_le_of_feasible hfeas

/-- Lower-bound characterization of `chvatalILPOptVal n` over all integer feasible points. -/
theorem le_chvatalILPOptVal_iff {n k : ℕ} :
    k ≤ chvatalILPOptVal n ↔
      ∀ (x y : Finset (Fin n) → ℤ) (z : ℤ), ChvatalILPFeasible n x y z → (k : ℤ) ≤ z := by
  refine ⟨fun hk x y z hfeas ↦ ?_, fun hall ↦ ?_⟩
  · have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hfeas.z_nonneg
    have hle : chvatalILPOptVal n ≤ z.toNat :=
      chvatalILPOptVal_le_of_feasible (hz_eq.symm ▸ hfeas)
    have hk_le : k ≤ z.toNat := hk.trans hle
    omega
  · obtain ⟨x, y, hfeas⟩ := chvatalILPOptVal_attained n
    exact_mod_cast hall x y (chvatalILPOptVal n : ℤ) hfeas

/-- The optimal objective value `chvatalILPOptVal n` equals `0` if and only if the reduced Chvátal
ILP admits a feasible solution with `z = 0`. -/
theorem chvatalILPOptVal_eq_zero_iff (n : ℕ) :
    chvatalILPOptVal n = 0 ↔ ∃ x y : Finset (Fin n) → ℤ, ChvatalILPFeasible n x y 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨x, y, h0⟩ ↦
    Nat.eq_zero_of_le_zero (chvatalILPOptVal_le_of_feasible (k := 0) h0)⟩
  obtain ⟨x, y, hfeas⟩ := chvatalILPOptVal_attained n
  rw [h0, Nat.cast_zero] at hfeas
  exact ⟨x, y, hfeas⟩

/-- The family predicate `φ^{ILP}` generated by the `y` variables of the reduced Chvátal ILP at
optimal objective value `z = 0`. -/
def chvatalILPPred (n : ℕ) (Y : Finset (Finset (Fin n))) : Prop :=
  ∃ x : Finset (Fin n) → ℤ, ChvatalILPFeasible n x (fun s ↦ if s ∈ Y then 1 else 0) 0

theorem chvatalILPPred_def (n : ℕ) (Y : Finset (Finset (Fin n))) :
    chvatalILPPred n Y =
      ∃ x : Finset (Fin n) → ℤ, ChvatalILPFeasible n x (fun s ↦ if s ∈ Y then 1 else 0) 0 := rfl

@[simp, grind =]
theorem chvatalILPPred_iff {n : ℕ} {Y : Finset (Finset (Fin n))} :
    chvatalILPPred n Y ↔
      ∃ x : Finset (Fin n) → ℤ, ChvatalILPFeasible n x (fun s ↦ if s ∈ Y then 1 else 0) 0 :=
  Iff.rfl

/-- Satisfiability of `chvatalILPPred n` is equivalent to `chvatalILPOptVal n = 0`. -/
theorem isSatisfiable_chvatalILPPred_iff_optVal_eq_zero (n : ℕ) :
    IsSatisfiable (chvatalILPPred n) ↔ chvatalILPOptVal n = 0 := by
  rw [isSatisfiable_iff, chvatalILPOptVal_eq_zero_iff]
  refine ⟨fun ⟨Y, x, hx⟩ ↦ ⟨x, fun s ↦ if s ∈ Y then 1 else 0, hx⟩, fun ⟨x, y, hfeas⟩ ↦ ?_⟩
  refine ⟨chvatalILPSupport y, x, ?_⟩
  rwa [← hfeas.isBinaryVec_y.eq_ite_chvatalILPSupport]

/-- Positivity of the optimal objective value `0 < chvatalILPOptVal n` is equivalent to
unsatisfiability of `chvatalILPPred n`. -/
theorem chvatalILPOptVal_pos_iff_not_isSatisfiable (n : ℕ) :
    0 < chvatalILPOptVal n ↔ ¬ IsSatisfiable (chvatalILPPred n) := by
  rw [isSatisfiable_chvatalILPPred_iff_optVal_eq_zero, Nat.pos_iff_ne_zero]

end ReducedChvatalILP

/-! ### 3. Equisatisfiability with `chvatalPred`, isomorphism invariance, and small-`n` bounds -/

section EquisatisfiabilityAndSymmetry

/-- Every family `Y` satisfying `chvatalILPPred n Y` satisfies `chvatalPred n Y`. -/
theorem chvatalPred_of_chvatalILPPred {n : ℕ} {Y : Finset (Finset (Fin n))}
    (h : chvatalILPPred n Y) : chvatalPred n Y := by
  obtain ⟨x, hfeas⟩ := chvatalILPPred_iff.mp h
  let X : Finset (Finset (Fin n)) := chvatalILPSupport x
  have hx_eq : x = fun s ↦ if s ∈ X then 1 else 0 := hfeas.isBinaryVec_x.eq_ite_chvatalILPSupport
  have hint : (Y : Set (Finset (Fin n))).Intersecting := fun s hs t ht hdisj ↦ by
    have hsum := hfeas.1 s t hdisj
    simp only [Finset.mem_coe] at hs ht
    simp only [hs, ht, ↓reduceIte] at hsum
    omega
  have hYX : Y ⊆ X := fun s hs ↦ by
    have hle := hfeas.y_le_x s
    simp only [hs, ↓reduceIte] at hle
    have hx1 := hfeas.isBinaryVec_x.le_one s
    exact mem_chvatalILPSupport.mpr (by omega)
  have hXlow : IsLowerSet (X : Set (Finset (Fin n))) := fun t s hst ht ↦ by
    rw [Finset.mem_coe, mem_chvatalILPSupport] at ht ⊢
    have hle := hfeas.subset_le hst
    have hx1 := hfeas.isBinaryVec_x.le_one s
    omega
  have hdownX : Y.downwardClosure ⊆ X := fun s hs ↦ by
    obtain ⟨a, ha, hsa⟩ := Finset.mem_downwardClosure.mp hs
    exact hXlow hsa (hYX ha)
  rw [chvatalPred_iff]
  refine ⟨hint, fun e ↦ ?_⟩
  have hstar_le : #{s ∈ Y.downwardClosure | e ∈ s} ≤ #{s ∈ X | e ∈ s} :=
    Finset.card_le_card fun s hs ↦
      Finset.mem_filter.mpr ⟨hdownX (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  have hineq := hfeas.2.2.2.1 e
  rw [hx_eq, sum_star_ite_mem X e, sum_univ_ite_mem Y] at hineq
  omega

/-- Every family `Y` satisfying `chvatalPred n Y` satisfies `chvatalILPPred n Y`. -/
theorem chvatalILPPred_of_chvatalPred {n : ℕ} {Y : Finset (Finset (Fin n))}
    (h : chvatalPred n Y) : chvatalILPPred n Y := by
  obtain ⟨hint, hstar⟩ := chvatalPred_iff.mp h
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hYempty : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
      have hs0 : s = ∅ := Finset.eq_empty_of_isEmpty s
      exact hint hs hs (hs0 ▸ Finset.disjoint_empty_left ∅)
    subst hYempty
    refine ⟨fun _ ↦ 1, ?_⟩
    exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ by simp, fun e ↦ Fin.elim0 e,
      fun _ _ ↦ by simp, fun e ↦ Fin.elim0 e, fun _ ↦ Or.inr rfl, isBinaryVec_ite _, le_rfl⟩
  · let D : Finset (Fin n) := Finset.univ
    let 𝒟 : Finset (Finset (Fin n)) := Y.downwardClosure
    have h𝒟D : 𝒟 ⊆ D.powerset := fun s _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ s)
    have hlow : IsLowerSet (𝒟 : Set (Finset (Fin n))) := Finset.isLowerSet_downwardClosure Y
    have hY𝒟 : Y ⊆ 𝒟 := Finset.subset_downwardClosure Y
    have hYpos : 0 < #Y :=
      lt_of_le_of_lt (Nat.zero_le _) (hstar ⟨0, hnpos⟩)
    have hsup_lt : (D.sup fun e ↦ #{s ∈ 𝒟 | e ∈ s}) < #Y :=
      (Finset.sup_lt_iff hYpos).mpr fun e _ ↦ hstar e
    have hcard3 : ∀ s ∈ Y, 3 ≤ #s :=
      (PaperLib.Finset.three_le_card_of_mem_of_sup_star_lt h𝒟D hlow hY𝒟 hint hsup_lt).2
    obtain ⟨_, hXlow, hYX, hXsing, hXsup⟩ :=
      PaperLib.Finset.sup_star_union_singletons_lt_of_sup_star_lt h𝒟D hlow hY𝒟 hint hsup_lt
    let X : Finset (Finset (Fin n)) := 𝒟 ∪ D.image singleton ∪ {∅}
    refine ⟨fun s ↦ if s ∈ X then 1 else 0, ?_⟩
    refine ⟨fun s t hdisj ↦ ?_, fun s t hst ↦ ?_, fun s ↦ ?_, fun e ↦ ?_,
      fun s hs12 ↦ ?_, fun e ↦ ?_, isBinaryVec_ite _, isBinaryVec_ite _, le_rfl⟩
    · by_cases hs : s ∈ Y <;> by_cases ht : t ∈ Y
      · exact False.elim (hint hs ht hdisj)
      · simp [hs, ht]
      · simp [hs, ht]
      · simp [hs, ht]
    · by_cases ht : t ∈ X
      · have hs : s ∈ X := hXlow hst ht
        simp [hs, ht]
      · simp [ht]; split_ifs <;> omega
    · by_cases hs : s ∈ Y
      · have hsX : s ∈ X := hYX hs
        simp [hs, hsX]
      · simp [hs]; split_ifs <;> omega
    · rw [sum_star_ite_mem X e, sum_univ_ite_mem Y]
      have he_lt : #{s ∈ X | e ∈ s} < #Y :=
        (Finset.le_sup (f := fun x ↦ #{s ∈ X | x ∈ s}) (Finset.mem_univ e)).trans_lt hXsup
      omega
    · have hsnot : s ∉ Y := fun hsY ↦ by have h3 := hcard3 s hsY; omega
      simp [hsnot]
    · have heX : ({e} : Finset (Fin n)) ∈ X := hXsing e (Finset.mem_univ e)
      simp [heX]

/-- Pointwise equivalence between the reduced ILP family predicate `chvatalILPPred n` and
Chvátal's counterexample predicate `chvatalPred n`. -/
theorem chvatalILPPred_iff_chvatalPred {n : ℕ} {Y : Finset (Finset (Fin n))} :
    chvatalILPPred n Y ↔ chvatalPred n Y :=
  ⟨chvatalPred_of_chvatalILPPred, chvatalILPPred_of_chvatalPred⟩

/-- Equisatisfiability of `chvatalILPPred n` and `chvatalPred n` for every `n : ℕ`. -/
theorem isSatisfiable_chvatalILPPred_iff_chvatalPred (n : ℕ) :
    IsSatisfiable (chvatalILPPred n) ↔ IsSatisfiable (chvatalPred n) := by
  simp only [isSatisfiable_iff, chvatalILPPred_iff_chvatalPred]

/-- The optimal value `chvatalILPOptVal n` equals `0` if and only if `chvatalPred n` is
satisfiable. -/
theorem chvatalILPOptVal_eq_zero_iff_isSatisfiable_chvatalPred (n : ℕ) :
    chvatalILPOptVal n = 0 ↔ IsSatisfiable (chvatalPred n) := by
  rw [← isSatisfiable_chvatalILPPred_iff_optVal_eq_zero,
    isSatisfiable_chvatalILPPred_iff_chvatalPred]

/-- For positive `n` (`[NeZero n]`), `chvatalILPPred n` is unsatisfiable if and only if
`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))` holds. -/
theorem not_isSatisfiable_chvatalILPPred_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    ¬ IsSatisfiable (chvatalILPPred n) ↔
      Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [isSatisfiable_chvatalILPPred_iff_chvatalPred,
    not_isSatisfiable_chvatalPred_iff_hasChvatalStarBoundOn]

/-- For positive `n` (`[NeZero n]`), strict positivity `0 < chvatalILPOptVal n` of the reduced ILP
optimal objective value is equivalent to `Finset.HasChvatalStarBoundOn Finset.univ`. -/
theorem chvatalILPOptVal_pos_iff_hasChvatalStarBoundOn (n : ℕ) [NeZero n] :
    0 < chvatalILPOptVal n ↔ Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  rw [chvatalILPOptVal_pos_iff_not_isSatisfiable,
    not_isSatisfiable_chvatalILPPred_iff_hasChvatalStarBoundOn]

private lemma chvatalILPFeasible_of_comp_finsetCongr {n : ℕ} (π : Fin n ≃ Fin n)
    {x y : Finset (Fin n) → ℤ} {z : ℤ} (h : ChvatalILPFeasible n x y z) :
    ChvatalILPFeasible n (x ∘ π.finsetCongr) (y ∘ π.finsetCongr) z := by
  refine ⟨fun s t hdisj ↦ h.1 _ _ ?_, fun s t hst ↦ h.2.1 _ _ ?_, fun s ↦ h.2.2.1 _,
    fun e ↦ ?_, fun s hs ↦ h.2.2.2.2.1 _ ?_, fun e ↦ ?_,
    h.isBinaryVec_x.comp _, h.isBinaryVec_y.comp _, h.z_nonneg⟩
  · rw [Finset.disjoint_left]
    intro a has hat
    simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding] at has hat
    obtain ⟨u, hu, rfl⟩ := has
    obtain ⟨v, hv, huv⟩ := hat
    exact Finset.disjoint_left.mp hdisj hu (π.injective huv ▸ hv)
  · simp only [Equiv.finsetCongr_apply, Finset.map_subset_map]
    exact hst
  · have hstar_sum :
        (∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e ∈ s}, x (π.finsetCongr s)) =
          ∑ s' ∈ {s' ∈ (Finset.univ : Finset (Finset (Fin n))) | π e ∈ s'}, x s' := by
      refine Finset.sum_nbij (π.finsetCongr ·) (fun s hs ↦ ?_)
        (fun _ _ _ _ hEq ↦ π.finsetCongr.injective hEq) (fun s' hs' ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨_, hes⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.finsetCongr_apply]; exact Finset.mem_map_of_mem π.toEmbedding hes⟩)
      · obtain ⟨_, hπes'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs')
        refine ⟨π.symm.finsetCongr s', Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩), π.finsetCongr.apply_symm_apply s'⟩
        have hmem := Finset.mem_map_of_mem π.symm.toEmbedding hπes'
        simpa [Equiv.finsetCongr_apply] using hmem
    have hy_sum :
        (∑ s : Finset (Fin n), y (π.finsetCongr s)) = ∑ s' : Finset (Fin n), y s' :=
      Equiv.sum_comp π.finsetCongr y
    dsimp only [Function.comp_apply]
    rw [hstar_sum, hy_sum]
    exact h.2.2.2.1 (π e)
  · simpa [Equiv.finsetCongr_apply] using hs
  · dsimp only [Function.comp_apply]
    have hsing : π.finsetCongr {e} = {π e} := by simp [Equiv.finsetCongr_apply]
    rw [hsing]
    exact h.2.2.2.2.2.1 (π e)

private lemma finsetCongr_symm_finsetCongr {n : ℕ} (π : Fin n ≃ Fin n) (s : Finset (Fin n)) :
    π.finsetCongr (π.symm.finsetCongr s) = s := by
  ext x; simp [Equiv.finsetCongr_apply]

private lemma symm_finsetCongr_finsetCongr {n : ℕ} (π : Fin n ≃ Fin n) (s : Finset (Fin n)) :
    π.symm.finsetCongr (π.finsetCongr s) = s := by
  ext x; simp [Equiv.finsetCongr_apply]

/-- Coordinate-permutation equivariance of `ChvatalILPFeasible`: reindexing `x` and `y` along
`π.finsetCongr` for any permutation `π : Fin n ≃ Fin n` preserves feasibility at every `z : ℤ`. -/
theorem chvatalILPFeasible_comp_finsetCongr {n : ℕ} (π : Fin n ≃ Fin n)
    {x y : Finset (Fin n) → ℤ} {z : ℤ} :
    ChvatalILPFeasible n (x ∘ π.finsetCongr) (y ∘ π.finsetCongr) z ↔
      ChvatalILPFeasible n x y z := by
  refine ⟨fun h ↦ ?_, chvatalILPFeasible_of_comp_finsetCongr π⟩
  have h' := chvatalILPFeasible_of_comp_finsetCongr π.symm h
  have hx : (x ∘ π.finsetCongr) ∘ π.symm.finsetCongr = x := by
    ext s; dsimp only [Function.comp_apply]; rw [finsetCongr_symm_finsetCongr]
  have hy : (y ∘ π.finsetCongr) ∘ π.symm.finsetCongr = y := by
    ext s; dsimp only [Function.comp_apply]; rw [finsetCongr_symm_finsetCongr]
  rwa [hx, hy] at h'

/-- The generated family predicate `chvatalILPPred n` of the symmetry-preserving reduced Chvátal
ILP is isomorphism-invariant. -/
theorem isIsoInvariant_chvatalILPPred (n : ℕ) : IsIsoInvariant (chvatalILPPred n) := by
  rw [isIsoInvariant_iff]
  intro f g hIso
  obtain ⟨π, rfl⟩ := Finset.familyIsomorphic_iff.mp hIso
  have hy_eq :
      (fun s : Finset (Fin n) ↦
          if s ∈ f.map π.finsetCongr.toEmbedding then (1 : ℤ) else 0) =
        (fun s : Finset (Fin n) ↦ if s ∈ f then (1 : ℤ) else 0) ∘ π.symm.finsetCongr := by
    ext s
    have hmem : s ∈ f.map π.finsetCongr.toEmbedding ↔ π.symm.finsetCongr s ∈ f := by
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hs
        change π.symm.finsetCongr (π.finsetCongr t) ∈ f
        rwa [symm_finsetCongr_finsetCongr]
      · have hm := Finset.mem_map_of_mem π.finsetCongr.toEmbedding hs
        rwa [Equiv.coe_toEmbedding, finsetCongr_symm_finsetCongr] at hm
    dsimp only [Function.comp_apply]
    simp only [hmem]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ π.symm.finsetCongr, ?_⟩
    rw [hy_eq]
    exact (chvatalILPFeasible_comp_finsetCongr π.symm).mpr hx
  · rintro ⟨x, hx⟩
    rw [hy_eq] at hx
    refine ⟨x ∘ π.finsetCongr, ?_⟩
    have h' := chvatalILPFeasible_of_comp_finsetCongr π hx
    have hy_cancel :
        ((fun s : Finset (Fin n) ↦ if s ∈ f then (1 : ℤ) else 0) ∘ π.symm.finsetCongr) ∘
            π.finsetCongr =
          fun s : Finset (Fin n) ↦ if s ∈ f then (1 : ℤ) else 0 := by
      ext s; dsimp only [Function.comp_apply]; rw [symm_finsetCongr_finsetCongr]
    rwa [hy_cancel] at h'

/-- Exact optimal objective value for `1 ≤ n ≤ 3`: `chvatalILPOptVal n = 2` holds unconditionally
under standard Lean axioms. -/
theorem chvatalILPOptVal_eq_two_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    chvatalILPOptVal n = 2 := by
  refine le_antisymm (chvatalILPOptVal_le_two n) (le_chvatalILPOptVal_iff.mpr fun x y z hfeas ↦ ?_)
  let e₀ : Fin n := ⟨0, by omega⟩
  by_cases hy0 : ∀ s : Finset (Fin n), y s = 0
  · have hysum : (∑ s : Finset (Fin n), y s) = 0 := Finset.sum_eq_zero fun s _ ↦ hy0 s
    have hx_ge :
        1 ≤ ∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e₀ ∈ s}, x s := by
      have hmem :
          ({e₀} : Finset (Fin n)) ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e₀ ∈ s} :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self e₀⟩
      have hle := Finset.single_le_sum (fun s _ ↦ hfeas.isBinaryVec_x.nonneg s) hmem
      rwa [hfeas.2.2.2.2.2.1 e₀] at hle
    have hineq := hfeas.2.2.2.1 e₀
    omega
  · push Not at hy0
    obtain ⟨s₀, hs₀⟩ := hy0
    have hs₀1 : y s₀ = 1 := (hfeas.isBinaryVec_y s₀).resolve_left hs₀
    have hs₀_card : 3 ≤ #s₀ := by
      by_contra hlt3
      exact hs₀ (hfeas.y_eq_zero_of_card_le_two (by omega))
    have hs₀_le_n : #s₀ ≤ n := by
      simpa using Finset.card_le_univ s₀
    have hn_eq : n = 3 := by omega
    have huniv_eq : ∀ s : Finset (Fin n), y s = 1 → s = Finset.univ := fun s hys ↦ by
      have h3 : 3 ≤ #s := by
        by_contra hlt3
        have hz0 := hfeas.y_eq_zero_of_card_le_two (s := s) (by omega)
        omega
      have hs_le : #s ≤ n := by simpa using Finset.card_le_univ s
      exact Finset.eq_univ_of_card s (by simp [hn_eq]; omega)
    have hY_eq : chvatalILPSupport y = {Finset.univ} := by
      ext s
      simp only [mem_chvatalILPSupport, Finset.mem_singleton]
      exact ⟨huniv_eq s, fun hEq ↦ by
        rw [hEq, ← huniv_eq s₀ hs₀1]
        exact hs₀1⟩
    have hysum : (∑ s : Finset (Fin n), y s) = 1 := by
      rw [hfeas.isBinaryVec_y.eq_ite_chvatalILPSupport, sum_univ_ite_mem, hY_eq,
        Finset.card_singleton, Nat.cast_one]
    have hx_univ : x Finset.univ = 1 := by
      have hy_univ : y Finset.univ = 1 := by
        rw [← huniv_eq s₀ hs₀1]; exact hs₀1
      have hle := hfeas.y_le_x Finset.univ
      have hx1 := hfeas.isBinaryVec_x.le_one Finset.univ
      omega
    have hx_all : ∀ s : Finset (Fin n), x s = 1 := fun s ↦ by
      have hle := hfeas.subset_le (Finset.subset_univ s)
      have hx1 := hfeas.isBinaryVec_x.le_one s
      omega
    have hpair_sub :
        ({{e₀}, Finset.univ} : Finset (Finset (Fin n))) ⊆
          {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e₀ ∈ s} := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self e₀⟩
      · rw [Finset.mem_singleton.mp hs']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ e₀⟩
    have hne_univ : ({e₀} : Finset (Fin n)) ≠ Finset.univ := fun hEq ↦ by
      have hcard := congrArg Finset.card hEq
      simp [hn_eq] at hcard
    have hx_ge :
        2 ≤ ∑ s ∈ {s ∈ (Finset.univ : Finset (Finset (Fin n))) | e₀ ∈ s}, x s := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
        (fun s _ _ ↦ hfeas.isBinaryVec_x.nonneg s)
      rw [Finset.sum_pair hne_univ, hx_all {e₀}, hx_all Finset.univ] at hle
      omega
    have hineq := hfeas.2.2.2.1 e₀
    omega

/-- Unconditional verification for `1 ≤ n ≤ 3`: the reduced Chvátal ILP optimal value is strictly
positive (`0 < chvatalILPOptVal n`). -/
theorem chvatalILPOptVal_pos_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    0 < chvatalILPOptVal n := by
  rw [chvatalILPOptVal_eq_two_of_le_three hn1 hn3]; omega

/-- Unconditional verification for `1 ≤ n ≤ 3`: `chvatalILPPred n` is unsatisfiable. -/
theorem not_isSatisfiable_chvatalILPPred_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ¬ IsSatisfiable (chvatalILPPred n) :=
  (chvatalILPOptVal_pos_iff_not_isSatisfiable n).mp (chvatalILPOptVal_pos_of_le_three hn1 hn3)

/-- Sharpness at `n = 0`: on the empty ground type `Fin 0`, `chvatalILPPred 0 ∅` holds. -/
theorem chvatalILPPred_zero_empty : chvatalILPPred 0 ∅ :=
  chvatalILPPred_of_chvatalPred chvatalPred_zero_empty

/-- Sharpness at `n = 0`: `chvatalILPOptVal 0 = 0`, showing why `[NeZero n]` is required in
`chvatalILPOptVal_pos_iff_hasChvatalStarBoundOn`. -/
@[simp]
theorem chvatalILPOptVal_zero : chvatalILPOptVal 0 = 0 :=
  (isSatisfiable_chvatalILPPred_iff_optVal_eq_zero 0).mp ⟨∅, chvatalILPPred_zero_empty⟩

end EquisatisfiabilityAndSymmetry

/-! ### 4. Node-restricted ILP subproblems, `{{1,2,3,4}}` branching, and leaf certificates -/

section NodeILPAndCertificates

/-- Primal feasibility of `(x, y, z)` for the subproblem ILP associated with a partitioning node
`N = ⟨curr, banned⟩`, adjoining the inclusion equalities `y s = 1` for `s ∈ N.curr` and the
isomorphism-orbit exclusion inequalities `∑ s ∈ b', y s ≤ (#b' : ℤ) - 1` for `b ∈ N.banned` and
`b' ∈ isoClass b`. -/
def ChvatalNodeILPFeasible (n : ℕ) (N : Node n) (x y : Finset (Fin n) → ℤ) (z : ℤ) : Prop :=
  ChvatalILPFeasible n x y z ∧
    (∀ s ∈ N.curr, y s = 1) ∧
    (∀ b ∈ N.banned, ∀ b' ∈ isoClass b, ∑ s ∈ b', y s ≤ (#b' : ℤ) - 1)

theorem chvatalNodeILPFeasible_def (n : ℕ) (N : Node n) (x y : Finset (Fin n) → ℤ) (z : ℤ) :
    ChvatalNodeILPFeasible n N x y z =
      (ChvatalILPFeasible n x y z ∧
        (∀ s ∈ N.curr, y s = 1) ∧
        (∀ b ∈ N.banned, ∀ b' ∈ isoClass b, ∑ s ∈ b', y s ≤ (#b' : ℤ) - 1)) := rfl

@[grind =]
theorem chvatalNodeILPFeasible_iff {n : ℕ} {N : Node n} {x y : Finset (Fin n) → ℤ} {z : ℤ} :
    ChvatalNodeILPFeasible n N x y z ↔
      ChvatalILPFeasible n x y z ∧
        (∀ s ∈ N.curr, y s = 1) ∧
        (∀ b ∈ N.banned, ∀ b' ∈ isoClass b, ∑ s ∈ b', y s ≤ (#b' : ℤ) - 1) := Iff.rfl

/-- At the root node `⟨∅, ∅⟩`, `ChvatalNodeILPFeasible` coincides with `ChvatalILPFeasible`. -/
@[simp]
theorem chvatalNodeILPFeasible_root_iff {n : ℕ} {x y : Finset (Fin n) → ℤ} {z : ℤ} :
    ChvatalNodeILPFeasible n ⟨∅, ∅⟩ x y z ↔ ChvatalILPFeasible n x y z := by
  simp [ChvatalNodeILPFeasible]

/-- Extended optimal objective value in `ℕ∞` of the node-restricted Chvátal ILP at `N : Node n`,
taking value `⊤` when the node subproblem is primal infeasible and `(k : ℕ∞)` when `k` is the
minimum feasible integer objective value. -/
noncomputable def chvatalNodeILPOptVal (n : ℕ) (N : Node n) : ℕ∞ :=
  sInf {v : ℕ∞ | ∃ (k : ℕ) (x y : Finset (Fin n) → ℤ),
    v = (k : ℕ∞) ∧ ChvatalNodeILPFeasible n N x y (k : ℤ)}

theorem chvatalNodeILPOptVal_def (n : ℕ) (N : Node n) :
    chvatalNodeILPOptVal n N =
      sInf {v : ℕ∞ | ∃ (k : ℕ) (x y : Finset (Fin n) → ℤ),
        v = (k : ℕ∞) ∧ ChvatalNodeILPFeasible n N x y (k : ℤ)} := rfl

/-- The extended node optimal value equals `0` if and only if `ChvatalNodeILPFeasible n N x y 0`
holds for some `(x, y)`. -/
theorem chvatalNodeILPOptVal_eq_zero_iff {n : ℕ} (N : Node n) :
    chvatalNodeILPOptVal n N = 0 ↔
      ∃ x y : Finset (Fin n) → ℤ, ChvatalNodeILPFeasible n N x y 0 := by
  rw [chvatalNodeILPOptVal_def]
  constructor
  · intro h0
    by_contra hno
    have h1 : (1 : ℕ∞) ≤ sInf {v : ℕ∞ | ∃ (k : ℕ) (x y : Finset (Fin n) → ℤ),
        v = (k : ℕ∞) ∧ ChvatalNodeILPFeasible n N x y (k : ℤ)} := by
      refine le_sInf ?_
      rintro _ ⟨k, x, y, rfl, hfeas⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact False.elim (hno ⟨x, y, hfeas⟩)
      · exact_mod_cast hk
    rw [h0] at h1
    exact not_le_of_gt zero_lt_one h1
  · rintro ⟨x, y, hfeas⟩
    exact nonpos_iff_eq_zero.mp (sInf_le ⟨0, x, y, rfl, hfeas⟩)

/-- The extended node optimal value is strictly positive (`0 < chvatalNodeILPOptVal n N`, covering
both positive finite optimum and `⊤` infeasibility) if and only if no `(x, y)` satisfies
`ChvatalNodeILPFeasible n N x y 0`. -/
theorem chvatalNodeILPOptVal_pos_iff {n : ℕ} (N : Node n) :
    0 < chvatalNodeILPOptVal n N ↔
      ¬ ∃ x y : Finset (Fin n) → ℤ, ChvatalNodeILPFeasible n N x y 0 := by
  rw [pos_iff_ne_zero, not_iff_not, chvatalNodeILPOptVal_eq_zero_iff]

/-- At `⟨∅, ∅⟩`, `chvatalNodeILPOptVal n ⟨∅, ∅⟩` equals `(chvatalILPOptVal n : ℕ∞)`. -/
@[simp]
theorem chvatalNodeILPOptVal_root (n : ℕ) :
    chvatalNodeILPOptVal n ⟨∅, ∅⟩ = (chvatalILPOptVal n : ℕ∞) := by
  rw [chvatalNodeILPOptVal_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · obtain ⟨x, y, hfeas⟩ := chvatalILPOptVal_attained n
    exact sInf_le ⟨chvatalILPOptVal n, x, y, rfl, chvatalNodeILPFeasible_root_iff.mpr hfeas⟩
  · rintro _ ⟨k, x, y, rfl, hfeas⟩
    exact Nat.cast_le.mpr
      (chvatalILPOptVal_le_of_feasible (chvatalNodeILPFeasible_root_iff.mp hfeas))

/-- Feasibility of the node-restricted Chvátal ILP at `z = 0` is equivalent to the existence of a
family `Y` satisfying `chvatalILPPred n Y`, extending `N.curr`, and avoiding every isomorphic copy
`b' ∈ isoClass b` of every `b ∈ N.banned`. -/
theorem exists_chvatalNodeILPFeasible_zero_iff {n : ℕ} (N : Node n) :
    (∃ x y : Finset (Fin n) → ℤ, ChvatalNodeILPFeasible n N x y 0) ↔
      ∃ Y : Finset (Finset (Fin n)),
        chvatalILPPred n Y ∧ N.curr ⊆ Y ∧
          ∀ b ∈ N.banned, ∀ b' ∈ isoClass b, ¬ b' ⊆ Y := by
  constructor
  · rintro ⟨x, y, hbase, hcurr, hban⟩
    let Y : Finset (Finset (Fin n)) := chvatalILPSupport y
    have hy : y = fun s ↦ if s ∈ Y then 1 else 0 := hbase.isBinaryVec_y.eq_ite_chvatalILPSupport
    refine ⟨Y, ⟨x, hy ▸ hbase⟩, fun s hs ↦ mem_chvatalILPSupport.mpr (hcurr s hs),
      fun b hb b' hb' ↦ ?_⟩
    rw [← sum_ite_le_card_sub_one_iff b' Y, ← hy]
    exact hban b hb b' hb'
  · rintro ⟨Y, ⟨x, hbase⟩, hcurr, hban⟩
    refine ⟨x, fun s ↦ if s ∈ Y then 1 else 0, hbase,
      fun s hs ↦ by simp [hcurr hs],
      fun b hb b' hb' ↦ (sum_ite_le_card_sub_one_iff b' Y).mpr (hban b hb b' hb')⟩

/-- Symmetry-breaking pruning equivalence for the Chvátal ILP node subproblem: `N` admits a
zero-cost feasible solution `(x, y)` in `ChvatalNodeILPFeasible n N` if and only if `existsPred
(chvatalILPPred n)` holds on the isomorphism-completion concretization of `N`. -/
theorem exists_chvatalNodeILPFeasible_zero_iff_existsPred {n : ℕ} (N : Node n) :
    (∃ x y : Finset (Fin n) → ℤ, ChvatalNodeILPFeasible n N x y 0) ↔
      existsPred (chvatalILPPred n)
        (N.concretization (fun f ↦ {g ∈ Finset.univ | ∃ f' ∈ isoClass f, f' ⊆ g})) := by
  rw [exists_chvatalNodeILPFeasible_zero_iff]
  constructor
  · rintro ⟨Y, hY, hcurr, hban⟩
    refine existsPred_iff.mpr ⟨Y, Node.mem_concretization.mpr ⟨?_, ?_⟩, hY⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨N.curr, self_mem_isoClass N.curr, hcurr⟩
    · rw [mem_compSet]
      rintro ⟨b, hb, hbmem⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbmem
      obtain ⟨b', hb', hb'Y⟩ := hbmem
      exact hban b hb b' hb' hb'Y
  · intro hex
    obtain ⟨g', hg'mem, hφg'⟩ := existsPred_iff.mp hex
    obtain ⟨hg'curr, hg'ban⟩ := Node.mem_concretization.mp hg'mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'curr
    obtain ⟨f', hf'iso, hf'sub⟩ := hg'curr
    obtain ⟨π, rfl⟩ := Finset.familyIsomorphic_iff.mp (mem_isoClass.mp hf'iso)
    let g : Finset (Finset (Fin n)) := g'.map π.symm.finsetCongr.toEmbedding
    have hIso : Finset.FamilyIsomorphic g' g :=
      Finset.familyIsomorphic_iff.mpr ⟨π.symm, rfl⟩
    refine ⟨g, (isIsoInvariant_iff.mp (isIsoInvariant_chvatalILPPred n) hIso).mp hφg',
      fun s hs ↦ ?_, fun b hb b' hb' hb'sub ↦ hg'ban ?_⟩
    · have hmap := hf'sub (Finset.mem_map_of_mem π.finsetCongr.toEmbedding hs)
      have hmem := Finset.mem_map_of_mem π.symm.finsetCongr.toEmbedding hmap
      rw [Equiv.coe_toEmbedding, Equiv.coe_toEmbedding, symm_finsetCongr_finsetCongr] at hmem
      exact hmem
    · rw [mem_compSet]
      refine ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ g', ?_⟩⟩
      let b'' : Finset (Finset (Fin n)) := b'.map π.finsetCongr.toEmbedding
      have hb''iso : Finset.FamilyIsomorphic b b'' :=
        (mem_isoClass.mp hb').trans (Finset.familyIsomorphic_iff.mpr ⟨π, rfl⟩)
      refine ⟨b'', mem_isoClass.mpr hb''iso, fun t ht ↦ ?_⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨u, hu, hus⟩ := Finset.mem_map.mp (hb'sub hs)
      have hu_eq : π.finsetCongr.toEmbedding s = u := by
        rw [Equiv.coe_toEmbedding, ← hus, Equiv.coe_toEmbedding, finsetCongr_symm_finsetCongr]
      exact hu_eq ▸ hu

/-- The canonical `4`-element subset `{0, 1, 2, 3}` of `Fin n` (for `4 ≤ n`), representing
`{1, 2, 3, 4}` in `0`-indexed coordinates. -/
def fourElemSet {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}

theorem fourElemSet_def {n : ℕ} (hn : 4 ≤ n) :
    fourElemSet hn = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := rfl

/-- The canonical subset `fourElemSet hn` has cardinality `4`. -/
@[simp]
theorem card_fourElemSet {n : ℕ} (hn : 4 ≤ n) : #(fourElemSet hn) = 4 := by
  rw [fourElemSet_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [Fin.ext_iff]

/-- Two singleton set families `{s}` and `{t}` on `Fin n` belong to the same `isoClass` if and only
if `#t = #s`. -/
theorem singleton_mem_isoClass_singleton_iff {n : ℕ} {s t : Finset (Fin n)} :
    {t} ∈ isoClass {s} ↔ #t = #s := by
  rw [mem_isoClass]
  refine ⟨fun hIso ↦ ?_, fun hcard ↦ ?_⟩
  · have hsz : (({s} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized #s :=
      fun _ ha ↦ by rw [Finset.mem_coe.mp ha |> Finset.mem_singleton.mp]
    exact (hIso.sized_iff.mp hsz) (Finset.mem_singleton_self t)
  · classical
    have hcard_coe : Fintype.card ↥(s : Set (Fin n)) = Fintype.card ↥(t : Set (Fin n)) := by
      simp [hcard]
    have hcard_compl :
        Fintype.card ↥((s : Set (Fin n))ᶜ) = Fintype.card ↥((t : Set (Fin n))ᶜ) := by
      rw [Fintype.card_compl_set, Fintype.card_compl_set, hcard_coe]
    let e₁ : ↥(s : Set (Fin n)) ≃ ↥(t : Set (Fin n)) := Fintype.equivOfCardEq hcard_coe
    let e₂ : ↥((s : Set (Fin n))ᶜ) ≃ ↥((t : Set (Fin n))ᶜ) := Fintype.equivOfCardEq hcard_compl
    let π : Fin n ≃ Fin n :=
      (Equiv.Set.sumCompl (s : Set (Fin n))).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (t : Set (Fin n))))
    have hmap_eq : π.finsetCongr s = t := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
        (by simp [Equiv.finsetCongr_apply, hcard])
      rw [Equiv.finsetCongr_apply, Finset.mem_map] at hy
      obtain ⟨x, hxs, rfl⟩ := hy
      have hxs' : x ∈ (s : Set (Fin n)) := Finset.mem_coe.mpr hxs
      have hπx : π x = (e₁ ⟨x, hxs'⟩).1 := by
        change (Equiv.Set.sumCompl (t : Set (Fin n)))
          ((Equiv.sumCongr e₁ e₂) ((Equiv.Set.sumCompl (s : Set (Fin n))).symm x)) = _
        rw [Equiv.Set.sumCompl_symm_apply_of_mem hxs']
        rfl
      rw [Equiv.coe_toEmbedding, hπx]
      exact Finset.mem_coe.mp (e₁ ⟨x, hxs'⟩).2
    refine Finset.familyIsomorphic_iff.mpr ⟨π, ?_⟩
    simp [hmap_eq]

/-- A singleton family `{t}` lies in `isoClass {fourElemSet hn}` if and only if `#t = 4`. -/
theorem singleton_mem_isoClass_fourElemSet_iff {n : ℕ} (hn : 4 ≤ n) {t : Finset (Fin n)} :
    {t} ∈ isoClass {fourElemSet hn} ↔ #t = 4 := by
  rw [singleton_mem_isoClass_singleton_iff, card_fourElemSet]

/-- Feasibility in the full serial reduced Chvátal ILP (`4 ≤ n`), adjoining the symmetry-breaking
constraint `x (fourElemSet hn) = 1` to `ChvatalILPFeasible n x y z`. -/
def ChvatalILPSerialFeasible (n : ℕ) (hn : 4 ≤ n) (x y : Finset (Fin n) → ℤ) (z : ℤ) : Prop :=
  ChvatalILPFeasible n x y z ∧ x (fourElemSet hn) = 1

theorem chvatalILPSerialFeasible_def (n : ℕ) (hn : 4 ≤ n) (x y : Finset (Fin n) → ℤ) (z : ℤ) :
    ChvatalILPSerialFeasible n hn x y z =
      (ChvatalILPFeasible n x y z ∧ x (fourElemSet hn) = 1) := rfl

@[grind =]
theorem chvatalILPSerialFeasible_iff {n : ℕ} {hn : 4 ≤ n} {x y : Finset (Fin n) → ℤ} {z : ℤ} :
    ChvatalILPSerialFeasible n hn x y z ↔
      ChvatalILPFeasible n x y z ∧ x (fourElemSet hn) = 1 := Iff.rfl

private def paddedFourPowerset {n : ℕ} (hn : 4 ≤ n) : Finset (Finset (Fin n)) :=
  (fourElemSet hn).powerset ∪
    (Finset.univ : Finset (Fin n)).image (fun u : Fin n ↦ ({u} : Finset (Fin n)))

private lemma isLowerSet_paddedFourPowerset {n : ℕ} (hn : 4 ≤ n) :
    IsLowerSet (paddedFourPowerset hn : Set (Finset (Fin n))) := fun t s hst ht ↦ by
  rw [Finset.mem_coe] at ht ⊢
  rcases Finset.mem_union.mp ht with htpow | htsing
  · exact Finset.mem_union_left _
      (Finset.mem_powerset.mpr (hst.trans (Finset.mem_powerset.mp htpow)))
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp htsing
    rcases Finset.subset_singleton_iff.mp hst with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.empty_mem_powerset (fourElemSet hn))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun u : Fin n ↦ ({u} : Finset (Fin n))) (Finset.mem_univ e))

private lemma fourElemSet_mem_paddedFourPowerset {n : ℕ} (hn : 4 ≤ n) :
    fourElemSet hn ∈ paddedFourPowerset hn :=
  Finset.mem_union_left _ (Finset.mem_powerset.mpr Finset.Subset.rfl)

private lemma singleton_mem_paddedFourPowerset {n : ℕ} (hn : 4 ≤ n) (e : Fin n) :
    ({e} : Finset (Fin n)) ∈ paddedFourPowerset hn :=
  Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun u : Fin n ↦ ({u} : Finset (Fin n))) (Finset.mem_univ e))

private lemma card_star_paddedFourPowerset_le {n : ℕ} (hn : 4 ≤ n) (e : Fin n) :
    #{s ∈ paddedFourPowerset hn | e ∈ s} ≤ 17 := by
  have hsub :
      {s ∈ paddedFourPowerset hn | e ∈ s} ⊆
        insert ({e} : Finset (Fin n)) (fourElemSet hn).powerset :=
    fun s hs ↦ by
      obtain ⟨hsX, hes⟩ := Finset.mem_filter.mp hs
      rcases Finset.mem_union.mp hsX with hpow | hsing
      · exact Finset.mem_insert_of_mem hpow
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hsing
        rw [← Finset.mem_singleton.mp hes]
        exact Finset.mem_insert_self ({e} : Finset (Fin n)) _
  calc #{s ∈ paddedFourPowerset hn | e ∈ s}
      ≤ #(insert ({e} : Finset (Fin n)) (fourElemSet hn).powerset) := Finset.card_le_card hsub
    _ ≤ 1 + #((fourElemSet hn).powerset) := by
        have h := Finset.card_insert_le ({e} : Finset (Fin n)) (fourElemSet hn).powerset; omega
    _ = 17 := by rw [Finset.card_powerset, card_fourElemSet]; norm_num

/-- For every `n ≥ 5`, adjoining the serial constraint `x (fourElemSet hn) = 1` breaks coordinate
permutation invariance: there exist a permutation `π : Fin n ≃ Fin n` and an integer point
`(x, y, z)` satisfying `ChvatalILPSerialFeasible` whose reindexing `(x ∘ π.finsetCongr,
y ∘ π.finsetCongr, z)` still satisfies `ChvatalILPFeasible` but violates
`ChvatalILPSerialFeasible`. -/
theorem exists_not_perm_invariant_chvatalILPSerialFeasible {n : ℕ} (hn5 : 5 ≤ n) :
    ∃ (π : Fin n ≃ Fin n) (x y : Finset (Fin n) → ℤ) (z : ℤ),
      ChvatalILPSerialFeasible n (by omega) x y z ∧
        ChvatalILPFeasible n (x ∘ π.finsetCongr) (y ∘ π.finsetCongr) z ∧
        ¬ ChvatalILPSerialFeasible n (by omega) (x ∘ π.finsetCongr) (y ∘ π.finsetCongr) z := by
  let hn4 : 4 ≤ n := by omega
  let π : Fin n ≃ Fin n := Equiv.swap ⟨0, by omega⟩ ⟨4, by omega⟩
  have hfeas₀ :
      ChvatalILPFeasible n (fun s ↦ if s ∈ paddedFourPowerset hn4 then 1 else 0) 0 18 := by
    refine ⟨fun _ _ _ ↦ by simp, fun s t hst ↦ ?_, fun s ↦ ?_, fun e ↦ ?_,
      fun _ _ ↦ rfl, fun e ↦ ?_, isBinaryVec_ite _, isBinaryVec_zero, by omega⟩
    · by_cases ht : t ∈ paddedFourPowerset hn4
      · have hs : s ∈ paddedFourPowerset hn4 := isLowerSet_paddedFourPowerset hn4 hst ht
        simp [hs, ht]
      · simp only [ht, ↓reduceIte]; split_ifs <;> omega
    · simp only [Pi.zero_apply]; split_ifs <;> omega
    · rw [sum_star_ite_mem (paddedFourPowerset hn4) e]
      have hcard_le := card_star_paddedFourPowerset_le hn4 e
      simp only [Pi.zero_apply, Finset.sum_const_zero]
      omega
    · simp [singleton_mem_paddedFourPowerset hn4 e]
  have hser₀ :
      ChvatalILPSerialFeasible n hn4 (fun s ↦ if s ∈ paddedFourPowerset hn4 then 1 else 0) 0 18 :=
    ⟨hfeas₀, by simp [fourElemSet_mem_paddedFourPowerset hn4]⟩
  have hfeas_π :
      ChvatalILPFeasible n
        ((fun s ↦ if s ∈ paddedFourPowerset hn4 then 1 else 0) ∘ π.finsetCongr)
        ((0 : Finset (Fin n) → ℤ) ∘ π.finsetCongr) 18 :=
    (chvatalILPFeasible_comp_finsetCongr π).mpr hfeas₀
  have hnot_mem : π.finsetCongr (fourElemSet hn4) ∉ paddedFourPowerset hn4 := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hpow | hsing
    · have h0_in : (⟨0, by omega⟩ : Fin n) ∈ fourElemSet hn4 := by simp [fourElemSet_def]
      have hπ0 : π ⟨0, by omega⟩ = ⟨4, by omega⟩ := Equiv.swap_apply_left _ _
      have h4_in : (⟨4, by omega⟩ : Fin n) ∈ π.finsetCongr (fourElemSet hn4) := by
        rw [Equiv.finsetCongr_apply]
        exact hπ0 ▸ Finset.mem_map_of_mem π.toEmbedding h0_in
      have h4_s₀ : (⟨4, by omega⟩ : Fin n) ∈ fourElemSet hn4 := Finset.mem_powerset.mp hpow h4_in
      simp [fourElemSet_def, Fin.ext_iff] at h4_s₀
    · obtain ⟨e, _, hEq⟩ := Finset.mem_image.mp hsing
      have hcard := congrArg Finset.card hEq
      simp [Equiv.finsetCongr_apply, card_fourElemSet] at hcard
  refine ⟨π, fun s ↦ if s ∈ paddedFourPowerset hn4 then 1 else 0, 0, 18, hser₀, hfeas_π,
    fun ⟨_, hx1⟩ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hx1
  rw [ite_eq_right hnot_mem] at hx1
  omega

/-- For `4 ≤ n`, branching the root node `⟨∅, ∅⟩` on `{fourElemSet hn}` is valid under
`basicExt` and `basicComp`. -/
theorem canBranch_root_fourElemSet {n : ℕ} (hn : 4 ≤ n) :
    CanBranch (basicExt (n := n)) basicComp ⟨∅, ∅⟩ {fourElemSet hn} := by
  refine ⟨mem_basicExt.mpr ⟨fourElemSet hn, Finset.notMem_empty _, by ext s; simp⟩,
    fun hsub ↦ ?_⟩
  have hin := hsub (mem_basicComp.mpr Finset.Subset.rfl)
  simp at hin

/-- More generally, for any `ext, comp` with `{fourElemSet hn} ∈ ext ∅` and nonempty completion
`comp {fourElemSet hn}`, branching `⟨∅, ∅⟩` on `{fourElemSet hn}` satisfies `CanBranch`. -/
theorem canBranch_root_fourElemSet_of_mem_ext {n : ℕ} (hn : 4 ≤ n)
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    (hext : {fourElemSet hn} ∈ ext ∅) (hne : (comp {fourElemSet hn}).Nonempty) :
    CanBranch ext comp ⟨∅, ∅⟩ {fourElemSet hn} := by
  refine ⟨hext, fun hsub ↦ ?_⟩
  obtain ⟨g, hg⟩ := hne
  have hmem := hsub hg
  simp at hmem

/-- Any solution `(x, y, z)` of `ChvatalILPFeasible` satisfying the left-branch inclusion constraint
`y (fourElemSet hn) = 1` automatically satisfies `x (fourElemSet hn) = 1`
(`ChvatalILPSerialFeasible`). -/
theorem chvatalILPSerialFeasible_of_y_fourElemSet_eq_one {n : ℕ} (hn : 4 ≤ n)
    {x y : Finset (Fin n) → ℤ} {z : ℤ} (hfeas : ChvatalILPFeasible n x y z)
    (hy : y (fourElemSet hn) = 1) : ChvatalILPSerialFeasible n hn x y z := by
  refine ⟨hfeas, ?_⟩
  have hle := hfeas.y_le_x (fourElemSet hn)
  have hx1 := hfeas.isBinaryVec_x.le_one (fourElemSet hn)
  omega

/-- Taking `{fourElemSet hn}` in the initial left child `((⟨∅, ∅⟩ : Node n).branchLeft
{fourElemSet hn})` forces `ChvatalILPSerialFeasible n hn x y z` on every node-feasible point. -/
theorem chvatalILPSerialFeasible_of_branchLeft_fourElemSet {n : ℕ} (hn : 4 ≤ n)
    {B : Finset (Finset (Finset (Fin n)))} {x y : Finset (Fin n) → ℤ} {z : ℤ}
    (hnode : ChvatalNodeILPFeasible n ((⟨∅, B⟩ : Node n).branchLeft {fourElemSet hn}) x y z) :
    ChvatalILPSerialFeasible n hn x y z :=
  chvatalILPSerialFeasible_of_y_fourElemSet_eq_one hn hnode.1
    (hnode.2.1 (fourElemSet hn) (Finset.mem_singleton_self _))

/-- Non-vacuity witness (`4 ≤ n`): the left-child node ILP at `⟨{fourElemSet hn}, ∅⟩` admits a
nontrivial feasible integer point `(x, y, z)` with `y (fourElemSet hn) = 1` and
`x (fourElemSet hn) = 1`. -/
theorem exists_chvatalNodeILPFeasible_branchLeft_fourElemSet {n : ℕ} (hn : 4 ≤ n) :
    ∃ (x y : Finset (Fin n) → ℤ) (z : ℤ),
      ChvatalNodeILPFeasible n ((⟨∅, ∅⟩ : Node n).branchLeft {fourElemSet hn}) x y z ∧
        y (fourElemSet hn) = 1 ∧ x (fourElemSet hn) = 1 := by
  have hfeas :
      ChvatalILPFeasible n
        (fun s ↦ if s ∈ paddedFourPowerset hn then 1 else 0)
        (fun s ↦ if s ∈ ({fourElemSet hn} : Finset (Finset (Fin n))) then 1 else 0) 17 := by
    refine ⟨fun s t hdisj ↦ ?_, fun s t hst ↦ ?_, fun s ↦ ?_, fun e ↦ ?_,
      fun s hs12 ↦ ?_, fun e ↦ ?_, isBinaryVec_ite _, isBinaryVec_ite _, by omega⟩
    · simp only [Finset.mem_singleton]
      by_cases hs : s = fourElemSet hn <;> by_cases ht : t = fourElemSet hn
      · subst hs; subst ht
        have h0_in : (⟨0, by omega⟩ : Fin n) ∈ fourElemSet hn := by simp [fourElemSet_def]
        exact False.elim (Finset.disjoint_left.mp hdisj h0_in h0_in)
      · simp [hs, ht]
      · simp [hs, ht]
      · simp [hs, ht]
    · by_cases ht : t ∈ paddedFourPowerset hn
      · have hs : s ∈ paddedFourPowerset hn := isLowerSet_paddedFourPowerset hn hst ht
        simp [hs, ht]
      · simp only [ht, ↓reduceIte]; split_ifs <;> omega
    · simp only [Finset.mem_singleton]
      by_cases hs : s = fourElemSet hn
      · subst hs
        simp [fourElemSet_mem_paddedFourPowerset hn]
      · simp only [hs, ↓reduceIte]; split_ifs <;> omega
    · rw [sum_star_ite_mem (paddedFourPowerset hn) e, sum_univ_ite_mem {fourElemSet hn},
        Finset.card_singleton, Nat.cast_one]
      have hcard_le := card_star_paddedFourPowerset_le hn e
      omega
    · have hne : s ≠ fourElemSet hn := fun hEq ↦ by
        rw [hEq, card_fourElemSet] at hs12; omega
      simp [Finset.mem_singleton, hne]
    · simp [singleton_mem_paddedFourPowerset hn e]
  have hnode :
      ChvatalNodeILPFeasible n ((⟨∅, ∅⟩ : Node n).branchLeft {fourElemSet hn})
        (fun s ↦ if s ∈ paddedFourPowerset hn then 1 else 0)
        (fun s ↦ if s ∈ ({fourElemSet hn} : Finset (Finset (Fin n))) then 1 else 0) 17 :=
    ⟨hfeas, fun s hs ↦ by rw [Node.branchLeft_curr] at hs; simp [hs], by simp⟩
  have hser := chvatalILPSerialFeasible_of_branchLeft_fourElemSet hn hnode
  exact ⟨_, _, 17, hnode, by simp, hser.2⟩

/-- In the right child spawned by banning `{fourElemSet hn}`, the orbit exclusion inequalities
force `y t = 0` on every `4`-element subset `t : Finset (Fin n)`. -/
theorem y_eq_zero_of_card_eq_four_of_branchRight_fourElemSet {n : ℕ} (hn : 4 ≤ n)
    {N : Node n} {x y : Finset (Fin n) → ℤ} {z : ℤ} {t : Finset (Fin n)}
    (hnode : ChvatalNodeILPFeasible n (N.branchRight {fourElemSet hn}) x y z)
    (ht : #t = 4) : y t = 0 := by
  have ht_iso : {t} ∈ isoClass {fourElemSet hn} :=
    (singleton_mem_isoClass_fourElemSet_iff hn).mpr ht
  have hban := hnode.2.2 {fourElemSet hn} (by simp) {t} ht_iso
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, sub_self] at hban
  have hnonneg := hnode.1.isBinaryVec_y.nonneg t
  omega

/-- **Partitioned leaf-certificate soundness (general `(ext, comp)` form)**: for positive `n`
(`[NeZero n]`), if `(ext, comp)` is an extension-completion pair with `comp ∅ = Finset.univ`,
`SymbreakSteps (chvatalILPPred n) ext comp k {⟨∅, ∅⟩} 𝒩` reaches a finite leaf state `𝒩`, and every
leaf `N ∈ 𝒩` satisfies `¬ existsPred (chvatalILPPred n) (N.concretization comp)`, then
`Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))` holds. -/
theorem hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred {n : ℕ} [NeZero n]
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {k : ℕ} {𝒩 : Finset (Node n)}
    (hext : IsExtCompPair ext comp) (hroot : comp ∅ = Finset.univ)
    (hsteps : SymbreakSteps (chvatalILPPred n) ext comp k {⟨∅, ∅⟩} 𝒩)
    (hleaves : ∀ N ∈ 𝒩, ¬ existsPred (chvatalILPPred n) (N.concretization comp)) :
    Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  have hnot_state : ¬ existsPred (chvatalILPPred n) (stateConcretization comp 𝒩) := by
    rw [stateConcretization_def, existsPred_biUnion]
    rintro ⟨N, hN, hNpred⟩
    exact hleaves N hN hNpred
  have hroot_conc : stateConcretization comp {⟨∅, ∅⟩} = Finset.univ := by
    rw [stateConcretization_singleton, Node.concretization_def, hroot, compSet_empty,
      Finset.sdiff_empty]
  have hnot_univ : ¬ existsPred (chvatalILPPred n) Finset.univ := by
    rw [← hroot_conc, ← existsPred_stateConcretization_iff_of_symbreakSteps hext hsteps]
    exact hnot_state
  rw [existsPred_univ_iff_isSatisfiable,
    not_isSatisfiable_chvatalILPPred_iff_hasChvatalStarBoundOn] at hnot_univ
  exact hnot_univ

/-- Specialization of `hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred` when all nodes have
been pruned (`𝒩 = ∅`). -/
theorem hasChvatalStarBoundOn_of_symbreakSteps_empty {n : ℕ} [NeZero n]
    {ext comp : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))} {k : ℕ}
    (hext : IsExtCompPair ext comp) (hroot : comp ∅ = Finset.univ)
    (hsteps : SymbreakSteps (chvatalILPPred n) ext comp k {⟨∅, ∅⟩} ∅) :
    Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) :=
  hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred hext hroot hsteps
    (fun _ hN ↦ False.elim (Finset.notMem_empty _ hN))

/-- **End-to-end partitioned ILP leaf-certificate soundness**: for positive `n` (`[NeZero n]`), if
`SymbreakSteps` with isomorphism-superset completion reaches a finite leaf state `𝒩` from
`{⟨∅, ∅⟩}`, and for every leaf `N ∈ 𝒩` the node-restricted Chvátal ILP has no zero-cost solution
(`0 < chvatalNodeILPOptVal n N`), then `Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n))`
holds. -/
theorem hasChvatalStarBoundOn_of_leaf_chvatalNodeILP_infeasible {n : ℕ} [NeZero n]
    {ext : Finset (Finset (Fin n)) → Finset (Finset (Finset (Fin n)))}
    {k : ℕ} {𝒩 : Finset (Node n)}
    (hext : IsExtCompPair ext (fun f ↦ {g ∈ Finset.univ | ∃ f' ∈ isoClass f, f' ⊆ g}))
    (hsteps : SymbreakSteps (chvatalILPPred n) ext
      (fun f ↦ {g ∈ Finset.univ | ∃ f' ∈ isoClass f, f' ⊆ g}) k {⟨∅, ∅⟩} 𝒩)
    (hleaves : ∀ N ∈ 𝒩, 0 < chvatalNodeILPOptVal n N) :
    Finset.HasChvatalStarBoundOn (Finset.univ : Finset (Fin n)) := by
  have hroot :
      (fun f : Finset (Finset (Fin n)) ↦
          {g ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))) |
            ∃ f' ∈ isoClass f, f' ⊆ g}) ∅ =
        Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨∅, self_mem_isoClass ∅, Finset.empty_subset g⟩
  refine hasChvatalStarBoundOn_of_symbreakSteps_chvatalILPPred hext hroot hsteps fun N hN hex ↦ ?_
  exact ((chvatalNodeILPOptVal_pos_iff N).mp (hleaves N hN))
    ((exists_chvatalNodeILPFeasible_zero_iff_existsPred N).mpr hex)

end NodeILPAndCertificates

end Papers.arxiv_2608_06432
