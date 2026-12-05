module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06832.GreedyMatching
public import Papers.arxiv_2602_06832.Model
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# LP Relaxation, Frank-Wolfe Algorithm, and Admissible Sequences

Formalization of the bistochastic `\ell_1` LP relaxation (`alg:lp_matching`), Frank-Wolfe
`\ell_1` relaxation (`alg:fw_linear_matching`), admissible asymptotic SCSBM sequences, and finite
`Fin 4` non-vacuity checks from Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded
graph matching* (`arXiv:2602.06832`).

## Main declarations

- `IsSeedFixedDoublyStochastic`, `lpMatchingObj`, `IsLPFeasible`, `IsLPMatchingMinimizer`,
  `IsLPMatchingOutput`, `exists_isLPMatchingMinimizer`, `lpMatchingEstimator`.
- `entrySign`, `IsDoublyStochasticBlock`, `seedAlignedAdj`, `fwResidualRU`, `fwResidualUR`,
  `fwResidualUU`, `fwGradient`, `blockPermMatrix`, `fwStep`, `fwIterate`,
  `isDoublyStochasticBlock_fwIterate`, `uniformBlockMatrix`, `fwEstimator`.
- `IsAdmissibleSCBMSeq`, `exists_admissibleSCBMSeq`, `exists_fin4_nonvacuity_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open Filter

/-! ### 1. Algorithm 3: Bistochastic `ℓ₁` LP relaxation + Hungarian projection -/

section LPMatching

/-- Matrix `D : Matrix V V ℝ` is a seed-fixed doubly stochastic matrix if it lies in the
Birkhoff polytope `doublyStochastic ℝ V` and satisfies `D r (πR r) = 1` for all `r ∈ R`. -/
def IsSeedFixedDoublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (D : Matrix V V ℝ) : Prop :=
  D ∈ doublyStochastic ℝ V ∧ ∀ r ∈ R, D r (πR r) = 1

lemma isSeedFixedDoublyStochastic_iff {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (D : Matrix V V ℝ) :
    IsSeedFixedDoublyStochastic R πR D ↔
      (∀ u v, 0 ≤ D u v) ∧ (∀ u, ∑ v, D u v = 1) ∧ (∀ v, ∑ u, D u v = 1) ∧
        (∀ r ∈ R, D r (πR r) = 1) := by
  simp only [IsSeedFixedDoublyStochastic, mem_doublyStochastic_iff_sum, and_assoc]

lemma isSeedFixedDoublyStochastic_entry_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {r : V} (hr : r ∈ R) {v : V} (hv : v ≠ πR r) :
    D r v = 0 := by
  have hnn : ∀ w : V, 0 ≤ if w = πR r then (0 : ℝ) else D r w := fun w ↦ by
    split_ifs
    · exact le_rfl
    · exact nonneg_of_mem_doublyStochastic hD.1
  have hsum : ∑ w : V, (if w = πR r then (0 : ℝ) else D r w) = 0 := by
    have htot := sum_row_of_mem_doublyStochastic hD.1 r
    have hcomp : ∑ w ∈ ({πR r} : Finset V)ᶜ, D r w = 0 := by
      have hsplit := Finset.sum_add_sum_compl {πR r} (fun w ↦ D r w)
      have h1 : ∑ w ∈ ({πR r} : Finset V), D r w = 1 := by simp [hD.2 r hr]
      linarith
    rw [← Finset.sum_add_sum_compl {πR r} (fun w ↦ if w = πR r then (0 : ℝ) else D r w)]
    have hsing : ∑ w ∈ ({πR r} : Finset V), (if w = πR r then (0 : ℝ) else D r w) = 0 := by simp
    rw [hsing, zero_add, ← hcomp]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : w ≠ πR r := by simpa using hw
    simp [hne]
  have hle : D r v ≤ ∑ w : V, (if w = πR r then (0 : ℝ) else D r w) := by
    have hsingle := Finset.single_le_sum (fun w _ ↦ hnn w) (Finset.mem_univ v)
    simpa [hv] using hsingle
  rw [hsum] at hle
  exact le_antisymm hle (nonneg_of_mem_doublyStochastic hD.1)

lemma isSeedFixedDoublyStochastic_entry_col_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) {r : V} (hr : r ∈ R) {u : V} (hu : u ≠ r) :
    D u (πR r) = 0 := by
  have hnn : ∀ w : V, 0 ≤ if w = r then (0 : ℝ) else D w (πR r) := fun w ↦ by
    split_ifs
    · exact le_rfl
    · exact nonneg_of_mem_doublyStochastic hD.1
  have hsum : ∑ w : V, (if w = r then (0 : ℝ) else D w (πR r)) = 0 := by
    have htot := sum_col_of_mem_doublyStochastic hD.1 (πR r)
    have hcomp : ∑ w ∈ ({r} : Finset V)ᶜ, D w (πR r) = 0 := by
      have hsplit := Finset.sum_add_sum_compl {r} (fun w ↦ D w (πR r))
      have h1 : ∑ w ∈ ({r} : Finset V), D w (πR r) = 1 := by simp [hD.2 r hr]
      linarith
    rw [← Finset.sum_add_sum_compl {r} (fun w ↦ if w = r then (0 : ℝ) else D w (πR r))]
    have hsing : ∑ w ∈ ({r} : Finset V), (if w = r then (0 : ℝ) else D w (πR r)) = 0 := by simp
    rw [hsing, zero_add, ← hcomp]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hne : w ≠ r := by simpa using hw
    simp [hne]
  have hle : D u (πR r) ≤ ∑ w : V, (if w = r then (0 : ℝ) else D w (πR r)) := by
    have hsingle := Finset.single_le_sum (fun w _ ↦ hnn w) (Finset.mem_univ u)
    simpa [hu] using hsingle
  rw [hsum] at hle
  exact le_antisymm hle (nonneg_of_mem_doublyStochastic hD.1)

lemma permMatrix_isSeedFixedDoublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} {π : Equiv.Perm V} (hext : ExtendsSeeds R πR π) :
    IsSeedFixedDoublyStochastic R πR (Equiv.Perm.permMatrix ℝ π) := by
  refine ⟨permMatrix_mem_doublyStochastic, fun r hr ↦ ?_⟩
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp [hext r hr]

/-- Adjacency-alignment `ℓ₁` LP objective `‖A D - D B‖₁ = ∑_{u, v} |(A D - D B)_{uv}|`. -/
noncomputable def lpMatchingObj {V : Type*} [Fintype V] (A B : SimpleGraph V)
    (D : Matrix V V ℝ) : ℝ := by
  classical
  exact ∑ u : V, ∑ v : V, |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)|

lemma lpMatchingObj_def {V : Type*} [Fintype V] (A B : SimpleGraph V) (D : Matrix V V ℝ) :
    lpMatchingObj A B D = by
      classical
      exact ∑ u : V, ∑ v : V, |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)| := rfl

lemma continuous_lpMatchingObj {V : Type*} [Fintype V] (A B : SimpleGraph V) :
    Continuous (lpMatchingObj A B : Matrix V V ℝ → ℝ) := by
  classical
  refine continuous_finsetSum Finset.univ fun u _ ↦
    continuous_finsetSum Finset.univ fun v _ ↦ ?_
  refine Continuous.abs (Continuous.sub ?_ ?_)
  · simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun w _ ↦ ?_
    exact continuous_const.mul ((continuous_apply v).comp (continuous_apply w))
  · simp only [Matrix.mul_apply]
    refine continuous_finsetSum Finset.univ fun w _ ↦ ?_
    have hw : Continuous (fun D : Matrix V V ℝ ↦ D u w) :=
      (continuous_apply w).comp (continuous_apply u)
    exact hw.mul continuous_const

/-- Feasibility of the slack pair `(D, Y)` in Algorithm 3's linearized `ℓ₁` LP. -/
def IsLPFeasible {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    [DecidableRel A.Adj] [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) (D Y : Matrix V V ℝ) : Prop :=
  IsSeedFixedDoublyStochastic R πR D ∧
    ∀ u v, |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)| ≤ Y u v

lemma lpMatchingObj_le_sum_of_isLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]
    {R : Finset V} {πR : V → V} {D Y : Matrix V V ℝ}
    (h : IsLPFeasible A B R πR D Y) :
    lpMatchingObj A B D ≤ ∑ u : V, ∑ v : V, Y u v := by
  classical
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  convert h.2 u v

lemma isLPFeasible_abs {V : Type*} [Fintype V] [DecidableEq V] {A B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj]
    {R : Finset V} {πR : V → V} {D : Matrix V V ℝ}
    (hD : IsSeedFixedDoublyStochastic R πR D) :
    IsLPFeasible A B R πR D
      (Matrix.of fun u v ↦ |((A.adjMatrix ℝ * D - D * B.adjMatrix ℝ) u v)|) :=
  ⟨hD, fun _ _ ↦ le_rfl⟩

/-- Matrix `D` minimizes `lpMatchingObj A B` over all seed-fixed doubly stochastic matrices. -/
def IsLPMatchingMinimizer {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V) (D : Matrix V V ℝ) : Prop :=
  IsSeedFixedDoublyStochastic R πR D ∧
    ∀ D' : Matrix V V ℝ, IsSeedFixedDoublyStochastic R πR D' →
      lpMatchingObj A B D ≤ lpMatchingObj A B D'

lemma isCompact_isSeedFixedDoublyStochastic {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) :
    IsCompact {D : Matrix V V ℝ | IsSeedFixedDoublyStochastic R πR D} := by
  have hsub : {D : Matrix V V ℝ | IsSeedFixedDoublyStochastic R πR D} ⊆
      (Set.Icc (0 : ℝ) 1).matrix := fun D hD u v ↦
    ⟨nonneg_of_mem_doublyStochastic hD.1, le_one_of_mem_doublyStochastic hD.1⟩
  refine (IsCompact.matrix isCompact_Icc).of_isClosed_subset ?_ hsub
  have hentry : ∀ u v : V, Continuous (fun D : Matrix V V ℝ ↦ D u v) := fun u v ↦
    (continuous_apply v).comp (continuous_apply u)
  have hclosed_nn : IsClosed (⋂ u : V, ⋂ v : V, {D : Matrix V V ℝ | 0 ≤ D u v}) :=
    isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      isClosed_le continuous_const (hentry u v)
  have hclosed_row : IsClosed (⋂ u : V, {D : Matrix V V ℝ | ∑ v, D u v = 1}) :=
    isClosed_iInter fun u ↦
      isClosed_eq (continuous_finsetSum Finset.univ fun v _ ↦ hentry u v) continuous_const
  have hclosed_col : IsClosed (⋂ v : V, {D : Matrix V V ℝ | ∑ u, D u v = 1}) :=
    isClosed_iInter fun v ↦
      isClosed_eq (continuous_finsetSum Finset.univ fun u _ ↦ hentry u v) continuous_const
  have hclosed_seed :
      IsClosed (⋂ r : V, ⋂ (_ : r ∈ R), {D : Matrix V V ℝ | D r (πR r) = 1}) :=
    isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hentry r (πR r)) continuous_const
  have heq : {D : Matrix V V ℝ | IsSeedFixedDoublyStochastic R πR D} =
      (⋂ u : V, ⋂ v : V, {D : Matrix V V ℝ | 0 ≤ D u v}) ∩
      (⋂ u : V, {D : Matrix V V ℝ | ∑ v, D u v = 1}) ∩
      (⋂ v : V, {D : Matrix V V ℝ | ∑ u, D u v = 1}) ∩
      (⋂ r : V, ⋂ (_ : r ∈ R), {D : Matrix V V ℝ | D r (πR r) = 1}) := by
    ext D
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      isSeedFixedDoublyStochastic_iff, and_assoc]
  rw [heq]
  exact ((hclosed_nn.inter hclosed_row).inter hclosed_col).inter hclosed_seed

lemma exists_isLPMatchingMinimizer {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) {πR : V → V} (hinj : Set.InjOn πR R) :
    ∃ D : Matrix V V ℝ, IsLPMatchingMinimizer A B R πR D := by
  obtain ⟨πU⟩ := exists_unrevealed_equiv hinj
  let π₀ := combineMatchingPerm R πR hinj πU
  have hext : ExtendsSeeds R πR π₀ := fun r hr ↦ by simp [π₀, hr]
  have hπ₀ : IsSeedFixedDoublyStochastic R πR (Equiv.Perm.permMatrix ℝ π₀) :=
    permMatrix_isSeedFixedDoublyStochastic hext
  have hne : ({D : Matrix V V ℝ | IsSeedFixedDoublyStochastic R πR D}).Nonempty :=
    ⟨Equiv.Perm.permMatrix ℝ π₀, hπ₀⟩
  obtain ⟨D, hD, hmin⟩ := (isCompact_isSeedFixedDoublyStochastic R πR).exists_isMinOn hne
    (continuous_lpMatchingObj A B).continuousOn
  exact ⟨D, hD, fun D' hD' ↦ hmin hD'⟩

/-- An output `πhat` is a valid Algorithm 3 LP+Hungarian output if it extends `πR` via an
unrevealed bijection maximizing the unrevealed block `D_{U,U}` weight of some LP minimizer `D`. -/
def IsLPMatchingOutput {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (A B : SimpleGraph V) (πR : V → V) (πhat : V → V) : Prop :=
  ∃ (D : Matrix V V ℝ) (πU : unrevealedSet R ≃ unrevealedTarget R πR),
    IsLPMatchingMinimizer A B R πR D ∧
    πhat = combineMatchings R πR πU ∧
    BipartiteAssignment.IsMinWeightMatching (fun _ _ ↦ True)
      (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦ -(D u.1 v.1)) πU

/-- Concrete LP-relaxation + Hungarian-projection estimator for Algorithm 3. -/
noncomputable def lpMatchingEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) : MatchingEstimator V := fun A B πR _ ↦ by
  classical
  exact if hinj : Set.InjOn πR R then
    let D := Classical.choose (exists_isLPMatchingMinimizer A B R hinj)
    let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
        BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
      let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
    combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦ -(D u.1 v.1)) hex))
  else id

lemma isLPMatchingOutput_lpMatchingEstimator {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    IsLPMatchingOutput R A B πR (lpMatchingEstimator R A B πR σR) := by
  classical
  let D := Classical.choose (exists_isLPMatchingMinimizer A B R hinj)
  let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
      BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
    let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
  have hdef : lpMatchingEstimator R A B πR σR = combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦ -(D u.1 v.1)) hex)) := by
    simp [lpMatchingEstimator, hinj, D]
  rw [hdef]
  exact ⟨D, _, Classical.choose_spec (exists_isLPMatchingMinimizer A B R hinj), rfl,
    Classical.choose_spec (BipartiteAssignment.exists_isMinWeightMatching_of_exists _ hex)⟩

lemma lpMatchingEstimator_extendsSeeds {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    ExtendsSeeds R πR (lpMatchingEstimator R A B πR σR) := by
  rcases isLPMatchingOutput_lpMatchingEstimator A B hinj σR with ⟨_, πU, _, h, _⟩
  rw [h]; exact extendsSeeds_combineMatchings R πR πU

lemma lpMatchingEstimator_bijective {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    Function.Bijective (lpMatchingEstimator R A B πR σR) := by
  rcases isLPMatchingOutput_lpMatchingEstimator A B hinj σR with ⟨_, πU, _, h, _⟩
  rw [h]; exact combineMatchings_bijective hinj πU

lemma isLabelEquivariant_lpMatchingEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) : IsLabelEquivariant (lpMatchingEstimator R) := by
  intro _ _ _ _ _; rfl

end LPMatching

/-! ### 2. Algorithm 4: Frank–Wolfe `ℓ₁` relaxation -/

section FrankWolfe

/-- Sign subgradient entrywise on real matrices. -/
noncomputable def entrySign {α β : Type*} (M : Matrix α β ℝ) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ if M i j > 0 then 1 else if M i j < 0 then -1 else 0

/-- Doubly stochastic block matrix `D_{U, U}` on `unrevealedSet R × unrevealedTarget R πR`. -/
def IsDoublyStochasticBlock {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V)
    (πR : V → V) (D : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) : Prop :=
  (∀ u v, 0 ≤ D u v) ∧ (∀ u, ∑ v, D u v = 1) ∧ (∀ v, ∑ u, D u v = 1)

/-- Seed-aligned adjacency indicator `B̃(i, j)` obtained by aligning `R` via `πR`. -/
def seedAlignedAdj {V : Type*} [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (R : Finset V) (πR : V → V) (u v : V) : ℝ :=
  let φ : V → V := fun x ↦ if x ∈ R then πR x else x
  if B.Adj (φ u) (φ v) then 1 else 0

/-- Frank–Wolfe residual block `R_{R, U} = B̃_{R, U} D_{U, U} - A_{R, U}`. -/
noncomputable def fwResidualRU {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V)
    (D : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) :
    Matrix R (unrevealedTarget R πR) ℝ := by
  classical
  exact Matrix.of fun r v ↦
    (∑ w : unrevealedSet R, seedAlignedAdj B R πR r.1 w.1 * D w v) -
      if A.Adj r.1 v.1 then 1 else 0

/-- Frank–Wolfe residual block `R_{U, R} = B̃_{U, R} - D_{U, U} A_{U, R}`. -/
noncomputable def fwResidualUR {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V)
    (D : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) :
    Matrix (unrevealedSet R) R ℝ := by
  classical
  exact Matrix.of fun u r ↦
    seedAlignedAdj B R πR u.1 r.1 -
      ∑ w : unrevealedTarget R πR, D u w * (if A.Adj w.1 r.1 then 1 else 0)

/-- Frank–Wolfe residual block `R_{U, U} = B̃_{U, U} D_{U, U} - D_{U, U} A_{U, U}`. -/
noncomputable def fwResidualUU {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V)
    (D : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) :
    Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ := by
  classical
  exact Matrix.of fun u v ↦
    (∑ w : unrevealedSet R, seedAlignedAdj B R πR u.1 w.1 * D w v) -
      ∑ w : unrevealedTarget R πR, D u w * (if A.Adj w.1 v.1 then 1 else 0)

/-- Subgradient of the Frank–Wolfe `ℓ₁` objective with respect to `D_{U, U}`. -/
noncomputable def fwGradient {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V)
    (D : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) :
    Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ := by
  classical
  let GRU := entrySign (fwResidualRU A B R πR D)
  let GUR := entrySign (fwResidualUR A B R πR D)
  let GUU := entrySign (fwResidualUU A B R πR D)
  exact Matrix.of fun u v ↦
    (∑ r : R, seedAlignedAdj B R πR r.1 u.1 * GRU r v) -
      (∑ r : R, GUR u r * (if A.Adj v.1 r.1 then 1 else 0)) +
      (∑ w : unrevealedSet R, seedAlignedAdj B R πR w.1 u.1 * GUU w v) -
      (∑ w : unrevealedTarget R πR, GUU u w * (if A.Adj v.1 w.1 then 1 else 0))

/-- Matrix entry indicator for a bijection `m : unrevealedSet R ≃ unrevealedTarget R πR`. -/
def blockPermMatrix {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (πR : V → V)
    (m : unrevealedSet R ≃ unrevealedTarget R πR) :
    Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ :=
  Matrix.of fun u v ↦ if m u = v then 1 else 0

lemma isDoublyStochasticBlock_blockPermMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) (m : unrevealedSet R ≃ unrevealedTarget R πR) :
    IsDoublyStochasticBlock R πR (blockPermMatrix R πR m) := by
  refine ⟨fun u v ↦ by dsimp [blockPermMatrix]; split_ifs <;> norm_num, fun u ↦ ?_, fun v ↦ ?_⟩
  · simp [blockPermMatrix]
  · simp only [blockPermMatrix, Matrix.of_apply]
    rw [← Equiv.sum_comp m.symm (fun u' : unrevealedSet R ↦ if m u' = v then (1 : ℝ) else 0)]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_ite_eq']
    simp

/-- Single Frank–Wolfe iteration minimizing `⟨∇f(D), S⟩` over
`unrevealedSet R ≃ unrevealedTarget R πR` with step size `γ_t = 1 / (t + 2)`. -/
noncomputable def fwStep {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R) (t : ℕ)
    (D : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) :
    Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ :=
  let G := fwGradient A B R πR D
  let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
      BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
    let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
  let m : unrevealedSet R ≃ unrevealedTarget R πR := Classical.choose
    (BipartiteAssignment.exists_isMinWeightMatching_of_exists
      (fun u v ↦ G u v) hex)
  let S := blockPermMatrix R πR m
  let γ : ℝ := 1 / ((t : ℝ) + 2)
  (1 - γ) • D + γ • S

/-- `T` iterations of Algorithm 4 starting from `D₀`. -/
noncomputable def fwIterate {V : Type*} [Fintype V] [DecidableEq V] (A B : SimpleGraph V)
    (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    (D₀ : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ) : ℕ →
    Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ
  | 0 => D₀
  | t + 1 => fwStep A B R πR hinj t (fwIterate A B R πR hinj D₀ t)

lemma isDoublyStochasticBlock_convex_comb {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V}
    {D S : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ}
    (hD : IsDoublyStochasticBlock R πR D) (hS : IsDoublyStochasticBlock R πR S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsDoublyStochasticBlock R πR ((1 - γ) • D + γ • S) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) (hD.1 u v)) (mul_nonneg hγ0 (hS.1 u v))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hD.2.1 u, hS.2.1 u, mul_one]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hD.2.2 v, hS.2.2 v, mul_one]
    ring

lemma isDoublyStochasticBlock_fwIterate {V : Type*} [Fintype V] [DecidableEq V]
    (A B : SimpleGraph V) (R : Finset V) (πR : V → V) (hinj : Set.InjOn πR R)
    {D₀ : Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ}
    (hD₀ : IsDoublyStochasticBlock R πR D₀) (T : ℕ) :
    IsDoublyStochasticBlock R πR (fwIterate A B R πR hinj D₀ T) := by
  induction T with
  | zero => exact hD₀
  | succ t ih =>
    dsimp [fwIterate, fwStep]
    refine isDoublyStochasticBlock_convex_comb ih (isDoublyStochasticBlock_blockPermMatrix _ _ _)
      ?_ ?_
    · positivity
    · rw [div_le_one (by positivity)]; linarith

/-- Uniform doubly stochastic initialization on `unrevealedSet R × unrevealedTarget R πR`. -/
noncomputable def uniformBlockMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (πR : V → V) :
    Matrix (unrevealedSet R) (unrevealedTarget R πR) ℝ :=
  Matrix.of fun _ _ ↦ 1 / ((unrevealedSet R).card : ℝ)

lemma isDoublyStochasticBlock_uniformBlockMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} {πR : V → V} (hinj : Set.InjOn πR R) (hne : (unrevealedSet R).Nonempty) :
    IsDoublyStochasticBlock R πR (uniformBlockMatrix R πR) := by
  have hpos : (0 : ℝ) < ((unrevealedSet R).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard : Fintype.card (unrevealedTarget R πR) = (unrevealedSet R).card := by
    rw [Fintype.card_coe]
    exact card_unrevealedTarget_eq_card_unrevealedSet hinj
  refine ⟨fun _ _ ↦ div_nonneg zero_le_one hpos.le, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [uniformBlockMatrix, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hcard, mul_one_div_cancel hpos.ne']
  · simp only [uniformBlockMatrix, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_coe]
    exact mul_one_div_cancel hpos.ne'

/-- Concrete Frank–Wolfe + Hungarian-projection estimator for Algorithm 4. -/
noncomputable def fwEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (T : ℕ) : MatchingEstimator V := fun A B πR _ ↦ by
  classical
  exact if hinj : Set.InjOn πR R then
    let W := fwIterate A B R πR hinj (uniformBlockMatrix R πR) T
    let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
        BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
      let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
    combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦ -(W u v)) hex))
  else id

lemma fwEstimator_extendsSeeds {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (T : ℕ) (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    ExtendsSeeds R πR (fwEstimator R T A B πR σR) := by
  classical
  let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
      BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
    let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
  have hdef : fwEstimator R T A B πR σR = combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
          -(fwIterate A B R πR hinj (uniformBlockMatrix R πR) T u v)) hex)) := by
    simp [fwEstimator, hinj]
  rw [hdef]
  exact extendsSeeds_combineMatchings R πR _

lemma fwEstimator_bijective {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (T : ℕ) (A B : SimpleGraph V) {πR : V → V} (hinj : Set.InjOn πR R)
    (σR : V → Bool) :
    Function.Bijective (fwEstimator R T A B πR σR) := by
  classical
  let hex : ∃ m : unrevealedSet R ≃ unrevealedTarget R πR,
      BipartiteAssignment.IsPerfectMatching (fun _ _ ↦ True) m :=
    let ⟨m⟩ := exists_unrevealed_equiv hinj; ⟨m, fun _ ↦ trivial⟩
  have hdef : fwEstimator R T A B πR σR = combineMatchings R πR (Classical.choose
      (BipartiteAssignment.exists_isMinWeightMatching_of_exists
        (fun (u : unrevealedSet R) (v : unrevealedTarget R πR) ↦
          -(fwIterate A B R πR hinj (uniformBlockMatrix R πR) T u v)) hex)) := by
    simp [fwEstimator, hinj]
  rw [hdef]
  exact combineMatchings_bijective hinj _

lemma isLabelEquivariant_fwEstimator {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (T : ℕ) : IsLabelEquivariant (fwEstimator R T) := by
  intro _ _ _ _ _; rfl

end FrankWolfe

/-! ### 3. Admissible asymptotic SCSBM sequences and non-vacuity checks -/

section AdmissibleSequences

/-- Sequence of SCSBM instances on `Fin n` with balanced communities, balanced seeds, and
`|U_n| / n^{1 - α} → 1` (`|U_n| = n - |R_n|`) for `α ∈ (0, 1)`. -/
structure IsAdmissibleSCBMSeq (α : ℝ) (Rseq : (n : ℕ) → Finset (Fin n))
    (labSeq : (n : ℕ) → Fin n → Bool) : Prop where
  alpha_mem : α ∈ Set.Ioo (0 : ℝ) 1
  balanced_comm : ∀ n, Even n → IsBalancedCommunities (Fin n) (labSeq n)
  balanced_seeds : ∀ n, Even n → IsBalancedSeeds (Fin n) (labSeq n) (Rseq n)
  unrevealed_asymp :
    Tendsto (fun n : ℕ ↦ ((unrevealedSet (Rseq (2 * n + 2))).card : ℝ) /
      ((2 * n + 2 : ℝ) ^ (1 - α))) atTop (nhds 1)

/-- Canonical constructive witness of an `IsAdmissibleSCBMSeq` for every `α ∈ (0, 1)`. -/
lemma exists_admissibleSCBMSeq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Rseq : (n : ℕ) → Finset (Fin n)) (labSeq : (n : ℕ) → Fin n → Bool),
      IsAdmissibleSCBMSeq α Rseq labSeq := by
  let labSeq : (n : ℕ) → Fin n → Bool := fun _ i ↦ decide (i.1 % 2 = 0)
  let hnat : ℕ → ℕ := fun n ↦
    if n = 0 then 0 else min (n / 2) (Nat.floor (((n : ℝ) ^ (1 - α)) / 2))
  let Rseq : (n : ℕ) → Finset (Fin n) := fun n ↦
    Finset.univ.filter fun i : Fin n ↦ hnat n ≤ i.1 / 2
  have hlab_bal : ∀ n, Even n → IsBalancedCommunities (Fin n) (labSeq n) := fun n hn ↦ by
    rcases hn with ⟨m, rfl⟩
    rw [isBalancedCommunities_iff]
    refine Finset.card_bij (fun i _ ↦ ⟨(i.1 + 1) % (m + m), Nat.mod_lt _ (by
        have : i.1 < m + m := i.isLt; omega)⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, labSeq, decide_eq_true_eq,
        decide_eq_false_iff_not] at hi ⊢
      have hlt : i.1 < m + m := i.isLt
      have hne : i.1 + 1 < m + m := by
        by_contra hge
        have heq : i.1 = m + m - 1 := by omega
        omega
      rw [Nat.mod_eq_of_lt hne]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, labSeq,
        decide_eq_true_eq] at hi₁ hi₂
      have h1 : i₁.1 + 1 < m + m := by have := i₁.isLt; omega
      have h2 : i₂.1 + 1 < m + m := by have := i₂.isLt; omega
      have heqv := congrArg Fin.val h
      simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heqv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, labSeq,
        decide_eq_false_iff_not] at hj
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 ↦ hj (by simp [h0]))
      refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [labSeq, decide_eq_true_eq]; omega
      · ext; simp [Nat.sub_add_cancel hj_pos, Nat.mod_eq_of_lt j.isLt]
  refine ⟨Rseq, labSeq, hα, hlab_bal, ?_, ?_⟩
  · intro n hn
    rcases hn with ⟨m, rfl⟩
    rw [isBalancedSeeds_iff]
    refine Finset.card_bij (fun i _ ↦ ⟨(i.1 + 1) % (m + m), Nat.mod_lt _ (by
        have : i.1 < m + m := i.isLt; omega)⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rseq, labSeq,
        decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢
      have hlt : i.1 < m + m := i.isLt
      have hne : i.1 + 1 < m + m := by omega
      rw [Nat.mod_eq_of_lt hne]
      exact ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rseq, labSeq,
        decide_eq_true_eq] at hi₁ hi₂
      have hlt1 : i₁.1 + 1 < m + m := by have := i₁.isLt; omega
      have hlt2 : i₂.1 + 1 < m + m := by have := i₂.isLt; omega
      have heqv := congrArg Fin.val h
      simp only [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heqv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rseq, labSeq,
        decide_eq_false_iff_not] at hj
      have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 ↦ hj.2 (by simp [h0]))
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [Rseq, Finset.mem_filter, Finset.mem_univ, true_and, labSeq, decide_eq_true_eq]
        exact ⟨by omega, by omega⟩
      · ext; simp [Nat.sub_add_cancel hj_pos, Nat.mod_eq_of_lt j.isLt]
  · have hcard_U : ∀ m : ℕ, (unrevealedSet (Rseq (2 * m + 2))).card = 2 * hnat (2 * m + 2) := by
      intro m
      rw [unrevealedSet_def]
      have hcompl : (Rseq (2 * m + 2))ᶜ =
          Finset.univ.filter fun i : Fin (2 * m + 2) ↦ i.1 / 2 < hnat (2 * m + 2) := by
        ext i; simp [Rseq]
      rw [hcompl]
      have hle : hnat (2 * m + 2) ≤ m + 1 := by
        dsimp [hnat]
        exact min_le_left _ _ |>.trans (by omega)
      have heq_lt : ∀ i : Fin (2 * m + 2),
          (i.1 / 2 < hnat (2 * m + 2)) ↔ i.1 < 2 * hnat (2 * m + 2) := fun i ↦ by omega
      trans (Finset.univ.filter fun i : Fin (2 * m + 2) ↦ i.1 < 2 * hnat (2 * m + 2)).card
      · congr 1; ext i; simp [heq_lt]
      · refine (Finset.card_bij (β := Fin (2 * hnat (2 * m + 2)))
            (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_).trans
          (Fintype.card_fin _)
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin (2 * hnat (2 * m + 2)) → ℕ) h)
        · intro j _
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    have hev : ∀ᶠ n : ℕ in atTop,
        ((unrevealedSet (Rseq (2 * n + 2))).card : ℝ) / ((2 * n + 2 : ℝ) ^ (1 - α)) =
          (2 * (Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) : ℝ)) /
            ((2 * n + 2 : ℝ) ^ (1 - α)) := by
      filter_upwards with n
      rw [hcard_U n]
      have hN : (1 : ℝ) ≤ (2 * n + 2 : ℝ) := by norm_cast; omega
      have hpow_le : (2 * n + 2 : ℝ) ^ (1 - α) ≤ (2 * n + 2 : ℝ) := by
        calc (2 * n + 2 : ℝ) ^ (1 - α) ≤ (2 * n + 2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN (by linarith [hα.1])
          _ = (2 * n + 2 : ℝ) := Real.rpow_one _
      have hfloor_le : Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) ≤ (2 * n + 2) / 2 := by
        refine Nat.floor_le_of_le ?_
        have h1 : (((2 * n + 2) / 2 : ℕ) : ℝ) = (n + 1 : ℝ) := by norm_cast; omega
        have h2 : ((2 * n + 2 : ℕ) : ℝ) = (2 * n + 2 : ℝ) := by norm_cast
        linarith
      have hmin : hnat (2 * n + 2) = Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) := by
        dsimp [hnat]
        have hcast : ((2 * n + 2 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        exact min_eq_right hfloor_le
      rw [hmin]
      push_cast
      rfl
    rw [tendsto_congr' hev]
    have hden_pos : ∀ n : ℕ, 0 < (2 * n + 2 : ℝ) ^ (1 - α) := fun n ↦
      Real.rpow_pos_of_pos (by positivity) _
    have hlow : ∀ n : ℕ, 1 - 2 / ((2 * n + 2 : ℝ) ^ (1 - α)) ≤
        (2 * (Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) : ℝ)) /
          ((2 * n + 2 : ℝ) ^ (1 - α)) := fun n ↦ by
      have hlt : ((2 * n + 2 : ℝ) ^ (1 - α)) / 2 - 1 <
          (Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hmul : (2 * n + 2 : ℝ) ^ (1 - α) - 2 ≤
          2 * (Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) : ℝ) := by linarith
      have hsub : 1 - 2 / ((2 * n + 2 : ℝ) ^ (1 - α)) =
          ((2 * n + 2 : ℝ) ^ (1 - α) - 2) / ((2 * n + 2 : ℝ) ^ (1 - α)) := by
        rw [sub_div, div_self (hden_pos n).ne']
      rw [hsub]
      exact div_le_div_of_nonneg_right hmul (hden_pos n).le
    have hupp : ∀ n : ℕ,
        (2 * (Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) : ℝ)) /
          ((2 * n + 2 : ℝ) ^ (1 - α)) ≤ 1 := fun n ↦ by
      have hfl : (Nat.floor (((2 * n + 2 : ℝ) ^ (1 - α)) / 2) : ℝ) ≤
          ((2 * n + 2 : ℝ) ^ (1 - α)) / 2 :=
        Nat.floor_le (by positivity)
      rw [div_le_one (hden_pos n)]
      linarith
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (2 * n + 2 : ℝ) ^ (1 - α)) atTop atTop := by
      have hbase : Tendsto (fun n : ℕ ↦ (2 * n + 2 : ℝ)) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun n hn ↦ ?_⟩
        have h1 : B ≤ (Nat.ceil (max B 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
        have h2 : (Nat.ceil (max B 0) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (tendsto_rpow_atTop (sub_pos.mpr hα.2)).comp hbase
    have hzero : Tendsto (fun n : ℕ ↦ 1 - 2 / ((2 * n + 2 : ℝ) ^ (1 - α))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hzero tendsto_const_nhds hlow hupp

/-- Non-vacuity witness on `Fin 4` showing balanced communities/seeds, exact `id` recovery
for Hungarian and Greedy when `{0, 1}` are revealed and `{2, 3}` have distinct seed neighborhoods
`(0 ~ 2, 1 ~ 3)`, and well-definedness (seed extension + bijectivity) of LP and Frank–Wolfe. -/
lemma exists_fin4_nonvacuity_witness :
    let V := Fin 4
    let R : Finset V := {0, 1}
    let lab : V → Bool := fun i ↦ decide (i.1 % 2 = 0)
    let A : SimpleGraph V := SimpleGraph.fromEdgeSet {s(0, 2), s(1, 3)}
    let B : SimpleGraph V := SimpleGraph.fromEdgeSet {s(0, 2), s(1, 3)}
    IsBalancedCommunities V lab ∧ IsBalancedSeeds V lab R ∧
      ExtendsSeeds R id (hungarianEstimator R A B id lab) ∧
      hungarianEstimator R A B id lab = id ∧
      ExtendsSeeds R id (greedyEstimator R A B id lab) ∧
      greedyEstimator R A B id lab = id ∧
      ExtendsSeeds R id (lpMatchingEstimator R A B id lab) ∧
      Function.Bijective (lpMatchingEstimator R A B id lab) ∧
      ExtendsSeeds R id (fwEstimator R 1 A B id lab) ∧
      Function.Bijective (fwEstimator R 1 A B id lab) := by
  intro V R lab A B
  have hbal : IsBalancedCommunities V lab := by
    rw [isBalancedCommunities_iff]; decide
  have hseeds : IsBalancedSeeds V lab R := by
    rw [isBalancedSeeds_iff]; decide
  have hinj : Set.InjOn (id : V → V) R := Set.injOn_id (R : Set V)
  have h2_mem : (2 : V) ∈ unrevealedSet R := by decide
  have h3_mem : (3 : V) ∈ unrevealedSet R := by decide
  have h2_tgt : (2 : V) ∈ unrevealedTarget R id := by decide
  have h3_tgt : (3 : V) ∈ unrevealedTarget R id := by decide
  have hU_mem : ∀ x : V, x ∈ unrevealedSet R → x = 2 ∨ x = 3 := by decide
  have h01 : (0 : V) ≠ 1 := by decide
  have h2R : (2 : V) ∉ R := by decide
  have h3R : (3 : V) ∉ R := by decide
  have h20 : (2 : V) ≠ 0 := by decide
  have h21 : (2 : V) ≠ 1 := by decide
  have h30 : (3 : V) ≠ 0 := by decide
  have h31 : (3 : V) ≠ 1 := by decide
  have h23 : (2 : V) ≠ 3 := by decide
  have h32 : (3 : V) ≠ 2 := by decide
  have huniq : ∀ m : unrevealedSet R ≃ unrevealedTarget R id,
      m ⟨2, h2_mem⟩ = ⟨2, h2_tgt⟩ ∨ m ⟨2, h2_mem⟩ = ⟨3, h3_tgt⟩ := by
    intro m
    have hmem : (m ⟨2, h2_mem⟩).1 ∈ unrevealedTarget R id := (m ⟨2, h2_mem⟩).2
    have hfin : ∀ x : V, x ∈ unrevealedTarget R id → x = 2 ∨ x = 3 := by decide
    rcases hfin _ hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have h3_val : ∀ (m : unrevealedSet R ≃ unrevealedTarget R id),
      m ⟨2, h2_mem⟩ = ⟨2, h2_tgt⟩ → m ⟨3, h3_mem⟩ = ⟨3, h3_tgt⟩ := by
    intro m hm2
    have hne : m ⟨3, h3_mem⟩ ≠ m ⟨2, h2_mem⟩ :=
      m.injective.ne (ne_of_apply_ne Subtype.val h32)
    have hfin : ∀ x : V, x ∈ unrevealedTarget R id → x ≠ 2 → x = 3 := by decide
    exact Subtype.ext (hfin _ (m ⟨3, h3_mem⟩).2 (fun h ↦ hne (Subtype.ext h |>.trans hm2.symm)))
  have hA20 : A.Adj 2 0 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    decide
  have hA21 : ¬ A.Adj 2 1 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    decide
  have hA30 : ¬ A.Adj 3 0 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    decide
  have hA31 : A.Adj 3 1 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    decide
  have hB20 : B.Adj 2 0 := hA20
  have hB21 : ¬ B.Adj 2 1 := hA21
  have hB30 : ¬ B.Adj 3 0 := hA30
  have hB31 : B.Adj 3 1 := hA31
  have hscore22 : overlapScore A B R id 2 2 = 1 := by
    classical
    rw [overlapScore_eq_card_filter]
    have hset : R.filter (fun r ↦ A.Adj 2 r ∧ B.Adj 2 (id r)) = {0} := by
      ext r; fin_cases r
      · simp [R, hA20, hB20]
      · simp [R, hA21, h01.symm]
      · simp [h2R, h20]
      · simp [h3R, h30]
    rw [hset]; simp
  have hscore33 : overlapScore A B R id 3 3 = 1 := by
    classical
    rw [overlapScore_eq_card_filter]
    have hset : R.filter (fun r ↦ A.Adj 3 r ∧ B.Adj 3 (id r)) = {1} := by
      ext r; fin_cases r
      · simp [R, hA30, h01]
      · simp [R, hA31, hB31]
      · simp [h2R, h21]
      · simp [h3R, h31]
    rw [hset]; simp
  have hscore23 : overlapScore A B R id 2 3 = 0 := by
    classical
    rw [overlapScore_eq_card_filter]
    have hset : R.filter (fun r ↦ A.Adj 2 r ∧ B.Adj 3 (id r)) = ∅ := by
      ext r; fin_cases r
      · simp [R, hB30]
      · simp [R, hA21]
      · simp [h2R]
      · simp [h3R]
    rw [hset]; simp
  have hscore32 : overlapScore A B R id 3 2 = 0 := by
    classical
    rw [overlapScore_eq_card_filter]
    have hset : R.filter (fun r ↦ A.Adj 3 r ∧ B.Adj 2 (id r)) = ∅ := by
      ext r; fin_cases r
      · simp [R, hA30]
      · simp [R, hB21]
      · simp [h2R]
      · simp [h3R]
    rw [hset]; simp
  have hsub_univ : (Finset.univ : Finset (unrevealedSet R)) = {⟨2, h2_mem⟩, ⟨3, h3_mem⟩} := by
    ext ⟨x, hx⟩
    rcases hU_mem x hx with rfl | rfl <;> simp
  have h23_ne : (⟨2, h2_mem⟩ : unrevealedSet R) ≠ ⟨3, h3_mem⟩ :=
    ne_of_apply_ne Subtype.val h23
  have hhung : hungarianEstimator R A B id lab = id := by
    have hout := isHungarianOutput_hungarianEstimator (R := R) A B hinj lab
    rw [isHungarianOutput_iff_max_score] at hout
    rcases hout with ⟨πU, hpi, hmax⟩
    have hm2 : πU ⟨2, h2_mem⟩ = ⟨2, h2_tgt⟩ := by
      rcases huniq πU with h2 | h3
      · exact h2
      · exfalso
        let idU : unrevealedSet R ≃ unrevealedTarget R id :=
          { toFun := fun x ↦ ⟨x.1, by revert x; decide⟩
            invFun := fun y ↦ ⟨y.1, by revert y; decide⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hle := hmax idU
        have hsum_idU : ∑ u : unrevealedSet R, overlapScore A B R id u.1 (idU u).1 = 2 := by
          rw [hsub_univ, Finset.sum_pair h23_ne]
          simp [idU, hscore22, hscore33]
        have h3_back : πU ⟨3, h3_mem⟩ = ⟨2, h2_tgt⟩ := by
          have hne : πU ⟨3, h3_mem⟩ ≠ πU ⟨2, h2_mem⟩ :=
            πU.injective.ne (ne_of_apply_ne Subtype.val h32)
          have hfin : ∀ x : V, x ∈ unrevealedTarget R id → x ≠ 3 → x = 2 := by decide
          exact Subtype.ext
            (hfin _ (πU ⟨3, h3_mem⟩).2 (fun h ↦ hne (Subtype.ext h |>.trans h3.symm)))
        have hsum_piU : ∑ u : unrevealedSet R, overlapScore A B R id u.1 (πU u).1 = 0 := by
          rw [hsub_univ, Finset.sum_pair h23_ne, h3, h3_back]
          simp [hscore23, hscore32]
        omega
    have hm3 := h3_val πU hm2
    rw [hpi]
    ext x
    have hnot2 : (2 : V) ∉ R := by decide
    have hnot3 : (3 : V) ∉ R := by decide
    have h2eq : combineMatchings R id πU 2 = id 2 := by
      rw [combineMatchings_of_notMem πU hnot2]; exact congrArg Subtype.val hm2
    have h3eq : combineMatchings R id πU 3 = id 3 := by
      rw [combineMatchings_of_notMem πU hnot3]; exact congrArg Subtype.val hm3
    fin_cases x
    · simp [R]
    · simp [R]
    · exact congrArg Fin.val h2eq
    · exact congrArg Fin.val h3eq
  have hgreedy : greedyEstimator R A B id lab = id := by
    rcases isGreedyOutput_greedyEstimator (R := R) A B hinj lab with ⟨hinj', L, hord, hpi⟩
    let πU := greedyMatchingOfOrder R id hinj' L hord.2.1
    have hm2 : πU ⟨2, h2_mem⟩ = ⟨2, h2_tgt⟩ := by
      rcases huniq πU with h2 | h3
      · exact h2
      · exfalso
        have h3_back : πU ⟨3, h3_mem⟩ = ⟨2, h2_tgt⟩ := by
          have hne : πU ⟨3, h3_mem⟩ ≠ πU ⟨2, h2_mem⟩ :=
            πU.injective.ne (ne_of_apply_ne Subtype.val h32)
          have hfin : ∀ x : V, x ∈ unrevealedTarget R id → x ≠ 3 → x = 2 := by decide
          exact Subtype.ext
            (hfin _ (πU ⟨3, h3_mem⟩).2 (fun h ↦ hne (Subtype.ext h |>.trans h3.symm)))
        obtain ⟨u₀, _, hu₀⟩ := overlapScore_le_of_greedyMatchPairs_first hinj' hord
          ⟨⟨2, h2_mem⟩, Finset.mem_univ _⟩ (T := Finset.univ)
          (fun v _ ↦ ⟨πU.symm v, Finset.mem_univ _, by simp [πU]⟩)
        rcases u₀ with ⟨x, hx⟩
        rcases hU_mem x hx with rfl | rfl
        · have hle := hu₀ ⟨2, h2_tgt⟩ (Finset.mem_univ _)
          change overlapScore A B R id 2 2 ≤ overlapScore A B R id 2 (πU ⟨2, hx⟩).1 at hle
          rw [show (⟨2, hx⟩ : unrevealedSet R) = ⟨2, h2_mem⟩ from rfl, h3] at hle
          simp [hscore22, hscore23] at hle
        · have hle := hu₀ ⟨3, h3_tgt⟩ (Finset.mem_univ _)
          change overlapScore A B R id 3 3 ≤ overlapScore A B R id 3 (πU ⟨3, hx⟩).1 at hle
          rw [show (⟨3, hx⟩ : unrevealedSet R) = ⟨3, h3_mem⟩ from rfl, h3_back] at hle
          simp [hscore33, hscore32] at hle
    have hm3 := h3_val πU hm2
    rw [hpi]
    ext x
    have hnot2 : (2 : V) ∉ R := by decide
    have hnot3 : (3 : V) ∉ R := by decide
    have h2eq : combineMatchings R id πU 2 = id 2 := by
      rw [combineMatchings_of_notMem πU hnot2]; exact congrArg Subtype.val hm2
    have h3eq : combineMatchings R id πU 3 = id 3 := by
      rw [combineMatchings_of_notMem πU hnot3]; exact congrArg Subtype.val hm3
    fin_cases x
    · simp [R]
    · simp [R]
    · exact congrArg Fin.val h2eq
    · exact congrArg Fin.val h3eq
  refine ⟨hbal, hseeds, hungarianEstimator_extendsSeeds A B hinj lab, hhung,
    greedyEstimator_extendsSeeds A B hinj lab, hgreedy,
    lpMatchingEstimator_extendsSeeds A B hinj lab, lpMatchingEstimator_bijective A B hinj lab,
    fwEstimator_extendsSeeds 1 A B hinj lab, fwEstimator_bijective 1 A B hinj lab⟩

end AdmissibleSequences

end Papers.arxiv_2602_06832
