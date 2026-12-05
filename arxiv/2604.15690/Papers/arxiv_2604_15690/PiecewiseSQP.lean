module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Papers.arxiv_2604_15690.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Piecewise Sequential Quadratic Programming (PSQP) for MPECs

Formalization of Section 6 and Practice True/False (vii), (viii), and (x) of Jiguang Yu's MPEC
workshop notes (`ch6ed2.tex`, `arXiv:2604.15690v1`):

1. **Piecewise NLP decomposition (`\eqref{eq:piece-nlp}`, Subsections 6.1–6.2)**:
   `KKTMPECProblem.IsAdmissiblePartition`, `KKTMPECProblem.IsPieceFeasible`,
   `KKTMPECProblem.pieceFeasibleSet`, bridge `KKTMPECProblem.pieceNonlinearProgram` to
   `Optimization.NonlinearProgram`, exact finite-union decomposition
   `KKTMPECProblem.feasibleSet_eq_biUnion_pieceFeasibleSet`, admissible-piece characterization
   via `degenerateSet` ($2^{|I_0|}$ pieces; unique piece under strict complementarity
   $I_0 = \emptyset$), Bouligand tangent-cone union decomposition
   `KKTMPECProblem.posTangentConeAt_feasibleSet_eq_biUnion`, and piecewise stationarity
   equivalence `KKTMPECProblem.isKKTStationary_iff_forall_pieceStationary`.
2. **Failure of single-NLP MFCQ/SMFCQ vs. piece-wise LICQ (`T/F (vii)` & `T/F (viii)`)**:
   the naive single-NLP reformulation violates Mangasarian–Fromovitz constraint qualification
   (`KKTMPECProblem.not_hasNaiveMFCQ`) at *every* feasible point, whereas each admissible NLP piece
   satisfies `Optimization.HasLICQ` on `kktPiecewiseWitnessProblem` even at a degenerate point
   (`0 ∈ I₀`) without requiring strict complementarity.
3. **PSQP quadratic subproblem (`\eqref{eq:psqp}`, Subsection 6.3, `T/F (x)`)**:
   `KKTMPECProblem.IsPSQPFeasible`, `KKTMPECProblem.psqpObj`, `KKTMPECProblem.IsPSQPSubproblemOpt`,
   exact reduction to `Optimization.qpObj` / `Optimization.IsQPFeasible`, unique solvability under
   `H.PosDef` (`KKTMPECProblem.existsUnique_isPSQPSubproblemOpt_of_posDef`), and separation between
   PSQP's inequality-constrained QP subproblem and Kojima–Shindo's equality-only Newton system.
   (Finite-piece uniformization and Q-quadratic/Q-superlinear convergence for Subsection 6.4 are
   continued in `Papers.arxiv_2604_15690.PiecewiseSQPConvergence`.)

## Main declarations

- `KKTMPECProblem.IsAdmissiblePartition`, `KKTMPECProblem.IsPieceFeasible`,
  `KKTMPECProblem.pieceFeasibleSet`, `KKTMPECProblem.pieceNonlinearProgram`,
  `KKTMPECProblem.isFeasible_pieceNonlinearProgram_iff`,
  `KKTMPECProblem.isFeasible_of_isPieceFeasible`,
  `KKTMPECProblem.exists_isAdmissiblePartition_of_isFeasible`,
  `KKTMPECProblem.feasibleSet_eq_biUnion_pieceFeasibleSet`,
  `KKTMPECProblem.isAdmissiblePartition_iff_subsets`,
  `KKTMPECProblem.isAdmissiblePartition_unique_of_degenerateSet_eq_empty`.
- `KKTMPECProblem.IsKKTStationary`, `KKTMPECProblem.IsPieceStationary`,
  `KKTMPECProblem.posTangentConeAt_feasibleSet_eq_biUnion`,
  `KKTMPECProblem.isKKTStationary_iff_forall_pieceStationary`.
- `KKTMPECProblem.HasNaiveMFCQ`, `KKTMPECProblem.not_hasNaiveMFCQ`.
- `KKTMPECProblem.psqpObj`, `KKTMPECProblem.IsPSQPFeasible`, `KKTMPECProblem.IsPSQPSubproblemOpt`,
  `KKTMPECProblem.isPSQPFeasible_iff_isQPFeasible`,
  `KKTMPECProblem.existsUnique_isPSQPSubproblemOpt_of_posDef`,
  `psqp_ne_kojimaShindo_linearSystem`.
- `KKTMPECProblem.eventually_isAdmissiblePartition_subset`,
  `KKTMPECProblem.psqp_uniform_local_quadratic_step`,
  `KKTMPECProblem.psqp_seq_qQuadratic_convergence`,
  `KKTMPECProblem.psqp_seq_qSuperlinear_convergence`.
- `kktPiecewiseWitness_psqp_and_licq`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- `\label{eq:kkt-mpec}`, `\label{eq:piece-nlp}` (Subsections 6.1–6.2): `IsAdmissiblePartition`,
  `IsPieceFeasible`, `pieceFeasibleSet`, `pieceNonlinearProgram`,
  `feasibleSet_eq_biUnion_pieceFeasibleSet`, `posTangentConeAt_feasibleSet_eq_biUnion`,
  `isKKTStationary_iff_forall_pieceStationary`.
- Practice T/F (vii)–(viii) & Subsection 6.2: `HasNaiveMFCQ`, `not_hasNaiveMFCQ`,
  `kktPiecewiseWitness_psqp_and_licq`.
- `\label{eq:psqp}` (Subsection 6.3) & Practice T/F (x): `IsPSQPFeasible`, `psqpObj`,
  `IsPSQPSubproblemOpt`, `existsUnique_isPSQPSubproblemOpt_of_posDef`,
  `psqp_ne_kojimaShindo_linearSystem`.
- Subsection 6.4 (finite-piece uniformization): `eventually_isAdmissiblePartition_subset`,
  `psqp_uniform_local_quadratic_step`, `psqp_seq_qQuadratic_convergence`,
  `psqp_seq_qSuperlinear_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2604_15690

/-! ### 1. Piecewise NLP Decomposition and Tangent-Cone Stationarity -/

namespace KKTMPECProblem

section PiecewiseDecomposition

variable {n m p q : ℕ} (P : KKTMPECProblem n m p q)

/-- Admissible complementarity partition `(J₁, J₂)` of `Fin p` at `(x, y, lam)`: `J₁` and `J₂`
partition `Finset.univ`, all strictly positive multiplier indices `I₊` lie in `J₂`, and all
strictly inactive inequality indices `I₋` lie in `J₁`. -/
noncomputable def IsAdmissiblePartition (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) (J₁ J₂ : Finset (Fin p)) : Prop :=
  Disjoint J₁ J₂ ∧ J₁ ∪ J₂ = Finset.univ ∧
    P.activePosSet x y lam ⊆ J₂ ∧ P.inactiveSet x y lam ⊆ J₁

theorem isAdmissiblePartition_def (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) (J₁ J₂ : Finset (Fin p)) :
    P.IsAdmissiblePartition x y lam J₁ J₂ =
      (Disjoint J₁ J₂ ∧ J₁ ∪ J₂ = Finset.univ ∧
        P.activePosSet x y lam ⊆ J₂ ∧ P.inactiveSet x y lam ⊆ J₁) := rfl

@[simp, grind =] theorem isAdmissiblePartition_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ} {J₁ J₂ : Finset (Fin p)} :
    P.IsAdmissiblePartition x y lam J₁ J₂ ↔
      Disjoint J₁ J₂ ∧ J₁ ∪ J₂ = Finset.univ ∧
        P.activePosSet x y lam ⊆ J₂ ∧ P.inactiveSet x y lam ⊆ J₁ := Iff.rfl

/-- Feasibility on the smooth NLP piece `\eqref{eq:piece-nlp}` indexed by `(J₁, J₂)`:
`Gx + Hy + a ≤ 0`, `L(x, y, λ) = 0`, `λ_i = 0 ∧ g_i(x, y) ≤ 0` for `i ∈ J₁`, and
`0 ≤ λ_i ∧ g_i(x, y) = 0` for `i ∈ J₂`. -/
noncomputable def IsPieceFeasible (J₁ J₂ : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) : Prop :=
  (∀ j, (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0) ∧
    P.kktEqResidual x y lam = 0 ∧
    (∀ i ∈ J₁, lam i = 0 ∧ P.lowerIneq i x y ≤ 0) ∧
    (∀ i ∈ J₂, 0 ≤ lam i ∧ P.lowerIneq i x y = 0)

theorem isPieceFeasible_def (J₁ J₂ : Finset (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    P.IsPieceFeasible J₁ J₂ x y lam =
      ((∀ j, (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0) ∧
        P.kktEqResidual x y lam = 0 ∧
        (∀ i ∈ J₁, lam i = 0 ∧ P.lowerIneq i x y ≤ 0) ∧
        (∀ i ∈ J₂, 0 ≤ lam i ∧ P.lowerIneq i x y = 0)) := rfl

@[simp, grind =] theorem isPieceFeasible_iff {J₁ J₂ : Finset (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ} :
    P.IsPieceFeasible J₁ J₂ x y lam ↔
      (∀ j, (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0) ∧
        P.kktEqResidual x y lam = 0 ∧
        (∀ i ∈ J₁, lam i = 0 ∧ P.lowerIneq i x y ≤ 0) ∧
        (∀ i ∈ J₂, 0 ≤ lam i ∧ P.lowerIneq i x y = 0) := Iff.rfl

/-- Feasible set of the local NLP piece `\eqref{eq:piece-nlp}` indexed by `(J₁, J₂)`. -/
noncomputable def pieceFeasibleSet (J₁ J₂ : Finset (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) :=
  {w | P.IsPieceFeasible J₁ J₂ w.1 w.2.1 w.2.2}

theorem pieceFeasibleSet_def (J₁ J₂ : Finset (Fin p)) :
    P.pieceFeasibleSet J₁ J₂ = {w | P.IsPieceFeasible J₁ J₂ w.1 w.2.1 w.2.2} := rfl

@[simp, grind =] theorem mem_pieceFeasibleSet_iff {J₁ J₂ : Finset (Fin p)}
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)} :
    w ∈ P.pieceFeasibleSet J₁ J₂ ↔ P.IsPieceFeasible J₁ J₂ w.1 w.2.1 w.2.2 := Iff.rfl

/-- Canonical `Optimization.NonlinearProgram` representation of the local NLP piece
`\eqref{eq:piece-nlp}` indexed by `(J₁, J₂)` over `w = (x, y, lam)`. -/
noncomputable def pieceNonlinearProgram (J₁ J₂ : Finset (Fin p)) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ))
      (Fin m ⊕ J₁ ⊕ J₂) (Fin q ⊕ J₁ ⊕ J₂) where
  obj w := P.obj w.1 w.2.1
  eqCon
    | Sum.inl j => fun w ↦ P.kktEqResidual w.1 w.2.1 w.2.2 j
    | Sum.inr (Sum.inl i) => fun w ↦ w.2.2 i.1
    | Sum.inr (Sum.inr i) => fun w ↦ P.lowerIneq i.1 w.1 w.2.1
  ineqCon
    | Sum.inl j => fun w ↦ -(P.upperXMat *ᵥ w.1.ofLp + P.upperYMat *ᵥ w.2.1.ofLp + P.upperRhs) j
    | Sum.inr (Sum.inl i) => fun w ↦ -P.lowerIneq i.1 w.1 w.2.1
    | Sum.inr (Sum.inr i) => fun w ↦ w.2.2 i.1

@[simp] theorem pieceNonlinearProgram_eqCon_inl (J₁ J₂ : Finset (Fin p)) (j : Fin m) :
    (P.pieceNonlinearProgram J₁ J₂).eqCon (Sum.inl j) =
      fun w ↦ P.kktEqResidual w.1 w.2.1 w.2.2 j := rfl

@[simp] theorem pieceNonlinearProgram_eqCon_inr_inl (J₁ J₂ : Finset (Fin p)) (i : J₁) :
    (P.pieceNonlinearProgram J₁ J₂).eqCon (Sum.inr (Sum.inl i)) =
      fun w ↦ w.2.2 i.1 := rfl

@[simp] theorem pieceNonlinearProgram_eqCon_inr_inr (J₁ J₂ : Finset (Fin p)) (i : J₂) :
    (P.pieceNonlinearProgram J₁ J₂).eqCon (Sum.inr (Sum.inr i)) =
      fun w ↦ P.lowerIneq i.1 w.1 w.2.1 := rfl

@[simp] theorem pieceNonlinearProgram_ineqCon_inl (J₁ J₂ : Finset (Fin p)) (j : Fin q) :
    (P.pieceNonlinearProgram J₁ J₂).ineqCon (Sum.inl j) =
      fun w ↦ -(P.upperXMat *ᵥ w.1.ofLp + P.upperYMat *ᵥ w.2.1.ofLp + P.upperRhs) j := rfl

@[simp] theorem pieceNonlinearProgram_ineqCon_inr_inl (J₁ J₂ : Finset (Fin p)) (i : J₁) :
    (P.pieceNonlinearProgram J₁ J₂).ineqCon (Sum.inr (Sum.inl i)) =
      fun w ↦ -P.lowerIneq i.1 w.1 w.2.1 := rfl

@[simp] theorem pieceNonlinearProgram_ineqCon_inr_inr (J₁ J₂ : Finset (Fin p)) (i : J₂) :
    (P.pieceNonlinearProgram J₁ J₂).ineqCon (Sum.inr (Sum.inr i)) =
      fun w ↦ w.2.2 i.1 := rfl

/-- Feasibility in `P.pieceNonlinearProgram J₁ J₂` coincides with `P.IsPieceFeasible J₁ J₂`. -/
theorem isFeasible_pieceNonlinearProgram_iff (J₁ J₂ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) :
    (P.pieceNonlinearProgram J₁ J₂).IsFeasible w ↔ P.IsPieceFeasible J₁ J₂ w.1 w.2.1 w.2.2 := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isPieceFeasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun j ↦ neg_nonneg.mp (hineq (Sum.inl j)), ?_,
      fun i hi ↦ ⟨heq (Sum.inr (Sum.inl ⟨i, hi⟩)),
        neg_nonneg.mp (hineq (Sum.inr (Sum.inl ⟨i, hi⟩)))⟩,
      fun i hi ↦ ⟨hineq (Sum.inr (Sum.inr ⟨i, hi⟩)), heq (Sum.inr (Sum.inr ⟨i, hi⟩))⟩⟩
    ext j; exact heq (Sum.inl j)
  · rintro ⟨hup, hkkt, hJ₁, hJ₂⟩
    refine ⟨?_, ?_⟩
    · rintro (j | ⟨i, hi⟩ | ⟨i, hi⟩)
      · exact congrFun (congrArg WithLp.ofLp hkkt) j
      · exact (hJ₁ i hi).1
      · exact (hJ₂ i hi).2
    · rintro (j | ⟨i, hi⟩ | ⟨i, hi⟩)
      · exact neg_nonneg.mpr (hup j)
      · exact neg_nonneg.mpr (hJ₁ i hi).2
      · exact (hJ₂ i hi).1

/-- Every point feasible for a local NLP piece `(J₁, J₂)` covering `Finset.univ` is feasible for the
KKT-constrained MPEC `\eqref{eq:kkt-mpec}`. -/
theorem isFeasible_of_isPieceFeasible {J₁ J₂ : Finset (Fin p)} (hcov : J₁ ∪ J₂ = Finset.univ)
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
    (hp : P.IsPieceFeasible J₁ J₂ x y lam) : P.IsFeasible x y lam := by
  rcases hp with ⟨hup, hkkt, hJ₁, hJ₂⟩
  have hmem : ∀ i : Fin p, i ∈ J₁ ∨ i ∈ J₂ := fun i ↦
    Finset.mem_union.mp (hcov ▸ Finset.mem_univ i)
  refine ⟨hup, fun i ↦ ?_, fun i ↦ ?_, hkkt, Finset.sum_eq_zero fun i _ ↦ ?_⟩
  · rcases hmem i with h1 | h2
    · exact (hJ₁ i h1).1.ge
    · exact (hJ₂ i h2).1
  · rcases hmem i with h1 | h2
    · exact (hJ₁ i h1).2
    · exact (hJ₂ i h2).2.le
  · rcases hmem i with h1 | h2
    · simp [(hJ₁ i h1).1]
    · simp [(hJ₂ i h2).2]

/-- A KKT-feasible point lies on the piece `(J₁, J₁ᶜ)` iff `(J₁, J₁ᶜ)` is admissible at that
point. -/
theorem isPieceFeasible_compl_iff_isAdmissiblePartition
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
    (hf : P.IsFeasible x y lam) (J₁ : Finset (Fin p)) :
    P.IsPieceFeasible J₁ J₁ᶜ x y lam ↔ P.IsAdmissiblePartition x y lam J₁ J₁ᶜ := by
  rw [isPieceFeasible_iff, isAdmissiblePartition_iff]
  refine ⟨fun ⟨_, _, hJ₁, hJ₂⟩ ↦ ⟨disjoint_compl_right, Finset.union_compl J₁,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun ⟨_, _, hpos, hin⟩ ↦ ⟨hf.1, hf.2.2.2.1, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · by_contra hnot
    have hi1 : i ∈ J₁ := Finset.notMem_compl.mp hnot
    exact (P.mem_activePosSet_iff.mp hi).2.ne' (hJ₁ i hi1).1
  · by_contra hnot
    have hi2 : i ∈ J₁ᶜ := Finset.mem_compl.mpr hnot
    exact (P.mem_inactiveSet_iff.mp hi).1.ne (hJ₂ i hi2).2
  · refine ⟨?_, hf.lowerIneq_nonpos i⟩
    by_contra hlam
    have hpos_mem : i ∈ P.activePosSet x y lam := by
      rw [mem_activePosSet_iff]
      refine ⟨?_, lt_of_le_of_ne (hf.lam_nonneg i) (Ne.symm hlam)⟩
      exact (mul_eq_zero.mp (hf.mul_eq_zero i)).resolve_left hlam
    exact Finset.disjoint_left.mp disjoint_compl_right hi (hpos hpos_mem)
  · have hi_not : i ∉ J₁ := Finset.mem_compl.mp hi
    refine ⟨hf.lam_nonneg i, ?_⟩
    by_contra hg
    have hin_mem : i ∈ P.inactiveSet x y lam := by
      rw [mem_inactiveSet_iff]
      refine ⟨lt_of_le_of_ne (hf.lowerIneq_nonpos i) hg, ?_⟩
      exact (mul_eq_zero.mp (hf.mul_eq_zero i)).resolve_right hg
    exact hi_not (hin hin_mem)

/-- Every KKT-feasible point admits at least one admissible partition `(J₁, J₁ᶜ)` and lies in the
corresponding NLP piece. -/
theorem exists_isAdmissiblePartition_of_isFeasible
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
    (hf : P.IsFeasible x y lam) :
    ∃ J₁ : Finset (Fin p),
      P.IsAdmissiblePartition x y lam J₁ J₁ᶜ ∧ P.IsPieceFeasible J₁ J₁ᶜ x y lam := by
  classical
  let J₁ : Finset (Fin p) := Finset.univ.filter fun i ↦ P.lowerIneq i x y < 0
  have hadm : P.IsAdmissiblePartition x y lam J₁ J₁ᶜ := by
    refine ⟨disjoint_compl_right, Finset.union_compl J₁, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Finset.mem_compl, Finset.mem_filter]
      exact fun h ↦ h.2.ne (P.mem_activePosSet_iff.mp hi).1
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, (P.mem_inactiveSet_iff.mp hi).1⟩
  exact ⟨J₁, hadm, (P.isPieceFeasible_compl_iff_isAdmissiblePartition hf J₁).mpr hadm⟩

/-- Exact finite-union decomposition `\eqref{eq:piece-nlp}`: the KKT-MPEC feasible set is the union
of the smooth NLP pieces `P.pieceFeasibleSet J₁ J₁ᶜ` over all subsets `J₁ ⊆ Finset.univ`. -/
theorem feasibleSet_eq_biUnion_pieceFeasibleSet :
    P.feasibleSet = ⋃ J₁ : Finset (Fin p), P.pieceFeasibleSet J₁ J₁ᶜ := by
  ext ⟨x, y, lam⟩
  simp only [mem_feasibleSet_iff, mem_iUnion, mem_pieceFeasibleSet_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨J₁, hp⟩ ↦ P.isFeasible_of_isPieceFeasible (Finset.union_compl J₁) hp⟩
  obtain ⟨J₁, _, hp⟩ := P.exists_isAdmissiblePartition_of_isFeasible hf
  exact ⟨J₁, hp⟩

/-- At any KKT-feasible point, admissible partitions `(J₁, J₁ᶜ)` are in canonical bijection with
subsets of the degenerate index set `I₀(x, y, lam)` (via `S ↦ (I₋ ∪ S, I₊ ∪ (I₀ \ S))`). -/
theorem isAdmissiblePartition_iff_subsets
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
    (hf : P.IsFeasible x y lam) (J₁ : Finset (Fin p)) :
    P.IsAdmissiblePartition x y lam J₁ J₁ᶜ ↔
      ∃ S : Finset (Fin p), S ⊆ P.degenerateSet x y lam ∧ J₁ = P.inactiveSet x y lam ∪ S := by
  rw [isAdmissiblePartition_iff]
  refine ⟨fun ⟨_, _, hpos, hin⟩ ↦ ⟨J₁ ∩ P.degenerateSet x y lam, Finset.inter_subset_right, ?_⟩,
    ?_⟩
  · ext i
    simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi.elim (fun h ↦ hin h) (fun h ↦ h.1)⟩
    have huniv : i ∈ P.degenerateSet x y lam ∪ P.activePosSet x y lam ∪ P.inactiveSet x y lam := by
      rw [P.degenerateSet_union_activePosSet_union_inactiveSet_eq_univ hf]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp huniv with h12 | hin_mem
    · rcases Finset.mem_union.mp h12 with h0 | hpos_mem
      · exact Or.inr ⟨hi, h0⟩
      · exact absurd (hpos hpos_mem) fun hmem ↦ (Finset.mem_compl.mp hmem) hi
    · exact Or.inl hin_mem
  · rintro ⟨S, hS, rfl⟩
    refine ⟨disjoint_compl_right, Finset.union_compl _, fun i hi ↦ ?_, Finset.subset_union_left⟩
    rw [Finset.mem_compl, Finset.mem_union]
    rintro (hin | hSmem)
    · exact Finset.disjoint_left.mp (P.disjoint_activePosSet_inactiveSet x y lam) hi hin
    · exact Finset.disjoint_left.mp (P.disjoint_degenerateSet_activePosSet x y lam) (hS hSmem) hi

/-- Under strict complementarity (`I₀ = ∅`), a KKT-feasible point lies in a unique NLP piece. -/
theorem isAdmissiblePartition_unique_of_degenerateSet_eq_empty
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
    (hf : P.IsFeasible x y lam) (hI₀ : P.degenerateSet x y lam = ∅) (J₁ : Finset (Fin p)) :
    P.IsAdmissiblePartition x y lam J₁ J₁ᶜ ↔ J₁ = P.inactiveSet x y lam := by
  rw [P.isAdmissiblePartition_iff_subsets hf, hI₀]
  refine ⟨?_, fun h ↦ ⟨∅, Finset.empty_subset _, by simpa using h⟩⟩
  rintro ⟨S, hS, rfl⟩
  rw [Finset.subset_empty.mp hS, Finset.union_empty]

/-! ### 2. Bouligand Tangent Cone and Piecewise Stationarity -/

/-- First-order Bouligand tangent-cone stationarity for `KKTMPECProblem` at `w`. -/
noncomputable def IsKKTStationary
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) : Prop :=
  w ∈ P.feasibleSet ∧
    ∀ d ∈ posTangentConeAt P.feasibleSet w,
      0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1) w d

theorem isKKTStationary_def
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) :
    P.IsKKTStationary w = (w ∈ P.feasibleSet ∧
      ∀ d ∈ posTangentConeAt P.feasibleSet w,
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1) w d) := rfl

@[simp, grind =] theorem isKKTStationary_iff
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)} :
    P.IsKKTStationary w ↔ w ∈ P.feasibleSet ∧
      ∀ d ∈ posTangentConeAt P.feasibleSet w,
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1) w d := Iff.rfl

/-- Bouligand tangent-cone stationarity on the individual NLP piece `(J₁, J₂)`. -/
noncomputable def IsPieceStationary (J₁ J₂ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) : Prop :=
  w ∈ P.pieceFeasibleSet J₁ J₂ ∧
    ∀ d ∈ posTangentConeAt (P.pieceFeasibleSet J₁ J₂) w,
      0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1) w d

theorem isPieceStationary_def (J₁ J₂ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) :
    P.IsPieceStationary J₁ J₂ w = (w ∈ P.pieceFeasibleSet J₁ J₂ ∧
      ∀ d ∈ posTangentConeAt (P.pieceFeasibleSet J₁ J₂) w,
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1) w d) := rfl

@[simp, grind =] theorem isPieceStationary_iff {J₁ J₂ : Finset (Fin p)}
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)} :
    P.IsPieceStationary J₁ J₂ w ↔ w ∈ P.pieceFeasibleSet J₁ J₂ ∧
      ∀ d ∈ posTangentConeAt (P.pieceFeasibleSet J₁ J₂) w,
        0 ≤ fderiv ℝ (fun u ↦ P.obj u.1 u.2.1) w d := Iff.rfl

private lemma posTangentConeAt_finset_biUnion {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → Set E) (x : E) :
    posTangentConeAt (⋃ i ∈ s, f i) x = ⋃ i ∈ s, posTangentConeAt (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact VariationalAnalysis.posTangentConeAt_of_notMem_closure (by simp)
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    rw [VariationalAnalysis.posTangentConeAt_union, ih]

/-- Exact Bouligand tangent-cone decomposition across the finitely many NLP pieces:
`T(w; F) = ⋃_{J₁} T(w; F_{J₁, J₁ᶜ})`. -/
theorem posTangentConeAt_feasibleSet_eq_biUnion
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) :
    posTangentConeAt P.feasibleSet w =
      ⋃ J₁ : Finset (Fin p), posTangentConeAt (P.pieceFeasibleSet J₁ J₁ᶜ) w := by
  have huniv : P.feasibleSet = ⋃ J₁ ∈ (Finset.univ : Finset (Finset (Fin p))),
      P.pieceFeasibleSet J₁ J₁ᶜ := by
    rw [P.feasibleSet_eq_biUnion_pieceFeasibleSet]; simp
  rw [huniv, posTangentConeAt_finset_biUnion]
  simp

/-- Bouligand stationarity for `\eqref{eq:kkt-mpec}` holds if and only if `w` is feasible and
stationary for every NLP piece `(J₁, J₁ᶜ)` containing `w` (assuming continuity of `lowerIneq`
at `(w.1, w.2.1)` so non-admissible closed pieces miss `w`). -/
theorem isKKTStationary_iff_forall_pieceStationary
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    (hg_cont : ∀ i, ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      P.lowerIneq i z.1 z.2) (w.1, w.2.1)) :
    P.IsKKTStationary w ↔
      w ∈ P.feasibleSet ∧
        ∀ J₁ : Finset (Fin p), w ∈ P.pieceFeasibleSet J₁ J₁ᶜ → P.IsPieceStationary J₁ J₁ᶜ w := by
  rw [isKKTStationary_iff, P.posTangentConeAt_feasibleSet_eq_biUnion w]
  simp only [mem_iUnion, forall_exists_index, isPieceStationary_iff]
  refine ⟨fun ⟨hf, htan⟩ ↦ ⟨hf, fun J₁ hw ↦ ⟨hw, fun d hd ↦ htan d J₁ hd⟩⟩,
    fun ⟨hf, hpiece⟩ ↦ ⟨hf, fun d J₁ hd ↦ ?_⟩⟩
  by_cases hw : w ∈ P.pieceFeasibleSet J₁ J₁ᶜ
  · exact (hpiece J₁ hw).2 d hd
  · exfalso
    let S_box := {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) |
      (∀ i ∈ J₁, u.2.2 i = 0) ∧ (∀ i ∈ J₁ᶜ, P.lowerIneq i u.1 u.2.1 = 0)}
    have hsub : P.pieceFeasibleSet J₁ J₁ᶜ ⊆ S_box := fun u hu ↦
      ⟨fun i hi ↦ (hu.2.2.1 i hi).1, fun i hi ↦ (hu.2.2.2 i hi).2⟩
    have hw_not_box : w ∉ S_box := fun hbox ↦ hw ⟨hf.1, hf.2.2.2.1,
      fun i hi ↦ ⟨hbox.1 i hi, hf.lowerIneq_nonpos i⟩,
      fun i hi ↦ ⟨hf.lam_nonneg i, hbox.2 i hi⟩⟩
    have hopen : S_boxᶜ ∈ 𝓝 w := by
      have hall : ∀ᶠ u in 𝓝 w, (∀ i ∈ J₁, u.2.2 i = 0) →
          (∀ i ∈ J₁ᶜ, P.lowerIneq i u.1 u.2.1 = 0) → False := by
        have hJ₁_open : IsOpen
            {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) |
              ∀ i ∈ J₁, u.2.2 i = 0}ᶜ := by
          rw [isOpen_compl_iff]
          have heq : {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) |
              ∀ i ∈ J₁, u.2.2 i = 0} = ⋂ i ∈ J₁, {u | u.2.2 i = 0} := by ext; simp
          rw [heq]
          exact isClosed_biInter fun i _ ↦ isClosed_eq
            (f := fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
              u.2.2 i) (g := fun _ ↦ (0 : ℝ)) (by fun_prop) continuous_const
        by_cases h1 : ∀ i ∈ J₁, w.2.2 i = 0
        · have h2_not : ¬ ∀ i ∈ J₁ᶜ, P.lowerIneq i w.1 w.2.1 = 0 := fun h2 ↦ hw_not_box ⟨h1, h2⟩
          push Not at h2_not
          obtain ⟨i₀, hi₀, hne⟩ := h2_not
          have hcont_i₀ : ContinuousAt
              (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
                P.lowerIneq i₀ u.1 u.2.1) w :=
            (hg_cont i₀).comp
              (f := fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
                (u.1, u.2.1)) (x := w) (by fun_prop)
          filter_upwards [hcont_i₀.eventually (isOpen_ne.mem_nhds hne)] with u hu _ h2u
          exact hu (h2u i₀ hi₀)
        · filter_upwards [hJ₁_open.mem_nhds h1] with u hu h1u _
          exact hu h1u
      filter_upwards [hall] with u hu hbox
      exact hu hbox.1 hbox.2
    have hnot_cl : w ∉ closure (P.pieceFeasibleSet J₁ J₁ᶜ) :=
      fun hcl ↦ (mem_closure_iff_nhds.mp hcl S_boxᶜ hopen).elim fun u ⟨hu1, hu2⟩ ↦ hu1 (hsub hu2)
    rw [VariationalAnalysis.posTangentConeAt_of_notMem_closure hnot_cl] at hd
    exact hd

/-! ### 3. Failure of Naive Single-NLP MFCQ vs. Piecewise LICQ (`T/F (vii)` & `(viii)`) -/

/-- Mangasarian–Fromovitz regularity condition for the naive single-NLP reformulation of
`\eqref{eq:kkt-mpec}` (which adds `-g(x, y) ≥ 0`, `λ ≥ 0`, and `λᵀ g(x, y) ≥ 0`): requires a
tangent direction `d = (dx, dy, dλ)` strictly pointing into all active complementarity inequalities
`-g_i(x, y) > 0` (`i ∈ I₊ ∪ I₀`), `λ_i > 0` (`i ∈ I₋ ∪ I₀`), and `∇(λᵀ g)(w) d > 0`. -/
noncomputable def HasNaiveMFCQ
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) : Prop :=
  ∃ (dx : EuclideanSpace ℝ (Fin n)) (dy : EuclideanSpace ℝ (Fin m)) (dlam : Fin p → ℝ),
    (∀ i, P.lowerIneq i w.1 w.2.1 = 0 →
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.lowerIneq i z.1 z.2) (w.1, w.2.1) (dx, dy) < 0) ∧
    (∀ i, w.2.2 i = 0 → 0 < dlam i) ∧
    0 < ∑ i : Fin p, (dlam i * P.lowerIneq i w.1 w.2.1 +
      w.2.2 i * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.lowerIneq i z.1 z.2) (w.1, w.2.1) (dx, dy))

/-- Practice True/False (vii): at *every* feasible point of `\eqref{eq:kkt-mpec}`, the naive
single-NLP reformulation violates MFCQ (and hence SMFCQ), explaining why direct SQP fails. -/
theorem not_hasNaiveMFCQ
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)}
    (hf : P.IsFeasible w.1 w.2.1 w.2.2) : ¬ P.HasNaiveMFCQ w := by
  rintro ⟨dx, dy, dlam, hg, hlam, hcomp⟩
  have hsum_nonpos : ∑ i : Fin p, (dlam i * P.lowerIneq i w.1 w.2.1 +
      w.2.2 i * fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        P.lowerIneq i z.1 z.2) (w.1, w.2.1) (dx, dy)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rcases (hf.lowerIneq_nonpos i).lt_or_eq with hglt | hgeq
    · have hl0 : w.2.2 i = 0 := (mul_eq_zero.mp (hf.mul_eq_zero i)).resolve_right hglt.ne
      rw [hl0, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam i hl0).le hglt.le
    · rw [hgeq, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (hf.lam_nonneg i) (hg i hgeq).le
  exact not_lt_of_ge hsum_nonpos hcomp

/-! ### 4. PSQP Quadratic Subproblem `\eqref{eq:psqp}` (`Subsection 6.3` & `T/F (x)`) -/

/-- Objective function of the PSQP subproblem `\eqref{eq:psqp}` at `(x, y)` with Hessian `H`:
`∇_x f(x, y)ᵀ dx + ∇_y f(x, y)ᵀ dy + (1 / 2) dwᵀ H dw`. -/
noncomputable def psqpObj (H : Matrix (Fin n ⊕ Fin m ⊕ Fin p) (Fin n ⊕ Fin m ⊕ Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) : ℝ :=
  let dw : Fin n ⊕ Fin m ⊕ Fin p → ℝ := Sum.elim dx (Sum.elim dy dlam)
  fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj z.1 z.2)
      (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) +
    (1 / 2 : ℝ) * (dw ⬝ᵥ (H *ᵥ dw))

/-- Feasibility predicate for the PSQP subproblem `\eqref{eq:psqp}` on the active piece `(J₁, J₂)`
at `(x, y, lam)`: linearized upper inequalities, linearized KKT stationarity equation
`L(w) + ∇L(w) dw = 0`, `(λ + d_λ)_i = 0` and linearized `g_i ≤ 0` for `i ∈ J₁`, and
`(λ + d_λ)_i ≥ 0` and linearized `g_i = 0` for `i ∈ J₂`. -/
noncomputable def IsPSQPFeasible (J₁ J₂ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) : Prop :=
  (∀ j, (P.upperXMat *ᵥ (x.ofLp + dx) + P.upperYMat *ᵥ (y.ofLp + dy) + P.upperRhs) j ≤ 0) ∧
    P.kktEqResidual x y lam +
      fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
        P.kktEqResidual u.1 u.2.1 u.2.2) (x, y, lam)
        (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) = 0 ∧
    (∀ i ∈ J₁, lam i + dlam i = 0 ∧
      P.lowerIneq i x y +
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          P.lowerIneq i z.1 z.2) (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) ≤ 0) ∧
    (∀ i ∈ J₂, 0 ≤ lam i + dlam i ∧
      P.lowerIneq i x y +
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          P.lowerIneq i z.1 z.2) (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) = 0)

theorem isPSQPFeasible_def (J₁ J₂ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) :
    P.IsPSQPFeasible J₁ J₂ x y lam dx dy dlam =
      ((∀ j, (P.upperXMat *ᵥ (x.ofLp + dx) + P.upperYMat *ᵥ (y.ofLp + dy) + P.upperRhs) j ≤ 0) ∧
        P.kktEqResidual x y lam +
          fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
            P.kktEqResidual u.1 u.2.1 u.2.2) (x, y, lam)
            (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) = 0 ∧
        (∀ i ∈ J₁, lam i + dlam i = 0 ∧
          P.lowerIneq i x y +
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
              P.lowerIneq i z.1 z.2) (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) ≤ 0) ∧
        (∀ i ∈ J₂, 0 ≤ lam i + dlam i ∧
          P.lowerIneq i x y +
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
              P.lowerIneq i z.1 z.2) (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) = 0)) := rfl

@[simp, grind =] theorem isPSQPFeasible_iff {J₁ J₂ : Finset (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
    {dx : Fin n → ℝ} {dy : Fin m → ℝ} {dlam : Fin p → ℝ} :
    P.IsPSQPFeasible J₁ J₂ x y lam dx dy dlam ↔
      (∀ j, (P.upperXMat *ᵥ (x.ofLp + dx) + P.upperYMat *ᵥ (y.ofLp + dy) + P.upperRhs) j ≤ 0) ∧
        P.kktEqResidual x y lam +
          fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
            P.kktEqResidual u.1 u.2.1 u.2.2) (x, y, lam)
            (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) = 0 ∧
        (∀ i ∈ J₁, lam i + dlam i = 0 ∧
          P.lowerIneq i x y +
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
              P.lowerIneq i z.1 z.2) (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) ≤ 0) ∧
        (∀ i ∈ J₂, 0 ≤ lam i + dlam i ∧
          P.lowerIneq i x y +
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
              P.lowerIneq i z.1 z.2) (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy) = 0) := Iff.rfl

/-- Global optimality predicate for the PSQP subproblem `\eqref{eq:psqp}`. -/
noncomputable def IsPSQPSubproblemOpt (J₁ J₂ : Finset (Fin p))
    (H : Matrix (Fin n ⊕ Fin m ⊕ Fin p) (Fin n ⊕ Fin m ⊕ Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) : Prop :=
  P.IsPSQPFeasible J₁ J₂ x y lam dx dy dlam ∧
    ∀ dx' dy' dlam', P.IsPSQPFeasible J₁ J₂ x y lam dx' dy' dlam' →
      P.psqpObj H x y dx dy dlam ≤ P.psqpObj H x y dx' dy' dlam'

/-- Linear gradient vector for `Optimization.qpObj` of the PSQP subproblem `\eqref{eq:psqp}`. -/
noncomputable def psqpLinearGrad
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Fin n ⊕ Fin m ⊕ Fin p → ℝ :=
  Sum.elim
    (fun i ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj z.1 z.2)
        (x, y) (EuclideanSpace.single i 1, 0))
    (Sum.elim
      (fun j ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj z.1 z.2)
          (x, y) (0, EuclideanSpace.single j 1))
      (fun _ ↦ 0))

/-- Exact equivalence between `P.psqpObj` and `Optimization.qpObj` on `Fin n ⊕ Fin m ⊕ Fin p`. -/
theorem psqpObj_eq_qpObj (H : Matrix (Fin n ⊕ Fin m ⊕ Fin p) (Fin n ⊕ Fin m ⊕ Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) :
    P.psqpObj H x y dx dy dlam =
      Optimization.qpObj H (P.psqpLinearGrad x y) (Sum.elim dx (Sum.elim dy dlam)) := by
  let L := fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.obj z.1 z.2)
    (x, y)
  have hx_vec : WithLp.toLp 2 dx = ∑ i : Fin n, dx i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  have hy_vec : WithLp.toLp 2 dy = ∑ j : Fin m, dy j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  have hpair : (WithLp.toLp 2 dx, WithLp.toLp 2 dy) =
      (∑ i : Fin n, dx i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) +
      (∑ j : Fin m, dy j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ))) := by
    have hsum_fst : (∑ i : Fin n,
        dx i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))) =
        (∑ i : Fin n, dx i • EuclideanSpace.single i (1 : ℝ), 0) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction_on with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        simp [Prod.mk_add_mk]
    have hsum_snd : (∑ j : Fin m,
        dy j • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single j (1 : ℝ))) =
        (0, ∑ j : Fin m, dy j • EuclideanSpace.single j (1 : ℝ)) := by
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction_on with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        simp [Prod.mk_add_mk]
    rw [hx_vec, hy_vec, hsum_fst, hsum_snd, Prod.mk_add_mk, add_zero, zero_add]
  rw [psqpObj, Optimization.qpObj_def]
  congr 1
  change L (WithLp.toLp 2 dx, WithLp.toLp 2 dy) =
    (P.psqpLinearGrad x y) ⬝ᵥ Sum.elim dx (Sum.elim dy dlam)
  rw [hpair, map_add, map_sum, map_sum]
  simp only [psqpLinearGrad, Sum.elim_inl, Sum.elim_inr, map_smul, smul_eq_mul,
    dotProduct, Fintype.sum_sum_type, mul_comm, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- Disjoint constraint index type encoding all linear inequalities and linear equalities of
the PSQP subproblem `\eqref{eq:psqp}` on `(J₁, J₂)`. -/
abbrev PSQPConstraintIdx {p : ℕ} (J₁ J₂ : Finset (Fin p)) (q m : ℕ) :=
  Fin q ⊕ (Fin m ⊕ Fin m) ⊕ (J₁ ⊕ J₁) ⊕ J₁ ⊕ J₂ ⊕ (J₂ ⊕ J₂)

/-- Linear constraint matrix `A_psqp` of the PSQP subproblem `\eqref{eq:psqp}`. -/
noncomputable def psqpConstraintMat (J₁ J₂ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    Matrix (PSQPConstraintIdx J₁ J₂ q m) (Fin n ⊕ Fin m ⊕ Fin p) ℝ :=
  fun r c ↦
    let dw : Fin n ⊕ Fin m ⊕ Fin p → ℝ := Pi.single c 1
    let dx := dw ∘ Sum.inl
    let dy := dw ∘ Sum.inr ∘ Sum.inl
    let dlam := dw ∘ Sum.inr ∘ Sum.inr
    let dL := fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
      P.kktEqResidual u.1 u.2.1 u.2.2) (x, y, lam) (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam)
    let dg (i : Fin p) := fderiv ℝ
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq i z.1 z.2)
      (x, y) (WithLp.toLp 2 dx, WithLp.toLp 2 dy)
    match r with
    | Sum.inl j => (P.upperXMat *ᵥ dx + P.upperYMat *ᵥ dy) j
    | Sum.inr (Sum.inl (Sum.inl j)) => dL j
    | Sum.inr (Sum.inl (Sum.inr j)) => -dL j
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) => dlam i.1
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) => -dlam i.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => dg i.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => -dlam i.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => dg i.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) => -dg i.1

/-- Right-hand side vector `b_psqp` of the PSQP subproblem `\eqref{eq:psqp}`. -/
noncomputable def psqpConstraintRhs (J₁ J₂ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    PSQPConstraintIdx J₁ J₂ q m → ℝ
  | Sum.inl j => -(P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j
  | Sum.inr (Sum.inl (Sum.inl j)) => -P.kktEqResidual x y lam j
  | Sum.inr (Sum.inl (Sum.inr j)) => P.kktEqResidual x y lam j
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) => -lam i.1
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) => lam i.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => -P.lowerIneq i.1 x y
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => lam i.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) => -P.lowerIneq i.1 x y
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) => P.lowerIneq i.1 x y

private lemma sum_single_elim {n m p : ℕ} (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) :
    (∑ c : Fin n ⊕ Fin m ⊕ Fin p,
      (Sum.elim dx (Sum.elim dy dlam) c) • (Pi.single c (1 : ℝ) : Fin n ⊕ Fin m ⊕ Fin p → ℝ)) =
      Sum.elim dx (Sum.elim dy dlam) := by
  ext c; simp [Pi.single_apply]

/-- Exact equivalence between `P.IsPSQPFeasible` and `Optimization.IsQPFeasible` on
`Fin n ⊕ Fin m ⊕ Fin p`. -/
theorem isPSQPFeasible_iff_isQPFeasible (J₁ J₂ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dlam : Fin p → ℝ) :
    P.IsPSQPFeasible J₁ J₂ x y lam dx dy dlam ↔
      Optimization.IsQPFeasible (P.psqpConstraintMat J₁ J₂ x y lam)
        (P.psqpConstraintRhs J₁ J₂ x y lam) (Sum.elim dx (Sum.elim dy dlam)) := by
  let dw : Fin n ⊕ Fin m ⊕ Fin p → ℝ := Sum.elim dx (Sum.elim dy dlam)
  let Φ : (Fin n ⊕ Fin m ⊕ Fin p → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) :=
    { toFun := fun v ↦ (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr ∘ Sum.inl),
        v ∘ Sum.inr ∘ Sum.inr)
      map_add' := fun u v ↦ by ext <;> rfl
      map_smul' := fun r v ↦ by ext <;> rfl }
  have hΦ_dw : Φ dw = (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) := by ext <;> rfl
  let fL := fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ) ↦
    P.kktEqResidual u.1 u.2.1 u.2.2) (x, y, lam)
  let fg (i : Fin p) := fderiv ℝ
    (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ P.lowerIneq i z.1 z.2) (x, y)
  have hrow_up : ∀ j, ((P.psqpConstraintMat J₁ J₂ x y lam) *ᵥ dw) (Sum.inl j) =
      (P.upperXMat *ᵥ dx + P.upperYMat *ᵥ dy) j := by
    intro j
    simp only [psqpConstraintMat, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, dw]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrow_dL : ∀ j, ((P.psqpConstraintMat J₁ J₂ x y lam) *ᵥ dw)
      (Sum.inr (Sum.inl (Sum.inl j))) = fL (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) j := by
    intro j
    have hof : ∀ u : Fin n ⊕ Fin m ⊕ Fin p → EuclideanSpace ℝ (Fin m),
        (∑ c : Fin n ⊕ Fin m ⊕ Fin p, u c).ofLp j = ∑ c : Fin n ⊕ Fin m ⊕ Fin p, (u c).ofLp j := by
      intro u
      induction (Finset.univ : Finset (Fin n ⊕ Fin m ⊕ Fin p)) using Finset.cons_induction_on with
      | empty => simp
      | cons a s ha _ => simp
    have hlin : (∑ c : Fin n ⊕ Fin m ⊕ Fin p, dw c * (fL (Φ (Pi.single c 1))).ofLp j) =
        (fL (Φ (∑ c : Fin n ⊕ Fin m ⊕ Fin p, dw c • Pi.single c 1))).ofLp j := by
      rw [map_sum, map_sum, hof]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [sum_single_elim, hΦ_dw] at hlin
    dsimp only [fL] at hlin
    simpa [psqpConstraintMat, mulVec, dotProduct, Φ, mul_comm _ (dw _)] using hlin
  have hrow_dg : ∀ i, (∑ c : Fin n ⊕ Fin m ⊕ Fin p, dw c *
      fg i (WithLp.toLp 2 ((Pi.single c (1 : ℝ)) ∘ Sum.inl),
        WithLp.toLp 2 ((Pi.single c (1 : ℝ)) ∘ Sum.inr ∘ Sum.inl))) =
      fg i (WithLp.toLp 2 dx, WithLp.toLp 2 dy) := by
    intro i
    let Ψ : (Fin n ⊕ Fin m ⊕ Fin p → ℝ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
      { toFun := fun v ↦ (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr ∘ Sum.inl))
        map_add' := fun u v ↦ by ext <;> rfl
        map_smul' := fun r v ↦ by ext <;> rfl }
    have hΨ_dw : Ψ dw = (WithLp.toLp 2 dx, WithLp.toLp 2 dy) := by ext <;> rfl
    calc (∑ c, dw c * fg i (Ψ (Pi.single c 1)))
        = fg i (Ψ (∑ c, dw c • Pi.single c 1)) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul]
      _ = fg i (WithLp.toLp 2 dx, WithLp.toLp 2 dy) := by rw [sum_single_elim, hΨ_dw]
  have hdlam_pos : ∀ i : Fin p,
      (∑ c : Fin n ⊕ Fin m ⊕ Fin p, dw c * ((Pi.single c (1 : ℝ)) ∘ Sum.inr ∘ Sum.inr) i) =
        dlam i := fun i ↦ by simp [dw, Pi.single_apply]
  have hdlam_neg : ∀ i : Fin p,
      (∑ c : Fin n ⊕ Fin m ⊕ Fin p, dw c * -((Pi.single c (1 : ℝ)) ∘ Sum.inr ∘ Sum.inr) i) =
        -dlam i := fun i ↦ by simp [dw, Pi.single_apply]
  have hcomm_dw : ∀ (a : ℝ) (c : Fin n ⊕ Fin m ⊕ Fin p),
      a * Sum.elim dx (Sum.elim dy dlam) c = dw c * a := fun _ _ ↦ mul_comm _ _
  rw [isPSQPFeasible_iff, Optimization.isQPFeasible_iff]
  constructor
  · rintro ⟨hup, hdL, hJ₁, hJ₂⟩
    rintro (j | (j | j) | (i | i) | i | i | (i | i))
    · have hupj := hup j
      simp only [Matrix.mulVec_add, Pi.add_apply] at hupj
      rw [hrow_up j]; simp only [psqpConstraintRhs, Pi.add_apply]; linarith
    · rw [hrow_dL j]; simp only [psqpConstraintRhs]
      have hdLj := congrFun (congrArg WithLp.ofLp hdL) j
      simp only [PiLp.add_apply, PiLp.zero_apply] at hdLj; linarith
    · have hneg : ((P.psqpConstraintMat J₁ J₂ x y lam) *ᵥ dw) (Sum.inr (Sum.inl (Sum.inr j))) =
          -fL (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) j := by
        simpa [psqpConstraintMat, mulVec, dotProduct] using congrArg Neg.neg (hrow_dL j)
      rw [hneg]; simp only [psqpConstraintRhs]
      have hdLj := congrFun (congrArg WithLp.ofLp hdL) j
      simp only [PiLp.add_apply, PiLp.zero_apply] at hdLj; linarith
    · simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw]
      rw [hdlam_pos]; linarith [(hJ₁ i.1 i.2).1]
    · simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw]
      rw [hdlam_neg]; linarith [(hJ₁ i.1 i.2).1]
    · simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw]
      rw [hrow_dg]; linarith [(hJ₁ i.1 i.2).2]
    · simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw]
      rw [hdlam_neg]; linarith [(hJ₂ i.1 i.2).1]
    · simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw]
      rw [hrow_dg]; linarith [(hJ₂ i.1 i.2).2]
    · have hneg : ((P.psqpConstraintMat J₁ J₂ x y lam) *ᵥ dw)
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) =
          -fg i.1 (WithLp.toLp 2 dx, WithLp.toLp 2 dy) := by
        have hn := congrArg Neg.neg (hrow_dg i.1)
        dsimp only [fg] at hn
        simp_rw [mul_comm (dw _)] at hn
        simpa [psqpConstraintMat, mulVec, dotProduct] using hn
      rw [hneg]; simp only [psqpConstraintRhs]; linarith [(hJ₂ i.1 i.2).2]
  · intro hqp
    refine ⟨fun j ↦ ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h1 := hqp (Sum.inl j); rw [hrow_up j] at h1
      simp only [psqpConstraintRhs, Pi.add_apply] at h1
      simp only [Matrix.mulVec_add, Pi.add_apply]; linarith
    · ext j
      have h1 := hqp (Sum.inr (Sum.inl (Sum.inl j)))
      have h2 := hqp (Sum.inr (Sum.inl (Sum.inr j)))
      rw [hrow_dL j] at h1
      have h2' : -fL (WithLp.toLp 2 dx, WithLp.toLp 2 dy, dlam) j ≤ P.kktEqResidual x y lam j := by
        have h2_neg : (P.psqpConstraintMat J₁ J₂ x y lam *ᵥ dw) (Sum.inr (Sum.inl (Sum.inr j))) =
            -((P.psqpConstraintMat J₁ J₂ x y lam *ᵥ dw) (Sum.inr (Sum.inl (Sum.inl j)))) := by
          simp [psqpConstraintMat, mulVec, dotProduct]
        rw [h2_neg, hrow_dL j] at h2
        simp only [psqpConstraintRhs] at h2
        exact h2
      simp only [psqpConstraintRhs] at h1
      simp only [PiLp.add_apply, PiLp.zero_apply]; linarith
    · have h1 := hqp (Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨i, hi⟩))))
      have h2 := hqp (Sum.inr (Sum.inr (Sum.inl (Sum.inr ⟨i, hi⟩))))
      have h3 := hqp (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))))
      simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw] at h1 h2 h3
      rw [hdlam_pos] at h1; rw [hdlam_neg] at h2; rw [hrow_dg] at h3
      exact ⟨by linarith, by linarith⟩
    · have h1 := hqp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩)))))
      have h2 := hqp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))))))
      have h3 := hqp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩))))))
      simp only [psqpConstraintMat, psqpConstraintRhs, mulVec, dotProduct, hcomm_dw] at h1 h2 h3
      rw [hdlam_neg] at h1; rw [hrow_dg] at h2
      have h3' : -fg i (WithLp.toLp 2 dx, WithLp.toLp 2 dy) ≤ P.lowerIneq i x y := by
        have h3_neg : (∑ c : Fin n ⊕ Fin m ⊕ Fin p, dw c *
            -fg i (WithLp.toLp 2 ((Pi.single c (1 : ℝ)) ∘ Sum.inl),
              WithLp.toLp 2 ((Pi.single c (1 : ℝ)) ∘ Sum.inr ∘ Sum.inl))) =
            -fg i (WithLp.toLp 2 dx, WithLp.toLp 2 dy) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, hrow_dg i]
        dsimp only [fg] at h3_neg
        rwa [h3_neg] at h3
      exact ⟨by linarith, by linarith⟩

/-- Existence and uniqueness of the optimal PSQP search direction `\eqref{eq:psqp}` whenever the
Lagrangian Hessian `H` is positive definite and the linearized piece constraints are consistent. -/
theorem existsUnique_isPSQPSubproblemOpt_of_posDef (J₁ J₂ : Finset (Fin p))
    {H : Matrix (Fin n ⊕ Fin m ⊕ Fin p) (Fin n ⊕ Fin m ⊕ Fin p) ℝ} (hH : H.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ)
    (hfeas : ∃ dx₀ dy₀ dlam₀, P.IsPSQPFeasible J₁ J₂ x y lam dx₀ dy₀ dlam₀) :
    ∃! d : (Fin n → ℝ) × (Fin m → ℝ) × (Fin p → ℝ),
      P.IsPSQPSubproblemOpt J₁ J₂ H x y lam d.1 d.2.1 d.2.2 := by
  let A := P.psqpConstraintMat J₁ J₂ x y lam
  let b := P.psqpConstraintRhs J₁ J₂ x y lam
  let g := P.psqpLinearGrad x y
  rcases hfeas with ⟨dx₀, dy₀, dlam₀, hf₀⟩
  obtain ⟨dwStar, hopt, huniq⟩ := Optimization.existsUnique_isQPPrimalOpt_of_posDef hH g A b
    ⟨Sum.elim dx₀ (Sum.elim dy₀ dlam₀),
      (P.isPSQPFeasible_iff_isQPFeasible J₁ J₂ x y lam dx₀ dy₀ dlam₀).mp hf₀⟩
  let dxStar : Fin n → ℝ := dwStar ∘ Sum.inl
  let dyStar : Fin m → ℝ := dwStar ∘ Sum.inr ∘ Sum.inl
  let dlamStar : Fin p → ℝ := dwStar ∘ Sum.inr ∘ Sum.inr
  have helim : Sum.elim dxStar (Sum.elim dyStar dlamStar) = dwStar := by
    ext (i | j | k) <;> rfl
  refine ⟨(dxStar, dyStar, dlamStar), ⟨?_, fun dx' dy' dlam' hf' ↦ ?_⟩, ?_⟩
  · rw [P.isPSQPFeasible_iff_isQPFeasible, helim]; exact hopt.1
  · rw [P.psqpObj_eq_qpObj, P.psqpObj_eq_qpObj, helim]
    exact hopt.2 _ ((P.isPSQPFeasible_iff_isQPFeasible J₁ J₂ x y lam dx' dy' dlam').mp hf')
  · rintro ⟨dx', dy', dlam'⟩ ⟨hf', hle'⟩
    have hqp' : Optimization.IsQPPrimalOpt H g A b (Sum.elim dx' (Sum.elim dy' dlam')) := by
      refine ⟨(P.isPSQPFeasible_iff_isQPFeasible J₁ J₂ x y lam dx' dy' dlam').mp hf', fun q hq ↦ ?_⟩
      let qx := q ∘ Sum.inl
      let qy := q ∘ Sum.inr ∘ Sum.inl
      let qlam := q ∘ Sum.inr ∘ Sum.inr
      have hq_elim : Sum.elim qx (Sum.elim qy qlam) = q := by ext (i | j | k) <;> rfl
      rw [← hq_elim, ← P.psqpObj_eq_qpObj, ← P.psqpObj_eq_qpObj]
      exact hle' qx qy qlam ((P.isPSQPFeasible_iff_isQPFeasible J₁ J₂ x y lam qx qy qlam).mpr
        (hq_elim.symm ▸ hq))
    have heq := huniq _ hqp'
    ext i
    · exact congrFun heq (Sum.inl i)
    · exact congrFun heq (Sum.inr (Sum.inl i))
    · exact congrFun heq (Sum.inr (Sum.inr i))

end PiecewiseDecomposition
end KKTMPECProblem

/-- Practice True/False (x): the PSQP subproblem `\eqref{eq:psqp}` is an inequality-constrained
quadratic program, so its unique optimal step can differ strictly from the equality-only Newton
(Kojima–Shindo) step when an inequality constraint (`-x - dx ≤ 0`, i.e. `x + dx ≥ 0`) is active. -/
theorem psqp_ne_kojimaShindo_linearSystem :
    let P : KKTMPECProblem 1 0 0 1 :=
      { obj := fun x _ ↦ x 0 + (1 / 2 : ℝ) * (x 0) ^ 2
        upperXMat := Matrix.of ![![(-1 : ℝ)]]
        upperYMat := 0
        upperRhs := ![0]
        lowerEq := fun _ _ ↦ 0
        lowerIneq := fun i ↦ Fin.elim0 i }
    let H : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 0) (Fin 1 ⊕ Fin 0 ⊕ Fin 0) ℝ := 1
    P.IsPSQPSubproblemOpt ∅ ∅ H 0 0 Fin.elim0 ![0] Fin.elim0 Fin.elim0 ∧
      ¬ P.IsPSQPFeasible ∅ ∅ 0 0 Fin.elim0 ![-1] Fin.elim0 Fin.elim0 := by
  intro P H
  have hgrad0 :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) ↦ P.obj z.1 z.2)
        (0, 0) = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0))) := by
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
      simpa using (h1.pow 2).const_mul (1 / 2 : ℝ)
    have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + (1 / 2 : ℝ) * (x 0) ^ 2)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 0 := by
      simpa using h1.fun_add h2
    exact (hsum.comp (0, 0) (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 0)))).fderiv
  refine ⟨⟨?_, fun dx' _ _ hf' ↦ ?_⟩, fun hneg ↦ ?_⟩
  · rw [KKTMPECProblem.isPSQPFeasible_iff]
    refine ⟨fun j ↦ by fin_cases j; simp [P],
      by ext j; exact Fin.elim0 j, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  · have hge0 : 0 ≤ dx' 0 := by
      have h0 := hf'.1 0
      simp only [P, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Pi.add_apply, PiLp.zero_apply,
        Matrix.zero_apply, zero_mul, add_zero, zero_add, neg_mul, one_mul, neg_nonpos] at h0
      exact h0
    have hhalf : 0 ≤ (1 / 2 : ℝ) * (dx' 0 * dx' 0) :=
      mul_nonneg (by norm_num) (mul_self_nonneg _)
    have h_ev : ∀ v : Fin 1 → ℝ,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (WithLp.toLp 2 v) = v 0 := fun _ ↦ rfl
    simp only [KKTMPECProblem.psqpObj, hgrad0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', h_ev, mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty,
      Sum.elim_inl, Matrix.one_apply_eq, Matrix.cons_val_zero, one_mul, mul_zero,
      add_zero, H]
    linarith
  · have h0 := hneg.1 0
    change (P.upperXMat *ᵥ (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 1)) + ![-1]) +
      P.upperYMat *ᵥ (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 0)) + Fin.elim0) +
      P.upperRhs) 0 ≤ 0 at h0
    norm_num [P, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_zero] at h0

end Papers.arxiv_2604_15690
