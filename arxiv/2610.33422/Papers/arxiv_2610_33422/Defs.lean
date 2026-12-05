module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi,
   "Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra",
   arXiv:2610.33422, https://arxiv.org/abs/2610.33422. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Defs
public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions and Graph-Diameter Helpers for `arXiv:2610.33422`

This module sets up the paper-specific abbreviations, notations, projective orthographs,
non-invertible vertex subsets, and graph-diameter characterization lemmas matching Section 1 of
Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi,
*Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
(`arXiv:2610.33422`).

## Main declarations

- `Papers.arxiv_2610_33422.unitSphere`, `Papers.arxiv_2610_33422.nonInvertibleSet`,
  `Papers.arxiv_2610_33422.nonInvertibleMatTwoOne`,
  `Papers.arxiv_2610_33422.nonInvertibleMatTwoTwo`: unit sphere, non-invertible elements, and the
  partition `NI₁ ∪ NI₂` of singular `2 × 2` complex matrices.
- `Papers.arxiv_2610_33422.numRadiusOrth`, `Papers.arxiv_2610_33422.strongNumRadiusOrth`,
  `Papers.arxiv_2610_33422.mutualNumRadiusOrth`,
  `Papers.arxiv_2610_33422.mutualStrongNumRadiusOrth`: operator and matrix orthogonality
  relations `⊥_w`, `⊥_w^s`, `⊥⊥_w`, and `⊥⊥_w^s`.
- `Papers.arxiv_2610_33422.opNumRadiusGraph`, `Papers.arxiv_2610_33422.opStrongNumRadiusGraph`,
  `Papers.arxiv_2610_33422.saNumRadiusGraph`, `Papers.arxiv_2610_33422.saStrongNumRadiusGraph`,
  `Papers.arxiv_2610_33422.matNumRadiusGraph`,
  `Papers.arxiv_2610_33422.matStrongNumRadiusGraph`,
  `Papers.arxiv_2610_33422.hermNumRadiusGraph`,
  `Papers.arxiv_2610_33422.hermStrongNumRadiusGraph`: projective orthographs and their
  non-invertible induced subgraphs.
- Extended diameter and shortest-path helpers (`ediam_eq_of_le_of_exists_gt`,
  `two_lt_edist_iff_no_path2`, `three_lt_edist_iff_no_path3`, `edist_le_two_of_path2`,
  `edist_le_three_of_path3`, `edist_le_four_of_path4`) over canonical `SimpleGraph.ediam`.

## Source correspondence

- `orthograph-SQH.tex`, Section 1 (lines 81–106) and Section 4
  (line 685).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2610_33422

/-! ### Operator Algebras, Self-Adjoint Subspaces, Unit Spheres, and Non-Invertible Subsets -/

section Spaces

/-- The unit sphere `{x ∈ H : ‖x‖ = 1}` of a normed space `H`. -/
def unitSphere (H : Type*) [NormedAddCommGroup H] : Set H :=
  Metric.sphere (0 : H) 1

@[simp]
theorem mem_unitSphere_iff {H : Type*} [NormedAddCommGroup H] {x : H} :
    x ∈ unitSphere H ↔ ‖x‖ = 1 := by
  simp [unitSphere]

/-- The algebra `ℬ(H)` of bounded linear operators on a complex Hilbert space `H`. -/
abbrev BoundedOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H →L[ℂ] H

/-- The real Jordan algebra `ℬ_s(H)` of self-adjoint operators in `ℬ(H)`. -/
noncomputable abbrev SelfAdjointOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :=
  selfAdjoint (H →L[ℂ] H)

/-- The algebra `M_n(ℂ)` of `n × n` complex matrices. -/
abbrev ComplexMat (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℂ

/-- The real Jordan algebra `ℍ_n` of Hermitian `n × n` complex matrices. -/
abbrev HermitianMat (n : ℕ) :=
  selfAdjoint (Matrix (Fin n) (Fin n) ℂ)

/-- The set `NI(S)` of elements of `S` that are not invertible in the ambient monoid `R`. -/
def nonInvertibleSet {R : Type*} [Monoid R] (S : Set R) : Set R :=
  {A ∈ S | ¬ IsUnit A}

@[simp]
theorem mem_nonInvertibleSet_iff {R : Type*} [Monoid R] {S : Set R} {A : R} :
    A ∈ nonInvertibleSet S ↔ A ∈ S ∧ ¬ IsUnit A :=
  Iff.rfl

/-- `NI₁ = {A ∈ NI(M_2(ℂ)) : A^2 ≠ 0}`. -/
def nonInvertibleMatTwoOne : Set (ComplexMat 2) :=
  {A : ComplexMat 2 | ¬ IsUnit A ∧ A ^ 2 ≠ 0}

@[simp]
theorem mem_nonInvertibleMatTwoOne_iff {A : ComplexMat 2} :
    A ∈ nonInvertibleMatTwoOne ↔ ¬ IsUnit A ∧ A ^ 2 ≠ 0 :=
  Iff.rfl

/-- `NI₂ = {A ∈ NI(M_2(ℂ)) : A^2 = 0}`. -/
def nonInvertibleMatTwoTwo : Set (ComplexMat 2) :=
  {A : ComplexMat 2 | ¬ IsUnit A ∧ A ^ 2 = 0}

@[simp]
theorem mem_nonInvertibleMatTwoTwo_iff {A : ComplexMat 2} :
    A ∈ nonInvertibleMatTwoTwo ↔ ¬ IsUnit A ∧ A ^ 2 = 0 :=
  Iff.rfl

theorem nonInvertibleSet_complexMatTwo_eq_union :
    nonInvertibleSet (Set.univ : Set (ComplexMat 2)) =
      nonInvertibleMatTwoOne ∪ nonInvertibleMatTwoTwo := by
  ext A
  simp only [mem_nonInvertibleSet_iff, Set.mem_univ, true_and, Set.mem_union,
    nonInvertibleMatTwoOne, nonInvertibleMatTwoTwo, Set.mem_ofPred_eq]
  by_cases hA : A ^ 2 = 0 <;> simp [hA]

end Spaces

/-! ### Orthogonality Predicates and Projective Orthographs -/

section Orthographs

/-- Numerical radius orthogonality `A ⊥_w B` on `ℬ(H)`. -/
def numRadiusOrth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : BoundedOp H) : Prop :=
  ContinuousLinearMap.IsNumericalRadiusOrthogonal ℂ A B

theorem numRadiusOrth_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : BoundedOp H} :
    numRadiusOrth A B ↔ ContinuousLinearMap.IsNumericalRadiusOrthogonal ℂ A B :=
  Iff.rfl

/-- Strong numerical radius orthogonality `A ⊥_w^s B` on `ℬ(H)`. -/
def strongNumRadiusOrth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : BoundedOp H) : Prop :=
  ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal A B

theorem strongNumRadiusOrth_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : BoundedOp H} :
    strongNumRadiusOrth A B ↔ ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal A B :=
  Iff.rfl

/-- Mutual numerical radius orthogonality `A ⊥⊥_w B` on `ℬ(H)`. -/
def mutualNumRadiusOrth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : BoundedOp H) : Prop :=
  numRadiusOrth A B ∧ numRadiusOrth B A

theorem mutualNumRadiusOrth_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : BoundedOp H} :
    mutualNumRadiusOrth A B ↔
      ContinuousLinearMap.IsNumericalRadiusOrthogonal ℂ A B ∧
        ContinuousLinearMap.IsNumericalRadiusOrthogonal ℂ B A :=
  Iff.rfl

/-- Mutual strong numerical radius orthogonality `A ⊥⊥_w^s B` on `ℬ(H)`. -/
def mutualStrongNumRadiusOrth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : BoundedOp H) : Prop :=
  strongNumRadiusOrth A B ∧ strongNumRadiusOrth B A

theorem mutualStrongNumRadiusOrth_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : BoundedOp H} :
    mutualStrongNumRadiusOrth A B ↔
      ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal A B ∧
        ContinuousLinearMap.IsStrongNumericalRadiusOrthogonal B A :=
  Iff.rfl

/-- Matrix numerical radius orthogonality `A ⊥_w B` on `M_n(ℂ)`. -/
def matNumRadiusOrth {n : ℕ} (A B : ComplexMat n) : Prop :=
  Matrix.IsNumericalRadiusOrthogonal A B

theorem matNumRadiusOrth_iff {n : ℕ} {A B : ComplexMat n} :
    matNumRadiusOrth A B ↔ Matrix.IsNumericalRadiusOrthogonal A B :=
  Iff.rfl

/-- Matrix strong numerical radius orthogonality `A ⊥_w^s B` on `M_n(ℂ)`. -/
def matStrongNumRadiusOrth {n : ℕ} (A B : ComplexMat n) : Prop :=
  Matrix.IsStrongNumericalRadiusOrthogonal A B

theorem matStrongNumRadiusOrth_iff {n : ℕ} {A B : ComplexMat n} :
    matStrongNumRadiusOrth A B ↔ Matrix.IsStrongNumericalRadiusOrthogonal A B :=
  Iff.rfl

/-- Matrix mutual numerical radius orthogonality `A ⊥⊥_w B` on `M_n(ℂ)`. -/
def matMutualNumRadiusOrth {n : ℕ} (A B : ComplexMat n) : Prop :=
  matNumRadiusOrth A B ∧ matNumRadiusOrth B A

theorem matMutualNumRadiusOrth_iff {n : ℕ} {A B : ComplexMat n} :
    matMutualNumRadiusOrth A B ↔
      Matrix.IsNumericalRadiusOrthogonal A B ∧ Matrix.IsNumericalRadiusOrthogonal B A :=
  Iff.rfl

/-- Matrix mutual strong numerical radius orthogonality `A ⊥⊥_w^s B` on `M_n(ℂ)`. -/
def matMutualStrongNumRadiusOrth {n : ℕ} (A B : ComplexMat n) : Prop :=
  matStrongNumRadiusOrth A B ∧ matStrongNumRadiusOrth B A

theorem matMutualStrongNumRadiusOrth_iff {n : ℕ} {A B : ComplexMat n} :
    matMutualStrongNumRadiusOrth A B ↔
      Matrix.IsStrongNumericalRadiusOrthogonal A B ∧
        Matrix.IsStrongNumericalRadiusOrthogonal B A :=
  Iff.rfl

/-- The projective numerical radius orthograph `Γ(ℬ(H), ⊥⊥_w)`. -/
@[expose] noncomputable def opNumRadiusGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : SimpleGraph (ℙ ℂ (BoundedOp H)) :=
  ContinuousLinearMap.numRadiusOrthograph ℂ H

@[simp]
theorem opNumRadiusGraph_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    opNumRadiusGraph H = ContinuousLinearMap.numRadiusOrthograph ℂ H :=
  rfl

/-- The projective strong numerical radius orthograph `Γ(ℬ(H), ⊥⊥_w^s)`. -/
@[expose] noncomputable def opStrongNumRadiusGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : SimpleGraph (ℙ ℂ (BoundedOp H)) :=
  ContinuousLinearMap.strongNumRadiusOrthograph ℂ H

@[simp]
theorem opStrongNumRadiusGraph_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    opStrongNumRadiusGraph H = ContinuousLinearMap.strongNumRadiusOrthograph ℂ H :=
  rfl

/-- The projective self-adjoint numerical radius orthograph `Γ(ℬ_s(H), ⊥⊥_w)`. -/
@[expose] noncomputable def saNumRadiusGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : SimpleGraph (ℙ ℝ (SelfAdjointOp H)) :=
  ContinuousLinearMap.numRadiusOrthographSelfAdjoint H

@[simp]
theorem saNumRadiusGraph_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    saNumRadiusGraph H = ContinuousLinearMap.numRadiusOrthographSelfAdjoint H :=
  rfl

/-- The projective self-adjoint strong numerical radius orthograph `Γ(ℬ_s(H), ⊥⊥_w^s)`. -/
@[expose] noncomputable def saStrongNumRadiusGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : SimpleGraph (ℙ ℝ (SelfAdjointOp H)) :=
  ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint H

@[simp]
theorem saStrongNumRadiusGraph_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    saStrongNumRadiusGraph H = ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint H :=
  rfl

/-- The induced subgraph `Γ(NI(ℬ_s(H)), ⊥⊥_w^s)` on non-invertible self-adjoint rays. -/
@[expose] noncomputable def saStrongNINumRadiusGraph (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    SimpleGraph (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H) :=
  (saStrongNumRadiusGraph H).induce (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H)

@[simp]
theorem saStrongNINumRadiusGraph_eq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    saStrongNINumRadiusGraph H =
      (ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint H).induce
        (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet H) :=
  rfl

/-- The projective matrix numerical radius orthograph `Γ(M_n(ℂ), ⊥⊥_w)`. -/
@[expose] noncomputable def matNumRadiusGraph (n : ℕ) : SimpleGraph (ℙ ℂ (ComplexMat n)) :=
  Matrix.numRadiusOrthograph ℂ (Fin n)

@[simp]
theorem matNumRadiusGraph_eq (n : ℕ) :
    matNumRadiusGraph n = Matrix.numRadiusOrthograph ℂ (Fin n) :=
  rfl

/-- The projective matrix strong numerical radius orthograph `Γ(M_n(ℂ), ⊥⊥_w^s)`. -/
@[expose] noncomputable def matStrongNumRadiusGraph (n : ℕ) : SimpleGraph (ℙ ℂ (ComplexMat n)) :=
  Matrix.strongNumRadiusOrthograph ℂ (Fin n)

@[simp]
theorem matStrongNumRadiusGraph_eq (n : ℕ) :
    matStrongNumRadiusGraph n = Matrix.strongNumRadiusOrthograph ℂ (Fin n) :=
  rfl

/-- The induced subgraph `Γ(NI(M_n(ℂ)), ⊥⊥_w^s)` on singular matrix rays. -/
@[expose] noncomputable def matStrongNINumRadiusGraph (n : ℕ) :
    SimpleGraph (Matrix.nonInvertibleProjSet ℂ (Fin n)) :=
  (matStrongNumRadiusGraph n).induce (Matrix.nonInvertibleProjSet ℂ (Fin n))

@[simp]
theorem matStrongNINumRadiusGraph_eq (n : ℕ) :
    matStrongNINumRadiusGraph n =
      (Matrix.strongNumRadiusOrthograph ℂ (Fin n)).induce
        (Matrix.nonInvertibleProjSet ℂ (Fin n)) :=
  rfl

/-- The projective Hermitian numerical radius orthograph `Γ(ℍ_n, ⊥⊥_w)`. -/
@[expose] noncomputable def hermNumRadiusGraph (n : ℕ) : SimpleGraph (ℙ ℝ (HermitianMat n)) :=
  Matrix.numRadiusOrthographHermitian (Fin n)

@[simp]
theorem hermNumRadiusGraph_eq (n : ℕ) :
    hermNumRadiusGraph n = Matrix.numRadiusOrthographHermitian (Fin n) :=
  rfl

/-- The projective Hermitian strong numerical radius orthograph `Γ(ℍ_n, ⊥⊥_w^s)`. -/
@[expose] noncomputable def hermStrongNumRadiusGraph (n : ℕ) : SimpleGraph (ℙ ℝ (HermitianMat n)) :=
  Matrix.strongNumRadiusOrthographHermitian (Fin n)

@[simp]
theorem hermStrongNumRadiusGraph_eq (n : ℕ) :
    hermStrongNumRadiusGraph n = Matrix.strongNumRadiusOrthographHermitian (Fin n) :=
  rfl

end Orthographs

/-! ### Extended Graph Diameter and Shortest-Path Lemmas -/

section GraphDiameter

/-- If `G.ediam ≤ d + 1` and some pair of vertices has `d < G.edist u v`, then `G.ediam = d + 1`. -/
theorem ediam_eq_of_le_of_exists_gt {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hle : G.ediam ≤ (d + 1 : ℕ)) (hgt : ∃ u v : V, (d : ℕ∞) < G.edist u v) :
    G.ediam = (d + 1 : ℕ) := by
  refine le_antisymm hle ?_
  obtain ⟨u, v, huv⟩ := hgt
  have hle' : ((d + 1 : ℕ) : ℕ∞) ≤ G.edist u v := Order.add_one_le_of_lt huv
  exact hle'.trans SimpleGraph.edist_le_ediam

/-- Extended distance between `u` and `v` exceeds `2` iff `u ≠ v`, `¬ G.Adj u v`, and `u, v`
share no common neighbor. -/
theorem two_lt_edist_iff_no_path2 {V : Type*} {G : SimpleGraph V} {u v : V} :
    2 < G.edist u v ↔ u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v) := by
  rw [G.two_lt_edist_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Set.eq_empty_iff_forall_notMem, SimpleGraph.mem_commonNeighbors, not_and]
  exact ⟨fun h w h1 h2 ↦ h w h1 h2.symm, fun h w h1 h2 ↦ h w h1 h2.symm⟩

/-- Extended distance between `u` and `v` exceeds `3` iff `2 < G.edist u v` and there is no
length-3 walk `u ~ w₁ ~ w₂ ~ v`. -/
theorem three_lt_edist_iff_no_path3 {V : Type*} {G : SimpleGraph V} {u v : V} :
    3 < G.edist u v ↔
      2 < G.edist u v ∧ ∀ w₁ w₂ : V, ¬ (G.Adj u w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ v) := by
  refine ⟨fun h ↦ ⟨lt_of_le_of_lt (by decide : (2 : ℕ∞) ≤ 3) h, fun w₁ w₂ ⟨h1, h2, h3⟩ ↦ ?_⟩,
    fun ⟨h2, hno3⟩ ↦ ?_⟩
  · have hle : G.edist u v ≤ 3 := by
      simpa using G.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil)))
    exact not_lt_of_ge hle h
  · by_contra hle
    push Not at hle
    have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
    have hp3 : p.length ≤ 3 := by
      have : (p.length : ℕ∞) ≤ 3 := hp.symm ▸ hle
      exact Nat.cast_le.mp this
    have hp2 : 2 < p.length := by
      have : (2 : ℕ∞) < p.length := hp.symm ▸ h2
      exact Nat.cast_lt.mp this
    have hlen : p.length = 3 := by omega
    match p, hlen with
    | .cons h1 (.cons h2' (.cons h3' .nil)), _ =>
      exact hno3 _ _ ⟨h1, h2', h3'⟩

/-- A path of length at most `4` bounds `G.edist u v ≤ 4`. -/
theorem edist_le_four_of_path4 {V : Type*} {G : SimpleGraph V} {u w₁ w₂ w₃ v : V}
    (h1 : G.Adj u w₁) (h2 : G.Adj w₁ w₂) (h3 : G.Adj w₂ w₃) (h4 : G.Adj w₃ v) :
    G.edist u v ≤ 4 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
    (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 SimpleGraph.Walk.nil))))

/-- A path of length at most `3` bounds `G.edist u v ≤ 3`. -/
theorem edist_le_three_of_path3 {V : Type*} {G : SimpleGraph V} {u w₁ w₂ v : V}
    (h1 : G.Adj u w₁) (h2 : G.Adj w₁ w₂) (h3 : G.Adj w₂ v) :
    G.edist u v ≤ 3 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
    (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil)))

/-- A path of length at most `2` bounds `G.edist u v ≤ 2`. -/
theorem edist_le_two_of_path2 {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) :
    G.edist u v ≤ 2 := by
  simpa using G.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))

end GraphDiameter

end Papers.arxiv_2610_33422
