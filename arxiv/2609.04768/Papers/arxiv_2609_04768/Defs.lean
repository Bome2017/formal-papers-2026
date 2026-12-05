module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# Resistance Laplacian, Resistance Centrality, and Resistance Deviation Operator

Foundational definitions and algebraic/spectral bridges for `arXiv:2609.04768v1`
(*Spectral Properties of the Resistance Laplacian with Applications to Data Clustering and
Anomaly Detection* by Priyavrat Deshpande and Gargi Lather), proved under standard Lean axioms
on canonical `SimpleGraph`, `SimpleGraph.lapMatrix`, `Matrix.pinv`, `Matrix.centeringProj`,
and `SimpleGraph.effectiveResistance` carriers.

## Main declarations

- `Papers.arxiv_2609_04768.lapMatrix_pinv_eq_hermitianPseudoInverse`,
  `Papers.arxiv_2609_04768.lapMatrix_mul_pinv_eq_centeringProj`,
  `Papers.arxiv_2609_04768.effectiveResistance_eq_pinv_entry`:
  identification of `(G.lapMatrix ℝ).pinv` with `(G.lapMatrix ℝ).hermitianPseudoInverse`,
  the connected Moore–Penrose projection identity `L * L⁺ = L⁺ * L = P`, uniqueness of `L⁺`,
  and the unit-resistor effective resistance formula `r_{ij} = L⁺_{ii} + L⁺_{jj} - 2 L⁺_{ij}`.
- `Papers.arxiv_2609_04768.resistanceMatrix`,
  `Papers.arxiv_2609_04768.resistanceTransmission`,
  `Papers.arxiv_2609_04768.avgResistanceTransmission`,
  `Papers.arxiv_2609_04768.resistanceTransmissionMatrix`,
  `Papers.arxiv_2609_04768.resistanceLaplacian`:
  the resistance distance matrix `R`, vertex resistance transmissions `t_i`, average resistance
  transmission `t̄`, diagonal transmission matrix `𝓣 = diag(R 1)`, and resistance Laplacian
  `𝓡 = diag(R 1) - R`, together with symmetry, positive semidefiniteness, quadratic form,
  nullspace on connected graphs, and strict positivity of `λ_max(𝓡)` on nontrivial connected
  graphs.
- `Papers.arxiv_2609_04768.resistanceCentrality`,
  `Papers.arxiv_2609_04768.resistanceDiagonal`,
  `Papers.arxiv_2609_04768.avgResistanceCentrality`,
  `Papers.arxiv_2609_04768.resistanceDeviation`,
  `Papers.arxiv_2609_04768.resistanceDeviationMatrix`,
  `Papers.arxiv_2609_04768.IsGloballyAccessible`,
  `Papers.arxiv_2609_04768.IsGloballyRemote`,
  `Papers.arxiv_2609_04768.IsResistanceTransmissionRegular`,
  `Papers.arxiv_2609_04768.resistanceDeviationOp`,
  `Papers.arxiv_2609_04768.oneOrthogonal`:
  resistance centrality `d_i = L⁺_{ii}`, diagonal `D`, average `d̄ = n⁻¹ tr(L⁺)`, resistance
  deviations `δ_i = d_i - d̄` and trace-free diagonal `Δ = D - d̄ I`, vertex accessibility
  classes, resistance-transmission regularity, the resistance deviation operator
  `T = Δ P + P Δ - Δ`, and the mean-zero subspace `1⊥`.

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 2 (`sec:spectral`,
lines 181–296, Equation `eqn:resistance laplacian` at line 217, and the definition of the
resistance deviation operator `T` at lines 408–415 and regularity at lines 453–456).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph ElectricalNetwork

/-! ### 1. Mean-Zero Subspace `1⊥` and Centering Projection Bridges -/

section OneOrthogonal

/-- The orthogonal complement `1⊥ = {x : V → ℝ | ∑ i, x i = 0}` of the all-ones vector in
`V → ℝ`. -/
def oneOrthogonal (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {x | ∑ i : V, x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : V, (x i + y i) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i : V, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

theorem oneOrthogonal_def (V : Type*) [Fintype V] :
    (oneOrthogonal V : Set (V → ℝ)) = {x | ∑ i : V, x i = 0} := by rfl

variable {V : Type*} [Fintype V]

@[simp, grind =]
theorem mem_oneOrthogonal_iff {x : V → ℝ} :
    x ∈ oneOrthogonal V ↔ ∑ i : V, x i = 0 := by rfl

/-- A vector lies in `oneOrthogonal V` if and only if its dot product with `(1 : V → ℝ)` is
zero. -/
theorem mem_oneOrthogonal_iff_dotProduct_one {x : V → ℝ} :
    x ∈ oneOrthogonal V ↔ (1 : V → ℝ) ⬝ᵥ x = 0 := by
  simp [dotProduct]

/-- Identity connecting `Matrix.centeringProj V` (`P`) and `ElectricalNetwork.allOnesMatrix V`
(`J`): `P = 1 - |V|⁻¹ • J`. -/
theorem centeringProj_eq_one_sub_inv_card_smul_allOnes [DecidableEq V] :
    Matrix.centeringProj V =
      (1 : Matrix V V ℝ) - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  ext i j
  simp [Matrix.one_apply]

/-- Expressing the all-ones matrix `J` via `P = Matrix.centeringProj V`:
`J = |V| • (1 - P)`. -/
theorem allOnesMatrix_eq_card_smul_one_sub_centeringProj [DecidableEq V] [Nonempty V] :
    allOnesMatrix V = (Fintype.card V : ℝ) • ((1 : Matrix V V ℝ) - Matrix.centeringProj V) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [allOnesMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.centeringProj_apply, smul_eq_mul]
  field_simp [hn]
  ring

/-- The image of every vector under `Matrix.centeringProj V` lies in `oneOrthogonal V`. -/
theorem centeringProj_mulVec_mem_oneOrthogonal [DecidableEq V] (x : V → ℝ) :
    Matrix.centeringProj V *ᵥ x ∈ oneOrthogonal V :=
  Matrix.sum_centeringProj_mulVec V x

/-- A vector lies in `oneOrthogonal V` if and only if it is fixed by `Matrix.centeringProj V`. -/
theorem centeringProj_mulVec_eq_self_iff [DecidableEq V] {x : V → ℝ} :
    Matrix.centeringProj V *ᵥ x = x ↔ x ∈ oneOrthogonal V := by
  refine ⟨fun h ↦ ?_, fun hx ↦ Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V hx⟩
  rw [← h]
  exact centeringProj_mulVec_mem_oneOrthogonal x

/-- `Matrix.centeringProj V * allOnesMatrix V = 0`. -/
@[simp, grind =]
theorem centeringProj_mul_allOnesMatrix [DecidableEq V] [Nonempty V] :
    Matrix.centeringProj V * allOnesMatrix V = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [centeringProj_eq_one_sub_inv_card_smul_allOnes, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, allOnesMatrix_mul_allOnesMatrix, smul_smul, inv_mul_cancel₀ hn, one_smul,
    sub_self]

/-- `allOnesMatrix V * Matrix.centeringProj V = 0`. -/
@[simp, grind =]
theorem allOnesMatrix_mul_centeringProj [DecidableEq V] [Nonempty V] :
    allOnesMatrix V * Matrix.centeringProj V = 0 := by
  have h := congrArg Matrix.transpose (centeringProj_mul_allOnesMatrix (V := V))
  have hJ : (allOnesMatrix V)ᵀ = allOnesMatrix V := by ext _ _; rfl
  rwa [Matrix.transpose_mul, Matrix.transpose_zero, (Matrix.isSymm_centeringProj V).eq, hJ] at h

/-- Trace of the centering projection: `tr(P) = |V| - 1` on any nonempty `V`. -/
theorem trace_centeringProj [DecidableEq V] [Nonempty V] :
    (Matrix.centeringProj V).trace = (Fintype.card V : ℝ) - 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [centeringProj_eq_one_sub_inv_card_smul_allOnes, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_smul, trace_allOnesMatrix, smul_eq_mul, inv_mul_cancel₀ hn]

end OneOrthogonal

/-! ### 2. Combinatorial Laplacian, Moore–Penrose Inverse, and Effective Resistance -/

section LaplacianMoorePenrose

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any real Hermitian (symmetric) square matrix `A`, the general Moore–Penrose inverse
`A.pinv` coincides with the spectral pseudoinverse `A.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.pinv = A.hermitianPseudoInverse :=
  Matrix.eq_hermitianPseudoInverse_of_penrose hA
    A.mul_pinv_mul_self A.pinv_mul_self_mul_pinv
    A.isHermitian_mul_pinv A.isHermitian_pinv_mul

/-- The matrix Laplacian of the unit-resistor network `G.resistorNetwork 1` coincides with
`G.lapMatrix ℝ`. -/
theorem resistorNetwork_one_laplacianMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  rw [ResistorNetwork.laplacianMatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hno : ¬ G.Adj i i := G.loopless.irrefl i
    simp only [↓reduceIte, hno, sub_zero, G.degree_eq_sum_if_adj i]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : G.Adj i k
    · rw [G.resistorNetwork_conductance_of_adj zero_lt_one hik]; simp [hik]
    · rw [G.resistorNetwork_conductance_of_not_adj 1 hik]; simp [hik]
  · simp only [hij, ↓reduceIte, zero_sub]
    by_cases hij_adj : G.Adj i j
    · rw [G.resistorNetwork_conductance_of_adj zero_lt_one hij_adj]; simp [hij_adj]
    · rw [G.resistorNetwork_conductance_of_not_adj 1 hij_adj]; simp [hij_adj]

/-- The Moore–Penrose inverse `(G.lapMatrix ℝ).pinv` equals the Hermitian spectral
pseudoinverse `(G.lapMatrix ℝ).hermitianPseudoInverse`. -/
theorem lapMatrix_pinv_eq_hermitianPseudoInverse (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv = (G.lapMatrix ℝ).hermitianPseudoInverse :=
  pinv_eq_hermitianPseudoInverse_of_isHermitian (G.isHermitian_lapMatrix (R := ℝ))

/-- `(G.lapMatrix ℝ).pinv` is symmetric. -/
theorem isSymm_lapMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv.IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, lapMatrix_pinv_eq_hermitianPseudoInverse]
  exact Matrix.isHermitian_hermitianPseudoInverse _

/-- `(G.lapMatrix ℝ).pinv` is Hermitian. -/
theorem isHermitian_lapMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lapMatrix_pinv G)

/-- `(G.lapMatrix ℝ).pinv` is positive semidefinite. -/
theorem posSemidef_lapMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv.PosSemidef := by
  rw [lapMatrix_pinv_eq_hermitianPseudoInverse]
  exact Matrix.posSemidef_hermitianPseudoInverse (G.posSemidef_lapMatrix (R := ℝ))

/-- `(G.lapMatrix ℝ).pinv` commutes with `G.lapMatrix ℝ`. -/
theorem commute_lapMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] :
    Commute (G.lapMatrix ℝ) (G.lapMatrix ℝ).pinv := by
  rw [lapMatrix_pinv_eq_hermitianPseudoInverse]
  exact Matrix.commute_hermitianPseudoInverse _

/-- `L⁺ * J = 0`. -/
@[simp, grind =]
theorem lapMatrix_pinv_mul_allOnes (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv * allOnesMatrix V = 0 := by
  rw [lapMatrix_pinv_eq_hermitianPseudoInverse, ← resistorNetwork_one_laplacianMatrix]
  exact (G.resistorNetwork 1).hermitianPseudoInverse_laplacianMatrix_mul_allOnes

/-- `J * L⁺ = 0`. -/
@[simp, grind =]
theorem allOnes_mul_lapMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] :
    allOnesMatrix V * (G.lapMatrix ℝ).pinv = 0 := by
  rw [lapMatrix_pinv_eq_hermitianPseudoInverse, ← resistorNetwork_one_laplacianMatrix]
  exact (G.resistorNetwork 1).allOnes_mul_hermitianPseudoInverse_laplacianMatrix

/-- `L⁺ *ᵥ 1 = 0`: the Moore–Penrose inverse of the graph Laplacian annihilates the all-ones
vector. -/
@[simp, grind =]
theorem lapMatrix_pinv_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv *ᵥ (1 : V → ℝ) = 0 := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    ext i
    have hcol := congrFun (congrFun (lapMatrix_pinv_mul_allOnes G) i) v₀
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol
  · have : IsEmpty V := not_nonempty_iff.mp hne
    ext i; exact IsEmpty.elim ‹IsEmpty V› i

/-- Every vector in the image of `(G.lapMatrix ℝ).pinv` lies in `oneOrthogonal V`. -/
theorem lapMatrix_pinv_mulVec_mem_oneOrthogonal (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    (G.lapMatrix ℝ).pinv *ᵥ x ∈ oneOrthogonal V := by
  rw [mem_oneOrthogonal_iff_dotProduct_one,
    (isSymm_lapMatrix_pinv G).dotProduct_mulVec_comm,
    dotProduct_comm, lapMatrix_pinv_mulVec_one, zero_dotProduct]

/-- `P * L⁺ = L⁺`. -/
@[simp]
theorem centeringProj_mul_lapMatrix_pinv (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.centeringProj V * (G.lapMatrix ℝ).pinv = (G.lapMatrix ℝ).pinv := by
  rw [centeringProj_eq_one_sub_inv_card_smul_allOnes, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, allOnes_mul_lapMatrix_pinv, smul_zero, sub_zero]

/-- `L⁺ * P = L⁺`. -/
@[simp]
theorem lapMatrix_pinv_mul_centeringProj (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).pinv * Matrix.centeringProj V = (G.lapMatrix ℝ).pinv := by
  rw [centeringProj_eq_one_sub_inv_card_smul_allOnes, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, lapMatrix_pinv_mul_allOnes, smul_zero, sub_zero]

/-- For a connected graph `G`, `L * L⁺ = P` (`Matrix.centeringProj V`). -/
theorem lapMatrix_mul_pinv_eq_centeringProj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.lapMatrix ℝ * (G.lapMatrix ℝ).pinv = Matrix.centeringProj V := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  have hres := ResistorNetwork.hermitianRangeProj_laplacianMatrix_add_allOnes hconn
  rw [Matrix.hermitianRangeProj_def, resistorNetwork_one_laplacianMatrix,
    ← lapMatrix_pinv_eq_hermitianPseudoInverse] at hres
  rw [centeringProj_eq_one_sub_inv_card_smul_allOnes, eq_sub_iff_add_eq]
  exact hres

/-- For a connected graph `G`, `L⁺ * L = P` (`Matrix.centeringProj V`). -/
theorem pinv_mul_lapMatrix_eq_centeringProj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (G.lapMatrix ℝ).pinv * G.lapMatrix ℝ = Matrix.centeringProj V := by
  rw [← (commute_lapMatrix_pinv G).eq, lapMatrix_mul_pinv_eq_centeringProj hG]

/-- Uniqueness characterization of `(G.lapMatrix ℝ).pinv` on a connected graph: `L⁺` is the
unique symmetric matrix `M` satisfying `L * M = P`, `M * L = P`, and `M *ᵥ 1 = 0`. -/
theorem eq_lapMatrix_pinv_of_centeringProj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {M : Matrix V V ℝ} (hSymm : M.IsSymm)
    (hLM : G.lapMatrix ℝ * M = Matrix.centeringProj V)
    (hML : M * G.lapMatrix ℝ = Matrix.centeringProj V)
    (hM1 : M *ᵥ (1 : V → ℝ) = 0) :
    M = (G.lapMatrix ℝ).pinv := by
  have : Nonempty V := hG.nonempty
  have hMJ : M * allOnesMatrix V = 0 := by
    ext i j
    have hcol : (M * allOnesMatrix V) i j = (M *ᵥ (1 : V → ℝ)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol, hM1]; rfl
  have hMP : M * Matrix.centeringProj V = M := by
    rw [centeringProj_eq_one_sub_inv_card_smul_allOnes, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, hMJ, smul_zero, sub_zero]
  have hPM : Matrix.centeringProj V * M = M := by
    calc Matrix.centeringProj V * M
        = (Mᵀ * (Matrix.centeringProj V)ᵀ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (M * Matrix.centeringProj V)ᵀ := by rw [hSymm.eq, (Matrix.isSymm_centeringProj V).eq]
      _ = M := by rw [hMP, hSymm.eq]
  refine (Matrix.eq_pinv_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hLM, G.centeringProj_mul_lapMatrix]
  · rw [hML, hPM]
  · rw [hLM]; exact Matrix.isHermitian_centeringProj V
  · rw [hML]; exact Matrix.isHermitian_centeringProj V

/-- **Effective resistance entrywise formula.** On a connected graph `G`, the unit-resistor
effective resistance `G.effectiveResistance 1 i j` equals
`(G.lapMatrix ℝ).pinv i i + (G.lapMatrix ℝ).pinv j j - 2 * (G.lapMatrix ℝ).pinv i j`. -/
theorem effectiveResistance_eq_pinv_entry {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i j : V) :
    G.effectiveResistance 1 i j =
      (G.lapMatrix ℝ).pinv i i + (G.lapMatrix ℝ).pinv j j - 2 * (G.lapMatrix ℝ).pinv i j := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  rw [SimpleGraph.effectiveResistance_def,
    ← ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn,
    ResistorNetwork.mpEffectiveResistance_eq_entry,
    resistorNetwork_one_laplacianMatrix, ← lapMatrix_pinv_eq_hermitianPseudoInverse]

end LaplacianMoorePenrose

/-! ### 3. Resistance Matrix, Resistance Transmissions, and Resistance Laplacian -/

section ResistanceLaplacian

variable {V : Type*} [Fintype V]

/-- Self-effective-resistance vanishes: `G.effectiveResistance 1 i i = 0`. -/
@[simp, grind =]
theorem effectiveResistance_one_self (G : SimpleGraph V) (i : V) :
    G.effectiveResistance 1 i i = 0 := by
  rw [SimpleGraph.effectiveResistance_def]
  exact (G.resistorNetwork 1).effectiveResistance_self i

/-- Symmetry of unit-resistor effective resistance:
`G.effectiveResistance 1 i j = G.effectiveResistance 1 j i`. -/
theorem effectiveResistance_one_symm (G : SimpleGraph V) (i j : V) :
    G.effectiveResistance 1 i j = G.effectiveResistance 1 j i := by
  rw [SimpleGraph.effectiveResistance_def, SimpleGraph.effectiveResistance_def]
  exact (G.resistorNetwork 1).effectiveResistance_symm i j

/-- Nonnegativity of unit-resistor effective resistance: `0 ≤ G.effectiveResistance 1 i j`. -/
theorem effectiveResistance_one_nonneg (G : SimpleGraph V) (i j : V) :
    0 ≤ G.effectiveResistance 1 i j := by
  rw [SimpleGraph.effectiveResistance_def]
  exact (G.resistorNetwork 1).effectiveResistance_nonneg i j

/-- On a connected graph, distinct vertices have strictly positive effective resistance. -/
theorem effectiveResistance_one_pos_of_ne {G : SimpleGraph V} (hG : G.Connected)
    {i j : V} (hij : i ≠ j) :
    0 < G.effectiveResistance 1 i j := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  rw [SimpleGraph.effectiveResistance_def]
  exact ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hij (hconn.preconnected i j)

/-- The **resistance matrix** `R = (r_{ij})_{i, j ∈ V}` of `G` with unit edge resistances
`r_{ij} = G.effectiveResistance 1 i j`. -/
noncomputable def resistanceMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ G.effectiveResistance 1 i j

theorem resistanceMatrix_def (G : SimpleGraph V) :
    resistanceMatrix G = Matrix.of fun i j ↦ G.effectiveResistance 1 i j := by rfl

@[simp, grind =]
theorem resistanceMatrix_apply (G : SimpleGraph V) (i j : V) :
    resistanceMatrix G i j = G.effectiveResistance 1 i j := by rfl

theorem resistanceMatrix_diag (G : SimpleGraph V) (i : V) :
    resistanceMatrix G i i = 0 :=
  effectiveResistance_one_self G i

/-- The resistance matrix `R` is symmetric. -/
theorem isSymm_resistanceMatrix (G : SimpleGraph V) :
    (resistanceMatrix G).IsSymm := by
  ext i j
  exact effectiveResistance_one_symm G j i

/-- The resistance matrix `R` is Hermitian. -/
theorem isHermitian_resistanceMatrix (G : SimpleGraph V) :
    (resistanceMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resistanceMatrix G)

/-- The **resistance transmission** `t_i = ∑ j, r_{ij}` of vertex `i` in `G`. -/
noncomputable def resistanceTransmission (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ j : V, resistanceMatrix G i j

theorem resistanceTransmission_def (G : SimpleGraph V) :
    resistanceTransmission G = fun i ↦ ∑ j : V, resistanceMatrix G i j := by rfl

theorem resistanceTransmission_apply (G : SimpleGraph V) (i : V) :
    resistanceTransmission G i = ∑ j : V, G.effectiveResistance 1 i j := by rfl

/-- `resistanceMatrix G *ᵥ 1` equals `resistanceTransmission G`. -/
@[simp, grind =]
theorem resistanceMatrix_mulVec_one (G : SimpleGraph V) :
    resistanceMatrix G *ᵥ (1 : V → ℝ) = resistanceTransmission G := by
  ext i
  simp [Matrix.mulVec, dotProduct, resistanceTransmission_apply]

/-- Every vertex resistance transmission is nonnegative. -/
theorem resistanceTransmission_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ resistanceTransmission G i :=
  Finset.sum_nonneg fun j _ ↦ effectiveResistance_one_nonneg G i j

/-- On a nontrivial connected graph, every vertex has strictly positive resistance
transmission `t_i > 0`. -/
theorem resistanceTransmission_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (i : V) :
    0 < resistanceTransmission G i := by
  obtain ⟨j, hij⟩ := exists_ne i
  exact lt_of_lt_of_le (effectiveResistance_one_pos_of_ne hG hij.symm)
    (Finset.single_le_sum (fun k _ ↦ effectiveResistance_one_nonneg G i k) (Finset.mem_univ j))

/-- The **average resistance transmission** `t̄ = |V|⁻¹ ∑ i, t_i` of `G`. -/
noncomputable def avgResistanceTransmission (G : SimpleGraph V) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, resistanceTransmission G i

theorem avgResistanceTransmission_def (G : SimpleGraph V) :
    avgResistanceTransmission G =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, resistanceTransmission G i := by rfl

/-- The diagonal **resistance transmission matrix** `𝓣 = diag(R 1) = diag(t_1, …, t_n)`. -/
noncomputable def resistanceTransmissionMatrix [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.diagonal (resistanceTransmission G)

theorem resistanceTransmissionMatrix_def [DecidableEq V] (G : SimpleGraph V) :
    resistanceTransmissionMatrix G = Matrix.diagonal (resistanceTransmission G) := by rfl

@[simp, grind =]
theorem resistanceTransmissionMatrix_apply_self [DecidableEq V] (G : SimpleGraph V) (i : V) :
    resistanceTransmissionMatrix G i i = resistanceTransmission G i := by
  simp [resistanceTransmissionMatrix]

@[simp, grind =]
theorem resistanceTransmissionMatrix_apply_of_ne [DecidableEq V] (G : SimpleGraph V)
    {i j : V} (hij : i ≠ j) :
    resistanceTransmissionMatrix G i j = 0 := by
  simp [resistanceTransmissionMatrix, hij]

/-- `resistanceTransmissionMatrix G = Matrix.diagonal (resistanceMatrix G *ᵥ 1)`. -/
theorem resistanceTransmissionMatrix_eq_diagonal_mulVec_one [DecidableEq V] (G : SimpleGraph V) :
    resistanceTransmissionMatrix G = Matrix.diagonal (resistanceMatrix G *ᵥ (1 : V → ℝ)) := by
  rw [resistanceMatrix_mulVec_one, resistanceTransmissionMatrix_def]

/-- `resistanceTransmissionMatrix G` is symmetric. -/
theorem isSymm_resistanceTransmissionMatrix [DecidableEq V] (G : SimpleGraph V) :
    (resistanceTransmissionMatrix G).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `resistanceTransmissionMatrix G` is Hermitian. -/
theorem isHermitian_resistanceTransmissionMatrix [DecidableEq V] (G : SimpleGraph V) :
    (resistanceTransmissionMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resistanceTransmissionMatrix G)

/-- The **resistance Laplacian** `𝓡 = diag(R 1) - R` of `G`. -/
noncomputable def resistanceLaplacian [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (resistanceMatrix G *ᵥ (1 : V → ℝ)) - resistanceMatrix G

theorem resistanceLaplacian_def [DecidableEq V] (G : SimpleGraph V) :
    resistanceLaplacian G =
      Matrix.diagonal (resistanceMatrix G *ᵥ (1 : V → ℝ)) - resistanceMatrix G := by rfl

/-- Expression of `resistanceLaplacian G` as `resistanceTransmissionMatrix G - resistanceMatrix G`.
-/
theorem resistanceLaplacian_eq_sub [DecidableEq V] (G : SimpleGraph V) :
    resistanceLaplacian G = resistanceTransmissionMatrix G - resistanceMatrix G := by
  rw [resistanceLaplacian_def, resistanceTransmissionMatrix_eq_diagonal_mulVec_one]

@[simp, grind =]
theorem resistanceLaplacian_apply [DecidableEq V] (G : SimpleGraph V) (i j : V) :
    resistanceLaplacian G i j =
      (if i = j then resistanceTransmission G i else 0) - G.effectiveResistance 1 i j := by
  simp [resistanceLaplacian_def, Matrix.diagonal_apply]

theorem resistanceLaplacian_apply_self [DecidableEq V] (G : SimpleGraph V) (i : V) :
    resistanceLaplacian G i i = resistanceTransmission G i := by
  simp

theorem resistanceLaplacian_apply_of_ne [DecidableEq V] (G : SimpleGraph V) {i j : V}
    (hij : i ≠ j) :
    resistanceLaplacian G i j = -G.effectiveResistance 1 i j := by
  simp [hij]

/-- The resistance Laplacian `𝓡` is symmetric. -/
theorem isSymm_resistanceLaplacian [DecidableEq V] (G : SimpleGraph V) :
    (resistanceLaplacian G).IsSymm :=
  (Matrix.isSymm_diagonal _).sub (isSymm_resistanceMatrix G)

/-- The resistance Laplacian `𝓡` is Hermitian. -/
theorem isHermitian_resistanceLaplacian [DecidableEq V] (G : SimpleGraph V) :
    (resistanceLaplacian G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resistanceLaplacian G)

/-- Coordinatewise action of `resistanceLaplacian G`:
`(𝓡 *ᵥ x) i = ∑ j, r_{ij} * (x i - x j)`. -/
theorem resistanceLaplacian_mulVec_apply [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) (i : V) :
    (resistanceLaplacian G *ᵥ x) i = ∑ j : V, G.effectiveResistance 1 i j * (x i - x j) := by
  rw [resistanceLaplacian_eq_sub, Matrix.sub_mulVec, Pi.sub_apply,
    resistanceTransmissionMatrix_def, Matrix.mulVec_diagonal, resistanceTransmission_apply,
    Matrix.mulVec, dotProduct]
  simp only [resistanceMatrix_apply, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]

/-- The resistance Laplacian annihilates the all-ones vector: `𝓡 *ᵥ 1 = 0`. -/
@[simp, grind =]
theorem resistanceLaplacian_mulVec_one [DecidableEq V] (G : SimpleGraph V) :
    resistanceLaplacian G *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  simp [resistanceLaplacian_mulVec_apply]

/-- Every vector in the image of `resistanceLaplacian G` lies in `oneOrthogonal V`. -/
theorem resistanceLaplacian_mulVec_mem_oneOrthogonal [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) :
    resistanceLaplacian G *ᵥ x ∈ oneOrthogonal V := by
  rw [mem_oneOrthogonal_iff_dotProduct_one,
    (isSymm_resistanceLaplacian G).dotProduct_mulVec_comm,
    dotProduct_comm, resistanceLaplacian_mulVec_one, zero_dotProduct]

/-- **Quadratic form of the resistance Laplacian**:
`x ⬝ᵥ (𝓡 *ᵥ x) = (1 / 2) * ∑ i, ∑ j, r_{ij} * (x i - x j) ^ 2`. -/
theorem dotProduct_resistanceLaplacian_mulVec [DecidableEq V] (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (resistanceLaplacian G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (x i - x j) ^ 2 := by
  have h1 : x ⬝ᵥ (resistanceLaplacian G *ᵥ x) =
      ∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (x i * (x i - x j)) := by
    simp only [dotProduct, resistanceLaplacian_mulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : x ⬝ᵥ (resistanceLaplacian G *ᵥ x) =
      ∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (-x j * (x i - x j)) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [effectiveResistance_one_symm G j i]
    ring
  have hsum : 2 * (x ⬝ᵥ (resistanceLaplacian G *ᵥ x)) =
      ∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (x i - x j) ^ 2 := by
    calc 2 * (x ⬝ᵥ (resistanceLaplacian G *ᵥ x))
        = (∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (x i * (x i - x j))) +
            ∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (-x j * (x i - x j)) := by
          linarith [h1, h2]
      _ = ∑ i : V, ∑ j : V, G.effectiveResistance 1 i j * (x i - x j) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- The resistance Laplacian `𝓡` is positive semidefinite. -/
theorem posSemidef_resistanceLaplacian [DecidableEq V] (G : SimpleGraph V) :
    (resistanceLaplacian G).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_resistanceLaplacian G) fun x ↦ by
    rw [star_trivial, dotProduct_resistanceLaplacian_mulVec]
    exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (effectiveResistance_one_nonneg G i j) (sq_nonneg _)

/-- On a connected graph, `x ⬝ᵥ (𝓡 *ᵥ x) = 0` if and only if `x` is constant. -/
theorem dotProduct_resistanceLaplacian_mulVec_eq_zero_iff [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V → ℝ) :
    x ⬝ᵥ (resistanceLaplacian G *ᵥ x) = 0 ↔ ∃ c : ℝ, ∀ i, x i = c := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨x v₀, fun i ↦ ?_⟩
    by_cases hiv : i = v₀
    · subst hiv; rfl
    · rw [dotProduct_resistanceLaplacian_mulVec] at h0
      have hsum0 : ∑ a : V, ∑ b : V, G.effectiveResistance 1 a b * (x a - x b) ^ 2 = 0 := by
        linarith
      have hterm0 : ∀ a ∈ (Finset.univ : Finset V),
          (∑ b : V, G.effectiveResistance 1 a b * (x a - x b) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          mul_nonneg (effectiveResistance_one_nonneg G a b) (sq_nonneg _)).mp hsum0
      have hij0 : G.effectiveResistance 1 i v₀ * (x i - x v₀) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (effectiveResistance_one_nonneg G i b) (sq_nonneg _)).mp
          (hterm0 i (Finset.mem_univ i)) v₀ (Finset.mem_univ v₀)
      have hrpos : 0 < G.effectiveResistance 1 i v₀ := effectiveResistance_one_pos_of_ne hG hiv
      have hsq0 : (x i - x v₀) ^ 2 = 0 := (mul_eq_zero.mp hij0).resolve_left hrpos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro ⟨c, hc⟩
    have hx : x = c • (1 : V → ℝ) := funext fun i ↦ by simp [hc i]
    rw [hx, Matrix.mulVec_smul, resistanceLaplacian_mulVec_one, smul_zero, dotProduct_zero]

/-- On a connected graph, `𝓡 *ᵥ x = 0` if and only if `x` is constant. -/
theorem resistanceLaplacian_mulVec_eq_zero_iff [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (x : V → ℝ) :
    resistanceLaplacian G *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ i, x i = c := by
  refine ⟨fun h ↦ (dotProduct_resistanceLaplacian_mulVec_eq_zero_iff hG x).mp (by simp [h]), ?_⟩
  rintro ⟨c, hc⟩
  have hx : x = c • (1 : V → ℝ) := funext fun i ↦ by simp [hc i]
  rw [hx, Matrix.mulVec_smul, resistanceLaplacian_mulVec_one, smul_zero]

/-- Trace of the resistance Laplacian: `tr(𝓡) = ∑ i, t_i`. -/
theorem trace_resistanceLaplacian [DecidableEq V] (G : SimpleGraph V) :
    (resistanceLaplacian G).trace = ∑ i : V, resistanceTransmission G i := by
  simp [Matrix.trace]

/-- On a nontrivial connected graph, the largest eigenvalue `ρ = λ_max(𝓡)` is strictly
positive (`0 < ρ`). -/
theorem maxEigenvalue_resistanceLaplacian_pos [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    0 < (isSymm_resistanceLaplacian G).maxEigenvalue := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let x : V → ℝ := Pi.single u 1 - Pi.single v 1
  have hx_pos : 0 < x ⬝ᵥ x := by
    have hxu : x u = 1 := by simp [x, huv]
    have hne : x ≠ 0 := fun h0 ↦ by simp [h0] at hxu
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hne
  have hRx_pos : 0 < x ⬝ᵥ (resistanceLaplacian G *ᵥ x) := by
    by_contra hle
    push Not at hle
    have h0 : x ⬝ᵥ (resistanceLaplacian G *ᵥ x) = 0 :=
      le_antisymm hle (by simpa [star_trivial] using
        (posSemidef_resistanceLaplacian G).dotProduct_mulVec_nonneg x)
    obtain ⟨c, hc⟩ := (dotProduct_resistanceLaplacian_mulVec_eq_zero_iff hG x).mp h0
    have hu := hc u
    have hv := hc v
    simp only [x, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne huv,
      Pi.single_eq_of_ne huv.symm] at hu hv
    linarith
  have hle := (isSymm_resistanceLaplacian G).dotProduct_mulVec_le_maxEigenvalue_mul x
  exact pos_of_mul_pos_left (lt_of_lt_of_le hRx_pos hle) hx_pos.le

/-- On a nontrivial connected graph, every eigenvector of `𝓡` associated with `ρ = λ_max(𝓡)`
lies in `oneOrthogonal V`. -/
theorem mem_oneOrthogonal_of_eigenvector_maxEigenvalue [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {w : V → ℝ}
    (hw : resistanceLaplacian G *ᵥ w = (isSymm_resistanceLaplacian G).maxEigenvalue • w) :
    w ∈ oneOrthogonal V := by
  have hρ : (isSymm_resistanceLaplacian G).maxEigenvalue ≠ 0 :=
    (maxEigenvalue_resistanceLaplacian_pos hG).ne'
  rw [mem_oneOrthogonal_iff_dotProduct_one]
  have h1 : (1 : V → ℝ) ⬝ᵥ (resistanceLaplacian G *ᵥ w) = 0 := by
    rw [(isSymm_resistanceLaplacian G).dotProduct_mulVec_comm, dotProduct_comm,
      resistanceLaplacian_mulVec_one, zero_dotProduct]
  rw [hw, dotProduct_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left hρ

end ResistanceLaplacian

/-! ### 4. Resistance Centrality, Deviations, Regularity, and Deviation Operator `T` -/

section CentralityAndDeviation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **resistance centrality** `d_i = (L⁺)_{ii}` of vertex `i` in `G`. -/
noncomputable def resistanceCentrality (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  (G.lapMatrix ℝ).pinv i i

theorem resistanceCentrality_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceCentrality G = fun i ↦ (G.lapMatrix ℝ).pinv i i := by rfl

theorem resistanceCentrality_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    resistanceCentrality G i = (G.lapMatrix ℝ).pinv i i := by rfl

/-- Sum of resistance centralities equals `tr(L⁺)`. -/
theorem sum_resistanceCentrality (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, resistanceCentrality G i = (G.lapMatrix ℝ).pinv.trace := by rfl

/-- The **resistance diagonal matrix** `D = diag(d_1, …, d_n)`. -/
noncomputable def resistanceDiagonal (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal (resistanceCentrality G)

theorem resistanceDiagonal_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDiagonal G = Matrix.diagonal (resistanceCentrality G) := by rfl

@[simp, grind =]
theorem resistanceDiagonal_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    resistanceDiagonal G i i = resistanceCentrality G i := by
  simp [resistanceDiagonal]

@[simp, grind =]
theorem resistanceDiagonal_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V}
    (hij : i ≠ j) :
    resistanceDiagonal G i j = 0 := by
  simp [resistanceDiagonal, hij]

/-- `resistanceDiagonal G` is symmetric. -/
theorem isSymm_resistanceDiagonal (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDiagonal G).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `resistanceDiagonal G *ᵥ 1 = resistanceCentrality G`. -/
@[simp, grind =]
theorem resistanceDiagonal_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDiagonal G *ᵥ (1 : V → ℝ) = resistanceCentrality G := by
  ext i
  rw [resistanceDiagonal, Matrix.mulVec_diagonal, Pi.one_apply, mul_one]

/-- The **average resistance centrality** `d̄ = |V|⁻¹ tr(L⁺)`. -/
noncomputable def avgResistanceCentrality (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * (G.lapMatrix ℝ).pinv.trace

theorem avgResistanceCentrality_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgResistanceCentrality G = (Fintype.card V : ℝ)⁻¹ * (G.lapMatrix ℝ).pinv.trace := by rfl

/-- On a nonempty vertex set, `|V| * d̄ = tr(L⁺)`. -/
theorem card_mul_avgResistanceCentrality [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * avgResistanceCentrality G = (G.lapMatrix ℝ).pinv.trace := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgResistanceCentrality_def, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The **resistance deviation** `δ_i = d_i - d̄` of vertex `i` in `G`. -/
noncomputable def resistanceDeviation (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  resistanceCentrality G i - avgResistanceCentrality G

theorem resistanceDeviation_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviation G = fun i ↦ resistanceCentrality G i - avgResistanceCentrality G := by rfl

theorem resistanceDeviation_apply (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    resistanceDeviation G i = resistanceCentrality G i - avgResistanceCentrality G := by rfl

/-- The **resistance deviation matrix** `Δ = D - d̄ I`. -/
noncomputable def resistanceDeviationMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  resistanceDiagonal G - avgResistanceCentrality G • (1 : Matrix V V ℝ)

theorem resistanceDeviationMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviationMatrix G =
      resistanceDiagonal G - avgResistanceCentrality G • (1 : Matrix V V ℝ) := by rfl

/-- `Δ` equals `Matrix.diagonal (resistanceDeviation G)`. -/
theorem resistanceDeviationMatrix_eq_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviationMatrix G = Matrix.diagonal (resistanceDeviation G) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [resistanceDeviationMatrix, resistanceDiagonal, resistanceDeviation]
  · simp [resistanceDeviationMatrix, resistanceDiagonal, hij]

@[simp, grind =]
theorem resistanceDeviationMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    resistanceDeviationMatrix G i i = resistanceDeviation G i := by
  rw [resistanceDeviationMatrix_eq_diagonal, Matrix.diagonal_apply_eq]

@[simp, grind =]
theorem resistanceDeviationMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V}
    (hij : i ≠ j) :
    resistanceDeviationMatrix G i j = 0 := by
  rw [resistanceDeviationMatrix_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Coordinatewise action `(Δ *ᵥ x) i = δ_i * x_i`. -/
@[simp, grind =]
theorem resistanceDeviationMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) (i : V) :
    (resistanceDeviationMatrix G *ᵥ x) i = resistanceDeviation G i * x i := by
  rw [resistanceDeviationMatrix_eq_diagonal, Matrix.mulVec_diagonal]

/-- `resistanceDeviationMatrix G` is symmetric. -/
theorem isSymm_resistanceDeviationMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationMatrix G).IsSymm := by
  rw [resistanceDeviationMatrix_eq_diagonal]
  exact Matrix.isSymm_diagonal _

/-- `resistanceDeviationMatrix G` is Hermitian. -/
theorem isHermitian_resistanceDeviationMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resistanceDeviationMatrix G)

/-- Sum of the resistance deviations vanishes: `∑ i, δ_i = 0` on any nonempty `V`. -/
@[simp, grind =]
theorem sum_resistanceDeviation [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, resistanceDeviation G i = 0 := by
  simp_rw [resistanceDeviation_apply]
  rw [Finset.sum_sub_distrib, sum_resistanceCentrality, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_mul_avgResistanceCentrality, sub_self]

/-- The resistance deviation matrix `Δ` is trace-free (`tr(Δ) = 0`) on any nonempty `V`. -/
@[simp, grind =]
theorem trace_resistanceDeviationMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationMatrix G).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, resistanceDeviationMatrix_apply_self, sum_resistanceDeviation]

/-- Vertex `i` is **globally accessible** in the resistance metric if `δ_i < 0`. -/
def IsGloballyAccessible (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : Prop :=
  resistanceDeviation G i < 0

@[simp, grind =]
theorem isGloballyAccessible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    IsGloballyAccessible G i ↔ resistanceDeviation G i < 0 := by rfl

/-- Vertex `i` is **globally remote** in the resistance metric if `0 < δ_i`. -/
def IsGloballyRemote (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : Prop :=
  0 < resistanceDeviation G i

@[simp, grind =]
theorem isGloballyRemote_iff (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    IsGloballyRemote G i ↔ 0 < resistanceDeviation G i := by rfl

/-- A graph `G` is **resistance-transmission regular** if all vertices have equal resistance
transmission `t_i = t_j`. -/
def IsResistanceTransmissionRegular {W : Type*} [Fintype W] (G : SimpleGraph W) : Prop :=
  ∀ i j : W, resistanceTransmission G i = resistanceTransmission G j

@[simp, grind =]
theorem isResistanceTransmissionRegular_iff {W : Type*} [Fintype W] (G : SimpleGraph W) :
    IsResistanceTransmissionRegular G ↔
      ∀ i j : W, resistanceTransmission G i = resistanceTransmission G j := by rfl

/-- The **resistance deviation operator** `T = Δ P + P Δ - Δ` associated with `G`, where
`P = Matrix.centeringProj V`. -/
noncomputable def resistanceDeviationOp (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  resistanceDeviationMatrix G * Matrix.centeringProj V +
    Matrix.centeringProj V * resistanceDeviationMatrix G -
    resistanceDeviationMatrix G

theorem resistanceDeviationOp_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviationOp G =
      resistanceDeviationMatrix G * Matrix.centeringProj V +
        Matrix.centeringProj V * resistanceDeviationMatrix G -
        resistanceDeviationMatrix G := by rfl

/-- The resistance deviation operator `T` is symmetric. -/
theorem isSymm_resistanceDeviationOp (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationOp G).IsSymm := by
  rw [Matrix.IsSymm, resistanceDeviationOp_def, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_resistanceDeviationMatrix G).eq, (Matrix.isSymm_centeringProj V).eq, add_comm]

/-- The resistance deviation operator `T` is Hermitian. -/
theorem isHermitian_resistanceDeviationOp (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationOp G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resistanceDeviationOp G)

end CentralityAndDeviation

end Papers.arxiv_2609_04768
