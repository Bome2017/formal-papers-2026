module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds", arXiv:2606.07459 (v1),
   https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Resistor-Network Adjacency Operators, Spectral Parameters, and Spielman–Srivastava Sampling

Foundational graph, spectral, effective-resistance, and Spielman–Srivastava sparsification
definitions and bounds for Joshua Steier, *Adjacency Spectral Radius Under Laplacian
Sparsification: Deterministic and Probabilistic Bounds* (`arXiv:2606.07459v1`), formalized in
Lean under standard Lean axioms on canonical `ElectricalNetwork.ResistorNetwork` and
`SimpleGraph.effectiveResistance` carriers.

## Main declarations
- **Resistor-network operators**: `networkAdjMatrix`, `networkDegree`, `networkDegMatrix`,
  `networkLapMatrix`, `networkAdjSpectralRadius`, `resistorNetwork_one_networkAdjMatrix`,
  `resistorNetwork_one_networkLapMatrix`, `scale_resistorNetwork_one_networkAdjSpectralRadius`.
- **Simple-graph bridges & spectral parameters**: `adjMatrixReal`, `degMatrixReal`,
  `lapMatrixReal`, `degreeNat`, `maxDegreeNat`, `minDegreeNat`, `edgeFinsetClassical`,
  `secondAdjEigenvalue`, `adjSpectralGap`, `adjSpectralGap_pos`, `perronVec`,
  `eq_or_eq_neg_perronVec_of_unit_eigenvector`, `eigenvectorDegreeAlpha`,
  `eigenvectorDegreeGamma`, `IsDelocalized`, `IsLaplacianSparsifier`, `perturbationMatrix`.
- **Typed edges, effective resistance & Spielman–Srivastava**: `GraphEdge`,
  `GraphEdge.equivSubtype`, `sum_mpEffectiveResistanceSym2_eq_card_sub_one`,
  `effectiveResistance_le_one`, `inv_min_degree_le_effectiveResistance`,
  `inv_maxDegree_le_effectiveResistance`, `effectiveResistance_pos`, `ssEdgeProb`, `ssEdgePMF`,
  `ssSampleMeasure`, `ssSampleCount`, `ssSparsifier`, `edgeAdjMatrix`, `ssSampleBudget`,
  `spielman_srivastava_probReal_ge`, `exists_spielman_srivastava_const`.

## Source correspondence
- `\label{sec:prelim}`: `networkAdjMatrix`, `networkLapMatrix`, `networkAdjSpectralRadius`,
  `secondAdjEigenvalue`, `adjSpectralGap`, `perronVec`, `perturbationMatrix`,
  `IsLaplacianSparsifier`, `sum_mpEffectiveResistanceSym2_eq_card_sub_one`.
- `\label{def:ss}`, `\label{thm:ss}`: `GraphEdge`, `ssEdgeProb`, `ssEdgePMF`, `ssSampleMeasure`,
  `ssSampleCount`, `ssSparsifier`, `ssSparsifier_networkAdjMatrix_eq_sum`, `ssSampleBudget`,
  `integral_ssSparsifier_networkAdjMatrix`, `integral_ssSparsifier_networkLapMatrix`,
  `spielman_srivastava_probReal_ge`, `spielman_srivastava_probReal_ge_of_ge_six_mul`,
  `exists_spielman_srivastava_const`.
- `\label{def:gamma}`, `\label{rem:gamma-bounds}` & `\label{def:deloc}`: `eigenvectorDegreeAlpha`,
  `eigenvectorDegreeGamma`, `one_le_eigenvectorDegreeGamma`, `eigenvectorDegreeGamma_le`,
  `eigenvectorDegreeGamma_of_isRegularOfDegree`, `IsDelocalized`, `one_le_of_isDelocalized`,
  `isDelocalized_one_of_isRegularOfDegree`.
- `\label{lem:re-bounds}`: `effectiveResistance_le_one`, `inv_min_degree_le_effectiveResistance`,
  `inv_maxDegree_le_effectiveResistance`, `effectiveResistance_pos`.

## Formalization Notes
None in the preliminaries or effective-resistance edge bounds.
-/

public section
open ElectricalNetwork Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  Polynomial
namespace Papers.arxiv_2606_07459

/-! ### 1. Adjacency, Degree, and Laplacian Operators on `ResistorNetwork` -/

section NetworkOperators
section Basic
variable {V : Type*} (H : ResistorNetwork V)
/-- Real adjacency matrix $A_H$ of a resistor network `H`, given by its edge conductances. -/
def networkAdjMatrix : Matrix V V ℝ := Matrix.of H.conductance
theorem networkAdjMatrix_def : networkAdjMatrix H = Matrix.of H.conductance := by rfl
@[simp, grind =] theorem networkAdjMatrix_apply (u v : V) :
    networkAdjMatrix H u v = H.conductance u v := by rfl
theorem isSymm_networkAdjMatrix : (networkAdjMatrix H).IsSymm :=
  Matrix.IsSymm.ext fun u v ↦ H.conductance_symm v u
theorem isHermitian_networkAdjMatrix : (networkAdjMatrix H).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_networkAdjMatrix H)
theorem networkAdjMatrix_nonneg (u v : V) : 0 ≤ networkAdjMatrix H u v := H.conductance_nonneg u v
end Basic

section Finite
variable {V : Type*} [Fintype V] (H : ResistorNetwork V)
/-- Weighted vertex degree $d_v(H) = \sum_{u \in V} c_H(v, u)$ of `v` in `H`. -/
def networkDegree (v : V) : ℝ := ∑ u : V, H.conductance v u
theorem networkDegree_def (v : V) : networkDegree H v = ∑ u : V, H.conductance v u := by rfl
theorem networkDegree_nonneg (v : V) : 0 ≤ networkDegree H v :=
  Finset.sum_nonneg fun u _ ↦ H.conductance_nonneg v u
theorem networkAdjMatrix_mulVec_one : networkAdjMatrix H *ᵥ (1 : V → ℝ) = networkDegree H := by
  ext v; simp [Matrix.mulVec, dotProduct, networkDegree]
/-- Diagonal weighted degree matrix $D_H = \mathrm{diag}(d_v(H))_{v \in V}$. -/
noncomputable def networkDegMatrix : Matrix V V ℝ :=
  let _ := Classical.decEq V; Matrix.diagonal (networkDegree H)
theorem networkDegMatrix_def [DecidableEq V] :
    networkDegMatrix H = Matrix.diagonal (networkDegree H) := by
  dsimp [networkDegMatrix]; congr 1; exact Subsingleton.elim _ _
@[simp, grind =] theorem networkDegMatrix_apply_same (v : V) :
    networkDegMatrix H v v = networkDegree H v := by
  classical rw [networkDegMatrix_def, Matrix.diagonal_apply_eq]
@[simp, grind =] theorem networkDegMatrix_apply_of_ne {u v : V} (huv : u ≠ v) :
    networkDegMatrix H u v = 0 := by
  classical rw [networkDegMatrix_def, Matrix.diagonal_apply_ne _ huv]
theorem isSymm_networkDegMatrix : (networkDegMatrix H).IsSymm := by
  classical rw [networkDegMatrix_def]; exact Matrix.isSymm_diagonal (networkDegree H)
theorem isHermitian_networkDegMatrix : (networkDegMatrix H).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_networkDegMatrix H)
@[simp, grind =] theorem networkDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (networkDegMatrix H *ᵥ x) v = networkDegree H v * x v := by
  classical rw [networkDegMatrix_def, Matrix.mulVec_diagonal]
theorem dotProduct_networkDegMatrix_mulVec (x : V → ℝ) :
    x ⬝ᵥ networkDegMatrix H *ᵥ x = ∑ v : V, networkDegree H v * x v ^ 2 := by
  simp only [dotProduct, networkDegMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Decidability-free wrapper for the canonical `ResistorNetwork.laplacianMatrix`. -/
noncomputable def networkLapMatrix : Matrix V V ℝ :=
  let _ := Classical.decEq V; H.laplacianMatrix
@[simp, grind =] theorem networkLapMatrix_eq [DecidableEq V] :
    networkLapMatrix H = H.laplacianMatrix := by
  ext u v; dsimp [networkLapMatrix]; split_ifs <;> rfl
theorem networkLapMatrix_eq_sub : networkLapMatrix H = networkDegMatrix H - networkAdjMatrix H := by
  classical
  ext u v; rw [networkLapMatrix_eq, Matrix.sub_apply, networkAdjMatrix_apply]
  by_cases huv : u = v
  · subst huv; rw [H.laplacianMatrix_apply_diag, networkDegMatrix_apply_same, networkDegree_def,
      H.conductance_self, sub_zero]
  · rw [H.laplacianMatrix_apply_ne huv, networkDegMatrix_apply_of_ne H huv, zero_sub]
theorem isHermitian_networkLapMatrix : (networkLapMatrix H).IsHermitian := by
  classical rw [networkLapMatrix_eq]; exact H.isHermitian_laplacianMatrix
theorem isSymm_networkLapMatrix : (networkLapMatrix H).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_networkLapMatrix H)
@[simp, grind =] theorem networkLapMatrix_apply_same (v : V) :
    networkLapMatrix H v v = networkDegree H v := by
  classical rw [networkLapMatrix_eq, H.laplacianMatrix_apply_diag, networkDegree_def]
@[simp, grind =] theorem networkLapMatrix_apply_of_ne {u v : V} (huv : u ≠ v) :
    networkLapMatrix H u v = -H.conductance u v := by
  classical rw [networkLapMatrix_eq, H.laplacianMatrix_apply_ne huv]
/-- Quadratic-form identity $x^\top L_H x = \frac{1}{2} \sum_{u, v} c_H(u, v) (x_u - x_v)^2$. -/
theorem dotProduct_networkLapMatrix_mulVec (x : V → ℝ) :
    x ⬝ᵥ networkLapMatrix H *ᵥ x =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, H.conductance u v * (x u - x v) ^ 2 := by
  classical rw [networkLapMatrix_eq]; exact H.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq x
theorem posSemidef_networkLapMatrix : (networkLapMatrix H).PosSemidef := by
  classical rw [networkLapMatrix_eq]; exact H.posSemidef_laplacianMatrix
@[simp, grind =] theorem networkLapMatrix_mulVec_one : networkLapMatrix H *ᵥ (1 : V → ℝ) = 0 := by
  classical rw [networkLapMatrix_eq]; exact H.laplacianMatrix_mulVec_const 1
/-- Adjacency spectral radius $\lambda_1(A_H)$ of a resistor network `H`. -/
noncomputable def networkAdjSpectralRadius : ℝ := (networkAdjMatrix H).realSpectralRadius
theorem networkAdjSpectralRadius_def :
    networkAdjSpectralRadius H = (networkAdjMatrix H).realSpectralRadius := by rfl
theorem networkAdjSpectralRadius_nonneg : 0 ≤ networkAdjSpectralRadius H :=
  (networkAdjMatrix H).realSpectralRadius_nonneg
@[simp] theorem networkAdjSpectralRadius_isEmpty [IsEmpty V] : networkAdjSpectralRadius H = 0 :=
  (networkAdjMatrix H).realSpectralRadius_isEmpty
theorem networkAdjSpectralRadius_eq_maxEigenvalue [Nonempty V] :
    networkAdjSpectralRadius H = (isSymm_networkAdjMatrix H).maxEigenvalue :=
  (isSymm_networkAdjMatrix H).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (networkAdjMatrix_nonneg H)
theorem networkAdjSpectralRadius_eq_hermitian_maxEigenvalue [DecidableEq V] [Nonempty V] :
    networkAdjSpectralRadius H = (isHermitian_networkAdjMatrix H).maxEigenvalue := by
  rw [networkAdjSpectralRadius_eq_maxEigenvalue,
    (isSymm_networkAdjMatrix H).maxEigenvalue_eq_eigenvalues₀_zero,
    Matrix.IsHermitian.maxEigenvalue_def]
/-- Rayleigh quotient upper bound $x^\top A_H x \le \lambda_1(A_H) \, x^\top x$. -/
theorem dotProduct_networkAdjMatrix_mulVec_le_networkAdjSpectralRadius (x : V → ℝ) :
    x ⬝ᵥ networkAdjMatrix H *ᵥ x ≤ networkAdjSpectralRadius H * (x ⬝ᵥ x) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [networkAdjSpectralRadius_eq_maxEigenvalue]
    exact (isSymm_networkAdjMatrix H).dotProduct_mulVec_le_maxEigenvalue_mul x
/-- Rayleigh quotient lower bound for nonzero `x`. -/
theorem le_networkAdjSpectralRadius_of_dotProduct {H : ResistorNetwork V} {x : V → ℝ}
    (hx : x ≠ 0) {r : ℝ} (hr : r * (x ⬝ᵥ x) ≤ x ⬝ᵥ networkAdjMatrix H *ᵥ x) :
    r ≤ networkAdjSpectralRadius H := by
  have hx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx
  exact le_of_mul_le_mul_right
    (hr.trans (dotProduct_networkAdjMatrix_mulVec_le_networkAdjSpectralRadius H x)) hx_pos
/-- Every resistor network on a nonempty finite vertex set admits a nonnegative unit eigenvector
attaining `networkAdjSpectralRadius H`. -/
theorem exists_unit_nonneg_eigenvector_networkAdjSpectralRadius [Nonempty V]
    (H : ResistorNetwork V) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      networkAdjMatrix H *ᵥ v = networkAdjSpectralRadius H • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (networkAdjMatrix_nonneg H)
  have hr_eq : networkAdjSpectralRadius H = r := by
    rw [networkAdjSpectralRadius_def, Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((networkAdjMatrix H).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  refine ⟨s • w, fun i ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]
/-- Entrywise Perron–Frobenius monotonicity of `networkAdjSpectralRadius`. -/
theorem networkAdjSpectralRadius_mono_of_conductance_le {H₁ H₂ : ResistorNetwork V}
    (hle : ∀ u v, H₁.conductance u v ≤ H₂.conductance u v) :
    networkAdjSpectralRadius H₁ ≤ networkAdjSpectralRadius H₂ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [networkAdjSpectralRadius_isEmpty, networkAdjSpectralRadius_isEmpty]
  · obtain ⟨v, hv_nn, hv1, heig⟩ := exists_unit_nonneg_eigenvector_networkAdjSpectralRadius H₁
    have hquad : v ⬝ᵥ networkAdjMatrix H₁ *ᵥ v ≤ v ⬝ᵥ networkAdjMatrix H₂ *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, networkAdjMatrix_apply]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hv_nn j)) (hv_nn i)
    have hray := dotProduct_networkAdjMatrix_mulVec_le_networkAdjSpectralRadius H₂ v
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hquad
    rw [hv1, mul_one] at hray; exact hquad.trans hray
end Finite
end NetworkOperators

/-! ### 2. Decidability-Free `SimpleGraph` Bridges and `G.resistorNetwork 1` Embeddings -/

section SimpleGraphBridges
variable {V : Type*}
/-- Classical decidability-free real adjacency matrix of a simple graph `G`. -/
noncomputable def adjMatrixReal (G : SimpleGraph V) : Matrix V V ℝ :=
  let _ := Classical.decRel G.Adj; G.adjMatrix ℝ
@[simp, grind =] theorem adjMatrixReal_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjMatrixReal G = G.adjMatrix ℝ := by
  dsimp [adjMatrixReal]; ext u v
  rw [SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> rfl
@[simp, grind =] theorem adjMatrixReal_apply_of_adj {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : adjMatrixReal G u v = 1 := by classical rw [adjMatrixReal_eq]; simp [h]
@[simp, grind =] theorem adjMatrixReal_apply_of_not_adj {G : SimpleGraph V} {u v : V}
    (h : ¬ G.Adj u v) : adjMatrixReal G u v = 0 := by classical rw [adjMatrixReal_eq]; simp [h]
theorem isSymm_adjMatrixReal (G : SimpleGraph V) : (adjMatrixReal G).IsSymm := by
  classical rw [adjMatrixReal_eq]; exact G.isSymm_adjMatrix
theorem isHermitian_adjMatrixReal (G : SimpleGraph V) : (adjMatrixReal G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_adjMatrixReal G)
theorem adjMatrixReal_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ adjMatrixReal G u v := by
  by_cases h : G.Adj u v <;> simp [h]
/-- Adjacency perturbation matrix $\Phi = A_H - A_G$ for `H : ResistorNetwork V`. -/
noncomputable def perturbationMatrix (G : SimpleGraph V) (H : ResistorNetwork V) :
    Matrix V V ℝ := networkAdjMatrix H - adjMatrixReal G
theorem perturbationMatrix_def (G : SimpleGraph V) (H : ResistorNetwork V) :
    perturbationMatrix G H = networkAdjMatrix H - adjMatrixReal G := by rfl
@[simp, grind =] theorem perturbationMatrix_apply (G : SimpleGraph V) (H : ResistorNetwork V)
    (u v : V) : perturbationMatrix G H u v = H.conductance u v - adjMatrixReal G u v := by rfl
theorem isSymm_perturbationMatrix (G : SimpleGraph V) (H : ResistorNetwork V) :
    (perturbationMatrix G H).IsSymm :=
  (isSymm_networkAdjMatrix H).sub (isSymm_adjMatrixReal G)
theorem isHermitian_perturbationMatrix (G : SimpleGraph V) (H : ResistorNetwork V) :
    (perturbationMatrix G H).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_perturbationMatrix G H)

section FiniteSimpleGraph
variable [Fintype V]
/-- Classical decidability-free vertex degree $d_v(G)$ as a natural number. -/
noncomputable def degreeNat (G : SimpleGraph V) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj; G.degree v
@[simp, grind =] theorem degreeNat_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degreeNat G v = G.degree v := by
  dsimp [degreeNat]; exact congrArg (@SimpleGraph.degree V G v) (Subsingleton.elim _ _)
/-- Classical decidability-free maximum degree $\Delta(G)$. -/
noncomputable def maxDegreeNat (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decRel G.Adj; G.maxDegree
@[simp, grind =] theorem maxDegreeNat_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDegreeNat G = G.maxDegree := by dsimp [maxDegreeNat]; congr 1
theorem degreeNat_le_maxDegreeNat (G : SimpleGraph V) (v : V) :
    degreeNat G v ≤ maxDegreeNat G := by classical simpa using G.degree_le_maxDegree v
/-- Classical decidability-free minimum degree $\delta(G)$. -/
noncomputable def minDegreeNat (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decRel G.Adj; G.minDegree
@[simp, grind =] theorem minDegreeNat_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    minDegreeNat G = G.minDegree := by dsimp [minDegreeNat]; congr 1
theorem minDegreeNat_le_degreeNat (G : SimpleGraph V) (v : V) :
    minDegreeNat G ≤ degreeNat G v := by classical simpa using G.minDegree_le_degree v
/-- Classical decidability-free finite edge set of `G`. -/
noncomputable def edgeFinsetClassical (G : SimpleGraph V) : Finset (Sym2 V) :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj; G.edgeFinset
@[simp, grind =] theorem edgeFinsetClassical_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeFinsetClassical G = G.edgeFinset := by ext e; dsimp [edgeFinsetClassical]; simp
@[simp, grind =] theorem mem_edgeFinsetClassical {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgeFinsetClassical G ↔ e ∈ G.edgeSet := by
  classical rw [edgeFinsetClassical_eq, SimpleGraph.mem_edgeFinset]
/-- Classical decidability-free real degree matrix $D_G$. -/
noncomputable def degMatrixReal (G : SimpleGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj; G.degMatrix ℝ
@[simp, grind =] theorem degMatrixReal_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : degMatrixReal G = G.degMatrix ℝ := by
  have hd : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  have hr : Classical.decRel G.Adj = ‹DecidableRel G.Adj› := Subsingleton.elim _ _
  dsimp [degMatrixReal]; rw [hd, hr]
@[simp, grind =] theorem degMatrixReal_mulVec_apply (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    (degMatrixReal G *ᵥ x) v = (degreeNat G v : ℝ) * x v := by
  classical simp [SimpleGraph.degMatrix_mulVec_apply]
theorem dotProduct_degMatrixReal_mulVec (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ degMatrixReal G *ᵥ x = ∑ v : V, (degreeNat G v : ℝ) * x v ^ 2 := by
  simp only [dotProduct, degMatrixReal_mulVec_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Classical decidability-free real combinatorial Laplacian matrix $L_G = D_G - A_G$. -/
noncomputable def lapMatrixReal (G : SimpleGraph V) : Matrix V V ℝ :=
  degMatrixReal G - adjMatrixReal G
theorem lapMatrixReal_def (G : SimpleGraph V) :
    lapMatrixReal G = degMatrixReal G - adjMatrixReal G := by rfl
@[simp, grind =] theorem lapMatrixReal_eq (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] : lapMatrixReal G = G.lapMatrix ℝ := by
  rw [lapMatrixReal_def, degMatrixReal_eq, adjMatrixReal_eq, SimpleGraph.lapMatrix]
theorem isSymm_lapMatrixReal (G : SimpleGraph V) : (lapMatrixReal G).IsSymm := by
  classical rw [lapMatrixReal_eq]; exact G.isSymm_lapMatrix ℝ
theorem isHermitian_lapMatrixReal (G : SimpleGraph V) : (lapMatrixReal G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lapMatrixReal G)
theorem posSemidef_lapMatrixReal (G : SimpleGraph V) : (lapMatrixReal G).PosSemidef := by
  classical rw [lapMatrixReal_eq]; exact G.posSemidef_lapMatrix ℝ
@[simp, grind =] theorem lapMatrixReal_mulVec_one (G : SimpleGraph V) :
    lapMatrixReal G *ᵥ (1 : V → ℝ) = 0 := by
  classical rw [lapMatrixReal_eq]; exact G.lapMatrix_mulVec_one_eq_zero ℝ
end FiniteSimpleGraph

section ResistorNetworkEmbedding
@[grind =] theorem resistorNetwork_one_conductance_of_adj {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : (G.resistorNetwork 1).conductance u v = 1 := by
  rw [G.resistorNetwork_conductance_of_adj zero_lt_one hadj, inv_one]
@[grind =] theorem resistorNetwork_one_conductance_of_not_adj {G : SimpleGraph V} {u v : V}
    (hnadj : ¬ G.Adj u v) : (G.resistorNetwork 1).conductance u v = 0 :=
  G.resistorNetwork_conductance_of_not_adj 1 hnadj
@[grind =] theorem scale_resistorNetwork_one_conductance_of_adj {c : ℝ} (hc : 0 ≤ c)
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    ((G.resistorNetwork 1).scale c hc).conductance u v = c := by
  rw [ResistorNetwork.scale_conductance, resistorNetwork_one_conductance_of_adj hadj, mul_one]
@[grind =] theorem scale_resistorNetwork_one_conductance_of_not_adj {c : ℝ} (hc : 0 ≤ c)
    {G : SimpleGraph V} {u v : V} (hnadj : ¬ G.Adj u v) :
    ((G.resistorNetwork 1).scale c hc).conductance u v = 0 := by
  rw [ResistorNetwork.scale_conductance, resistorNetwork_one_conductance_of_not_adj hnadj,
    mul_zero]
@[simp, grind =] theorem resistorNetwork_one_networkAdjMatrix (G : SimpleGraph V) :
    networkAdjMatrix (G.resistorNetwork 1) = adjMatrixReal G := by
  ext u v; by_cases h : G.Adj u v <;> simp [h]
@[simp, grind =] theorem scale_resistorNetwork_one_networkAdjMatrix (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) :
    networkAdjMatrix ((G.resistorNetwork 1).scale c hc) = c • adjMatrixReal G := by
  ext u v; by_cases h : G.Adj u v <;> simp [h]

section FiniteEmbedding
variable [Fintype V]
@[simp, grind =] theorem resistorNetwork_one_networkDegree (G : SimpleGraph V) (v : V) :
    networkDegree (G.resistorNetwork 1) v = (degreeNat G v : ℝ) := by
  classical
  rw [networkDegree_def, degreeNat_eq, G.degree_eq_sum_if_adj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; by_cases h : G.Adj v u <;> simp [h]
@[simp, grind =] theorem scale_resistorNetwork_one_networkDegree (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) (v : V) :
    networkDegree ((G.resistorNetwork 1).scale c hc) v = c * (degreeNat G v : ℝ) := by
  rw [networkDegree_def, ← resistorNetwork_one_networkDegree, networkDegree_def, Finset.mul_sum]
  rfl
@[simp, grind =] theorem resistorNetwork_one_networkDegMatrix (G : SimpleGraph V) :
    networkDegMatrix (G.resistorNetwork 1) = degMatrixReal G := by
  classical ext u v; by_cases huv : u = v <;> [subst huv; skip] <;>
    simp [SimpleGraph.degMatrix, *]
@[simp, grind =] theorem scale_resistorNetwork_one_networkDegMatrix (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) :
    networkDegMatrix ((G.resistorNetwork 1).scale c hc) = c • degMatrixReal G := by
  classical ext u v; by_cases huv : u = v <;> [subst huv; skip] <;>
    simp [SimpleGraph.degMatrix, *]
@[simp, grind =] theorem resistorNetwork_one_networkLapMatrix (G : SimpleGraph V) :
    networkLapMatrix (G.resistorNetwork 1) = lapMatrixReal G := by
  rw [networkLapMatrix_eq_sub, resistorNetwork_one_networkDegMatrix,
    resistorNetwork_one_networkAdjMatrix, lapMatrixReal_def]
@[simp, grind =] theorem resistorNetwork_one_laplacianMatrix [DecidableEq V] (G : SimpleGraph V) :
    (G.resistorNetwork 1).laplacianMatrix = lapMatrixReal G := by
  rw [← networkLapMatrix_eq, resistorNetwork_one_networkLapMatrix]
@[simp, grind =] theorem scale_resistorNetwork_one_networkLapMatrix (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) :
    networkLapMatrix ((G.resistorNetwork 1).scale c hc) = c • lapMatrixReal G := by
  classical rw [networkLapMatrix_eq, ResistorNetwork.laplacianMatrix_scale,
    resistorNetwork_one_laplacianMatrix]
@[simp, grind =] theorem resistorNetwork_one_networkAdjSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    networkAdjSpectralRadius (G.resistorNetwork 1) = G.adjSpectralRadius := by
  rw [networkAdjSpectralRadius_def, resistorNetwork_one_networkAdjMatrix, adjMatrixReal_eq,
    SimpleGraph.adjSpectralRadius_def]
@[simp, grind =] theorem scale_resistorNetwork_one_networkAdjSpectralRadius (c : ℝ) (hc : 0 ≤ c)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    networkAdjSpectralRadius ((G.resistorNetwork 1).scale c hc) = c * G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [networkAdjSpectralRadius_def]
    · refine le_antisymm ?_ ?_
      · obtain ⟨v, _, hv1, heig⟩ := exists_unit_nonneg_eigenvector_networkAdjSpectralRadius
          ((G.resistorNetwork 1).scale c hc)
        have hray : v ⬝ᵥ (c • adjMatrixReal G) *ᵥ v =
            networkAdjSpectralRadius ((G.resistorNetwork 1).scale c hc) := by
          rw [← scale_resistorNetwork_one_networkAdjMatrix c hc G, heig, dotProduct_smul,
            smul_eq_mul, hv1, mul_one]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          ← resistorNetwork_one_networkAdjMatrix] at hray
        have hle :=
          dotProduct_networkAdjMatrix_mulVec_le_networkAdjSpectralRadius (G.resistorNetwork 1) v
        rw [resistorNetwork_one_networkAdjSpectralRadius, hv1, mul_one] at hle; nlinarith
      · obtain ⟨v, _, hv1, heig⟩ :=
          exists_unit_nonneg_eigenvector_networkAdjSpectralRadius (G.resistorNetwork 1)
        have hv_ne : v ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hv1, h0, dotProduct_zero])
        refine le_networkAdjSpectralRadius_of_dotProduct hv_ne ?_
        rw [scale_resistorNetwork_one_networkAdjMatrix, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, ← resistorNetwork_one_networkAdjMatrix, heig,
          resistorNetwork_one_networkAdjSpectralRadius, dotProduct_smul, smul_eq_mul, mul_assoc]
end FiniteEmbedding
end ResistorNetworkEmbedding
end SimpleGraphBridges

/-! ### 3. Spectral Gap, Perron Eigenvector, Eigenvector-Degree Parameters, and Delocalization -/

section SpectralParameters
variable {V : Type*} [Fintype V]
theorem adjSpectralRadius_le_maxDegreeNat (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (maxDegreeNat G : ℝ) := by simpa using G.adjSpectralRadius_le_maxDegree
theorem one_le_degreeNat_of_connected [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (v : V) : 1 ≤ degreeNat G v := by
  classical
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨w⟩ := hG v u
  cases w with
  | nil => exact absurd rfl huv.symm
  | cons hadj _ => rw [degreeNat_eq]; exact Nat.succ_le_of_lt hadj.degree_pos_left
theorem one_le_maxDegreeNat [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ maxDegreeNat G := by
  obtain ⟨v⟩ := hG.nonempty
  exact (one_le_degreeNat_of_connected hG v).trans (degreeNat_le_maxDegreeNat G v)
theorem adjSpectralRadius_pos [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : 0 < G.adjSpectralRadius := by
  have h1 : 1 ≤ G.minDegree := G.le_minDegree_of_forall_le_degree 1 fun v ↦ by
    simpa only [degreeNat_eq] using one_le_degreeNat_of_connected hG v
  have hmin : (1 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast h1
  exact zero_lt_one.trans_le (hmin.trans G.minDegree_le_adjSpectralRadius)
/-- Second largest adjacency eigenvalue $\lambda_2(A_G)$ (and `0` when $|V| < 2$). -/
noncomputable def secondAdjEigenvalue (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  if h : 2 ≤ Fintype.card V then G.adjEigenvalues ⟨1, by omega⟩ else 0
theorem secondAdjEigenvalue_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondAdjEigenvalue G =
      if h : 2 ≤ Fintype.card V then G.adjEigenvalues ⟨1, by omega⟩ else 0 := by
  dsimp [secondAdjEigenvalue]; split_ifs with h2
  · have hd₁ : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
    have hd₂ : Classical.decRel G.Adj = ‹DecidableRel G.Adj› := Subsingleton.elim _ _
    subst hd₁ hd₂; rfl
  · rfl
private lemma secondAdjEigenvalue_eq_of_nontrivial [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondAdjEigenvalue G = G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
  rw [secondAdjEigenvalue_def]; split_ifs with h2
  · rfl
  · exact absurd Fintype.one_lt_card h2
/-- Adjacency spectral gap $\delta_{\mathrm{gap}}(G) = \lambda_1(A_G) - \lambda_2(A_G)$. -/
noncomputable def adjSpectralGap (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj; G.adjSpectralRadius - secondAdjEigenvalue G
theorem adjSpectralGap_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjSpectralGap G = G.adjSpectralRadius - secondAdjEigenvalue G := by
  dsimp [adjSpectralGap]; rw [SimpleGraph.adjSpectralRadius_congr]
/-- Strict positivity of the adjacency spectral gap $\delta_{\mathrm{gap}}(G) > 0$ for every
connected simple graph on at least two vertices. -/
theorem adjSpectralGap_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    0 < adjSpectralGap G := by
  classical
  rw [adjSpectralGap_def, secondAdjEigenvalue_eq_of_nontrivial,
    G.adjSpectralRadius_eq_adjEigenvalues_zero]
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  set i₀ : Fin (Fintype.card V) := 0; set i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have hi0_eq : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) = i₀ := rfl
  rw [hi0_eq]
  refine sub_pos.mpr ((G.adjEigenvalues_antitone (Fin.zero_le i₁)).lt_of_ne fun heq ↦ ?_)
  obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  have hmult : (G.adjMatrix ℝ).charpoly.rootMultiplicity G.adjSpectralRadius = 1 :=
    hG.isIrreducible_adjMatrix.rootMultiplicity_charpoly_eq_one hv_pos heig
  have hcnt : Multiset.count (G.adjEigenvalues i₀)
      (Multiset.map G.adjEigenvalues Finset.univ.val) = 1 := by
    rw [← hi0_eq, ← G.roots_charpoly_adjMatrix_real, ← G.adjSpectralRadius_eq_adjEigenvalues_zero,
      Polynomial.count_roots, hmult]
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hpair : Multiset.map G.adjEigenvalues ({i₀, i₁} : Finset _).val ≤
      Multiset.map G.adjEigenvalues Finset.univ.val :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ _))
  have h2 : Multiset.count (G.adjEigenvalues i₀)
      (Multiset.map G.adjEigenvalues ({i₀, i₁} : Finset _).val) = 2 := by
    rw [Finset.insert_val_of_notMem (by simp [hne01]), Finset.singleton_val, Multiset.map_cons,
      Multiset.map_singleton, heq, Multiset.count_cons_self, Multiset.count_singleton_self]
  have hcard := h2 ▸ Multiset.count_le_of_le (G.adjEigenvalues i₀) hpair; omega
/-- Canonical positive unit Perron eigenvector $v_1(G)$ of a connected finite simple graph `G`
(and `0` if `G` is disconnected). -/
noncomputable def perronVec (G : SimpleGraph V) : V → ℝ :=
  let _ := Classical.decRel G.Adj; let _ := Classical.propDecidable G.Connected
  if hG : G.Connected then hG.exists_pos_unit_eigenvector_adjSpectralRadius.choose else 0
private lemma perronVec_spec {G : SimpleGraph V} [inst : DecidableRel G.Adj] (hG : G.Connected) :
    (∀ i, 0 < perronVec G i) ∧ perronVec G ⬝ᵥ perronVec G = 1 ∧
      adjMatrixReal G *ᵥ perronVec G = G.adjSpectralRadius • perronVec G := by
  let d := Classical.decRel G.Adj
  have hspec :=
    (@SimpleGraph.Connected.exists_pos_unit_eigenvector_adjSpectralRadius V _ G d hG).choose_spec
  have hpv : perronVec G =
      (@SimpleGraph.Connected.exists_pos_unit_eigenvector_adjSpectralRadius V _ G d hG).choose :=
    by dsimp [perronVec]; split_ifs; rfl
  rw [hpv]; refine ⟨hspec.1, hspec.2.1, ?_⟩
  rw [@adjMatrixReal_eq V G d, @SimpleGraph.adjSpectralRadius_congr V _ G inst d]; exact hspec.2.2
theorem perronVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) : 0 < perronVec G v := by
  classical exact (perronVec_spec hG).1 v
@[simp, grind =] theorem perronVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    perronVec G ⬝ᵥ perronVec G = 1 := by classical exact (perronVec_spec hG).2.1
theorem adjMatrixReal_mulVec_perronVec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : adjMatrixReal G *ᵥ perronVec G = G.adjSpectralRadius • perronVec G :=
  (perronVec_spec hG).2.2
/-- Uniqueness up to sign of the unit Perron eigenvector of a connected graph. -/
theorem eq_or_eq_neg_perronVec_of_unit_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u : V → ℝ} (hu1 : u ⬝ᵥ u = 1)
    (heig : adjMatrixReal G *ᵥ u = G.adjSpectralRadius • u) :
    u = perronVec G ∨ u = -perronVec G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨v₀⟩ := hG.nonempty
    have huniq : ∀ x : V → ℝ, x ⬝ᵥ x = 1 → x v₀ = 1 ∨ x v₀ = -1 := fun x hx ↦ sq_eq_one_iff.mp
      ((by rw [dotProduct, Fintype.sum_subsingleton _ v₀, ← sq] : x ⬝ᵥ x = _) ▸ hx)
    have hp1 : perronVec G v₀ = 1 :=
      (huniq (perronVec G) (perronVec_dotProduct_self hG)).resolve_right
        (by linarith [perronVec_pos hG v₀])
    rcases huniq u hu1 with hu_pos | hu_neg
    · exact Or.inl (funext fun v ↦ Subsingleton.elim v v₀ ▸ hu_pos.trans hp1.symm)
    · exact Or.inr (funext fun v ↦ Subsingleton.elim v v₀ ▸ by simp [hu_neg, hp1])
  · rw [adjMatrixReal_eq] at heig
    have hp_eig := adjMatrixReal_mulVec_perronVec hG; rw [adjMatrixReal_eq] at hp_eig
    obtain ⟨c, rfl⟩ := hG.isIrreducible_adjMatrix.exists_eq_smul_of_mulVec_eq_smul
      (perronVec_pos hG) hp_eig heig
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, perronVec_dotProduct_self hG,
      mul_one, ← sq] at hu1; rcases sq_eq_one_iff.mp hu1 with rfl | rfl
    · exact Or.inl (one_smul ℝ _)
    · exact Or.inr (neg_one_smul ℝ _)
/-- Orthogonal-complement Rayleigh bound: for a connected graph on at least two vertices, every
vector $w \perp v_1(G)$ satisfies $w^\top A_G w \le \lambda_2(A_G) \, w^\top w$. -/
theorem dotProduct_adjMatrixReal_mulVec_le_secondAdjEigenvalue_of_orth [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {w : V → ℝ} (horth : perronVec G ⬝ᵥ w = 0) :
    w ⬝ᵥ adjMatrixReal G *ᵥ w ≤ secondAdjEigenvalue G * (w ⬝ᵥ w) := by
  classical
  rw [adjMatrixReal_eq, secondAdjEigenvalue_eq_of_nontrivial]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  set i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have hb0_unit : (b i₀).ofLp ⬝ᵥ (b i₀).ofLp = 1 := by
    have hsq : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] at hsq
  have hb0_eig : adjMatrixReal G *ᵥ (b i₀).ofLp = G.adjSpectralRadius • (b i₀).ofLp := by
    rw [adjMatrixReal_eq, G.adjSpectralRadius_eq_adjEigenvalues_zero,
      SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
    exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace i₀)
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 w
  have hb0_orth : b.repr x i₀ = 0 := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
    rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hG hb0_unit hb0_eig with hpos | hneg
    · rw [hpos, horth]
    · rw [hneg, neg_dotProduct, horth, neg_zero]
  have hquad : w ⬝ᵥ G.adjMatrix ℝ *ᵥ w =
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i * (b.repr x i) ^ 2 := by
    have hin : ⟪(G.adjMatrix ℝ).toEuclideanLin x, x⟫_ℝ = w ⬝ᵥ G.adjMatrix ℝ *ᵥ w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
    rw [← hin, SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
    simpa only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace x
  have hnorm : w ⬝ᵥ w = ∑ i : Fin (Fintype.card V), (b.repr x i) ^ 2 := by
    have hx2 : ‖x‖ ^ 2 = w ⬝ᵥ w := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, hx2] using
      (b.sum_sq_norm_inner_right x).symm
  rw [hquad, hnorm, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; by_cases hi : i = i₀
  · subst hi; simp [hb0_orth]
  · have hi1 : i₁ ≤ i := by
      rw [Fin.le_def]; have hne : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0); change 1 ≤ i.val; omega
    exact mul_le_mul_of_nonneg_right (G.adjEigenvalues_antitone hi1) (sq_nonneg _)
/-- Perron-weighted average degree $\alpha(G) = v_1^\top D_G v_1$. -/
noncomputable def eigenvectorDegreeAlpha (G : SimpleGraph V) : ℝ :=
  perronVec G ⬝ᵥ degMatrixReal G *ᵥ perronVec G
theorem eigenvectorDegreeAlpha_def (G : SimpleGraph V) :
    eigenvectorDegreeAlpha G = perronVec G ⬝ᵥ degMatrixReal G *ᵥ perronVec G := by rfl
theorem eigenvectorDegreeAlpha_eq_sum (G : SimpleGraph V) :
    eigenvectorDegreeAlpha G = ∑ v : V, (degreeNat G v : ℝ) * (perronVec G v) ^ 2 :=
  dotProduct_degMatrixReal_mulVec G (perronVec G)
/-- Sign-choice invariance of `eigenvectorDegreeAlpha G` on unit Perron eigenvectors. -/
theorem eigenvectorDegreeAlpha_eq_of_unit_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u : V → ℝ} (hu1 : u ⬝ᵥ u = 1)
    (heig : adjMatrixReal G *ᵥ u = G.adjSpectralRadius • u) :
    u ⬝ᵥ degMatrixReal G *ᵥ u = eigenvectorDegreeAlpha G := by
  rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hG hu1 heig with rfl | rfl
  · rfl
  · rw [eigenvectorDegreeAlpha_def, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
theorem adjSpectralRadius_le_eigenvectorDegreeAlpha {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : G.adjSpectralRadius ≤ eigenvectorDegreeAlpha G := by
  have hpsd : 0 ≤ perronVec G ⬝ᵥ lapMatrixReal G *ᵥ perronVec G := by
    simpa only [star_trivial] using
      (posSemidef_lapMatrixReal G).dotProduct_mulVec_nonneg (perronVec G)
  rw [lapMatrixReal_def, Matrix.sub_mulVec, dotProduct_sub, ← eigenvectorDegreeAlpha_def,
    adjMatrixReal_mulVec_perronVec hG, dotProduct_smul, smul_eq_mul,
    perronVec_dotProduct_self hG, mul_one, sub_nonneg] at hpsd; exact hpsd
theorem eigenvectorDegreeAlpha_le_maxDegreeNat (G : SimpleGraph V) :
    eigenvectorDegreeAlpha G ≤ (maxDegreeNat G : ℝ) := by
  by_cases hG : G.Connected
  · rw [eigenvectorDegreeAlpha_eq_sum]
    calc ∑ v : V, (degreeNat G v : ℝ) * (perronVec G v) ^ 2
        ≤ ∑ v : V, (maxDegreeNat G : ℝ) * (perronVec G v) ^ 2 := Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G v)) (sq_nonneg _)
      _ = (maxDegreeNat G : ℝ) * (perronVec G ⬝ᵥ perronVec G) := by
          rw [← Finset.mul_sum]; congr 1; simp [dotProduct, sq]
      _ = (maxDegreeNat G : ℝ) := by rw [perronVec_dotProduct_self hG, mul_one]
  · have hp0 : perronVec G = 0 := by dsimp [perronVec]; split_ifs; rfl
    simp [eigenvectorDegreeAlpha_def, hp0]
/-- Eigenvector-degree parameter $\gamma(G) = \frac{2\alpha(G)}{\lambda_1(A_G)} - 1$. -/
noncomputable def eigenvectorDegreeGamma (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj; 2 * eigenvectorDegreeAlpha G / G.adjSpectralRadius - 1
theorem eigenvectorDegreeGamma_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    eigenvectorDegreeGamma G = 2 * eigenvectorDegreeAlpha G / G.adjSpectralRadius - 1 := by
  dsimp [eigenvectorDegreeGamma]; rw [SimpleGraph.adjSpectralRadius_congr]
theorem one_le_eigenvectorDegreeGamma [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ eigenvectorDegreeGamma G := by
  let _ := Classical.decRel G.Adj
  have hpos := adjSpectralRadius_pos hG
  have hle := adjSpectralRadius_le_eigenvectorDegreeAlpha hG
  rw [eigenvectorDegreeGamma_def]
  linarith [(le_div_iff₀ hpos).mpr (by linarith : 2 * G.adjSpectralRadius ≤
    2 * eigenvectorDegreeAlpha G)]
theorem eigenvectorDegreeGamma_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    eigenvectorDegreeGamma G ≤ 2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1 := by
  rw [eigenvectorDegreeGamma_def]; have hα := eigenvectorDegreeAlpha_le_maxDegreeNat G
  exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) G.adjSpectralRadius_nonneg) 1
private lemma perronVec_regular_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = (d : ℝ) ∧
      ∀ v : V, perronVec G v = 1 / Real.sqrt (Fintype.card V : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hrad : G.adjSpectralRadius = (d : ℝ) := by
    let u1 : V → ℝ := fun _ ↦ 1
    have heig1 : G.adjMatrix ℝ *ᵥ u1 = (d : ℝ) • u1 := by ext v; simp [u1, hreg.degree_eq v]
    have hnn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by simpa using adjMatrixReal_nonneg G i j
    rw [SimpleGraph.adjSpectralRadius_def]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) heig1
  refine ⟨hrad, fun v ↦ ?_⟩
  have hcard_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : V → ℝ := fun _ ↦ 1 / Real.sqrt (Fintype.card V : ℝ)
  have hu1 : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    rw [← mul_inv, Real.mul_self_sqrt hcard_pos.le, mul_inv_cancel₀ hcard_pos.ne']
  have heig : adjMatrixReal G *ᵥ u = G.adjSpectralRadius • u := by
    rw [adjMatrixReal_eq, hrad]; ext w; simp [u, hreg.degree_eq w]
  rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hG hu1 heig with h_eq | h_neg
  · exact (congrFun h_eq v).symm
  · exfalso; have h1 := congrFun h_neg v; dsimp [u] at h1
    linarith [perronVec_pos hG v, div_pos zero_lt_one (Real.sqrt_pos.mpr hcard_pos)]
/-- Specialization of $(v_1(G), \alpha(G), \lambda_1(A_G), \gamma(G))$ to connected $d$-regular
graphs on at least two vertices. -/
theorem eigenvectorDegreeGamma_of_isRegularOfDegree [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (∀ v : V, perronVec G v = 1 / Real.sqrt (Fintype.card V : ℝ)) ∧
      eigenvectorDegreeAlpha G = (d : ℝ) ∧
      G.adjSpectralRadius = (d : ℝ) ∧ eigenvectorDegreeGamma G = 1 := by
  obtain ⟨hrad, hpv⟩ := perronVec_regular_aux hG hreg
  have hα : eigenvectorDegreeAlpha G = (d : ℝ) := by
    rw [eigenvectorDegreeAlpha_eq_sum]
    calc ∑ v : V, (degreeNat G v : ℝ) * (perronVec G v) ^ 2
        = ∑ v : V, (d : ℝ) * (perronVec G v) ^ 2 :=
          Finset.sum_congr rfl fun v _ ↦ by rw [degreeNat_eq, hreg.degree_eq v]
      _ = (d : ℝ) * (perronVec G ⬝ᵥ perronVec G) := by
          rw [← Finset.mul_sum]; congr 1; simp [dotProduct, sq]
      _ = (d : ℝ) := by rw [perronVec_dotProduct_self hG, mul_one]
  have hd_pos : 0 < (d : ℝ) := hrad ▸ adjSpectralRadius_pos hG
  refine ⟨hpv, hα, hrad, ?_⟩
  rw [eigenvectorDegreeGamma_def, hα, hrad]; field_simp [hd_pos.ne']; ring
/-- A graph `G` is `K`-delocalized if $\|v_1(G)\|_\infty \le K / \sqrt{|V|}$. -/
def IsDelocalized (G : SimpleGraph V) (K : ℝ) : Prop :=
  ∀ v : V, |perronVec G v| ≤ K / Real.sqrt (Fintype.card V : ℝ)
theorem isDelocalized_def (G : SimpleGraph V) (K : ℝ) :
    IsDelocalized G K ↔ ∀ v : V, |perronVec G v| ≤ K / Real.sqrt (Fintype.card V : ℝ) := Iff.rfl
@[simp, grind =] theorem isDelocalized_iff (G : SimpleGraph V) (K : ℝ) :
    IsDelocalized G K ↔ ∀ v : V, |perronVec G v| ≤ K / Real.sqrt (Fintype.card V : ℝ) := Iff.rfl
/-- Invariance of `IsDelocalized G K` under any choice of unit Perron eigenvector. -/
theorem isDelocalized_iff_of_unit_eigenvector {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u : V → ℝ} (hu1 : u ⬝ᵥ u = 1)
    (heig : adjMatrixReal G *ᵥ u = G.adjSpectralRadius • u) (K : ℝ) :
    IsDelocalized G K ↔ ∀ v : V, |u v| ≤ K / Real.sqrt (Fintype.card V : ℝ) := by
  rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hG hu1 heig with rfl | rfl
  · rfl
  · simp [IsDelocalized]
theorem one_le_of_isDelocalized {G : SimpleGraph V} (hG : G.Connected) {K : ℝ}
    (hdeloc : IsDelocalized G K) : 1 ≤ K := by
  have : Nonempty V := hG.nonempty; obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr hcard_pos
  have hsq_le : ∀ v : V, (perronVec G v) ^ 2 ≤ K ^ 2 / (Fintype.card V : ℝ) := fun v ↦ by
    have hmul := pow_le_pow_left₀ (abs_nonneg _) (hdeloc v) 2
    rwa [sq_abs, div_pow, Real.sq_sqrt hcard_pos.le] at hmul
  have hsum : 1 ≤ K ^ 2 := by
    calc (1 : ℝ) = perronVec G ⬝ᵥ perronVec G := (perronVec_dotProduct_self hG).symm
      _ = ∑ v : V, (perronVec G v) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _v : V, K ^ 2 / (Fintype.card V : ℝ) := Finset.sum_le_sum fun v _ ↦ hsq_le v
      _ = K ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  have hK0 : 0 ≤ K := by
    have hm := mul_le_mul_of_nonneg_right ((abs_nonneg _).trans (hdeloc v₀)) hsqrt_pos.le
    rwa [zero_mul, div_mul_cancel₀ _ hsqrt_pos.ne'] at hm
  nlinarith
theorem isDelocalized_one_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) : IsDelocalized G 1 := fun v ↦ by
  have : Nonempty V := hG.nonempty
  have hpos : 0 < (1 : ℝ) / Real.sqrt (Fintype.card V : ℝ) :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  rw [(perronVec_regular_aux hG hreg).2 v, abs_of_pos hpos]
/-- Resistor network `H` is a $(1 \pm \varepsilon)$-Laplacian sparsifier of `G` if `H` is
supported on edges of `G` and $(1 - \varepsilon) L_G \preceq L_H \preceq (1 + \varepsilon) L_G$. -/
def IsLaplacianSparsifier (G : SimpleGraph V) (H : ResistorNetwork V) (ε : ℝ) : Prop :=
  (∀ u v, ¬ G.Adj u v → H.conductance u v = 0) ∧
    (1 - ε) • lapMatrixReal G ≤ networkLapMatrix H ∧
    networkLapMatrix H ≤ (1 + ε) • lapMatrixReal G
theorem isLaplacianSparsifier_def (G : SimpleGraph V) (H : ResistorNetwork V) (ε : ℝ) :
    IsLaplacianSparsifier G H ε ↔ (∀ u v, ¬ G.Adj u v → H.conductance u v = 0) ∧
      (1 - ε) • lapMatrixReal G ≤ networkLapMatrix H ∧
      networkLapMatrix H ≤ (1 + ε) • lapMatrixReal G := Iff.rfl
@[simp, grind =] theorem isLaplacianSparsifier_iff (G : SimpleGraph V) (H : ResistorNetwork V)
    (ε : ℝ) : IsLaplacianSparsifier G H ε ↔ (∀ u v, ¬ G.Adj u v → H.conductance u v = 0) ∧
      (1 - ε) • lapMatrixReal G ≤ networkLapMatrix H ∧
      networkLapMatrix H ≤ (1 + ε) • lapMatrixReal G := Iff.rfl
/-- Characterization of `IsLaplacianSparsifier` directly in terms of canonical
`ResistorNetwork.laplacianMatrix`. -/
theorem isLaplacianSparsifier_iff_laplacianMatrix [DecidableEq V] (G : SimpleGraph V)
    (H : ResistorNetwork V) (ε : ℝ) :
    IsLaplacianSparsifier G H ε ↔ (∀ u v, ¬ G.Adj u v → H.conductance u v = 0) ∧
      (1 - ε) • (G.resistorNetwork 1).laplacianMatrix ≤ H.laplacianMatrix ∧
      H.laplacianMatrix ≤ (1 + ε) • (G.resistorNetwork 1).laplacianMatrix := by
  rw [isLaplacianSparsifier_iff, resistorNetwork_one_laplacianMatrix, networkLapMatrix_eq]
private lemma real_symm_loewner_iff_dotProduct {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : V → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.le_iff]; refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hnn := h.dotProduct_mulVec_nonneg x
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]; exact h x
/-- Quadratic-form characterization of `IsLaplacianSparsifier G H ε`. -/
theorem isLaplacianSparsifier_iff_dotProduct (G : SimpleGraph V) (H : ResistorNetwork V)
    (ε : ℝ) :
    IsLaplacianSparsifier G H ε ↔ (∀ u v, ¬ G.Adj u v → H.conductance u v = 0) ∧
      (∀ x : V → ℝ, (1 - ε) * (x ⬝ᵥ lapMatrixReal G *ᵥ x) ≤ x ⬝ᵥ networkLapMatrix H *ᵥ x) ∧
      (∀ x : V → ℝ, x ⬝ᵥ networkLapMatrix H *ᵥ x ≤ (1 + ε) * (x ⬝ᵥ lapMatrixReal G *ᵥ x)) := by
  have hsh : ∀ c : ℝ, (c • lapMatrixReal G).IsHermitian := fun c ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (isHermitian_lapMatrixReal G).eq]
  rw [isLaplacianSparsifier_def,
    real_symm_loewner_iff_dotProduct (hsh _) (isHermitian_networkLapMatrix H),
    real_symm_loewner_iff_dotProduct (isHermitian_networkLapMatrix H) (hsh _)]
  simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
private lemma single_one_dotProduct_mulVec [DecidableEq V] (M : Matrix V V ℝ) (u v : V) :
    (Pi.single u 1 : V → ℝ) ⬝ᵥ M *ᵥ (Pi.single v 1 : V → ℝ) = M u v := by
  rw [dotProduct, Matrix.mulVec_single_one]; simp [Pi.single_apply]
theorem nonneg_of_isLaplacianSparsifier [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) : 0 ≤ ε := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨_, hlo, hhi⟩ := (isLaplacianSparsifier_iff_dotProduct G H ε).mp hsp
  let x : V → ℝ := Pi.single v₀ 1
  have hxG : x ⬝ᵥ lapMatrixReal G *ᵥ x = (degreeNat G v₀ : ℝ) := by
    rw [single_one_dotProduct_mulVec, ← resistorNetwork_one_networkLapMatrix,
      networkLapMatrix_apply_same, resistorNetwork_one_networkDegree]
  have hxH : x ⬝ᵥ networkLapMatrix H *ᵥ x = networkDegree H v₀ := by
    rw [single_one_dotProduct_mulVec, networkLapMatrix_apply_same]
  have hlo₀ := hlo x; have hhi₀ := hhi x; rw [hxG, hxH] at hlo₀ hhi₀
  have hd_pos : 0 < (degreeNat G v₀ : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (one_le_degreeNat_of_connected hG v₀))
  linarith [le_of_mul_le_mul_right (hlo₀.trans hhi₀) hd_pos]
end SpectralParameters

/-! ### 4. Typed Graph Edges, Effective Resistance, Foster's Theorem, and Edge Bounds -/

/-- Typed edge of a finite simple graph `G`, carrying its own discrete measurable-space instance
without polluting `Subtype`. -/
@[ext] structure GraphEdge {V : Type*} [Fintype V] (G : SimpleGraph V) where
  /-- Underlying unordered vertex pair. -/
  val : Sym2 V
  /-- Membership in the finite edge set of `G`. -/
  property : val ∈ edgeFinsetClassical G

namespace GraphEdge
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
/-- Canonical bijection between `GraphEdge G` and `edgeFinsetClassical G`. -/
def equivSubtype (G : SimpleGraph V) : GraphEdge G ≃ edgeFinsetClassical G where
  toFun e := ⟨e.val, e.property⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem equivSubtype_apply_val (e : GraphEdge G) :
    ((equivSubtype G e) : Sym2 V) = e.val := by rfl
@[simp, grind =] theorem equivSubtype_symm_val (e : edgeFinsetClassical G) :
    ((equivSubtype G).symm e).val = e.1 := by rfl
noncomputable instance instFintype (G : SimpleGraph V) : Fintype (GraphEdge G) :=
  Fintype.ofEquiv (edgeFinsetClassical G) (equivSubtype G).symm
instance instDecidableEq [DecidableEq V] (G : SimpleGraph V) : DecidableEq (GraphEdge G) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) GraphEdge.ext_iff.symm
theorem card_eq (G : SimpleGraph V) :
    Fintype.card (GraphEdge G) = (edgeFinsetClassical G).card := by
  rw [Fintype.card_congr (equivSubtype G), Fintype.card_coe]
theorem val_mem_edgeSet (e : GraphEdge G) : e.val ∈ G.edgeSet :=
  mem_edgeFinsetClassical.mp e.property
theorem sum_eq_sum_edgeFinsetClassical {M : Type*} [AddCommMonoid M] (G : SimpleGraph V)
    (f : Sym2 V → M) :
    (∑ e : GraphEdge G, f e.val) = ∑ e ∈ edgeFinsetClassical G, f e := by
  simpa only [equivSubtype_apply_val] using
    ((equivSubtype G).sum_comp (fun x : edgeFinsetClassical G ↦ f x.1)).trans
      (Finset.sum_coe_sort (edgeFinsetClassical G) f)
end
end GraphEdge

/-- Discrete measurable space on `GraphEdge G`. -/
instance instMeasurableSpaceGraphEdge {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MeasurableSpace (GraphEdge G) := ⊤
/-- All subsets of `GraphEdge G` are measurable. -/
instance instDiscreteMeasurableSpaceGraphEdge {V : Type*} [Fintype V] (G : SimpleGraph V) :
    DiscreteMeasurableSpace (GraphEdge G) := ⟨fun _ ↦ trivial⟩

section EffectiveResistance
variable {V : Type*} [Fintype V]
private lemma sym2_eq_mk_out {α : Type*} (z : Sym2 α) : z = s((Quot.out z).1, (Quot.out z).2) :=
  (Quot.out_eq z).symm
private lemma unitDemand_dotProduct (u v : V) (x : V → ℝ) :
    unitDemand u v ⬝ᵥ x = x u - x v := by
  simpa only [dotProduct, mul_comm] using sum_mul_unitDemand x u v
private lemma sum_edgeFinsetClassical_eq_sum_sym2 {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) (f g : Sym2 V → M)
    (h_on : ∀ ⦃u v : V⦄, G.Adj u v → f s(u, v) = g s(u, v))
    (h_off : ∀ ⦃u v : V⦄, ¬ G.Adj u v → g s(u, v) = 0) :
    ∑ e ∈ edgeFinsetClassical G, f e = ∑ e : Sym2 V, g e := by
  refine (Finset.sum_congr rfl fun e he ↦ ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_)
  · induction e using Sym2.ind with | _ u v => exact h_on (mem_edgeFinsetClassical.mp he)
  · induction e using Sym2.ind with
    | _ u v => exact h_off fun h ↦ hnot (mem_edgeFinsetClassical.mpr h)
/-- On a connected simple graph, `(G.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v)` agrees
with `G.effectiveResistance 1 u v`. -/
theorem mpEffectiveResistanceSym2_mk_eq_effectiveResistance [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) :
    (G.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v) = G.effectiveResistance 1 u v := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  rw [ResistorNetwork.mpEffectiveResistanceSym2_mk,
    ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn,
    SimpleGraph.effectiveResistance_def]
/-- **Foster's theorem**: for any connected simple graph `G`, the Moore–Penrose effective
resistances summed over all edges of `G` equal $|V| - 1$. -/
theorem sum_mpEffectiveResistanceSym2_eq_card_sub_one [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∑ e ∈ edgeFinsetClassical G, (G.resistorNetwork 1).mpEffectiveResistanceSym2 e =
      (Fintype.card V : ℝ) - 1 := by
  have hconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  refine (sum_edgeFinsetClassical_eq_sum_sym2 G _
    (fun e ↦ (G.resistorNetwork 1).conductanceSym2 e *
      (G.resistorNetwork 1).mpEffectiveResistanceSym2 e)
    (fun _ _ hadj ↦ by simp [ResistorNetwork.conductanceSym2_mk, hadj])
    (fun _ _ hnadj ↦ by simp [ResistorNetwork.conductanceSym2_mk, hnadj])).trans
    ((G.resistorNetwork 1).foster_sum_sym2_of_connected hconn)
private lemma psd_dotProduct_mulVec_cauchy_schwarz_of_pos {M : Matrix V V ℝ} (hM : M.PosSemidef)
    {a : V → ℝ} (ha : 0 < a ⬝ᵥ M *ᵥ a) (b : V → ℝ) :
    (a ⬝ᵥ M *ᵥ b) ^ 2 ≤ (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) := by
  have hsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hba : b ⬝ᵥ M *ᵥ a = a ⬝ᵥ M *ᵥ b := by
    rw [dotProduct_comm, hsym.dotProduct_mulVec_comm, dotProduct_comm]
  set t : ℝ := -(a ⬝ᵥ M *ᵥ b) / (a ⬝ᵥ M *ᵥ a)
  have hnn := hM.dotProduct_mulVec_nonneg (t • a + b)
  rw [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hba] at hnn
  have hmul := mul_nonneg hnn ha.le
  have hident : (t * (t * (a ⬝ᵥ M *ᵥ a)) + t * (a ⬝ᵥ M *ᵥ b) +
      (t * (a ⬝ᵥ M *ᵥ b) + b ⬝ᵥ M *ᵥ b)) * (a ⬝ᵥ M *ᵥ a) =
      (a ⬝ᵥ M *ᵥ a) * (b ⬝ᵥ M *ᵥ b) - (a ⬝ᵥ M *ᵥ b) ^ 2 := by dsimp [t]; field_simp [ha.ne']; ring
  linarith
/-- Edge upper bound on effective resistance: for every edge $\{u, v\}$ in a connected graph `G`,
$R_{uv} \le 1$. -/
theorem effectiveResistance_le_one {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) : G.effectiveResistance 1 u v ≤ 1 := by
  classical
  set N := G.resistorNetwork 1
  have hconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  have huv : u ≠ v := G.ne_of_adj hadj
  set φ : V → ℝ := N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand u v)
  have hφ : N.IsUnitPotential u v φ :=
    N.isUnitPotential_hermitianPseudoInverse_mulVec (hconn.preconnected u v)
  have hReff : G.effectiveResistance 1 u v = φ u - φ v := by
    rw [SimpleGraph.effectiveResistance_def, N.effectiveResistance_eq_of_isUnitPotential hφ]
  have hE : N.dirichletEnergy φ = φ u - φ v := by
    rw [N.dirichletEnergy_def, N.dirichletForm_eq_sum_mul_netCurrent]
    refine (Finset.sum_congr rfl fun x _ ↦ by rw [(N.isUnitPotential_def u v φ).mp hφ x]).trans
      (sum_mul_unitDemand φ u v)
  let f : V × V → ℝ := fun p ↦ N.conductance p.1 p.2 * (φ p.1 - φ p.2) ^ 2
  have hpair_le : ∑ p ∈ ({(u, v), (v, u)} : Finset (V × V)), f p ≤
      ∑ p ∈ Finset.univ ×ˢ Finset.univ, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      fun p _ _ ↦ mul_nonneg (N.conductance_nonneg p.1 p.2) (sq_nonneg _)
  have hpair_eq : ∑ p ∈ ({(u, v), (v, u)} : Finset (V × V)), f p = 2 * (φ u - φ v) ^ 2 := by
    rw [Finset.sum_pair (fun h ↦ huv (Prod.mk.inj h).1)]; dsimp [f, N]
    rw [resistorNetwork_one_conductance_of_adj hadj,
      resistorNetwork_one_conductance_of_adj hadj.symm]; ring
  have huniv_eq : ∑ p ∈ Finset.univ ×ˢ Finset.univ, f p = 2 * N.dirichletEnergy φ := by
    rw [Finset.sum_product, N.dirichletEnergy_eq_half_sum_sq]; dsimp [f]; ring
  rw [hpair_eq, huniv_eq, hE] at hpair_le; rw [hReff]; nlinarith
private lemma inv_degree_le_effectiveResistance_left {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hadj : G.Adj u v) : 1 / (degreeNat G u : ℝ) ≤ G.effectiveResistance 1 u v := by
  classical
  set N := G.resistorNetwork 1
  have hconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  have huv : u ≠ v := G.ne_of_adj hadj
  set φ : V → ℝ := N.laplacianMatrix.hermitianPseudoInverse.mulVec (unitDemand u v)
  have hφ : N.IsUnitPotential u v φ :=
    N.isUnitPotential_hermitianPseudoInverse_mulVec (hconn.preconnected u v)
  have hLφ : N.laplacianMatrix *ᵥ φ = unitDemand u v := by
    rw [N.laplacianMatrix_mulVec_eq_netCurrent]
    exact funext ((N.isUnitPotential_def u v φ).mp hφ)
  have haa : (Pi.single u 1 : V → ℝ) ⬝ᵥ N.laplacianMatrix *ᵥ (Pi.single u 1 : V → ℝ) =
      (degreeNat G u : ℝ) := by
    rw [single_one_dotProduct_mulVec, ← networkLapMatrix_eq, networkLapMatrix_apply_same,
      resistorNetwork_one_networkDegree]
  have hd_pos : 0 < (degreeNat G u : ℝ) := by
    rw [degreeNat_eq]; exact Nat.cast_pos.mpr hadj.degree_pos_left
  have hcs := psd_dotProduct_mulVec_cauchy_schwarz_of_pos N.posSemidef_laplacianMatrix
    (haa.symm ▸ hd_pos) φ
  have hab : (Pi.single u 1 : V → ℝ) ⬝ᵥ N.laplacianMatrix *ᵥ φ = 1 := by
    rw [hLφ, dotProduct_comm, unitDemand_dotProduct]; simp [huv.symm]
  have hcc : φ ⬝ᵥ N.laplacianMatrix *ᵥ φ = G.effectiveResistance 1 u v := by
    rw [hLφ, SimpleGraph.effectiveResistance_def, N.effectiveResistance_eq_of_isUnitPotential hφ,
      ← sum_mul_unitDemand φ u v]; rfl
  rw [hab, haa, hcc, one_pow] at hcs; rwa [div_le_iff₀' hd_pos]
/-- Edge lower bound on effective resistance: for every edge $\{u, v\}$ in a connected graph `G`,
$1 / \min(d_u, d_v) \le R_{uv}$. -/
theorem inv_min_degree_le_effectiveResistance {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) :
    1 / min (degreeNat G u : ℝ) (degreeNat G v : ℝ) ≤ G.effectiveResistance 1 u v := by
  rcases min_choice (degreeNat G u : ℝ) (degreeNat G v : ℝ) with hmin | hmin
  · rw [hmin]; exact inv_degree_le_effectiveResistance_left hG hadj
  · rw [hmin, SimpleGraph.effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
      ← SimpleGraph.effectiveResistance_def]
    exact inv_degree_le_effectiveResistance_left hG hadj.symm
/-- Maximum-degree lower bound $1 / \Delta(G) \le R_{uv}$ for every edge $\{u, v\}$ in a connected
graph `G`. -/
theorem inv_maxDegree_le_effectiveResistance {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) : 1 / (maxDegreeNat G : ℝ) ≤ G.effectiveResistance 1 u v := by
  let _ := Classical.decRel G.Adj
  have hu : 0 < (degreeNat G u : ℝ) := by
    rw [degreeNat_eq]; exact Nat.cast_pos.mpr hadj.degree_pos_left
  have hv : 0 < (degreeNat G v : ℝ) := by
    rw [degreeNat_eq]; exact Nat.cast_pos.mpr hadj.degree_pos_right
  have hmin_le : min (degreeNat G u : ℝ) (degreeNat G v : ℝ) ≤ (maxDegreeNat G : ℝ) :=
    (min_le_left _ _).trans (Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G u))
  exact (one_div_le_one_div_of_le (lt_min hu hv) hmin_le).trans
    (inv_min_degree_le_effectiveResistance hG hadj)
/-- Strict positivity $R_{uv} > 0$ for every edge $\{u, v\}$ in a connected graph `G`. -/
theorem effectiveResistance_pos {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) : 0 < G.effectiveResistance 1 u v := by
  let _ := Classical.decRel G.Adj
  have hu_pos : 0 < degreeNat G u := by rw [degreeNat_eq]; exact hadj.degree_pos_left
  have hmax_pos : 0 < (maxDegreeNat G : ℝ) :=
    Nat.cast_pos.mpr (hu_pos.trans_le (degreeNat_le_maxDegreeNat G u))
  exact (div_pos zero_lt_one hmax_pos).trans_le (inv_maxDegree_le_effectiveResistance hG hadj)
end EffectiveResistance

/-! ### 5. Spielman–Srivastava Edge Sampling, Unbiasedness, and Spectral Sparsification -/

section SpielmanSrivastava
variable {V : Type*} [Fintype V]
/-- Spielman–Srivastava edge sampling probability $p_e = R_e / (|V| - 1)$. -/
noncomputable def ssEdgeProb (G : SimpleGraph V) (e : Sym2 V) : ℝ :=
  let _ := Classical.decEq V
  (G.resistorNetwork 1).mpEffectiveResistanceSym2 e / ((Fintype.card V : ℝ) - 1)
theorem ssEdgeProb_def (G : SimpleGraph V) (e : Sym2 V) :
    ssEdgeProb G e =
      (let _ := Classical.decEq V; (G.resistorNetwork 1).mpEffectiveResistanceSym2 e) /
        ((Fintype.card V : ℝ) - 1) := by rfl
@[simp, grind =] theorem ssEdgeProb_eq_mp [DecidableEq V] (G : SimpleGraph V) (e : Sym2 V) :
    ssEdgeProb G e =
      (G.resistorNetwork 1).mpEffectiveResistanceSym2 e / ((Fintype.card V : ℝ) - 1) := by
  dsimp [ssEdgeProb]; congr 2
theorem ssEdgeProb_mk_of_connected {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    ssEdgeProb G s(u, v) = G.effectiveResistance 1 u v / ((Fintype.card V : ℝ) - 1) := by
  classical rw [ssEdgeProb_eq_mp, mpEffectiveResistanceSym2_mk_eq_effectiveResistance hG]
theorem ssEdgeProb_nonneg [Nonempty V] (G : SimpleGraph V) (e : Sym2 V) :
    0 ≤ ssEdgeProb G e := by
  classical
  have hcard : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  rw [ssEdgeProb_eq_mp]
  exact div_nonneg ((G.resistorNetwork 1).mpEffectiveResistanceSym2_nonneg e) (by linarith)
theorem ssEdgeProb_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) : 0 < ssEdgeProb G s(u, v) := by
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  rw [ssEdgeProb_mk_of_connected hG]
  exact div_pos (effectiveResistance_pos hG hadj) (by linarith)
private lemma ssEdgeProb_pos_of_graphEdge [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (e : GraphEdge G) : 0 < ssEdgeProb G e.val := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v => exact ssEdgeProb_pos hG (mem_edgeFinsetClassical.mp he)
theorem sum_ssEdgeProb_eq_one [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∑ e ∈ edgeFinsetClassical G, ssEdgeProb G e = 1 := by
  classical
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [ssEdgeProb_eq_mp, ← Finset.sum_div, sum_mpEffectiveResistanceSym2_eq_card_sub_one hG,
    div_self hne]
/-- PMF on `GraphEdge G` with probabilities $p_e = R_e / (|V| - 1)$. -/
noncomputable def ssEdgePMF [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    PMF (GraphEdge G) :=
  PMF.ofFintype (fun e : GraphEdge G ↦ ENNReal.ofReal (ssEdgeProb G e.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ ssEdgeProb_nonneg G e.val),
      GraphEdge.sum_eq_sum_edgeFinsetClassical G (ssEdgeProb G),
      sum_ssEdgeProb_eq_one hG, ENNReal.ofReal_one])
@[simp, grind =] theorem ssEdgePMF_apply [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (e : GraphEdge G) : ssEdgePMF hG e = ENNReal.ofReal (ssEdgeProb G e.val) := by
  simp [ssEdgePMF]
theorem ssEdgePMF_toReal [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (e : GraphEdge G) :
    (ssEdgePMF hG e).toReal = ssEdgeProb G e.val := by
  rw [ssEdgePMF_apply, ENNReal.toReal_ofReal (ssEdgeProb_nonneg G e.val)]
/-- Product probability measure on `Fin q → GraphEdge G` for `q` i.i.d. edge draws. -/
noncomputable def ssSampleMeasure [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (q : ℕ) :
    Measure (Fin q → GraphEdge G) := Measure.pi fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure
theorem ssSampleMeasure_def [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (q : ℕ) :
    ssSampleMeasure hG q = Measure.pi fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure := by rfl
/-- `ssSampleMeasure hG q` is a probability measure. -/
instance instIsProbabilityMeasureSsSampleMeasure [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (q : ℕ) : IsProbabilityMeasure (ssSampleMeasure hG q) := by
  rw [ssSampleMeasure_def]; infer_instance
/-- Empirical multiplicity $N_e(\omega) = |\{k \in \mathrm{Fin}\,q : \omega(k) = e\}|$. -/
noncomputable def ssSampleCount {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (e : Sym2 V) : ℕ :=
  let _ := Classical.decEq (Sym2 V); (Finset.univ.filter fun k : Fin q ↦ (ω k).val = e).card
theorem ssSampleCount_def [DecidableEq V] {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (e : Sym2 V) :
    ssSampleCount ω e = (Finset.univ.filter fun k : Fin q ↦ (ω k).val = e).card := by
  dsimp [ssSampleCount]; congr 1; ext k; simp
theorem ssSampleCount_eq_sum_boole {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (e : Sym2 V) : (ssSampleCount ω e : ℝ) =
      let _ := Classical.decEq (Sym2 V); ∑ k : Fin q, if (ω k).val = e then (1 : ℝ) else 0 := by
  dsimp [ssSampleCount]; rw [Finset.sum_boole]
/-- Spielman–Srivastava random resistor network $H(\omega)$ assigning conductance
$N_e(\omega) / (q \, p_e)$ to each edge $e = \{u, v\}$ of `G` and `0` to non-edges. -/
noncomputable def ssSparsifier [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {q : ℕ}
    (ω : Fin q → GraphEdge G) : ResistorNetwork V where
  conductance u v := let _ := Classical.decRel G.Adj
    if G.Adj u v then (ssSampleCount ω s(u, v) : ℝ) / ((q : ℝ) * ssEdgeProb G s(u, v)) else 0
  conductance_nonneg u v := by
    let _ := Classical.decRel G.Adj; change 0 ≤ if G.Adj u v then _ else 0; split_ifs with hadj
    · exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (ssEdgeProb_pos hG hadj).le)
    · exact le_rfl
  conductance_symm u v := by
    classical
    change (if G.Adj u v then (ssSampleCount ω s(u, v) : ℝ) / ((q : ℝ) * ssEdgeProb G s(u, v))
        else 0) =
      if G.Adj v u then (ssSampleCount ω s(v, u) : ℝ) / ((q : ℝ) * ssEdgeProb G s(v, u)) else 0
    rw [G.adj_comm, Sym2.eq_swap]
  conductance_self v := by
    let _ := Classical.decRel G.Adj; change (if G.Adj v v then _ else 0) = 0; simp
@[simp, grind =] theorem ssSparsifier_conductance_of_adj [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (ω : Fin q → GraphEdge G) {u v : V} (hadj : G.Adj u v) :
    (ssSparsifier hG ω).conductance u v =
      (ssSampleCount ω s(u, v) : ℝ) / ((q : ℝ) * ssEdgeProb G s(u, v)) := by
  let _ := Classical.decRel G.Adj; change (if G.Adj u v then _ else 0) = _; simp [hadj]
@[simp, grind =] theorem ssSparsifier_conductance_of_not_adj [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (ω : Fin q → GraphEdge G) {u v : V} (hnadj : ¬ G.Adj u v) :
    (ssSparsifier hG ω).conductance u v = 0 := by
  let _ := Classical.decRel G.Adj; change (if G.Adj u v then _ else 0) = 0; simp [hnadj]
/-- Symmetric rank-2 edge adjacency matrix $P_e = e_u e_v^\top + e_v e_u^\top$ for $e = s(u, v)$
with $u \neq v$, and `0` on diagonal pairs $s(u, u)$. -/
noncomputable def edgeAdjMatrix {W : Type*} (e : Sym2 W) : Matrix W W ℝ :=
  Matrix.of fun i j ↦ let _ := Classical.decEq W; if i ≠ j ∧ s(i, j) = e then 1 else 0
theorem edgeAdjMatrix_apply {W : Type*} [DecidableEq W] (e : Sym2 W) (i j : W) :
    edgeAdjMatrix e i j = if i ≠ j ∧ s(i, j) = e then 1 else 0 := by
  dsimp [edgeAdjMatrix]; split_ifs <;> rfl
theorem edgeAdjMatrix_eq_vecMulVec_add {W : Type*} [DecidableEq W] {u v : W} (huv : u ≠ v) :
    edgeAdjMatrix s(u, v) = Matrix.vecMulVec (Pi.single u 1 : W → ℝ) (Pi.single v 1 : W → ℝ) +
      Matrix.vecMulVec (Pi.single v 1 : W → ℝ) (Pi.single u 1 : W → ℝ) := by
  ext i j
  rw [edgeAdjMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
  by_cases hij : i = j
  · subst hij; by_cases hiu : i = u <;> [subst hiu; skip] <;> simp [*]
  · by_cases heq : s(i, j) = s(u, v)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hij, heq⟩ h]
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huv]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 heq]; by_cases hiu : i = u
      · subst hiu; have hjv : j ≠ v := fun h ↦ heq (h ▸ rfl); simp [huv, hjv]
      · by_cases hiv : i = v
        · subst hiv; have hju : j ≠ u := fun h ↦ heq (h ▸ Sym2.eq_swap); simp [hiu, hju]
        · simp [hiu, hiv]
@[simp, grind =] theorem edgeAdjMatrix_self {W : Type*} (u : W) : edgeAdjMatrix s(u, u) = 0 := by
  let _ := Classical.decEq W
  ext i j; rw [edgeAdjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]; rintro ⟨hij, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hij
theorem sum_edgeAdjMatrix_eq_adjMatrixReal (G : SimpleGraph V) :
    ∑ e ∈ edgeFinsetClassical G, edgeAdjMatrix e = adjMatrixReal G := by
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  ext i j; rw [Matrix.sum_apply]; simp_rw [edgeAdjMatrix_apply]; by_cases hadj : G.Adj i j
  · have hij : i ≠ j := G.ne_of_adj hadj
    rw [adjMatrixReal_apply_of_adj hadj, Finset.sum_eq_single s(i, j)]
    · simp [hij]
    · intro e _ hne; simp [hne.symm]
    · intro hnot; exact absurd (mem_edgeFinsetClassical.mpr hadj) hnot
  · rw [adjMatrixReal_apply_of_not_adj hadj]; refine Finset.sum_eq_zero fun e he ↦ ?_
    have hne : s(i, j) ≠ e := fun h ↦ hadj (mem_edgeFinsetClassical.mp (h ▸ he)); simp [hne]
/-- Exact i.i.d. rank-2 sample decomposition of the Spielman–Srivastava adjacency matrix. -/
theorem ssSparsifier_networkAdjMatrix_eq_sum [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (ω : Fin q → GraphEdge G) :
    networkAdjMatrix (ssSparsifier hG ω) =
      ∑ k : Fin q, (1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) • edgeAdjMatrix (ω k).val := by
  let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
  ext i j; rw [networkAdjMatrix_apply, Matrix.sum_apply]
  have hterm : ∀ k : Fin q,
      ((1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) • edgeAdjMatrix (ω k).val) i j =
        ((q : ℝ) * ssEdgeProb G (ω k).val)⁻¹ * (if i ≠ j ∧ s(i, j) = (ω k).val then 1 else 0) :=
    fun k ↦ by rw [Matrix.smul_apply, smul_eq_mul, one_div, edgeAdjMatrix_apply]
  simp_rw [hterm]; by_cases hadj : G.Adj i j
  · have hij : i ≠ j := G.ne_of_adj hadj
    rw [ssSparsifier_conductance_of_adj hG ω hadj, ssSampleCount_def, div_eq_mul_inv]
    have hrewrite : ∀ k : Fin q,
        ((q : ℝ) * ssEdgeProb G (ω k).val)⁻¹ * (if i ≠ j ∧ s(i, j) = (ω k).val then 1 else 0) =
          (if (ω k).val = s(i, j) then (1 : ℝ) else 0) * ((q : ℝ) * ssEdgeProb G s(i, j))⁻¹ := by
      intro k; by_cases hk : (ω k).val = s(i, j)
      · rw [hk]; simp [hij]
      · simp [hk, Ne.symm hk]
    simp_rw [hrewrite, ← Finset.sum_mul, Finset.sum_boole]
  · rw [ssSparsifier_conductance_of_not_adj hG ω hadj]
    symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : s(i, j) ≠ (ω k).val :=
      fun h ↦ hadj (mem_edgeFinsetClassical.mp (h ▸ (ω k).property))
    simp [hne]
/-- Entrywise unbiasedness $\mathbb{E}[c_H(u, v)] = (A_G)_{uv}$ for $q > 0$. -/
theorem integral_ssSparsifier_conductance [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {q : ℕ} (hq : 0 < q) (u v : V) :
    ∫ ω, (ssSparsifier hG ω).conductance u v ∂(ssSampleMeasure hG q) = adjMatrixReal G u v := by
  let g : GraphEdge G → ℝ :=
    fun e ↦ (1 / ((q : ℝ) * ssEdgeProb G e.val)) * edgeAdjMatrix e.val u v
  have hsum : ∀ ω : Fin q → GraphEdge G,
      (ssSparsifier hG ω).conductance u v = ∑ k : Fin q, g (ω k) := fun ω ↦ by
    simpa [networkAdjMatrix_apply, Matrix.sum_apply, g] using
      congrFun (congrFun (ssSparsifier_networkAdjMatrix_eq_sum hG ω) u) v
  simp_rw [hsum]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hsingle : ∀ k : Fin q,
      ∫ ω, g (ω k) ∂(ssSampleMeasure hG q) = (q : ℝ)⁻¹ * adjMatrixReal G u v := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure) k
    have heval : ∫ ω, g (ω k) ∂(ssSampleMeasure hG q) = ∫ e, g e ∂(ssEdgePMF hG).toMeasure := by
      rw [← hmp.map_eq, ssSampleMeasure_def]
      exact (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable).symm
    rw [heval, PMF.integral_eq_sum]
    have hterm : ∀ e : GraphEdge G,
        (ssEdgePMF hG e).toReal • g e = (q : ℝ)⁻¹ * edgeAdjMatrix e.val u v := fun e ↦ by
      have hp_ne : ssEdgeProb G e.val ≠ 0 := (ssEdgeProb_pos_of_graphEdge hG e).ne'
      rw [ssEdgePMF_toReal, smul_eq_mul]; dsimp [g]; field_simp [hp_ne]
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    have hmat := congrFun (congrFun (sum_edgeAdjMatrix_eq_adjMatrixReal G) u) v
    rw [← hmat, ← GraphEdge.sum_eq_sum_edgeFinsetClassical G edgeAdjMatrix, Matrix.sum_apply]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
private noncomputable def matrixEntryCLM (u v : V) : Matrix V V ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Unbiasedness of the Spielman–Srivastava adjacency matrix: $\mathbb{E}[A_H] = A_G$
for $q > 0$. -/
theorem integral_ssSparsifier_networkAdjMatrix [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (hq : 0 < q) :
    ∫ ω, networkAdjMatrix (ssSparsifier hG ω) ∂(ssSampleMeasure hG q) = adjMatrixReal G := by
  ext u v
  exact ((matrixEntryCLM u v).integral_comp_comm
    (Integrable.of_finite (f := fun ω ↦ networkAdjMatrix (ssSparsifier hG ω)))).symm.trans
    (integral_ssSparsifier_conductance hG hq u v)
/-- Unbiasedness of the Spielman–Srivastava Laplacian matrix: $\mathbb{E}[L_H] = L_G$
for $q > 0$. -/
theorem integral_ssSparsifier_networkLapMatrix [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (hq : 0 < q) :
    ∫ ω, networkLapMatrix (ssSparsifier hG ω) ∂(ssSampleMeasure hG q) = lapMatrixReal G := by
  ext u v
  refine ((matrixEntryCLM u v).integral_comp_comm
    (Integrable.of_finite (f := fun ω ↦ networkLapMatrix (ssSparsifier hG ω)))).symm.trans ?_
  rw [← resistorNetwork_one_networkLapMatrix]
  change ∫ ω, networkLapMatrix (ssSparsifier hG ω) u v ∂(ssSampleMeasure hG q) = _
  by_cases huv : u = v
  · subst huv; simp_rw [networkLapMatrix_apply_same, networkDegree_def]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun w _ ↦ (integral_ssSparsifier_conductance hG hq u w).trans
      (congrFun (congrFun (resistorNetwork_one_networkAdjMatrix G).symm u) w)
  · simp_rw [networkLapMatrix_apply_of_ne _ huv]; rw [integral_neg, neg_inj]
    exact (integral_ssSparsifier_conductance hG hq u v).trans
      (congrFun (congrFun (resistorNetwork_one_networkAdjMatrix G).symm u) v)
/-- Canonical Spielman–Srivastava sample budget $\lceil C n \log n / \varepsilon^2 \rceil$. -/
noncomputable def ssSampleBudget (C : ℝ) (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (C * (n : ℝ) * Real.log (n : ℝ) / ε ^ 2)
theorem ssSampleBudget_def (C : ℝ) (n : ℕ) (ε : ℝ) :
    ssSampleBudget C n ε = Nat.ceil (C * (n : ℝ) * Real.log (n : ℝ) / ε ^ 2) := by rfl
theorem le_ssSampleBudget (C : ℝ) (n : ℕ) (ε : ℝ) :
    C * (n : ℝ) * Real.log (n : ℝ) / ε ^ 2 ≤ (ssSampleBudget C n ε : ℝ) := Nat.le_ceil _
private lemma idem_mul_of_range_le {m : Type*} [Fintype m] {P₁ P₂ : Matrix m m ℝ}
    (hI₁ : P₁ * P₁ = P₁) (hr : ∀ y : m → ℝ, (∃ x, P₂ *ᵥ x = y) → ∃ x, P₁ *ᵥ x = y) :
    P₁ * P₂ = P₂ := by
  classical
  ext i j; obtain ⟨x, hx⟩ := hr _ ⟨Pi.single j 1, rfl⟩
  simpa [Matrix.mulVec_single_one] using congrFun
    (by rw [← Matrix.mulVec_mulVec, ← hx, Matrix.mulVec_mulVec, hI₁] :
      (P₁ * P₂) *ᵥ (Pi.single j 1 : m → ℝ) = P₂ *ᵥ (Pi.single j 1 : m → ℝ)) i
private lemma symm_idem_eq_of_same_range {m : Type*} [Fintype m] {P₁ P₂ : Matrix m m ℝ}
    (hS₁ : P₁.IsSymm) (hS₂ : P₂.IsSymm) (hI₁ : P₁ * P₁ = P₁) (hI₂ : P₂ * P₂ = P₂)
    (hrange : ∀ y : m → ℝ, (∃ x, P₁ *ᵥ x = y) ↔ (∃ x, P₂ *ᵥ x = y)) : P₁ = P₂ := by
  classical
  have h12 := idem_mul_of_range_le hI₁ fun y hy ↦ (hrange y).mpr hy
  have h21 := idem_mul_of_range_le hI₂ fun y hy ↦ (hrange y).mp hy
  rw [← hS₁.eq, ← h21, Matrix.transpose_mul, hS₁.eq, hS₂.eq, h12]
private lemma sum_rankOnePairSym2_eq_laplacianMatrix [DecidableEq V] (G : SimpleGraph V) :
    ∑ e ∈ edgeFinsetClassical G, rankOnePairSym2 e = (G.resistorNetwork 1).laplacianMatrix := by
  rw [(G.resistorNetwork 1).laplacianMatrix_eq_sum_sym2]
  exact sum_edgeFinsetClassical_eq_sum_sym2 G rankOnePairSym2
    (fun e ↦ (G.resistorNetwork 1).conductanceSym2 e • rankOnePairSym2 e)
    (fun _ _ hadj ↦ by simp [ResistorNetwork.conductanceSym2_mk, hadj])
    (fun _ _ hnadj ↦ by simp [ResistorNetwork.conductanceSym2_mk, hnadj])
private noncomputable def ssIncMatrix (G : SimpleGraph V) :
    Matrix (GraphEdge G) V ℝ :=
  Matrix.of fun e v ↦ unitDemand (Quot.out e.val).1 (Quot.out e.val).2 v
private lemma ssIncMatrix_transpose_mul_self [DecidableEq V] (G : SimpleGraph V) :
    (ssIncMatrix G)ᵀ * ssIncMatrix G = (G.resistorNetwork 1).laplacianMatrix := by
  ext i j; rw [Matrix.mul_apply, ← sum_rankOnePairSym2_eq_laplacianMatrix G,
    ← GraphEdge.sum_eq_sum_edgeFinsetClassical G rankOnePairSym2, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; conv_rhs => rw [sym2_eq_mk_out e.val]
  rw [rankOnePairSym2_mk, rankOnePair_eq_vecMulVec_unitDemand, Matrix.vecMulVec_apply,
    Matrix.transpose_apply]; rfl
private lemma ssIncMatrix_quad [DecidableEq V] (G : SimpleGraph V) (x : EuclideanSpace ℝ V) :
    ‖(ssIncMatrix G).toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ lapMatrixReal G *ᵥ x.ofLp := by
  have h1 := (ssIncMatrix G).inner_toEuclideanLin_toEuclideanLin
    (1 : Matrix (GraphEdge G) (GraphEdge G) ℝ) x
  rw [Matrix.mul_one, show (1 : Matrix (GraphEdge G) (GraphEdge G) ℝ).toEuclideanLin
      ((ssIncMatrix G).toEuclideanLin x) = (ssIncMatrix G).toEuclideanLin x
      by simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq,
    Matrix.conjTranspose_eq_transpose_of_trivial, ssIncMatrix_transpose_mul_self,
    resistorNetwork_one_laplacianMatrix, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm] at h1; exact h1
private lemma ssIncMatrix_sketch_quad [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} {p : GraphEdge G → ℝ}
    (hp_eq : ∀ e, p e = ssEdgeProb G e.val) (ω : Fin q → GraphEdge G)
    (x : EuclideanSpace ℝ V) :
    ‖(Matrix.rowSubsampleSketch (𝕜 := ℝ) p ω * ssIncMatrix G).toEuclideanLin x‖ ^ 2 =
      x.ofLp ⬝ᵥ networkLapMatrix (ssSparsifier hG ω) *ᵥ x.ofLp := by
  let src : GraphEdge G → V := fun e ↦ (Quot.out e.val).1
  let tgt : GraphEdge G → V := fun e ↦ (Quot.out e.val).2
  have hentry : ∀ (k : Fin q) (v : V),
      (Matrix.rowSubsampleSketch (𝕜 := ℝ) p ω * ssIncMatrix G) k v =
        (1 / Real.sqrt ((q : ℝ) * ssEdgeProb G (ω k).val)) * ssIncMatrix G (ω k) v := fun k v ↦ by
    simp [Matrix.mul_apply, Matrix.rowSubsampleSketch_apply, hp_eq]
  have hcoord : ∀ k : Fin q,
      ((Matrix.rowSubsampleSketch (𝕜 := ℝ) p ω * ssIncMatrix G).toEuclideanLin x).ofLp k =
        (1 / Real.sqrt ((q : ℝ) * ssEdgeProb G (ω k).val)) *
          (x.ofLp (src (ω k)) - x.ofLp (tgt (ω k))) := fun k ↦ by
    change ∑ v : V, (Matrix.rowSubsampleSketch (𝕜 := ℝ) p ω * ssIncMatrix G) k v * x.ofLp v = _
    simp_rw [hentry, mul_assoc, ← Finset.mul_sum]
    exact congrArg _ (unitDemand_dotProduct (src (ω k)) (tgt (ω k)) x.ofLp)
  have hnorm : ‖(Matrix.rowSubsampleSketch (𝕜 := ℝ) p ω * ssIncMatrix G).toEuclideanLin x‖ ^ 2 =
      ∑ k : Fin q, ((q : ℝ) * ssEdgeProb G (ω k).val)⁻¹ *
        (x.ofLp (src (ω k)) - x.ofLp (tgt (ω k))) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hcoord k]
    have hqp : 0 ≤ (q : ℝ) * ssEdgeProb G (ω k).val :=
      mul_nonneg (Nat.cast_nonneg q) (ssEdgeProb_pos_of_graphEdge hG (ω k)).le
    have hsq : (1 / Real.sqrt ((q : ℝ) * ssEdgeProb G (ω k).val)) ^ 2 =
        ((q : ℝ) * ssEdgeProb G (ω k).val)⁻¹ := by rw [one_div, inv_pow, Real.sq_sqrt hqp]
    rw [← hsq]; ring
  have hlap_sum : networkLapMatrix (ssSparsifier hG ω) =
      ∑ e ∈ edgeFinsetClassical G,
        ((ssSampleCount ω e : ℝ) / ((q : ℝ) * ssEdgeProb G e)) • rankOnePairSym2 e := by
    rw [networkLapMatrix_eq, (ssSparsifier hG ω).laplacianMatrix_eq_sum_sym2]
    exact (sum_edgeFinsetClassical_eq_sum_sym2 G _ _
      (fun _ _ hadj ↦ by simp [ResistorNetwork.conductanceSym2_mk, hadj])
      (fun _ _ hnadj ↦ by simp [ResistorNetwork.conductanceSym2_mk, hnadj])).symm
  rw [hnorm, hlap_sum, ← GraphEdge.sum_eq_sum_edgeFinsetClassical G
      (fun e ↦ ((ssSampleCount ω e : ℝ) / ((q : ℝ) * ssEdgeProb G e)) • rankOnePairSym2 e),
    Matrix.sum_mulVec, dotProduct_sum]
  have hexp_e : ∀ e : GraphEdge G,
      x.ofLp ⬝ᵥ (((ssSampleCount ω e.val : ℝ) / ((q : ℝ) * ssEdgeProb G e.val)) •
        rankOnePairSym2 e.val) *ᵥ x.ofLp =
      ∑ k : Fin q, if ω k = e then
        ((q : ℝ) * ssEdgeProb G e.val)⁻¹ * (x.ofLp (src e) - x.ofLp (tgt e)) ^ 2 else 0 :=
    fun e ↦ by
      have hquad_e : x.ofLp ⬝ᵥ rankOnePairSym2 e.val *ᵥ x.ofLp =
          (x.ofLp (src e) - x.ofLp (tgt e)) ^ 2 := by
        conv_lhs => rw [sym2_eq_mk_out e.val]
        rw [rankOnePairSym2_mk, dotProduct_rankOnePair_mulVec]
      have hcard_eq : ((Finset.univ.filter fun k : Fin q ↦ (ω k).val = e.val).card : ℝ) =
          ∑ k : Fin q, if ω k = e then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]; simp only [GraphEdge.ext_iff]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_e, ssSampleCount_def,
        div_eq_mul_inv, hcard_eq, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  simp_rw [hexp_e]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq Finset.univ (ω k)]; simp
private lemma exists_ssOrthonormalBasis [DecidableEq V] [Nontrivial V]
    [Nonempty (Fin (Fintype.card V - 1))] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ Q : Matrix (GraphEdge G) (Fin (Fintype.card V - 1)) ℝ, ∃ hQ : Qᴴ * Q = 1,
      LinearMap.range (ssIncMatrix G).toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin ∧
        Matrix.leverageScorePMF hQ = ssEdgePMF hG := by
  let E := GraphEdge G; let Z := ssIncMatrix G; let N := G.resistorNetwork 1
  have hconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos zero_lt_one).mpr hG
  let W : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.range Z.toEuclideanLin
  have hker_eq : Module.finrank ℝ (LinearMap.ker Z.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.ker N.laplacianMatrix.mulVecLin) := by
    let φ : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := EuclideanSpace.equiv V ℝ
    have hiff : ∀ x : EuclideanSpace ℝ V,
        x ∈ LinearMap.ker Z.toEuclideanLin ↔
          φ x ∈ LinearMap.ker N.laplacianMatrix.mulVecLin := fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.mem_ker]; refine ⟨fun hZx ↦ ?_, fun hLx ↦ ?_⟩
      · have h' : Z *ᵥ x.ofLp = 0 := by
          simpa [Matrix.toEuclideanLin] using congrArg WithLp.ofLp hZx
        rw [← ssIncMatrix_transpose_mul_self]; change (Zᵀ * Z) *ᵥ x.ofLp = 0
        rw [← Matrix.mulVec_mulVec, h', Matrix.mulVec_zero]
      · refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
        rw [ssIncMatrix_quad G x, ← resistorNetwork_one_laplacianMatrix]
        change x.ofLp ⬝ᵥ N.laplacianMatrix.mulVecLin (φ x) = 0; rw [hLx, dotProduct_zero]
    exact LinearEquiv.finrank_eq { Equiv.subtypeEquiv φ.toEquiv hiff with
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdW : Module.finrank ℝ W = Fintype.card V - 1 := by
    have hrnZ := LinearMap.finrank_range_add_finrank_ker Z.toEuclideanLin
    have hrnL := N.laplacianMatrix.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace, hker_eq] at hrnZ; rw [Module.finrank_fintype_fun_eq_card ℝ] at hrnL
    have hrk := N.rank_laplacianMatrix_of_connected hconn
    change Module.finrank ℝ (LinearMap.range N.laplacianMatrix.mulVecLin) = _ at hrk
    change Module.finrank ℝ W + _ = Fintype.card V at hrnZ; omega
  let bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hdW)
  let Q : Matrix E (Fin (Fintype.card V - 1)) ℝ :=
    Matrix.of fun e j ↦ (bW j : EuclideanSpace ℝ E).ofLp e
  have hQ_orth : Qᴴ * Q = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; by_cases hij : i = j
    · subst hij; have hsq : ‖(bW i : EuclideanSpace ℝ E)‖ ^ 2 = 1 := by
        rw [Submodule.norm_coe, bW.orthonormal.1 i, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial] at hsq; simpa [Q, dotProduct] using hsq
    · have hin := bW.orthonormal.2 hij; dsimp only at hin
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm] at hin; simpa [Q, dotProduct, hij] using hin
  have hQ_col : ∀ y : EuclideanSpace ℝ (Fin (Fintype.card V - 1)),
      Q.toEuclideanLin y = ∑ j, y.ofLp j • (bW j : EuclideanSpace ℝ E) := fun y ↦ by
    ext e; simp only [Q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hZQ : LinearMap.range Z.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin := fun w hw ↦
    ⟨WithLp.toLp 2 (bW.repr ⟨w, hw⟩).ofLp, by
      rw [hQ_col]; simpa [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)⟩
  have hQZ : LinearMap.range Q.toEuclideanLin ≤ W := by
    rintro _ ⟨y, rfl⟩; rw [hQ_col]
    exact Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ (bW j).2
  let Lplus := N.laplacianMatrix.hermitianPseudoInverse; let PZ : Matrix E E ℝ := Z * Lplus * Zᵀ
  have hPZ_Z : PZ * Z = Z := by
    have hT : (PZ * Z)ᵀ = Zᵀ := by
      have h1 : PZ * Z = Z * (Lplus * N.laplacianMatrix) := by
        simp only [PZ, Z, N, Matrix.mul_assoc, ssIncMatrix_transpose_mul_self]
      have hsym_proj : (N.laplacianMatrix * Lplus)ᵀ = N.laplacianMatrix * Lplus := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.isHermitian_mul_hermitianPseudoInverse N.laplacianMatrix).eq
      rw [h1, (Matrix.commute_hermitianPseudoInverse N.laplacianMatrix).symm.eq,
        Matrix.transpose_mul, hsym_proj]; ext v e
      change ((N.laplacianMatrix * Lplus) *ᵥ
        unitDemand (Quot.out e.val).1 (Quot.out e.val).2) v = _
      rw [← Matrix.mulVec_mulVec, N.laplacianMatrix_mulVec_eq_netCurrent]
      exact (N.isUnitPotential_def _ _ _).mp
        (N.isUnitPotential_hermitianPseudoInverse_mulVec (hconn.preconnected _ _)) v
    rw [← Matrix.transpose_transpose (PZ * Z), hT, Matrix.transpose_transpose]
  have hP_eq : Q * Qᴴ = PZ := by
    refine symm_idem_eq_of_same_range ?_ ?_ ?_ ?_ fun y ↦ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose]
    · have hLp_symm := Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix)
      rw [Matrix.IsSymm, show PZ = Z * Lplus * Zᵀ from rfl, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hLp_symm.eq, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q Qᴴ, hQ_orth, Matrix.one_mul]
    · calc PZ * PZ = (PZ * Z) * Lplus * Zᵀ := by simp only [PZ, Matrix.mul_assoc]
        _ = PZ := by rw [hPZ_Z]
    · refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩; obtain ⟨u, hu⟩ := hQZ ⟨WithLp.toLp 2 (Qᴴ *ᵥ x), rfl⟩
        have hu' : Z *ᵥ u.ofLp = Q *ᵥ (Qᴴ *ᵥ x) := by
          simpa [Matrix.toEuclideanLin] using congrArg WithLp.ofLp hu
        exact ⟨Z *ᵥ u.ofLp, by
          rw [Matrix.mulVec_mulVec _ PZ Z, hPZ_Z, hu', ← Matrix.mulVec_mulVec]⟩
      · rintro ⟨x, rfl⟩; obtain ⟨u, hu⟩ := hZQ ⟨WithLp.toLp 2 (Lplus *ᵥ (Zᵀ *ᵥ x)), rfl⟩
        have hu' : Q *ᵥ u.ofLp = PZ *ᵥ x := by
          change (Q.toEuclideanLin u).ofLp = PZ *ᵥ x; rw [hu]
          simp only [PZ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
        exact ⟨PZ *ᵥ x, by
          rw [← hu', Matrix.mulVec_mulVec _ (Q * Qᴴ) Q, Matrix.mul_assoc, hQ_orth,
            Matrix.mul_one]⟩
  refine ⟨Q, hQ_orth, hZQ, ?_⟩; ext e
  have hdiag : (Q * Qᴴ) e e = Q.leverageScore e := by
    rw [Matrix.leverageScore_def]; simp [Matrix.mul_apply, sq]
  have hpz : PZ e e = N.mpEffectiveResistanceSym2 e.val := by
    conv_rhs => rw [sym2_eq_mk_out e.val]
    rw [ResistorNetwork.mpEffectiveResistanceSym2_mk, ResistorNetwork.mpEffectiveResistance_def]
    have hZr : Z e = unitDemand (Quot.out e.val).1 (Quot.out e.val).2 := by ext v; rfl
    simp only [PZ, Lplus, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      ← hZr, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.leverageScorePMF_apply, ssEdgePMF_apply, ← hdiag, hP_eq, hpz, Fintype.card_fin,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, ssEdgeProb_eq_mp]
/-- **Spielman–Srivastava spectral sparsification bound** for any connected simple graph `G` on at
least two vertices, `0 < ε < 1`, and sample budget `q`. -/
theorem spielman_srivastava_probReal_ge [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {q : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - 2 * ((Fintype.card V : ℝ) - 1) *
        Real.exp (-(q : ℝ) * ε ^ 2 / (3 * ((Fintype.card V : ℝ) - 1))) ≤
      (ssSampleMeasure hG q).real
        {ω : Fin q → GraphEdge G | IsLaplacianSparsifier G (ssSparsifier hG ω) ε} := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
    have hlhs : 1 - 2 * ((Fintype.card V : ℝ) - 1) *
        Real.exp (-((0 : ℕ) : ℝ) * ε ^ 2 / (3 * ((Fintype.card V : ℝ) - 1))) ≤ 0 := by
      simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]; linarith
    exact hlhs.trans MeasureTheory.measureReal_nonneg
  · let _ := Classical.decEq V
    have hhr : 0 < Fintype.card V - 1 := by
      have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card; omega
    let _ : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, hhr⟩⟩
    obtain ⟨Q, hQ_orth, hZQ, hpmf⟩ := exists_ssOrthonormalBasis hG
    have hmeas : Matrix.leverageScoreProductMeasure hQ_orth q = ssSampleMeasure hG q := by
      rw [Matrix.leverageScoreProductMeasure_def, ssSampleMeasure_def, hpmf]
    let p : GraphEdge G → ℝ := fun e ↦ (Matrix.leverageScorePMF hQ_orth e).toReal
    have hp_eq : ∀ e, p e = ssEdgeProb G e.val := fun e ↦ by
      dsimp [p]; rw [hpmf, ssEdgePMF_toReal]
    have hmain := Matrix.probReal_leverageScore_subspaceEmbedding hQ_orth hZQ hq hε0 hε1
    rw [Fintype.card_fin, Nat.cast_sub Fintype.card_pos, Nat.cast_one, hmeas] at hmain
    refine hmain.trans (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
    change IsLaplacianSparsifier G (ssSparsifier hG ω) ε
    rw [isLaplacianSparsifier_iff_dotProduct]
    refine ⟨fun u v hnadj ↦ ssSparsifier_conductance_of_not_adj hG ω hnadj, fun y ↦ ?_,
      fun y ↦ ?_⟩
    · have hy := (hω (WithLp.toLp 2 y)).1
      rwa [ssIncMatrix_quad, ssIncMatrix_sketch_quad hG hp_eq] at hy
    · have hy := (hω (WithLp.toLp 2 y)).2
      rwa [ssIncMatrix_quad, ssIncMatrix_sketch_quad hG hp_eq] at hy
/-- Explicit `C = 6` Spielman–Srivastava sample-complexity guarantee (`1 - 2 / |V|`). -/
theorem spielman_srivastava_probReal_ge_of_ge_six_mul [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {q : ℕ}
    (hq : 6 * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 / (Fintype.card V : ℝ) ≤ (ssSampleMeasure hG q).real
      {ω : Fin q → GraphEdge G | IsLaplacianSparsifier G (ssSparsifier hG ω) ε} := by
  set n : ℝ := (Fintype.card V : ℝ); have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hqε : 6 * (n - 1) * Real.log n ≤ (q : ℝ) * ε ^ 2 := by
    nlinarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hq]
  have hdiv : Real.log (n ^ 2) ≤ (q : ℝ) * ε ^ 2 / (3 * (n - 1)) := by
    have hn1 : 0 < 3 * (n - 1) := by linarith
    rw [Real.log_pow, Nat.cast_ofNat, le_div_iff₀ hn1]; linarith
  have hexp : Real.exp (-(q : ℝ) * ε ^ 2 / (3 * (n - 1))) ≤ 1 / n ^ 2 := by
    rw [show -(q : ℝ) * ε ^ 2 / (3 * (n - 1)) = -((q : ℝ) * ε ^ 2 / (3 * (n - 1))) by ring]
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (sq_pos_of_pos hn_pos), one_div])
  have hfail : 2 * (n - 1) * Real.exp (-(q : ℝ) * ε ^ 2 / (3 * (n - 1))) ≤ 2 / n := by
    have hn1_nn : 0 ≤ 2 * (n - 1) := by linarith
    calc 2 * (n - 1) * Real.exp (-(q : ℝ) * ε ^ 2 / (3 * (n - 1)))
        ≤ 2 * (n - 1) * (1 / n ^ 2) := mul_le_mul_of_nonneg_left hexp hn1_nn
      _ ≤ 2 * n * (1 / n ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 / n := by field_simp [hn_pos.ne']
  exact (sub_le_sub_left hfail 1).trans (spielman_srivastava_probReal_ge hG hε0 hε1)
/-- Existential absolute-constant Spielman–Srivastava guarantee (`C = 6`). -/
theorem exists_spielman_srivastava_const :
    ∃ C > 0, ∀ {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) (hG : G.Connected)
      {ε : ℝ}, 0 < ε → ε < 1 → ∀ {q : ℕ},
        C * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ) →
        1 - 2 / (Fintype.card V : ℝ) ≤ (ssSampleMeasure hG q).real
          {ω : Fin q → GraphEdge G | IsLaplacianSparsifier G (ssSparsifier hG ω) ε} :=
  ⟨6, by norm_num, fun _ hG _ hε0 hε1 _ hq ↦
    spielman_srivastava_probReal_ge_of_ge_six_mul hG hε0 hε1 hq⟩
end SpielmanSrivastava

end Papers.arxiv_2606_07459
