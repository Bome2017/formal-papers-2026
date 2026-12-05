module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.PToricQuadCorollaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Counterexample to the Converse of `\label{thmPtoricquad}` in Situation (iii)

Explicit $(5, 8, 4)$ integer quadratic `MassActionNetwork` demonstrating that the converse of
Proposition `\label{thmPtoricquad}` fails when $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) = 0$
(Situation (iii)), and that the nonvanishing hypothesis $\partial_\mu f_2 \ne 0$ is sharp.

## Main declarations
- `ce584Network`, `ce584Partition`, `ce584X0`, `ce584K0`, `ce584Z`, `ce584K`, `ce584W`, `ce584Q`,
  `ce584Alpha0`, `ce584CS`: explicit $(5, 8, 4)$ quadratic mass-action network, trivial $1$-block
  partition, positive equilibrium, dual-equation matrices, and flat flux cross-section.
- `isQuadraticNetwork_ce584`, `hasRank_ce584`, `isPToric_ce584`, `isConservationMatrix_ce584`,
  `isSolvabilityMatrix_ce584`, `isSourceKernelMatrix_ce584`: structural verification.
- `satisfiesB1_stoichRestrictedMap_ce584`: simple degeneracy of $\tilde{g}_K$ at $(0, \kappa_0)$.
- `hasUnfoldedCuspByAt_solvabilityMap_ce584`, `hasUnfoldedCuspAt_solvabilityMap_ce584`: unfolded
  cusp bifurcation of the solvability subsystem $f_1$ at $(\alpha_0, \kappa_0)$ unfolded by
  $(\kappa_0, \kappa_1)$.
- `paramDerivSnd_ce584_eq_zero`, `ce584_not_hasNondegenerateCuspAt`,
  `ce584_not_hasUnfoldedCuspAt`, `thmPtoricquad_converse_counterexample`: vanishing
  $\partial_\mu f_2 = 0$, obstruction against cusps on $\tilde{g}_K$, and full counterexample to
  the converse of `\label{thmPtoricquad}`.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 6.2
  (Proposition `\label{thmPtoricquad}`).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Polynomial Set Topology
open scoped ContDiff Matrix

/-! ## Section 1: Network, Equilibrium, Dual Matrices, and Cross-Section -/

section CounterexampleData

/-- Explicit $(5, 8, 4)$ integer quadratic mass-action network with $13$ distinct complexes. -/
def ce584Network : MassActionNetwork (Fin 5) (Fin 13) (Fin 8) ℝ where
  complexMatrix := Matrix.of
    ![![0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 4],
      ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0],
      ![1, 2, 1, 0, 0, 0, 0, 1, 3, 0, 1, 0, 1],
      ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  sourceComplex := ![0, 1, 2, 3, 4, 5, 4, 6]
  targetComplex := ![3, 7, 8, 9, 10, 4, 11, 12]
  rate := ![8, 2, 4, 4, 1, 8, 1, 1]

/-- Definitional unfolding of `ce584Network`. -/
theorem ce584Network_def : ce584Network = {
    complexMatrix := Matrix.of
      ![![0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 4],
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
        ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0],
        ![1, 2, 1, 0, 0, 0, 0, 1, 3, 0, 1, 0, 1],
        ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
    sourceComplex := ![0, 1, 2, 3, 4, 5, 4, 6]
    targetComplex := ![3, 7, 8, 9, 10, 4, 11, 12]
    rate := ![8, 2, 4, 4, 1, 8, 1, 1] } := by rfl

/-- Trivial $1$-block reaction partition for the $8$-reaction network `ce584Network`. -/
def ce584Partition : ReactionPartition 8 1 := trivialReactionPartition 8 (by decide)

/-- Definitional unfolding of `ce584Partition`. -/
theorem ce584Partition_def : ce584Partition = trivialReactionPartition 8 (by decide) := by rfl

/-- Positive equilibrium state $x_0 = (1, 1, 1, 1, 1)$. -/
def ce584X0 : Fin 5 → ℝ := ![1, 1, 1, 1, 1]

/-- Definitional unfolding of `ce584X0`. -/
theorem ce584X0_def : ce584X0 = ![1, 1, 1, 1, 1] := by rfl

/-- Coordinate evaluation of `ce584X0`. -/
@[simp, grind =] theorem ce584X0_apply (i : Fin 5) : ce584X0 i = 1 := by
  fin_cases i <;> rfl

/-- Positive equilibrium rate vector $\kappa_0 = (8, 2, 4, 4, 1, 8, 1, 1)$. -/
def ce584K0 : Fin 8 → ℝ := ![8, 2, 4, 4, 1, 8, 1, 1]

/-- Definitional unfolding of `ce584K0`. -/
theorem ce584K0_def : ce584K0 = ![8, 2, 4, 4, 1, 8, 1, 1] := by rfl

/-- Coordinate evaluation of `ce584K0`. -/
@[simp, grind =] theorem ce584K0_apply (j : Fin 8) :
    ce584K0 j = ![8, 2, 4, 4, 1, 8, 1, 1] j := by rfl

/-- Conservation matrix $Z = \begin{pmatrix} 1 & 2 & -1 & -1 & -1 \end{pmatrix}$. -/
def ce584Z : Matrix (Fin 1) (Fin 5) ℝ := Matrix.of ![![1, 2, -1, -1, -1]]

/-- Definitional unfolding of `ce584Z`. -/
theorem ce584Z_def : ce584Z = Matrix.of ![![1, 2, -1, -1, -1]] := by rfl

/-- Entry evaluation of `ce584Z`. -/
@[simp, grind =] theorem ce584Z_apply (i : Fin 1) (j : Fin 5) :
    ce584Z i j = ![1, 2, -1, -1, -1] j := by
  rw [Fin.eq_zero i]; rfl

/-- Stoichiometric compatibility constant $K = Z x_0 = (0)$. -/
def ce584K : Fin 1 → ℝ := ![0]

/-- Definitional unfolding of `ce584K`. -/
theorem ce584K_def : ce584K = ![0] := by rfl

/-- Coordinate evaluation of `ce584K`. -/
@[simp, grind =] theorem ce584K_apply (i : Fin 1) : ce584K i = 0 := by
  rw [Fin.eq_zero i]; rfl

/-- Solvability matrix $W \in \mathbb{R}^{3 \times 8}$ for `ce584Network`. -/
def ce584W : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.of
    ![![-1, 0, 1, -1, 1, 0, 0, 0],
      ![-2, 1, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, -1, 0, 1, 0]]

/-- Definitional unfolding of `ce584W`. -/
theorem ce584W_def : ce584W = Matrix.of
    ![![-1, 0, 1, -1, 1, 0, 0, 0],
      ![-2, 1, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, -1, 0, 1, 0]] := by rfl

/-- Entry evaluation of `ce584W`. -/
@[simp, grind =] theorem ce584W_apply (i : Fin 3) (j : Fin 8) :
    ce584W i j =
      ![![-1, 0, 1, -1, 1, 0, 0, 0],
        ![-2, 1, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, -1, 0, 1, 0]] i j := by rfl

/-- Source-kernel basis matrix $Q \in \mathbb{R}^{(5 + 1) \times 1}$ with top block
$\widehat{Q} = (-1, 1, 1, 0, 0)^\top$ and bottom entry $0$. -/
def ce584Q : Matrix (Fin 5 ⊕ Fin 1) (Fin 1) ℝ :=
  Matrix.fromRows (Matrix.of ![![-1], ![1], ![1], ![0], ![0]]) (Matrix.of ![![0]])

/-- Definitional unfolding of `ce584Q`. -/
theorem ce584Q_def : ce584Q =
    Matrix.fromRows (Matrix.of ![![-1], ![1], ![1], ![0], ![0]]) (Matrix.of ![![0]]) := by rfl

/-- Entry evaluation of `topSourceKernel ce584Q`. -/
theorem topSourceKernel_ce584Q_apply (i : Fin 5) (l : Fin 1) :
    topSourceKernel ce584Q i l = ![-1, 1, 1, 0, 0] i := by
  rw [topSourceKernel_apply, Fin.eq_zero l]; fin_cases i <;> rfl

/-- Entry evaluation of `botSourceKernel ce584Q`. -/
theorem botSourceKernel_ce584Q_apply (i l : Fin 1) :
    botSourceKernel ce584Q i l = 0 := by
  rw [botSourceKernel_apply, Fin.eq_zero i, Fin.eq_zero l]; rfl

/-- Cross-section parameter point $\alpha_0 = (1, 4, 1)$ corresponding to $\kappa_0$. -/
def ce584Alpha0 : Fin 3 → ℝ := ![1, 4, 1]

/-- Definitional unfolding of `ce584Alpha0`. -/
theorem ce584Alpha0_def : ce584Alpha0 = ![1, 4, 1] := by rfl

/-- Coordinate evaluation of `ce584Alpha0`. -/
@[simp, grind =] theorem ce584Alpha0_apply (i : Fin 3) : ce584Alpha0 i = ![1, 4, 1] i := by rfl

private lemma ce584_stoich_mulVec (z : Fin 8 → ℝ) :
    ce584Network.stoichiometricMatrixRing ℝ *ᵥ z =
      ![z 2 + z 4 - z 5 + 3 * z 7,
        z 6 - z 7,
        z 1 + z 3 - z 5 + 2 * z 6,
        -z 0 - z 1 + 2 * z 2 + z 4 + z 7,
        z 0 - z 2 - z 3] := by
  ext i
  fin_cases i <;>
    simp [ce584Network, MassActionNetwork.stoichiometricMatrixRing_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private def ce584LinPart : (Fin 3 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  (Matrix.of
    ![![2, 2, -1],
      ![2, 0, 0],
      ![2, 1, -1],
      ![0, 1, 0],
      ![0, 0, 0],
      ![2, 1, 2],
      ![0, 0, 1],
      ![0, 0, 1]] : Matrix (Fin 8) (Fin 3) ℝ).mulVecLin.toContinuousLinearMap

private lemma ce584LinPart_apply (α : Fin 3 → ℝ) :
    ce584LinPart α =
      ![2 * α 0 + 2 * α 1 - α 2, 2 * α 0, 2 * α 0 + α 1 - α 2, α 1, 0,
        2 * α 0 + α 1 + 2 * α 2, α 2, α 2] := by
  ext j
  fin_cases j <;> simp [ce584LinPart, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private def ce584CSDomain : Set (Fin 3 → ℝ) :=
  {α | 0 < 2 * α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧
    0 < 2 * α 0 + 2 * α 1 - 1 - α 2 ∧ 0 < 2 * α 0 + α 1 - 1 - α 2}

private lemma isOpen_ce584CSDomain : IsOpen ce584CSDomain := by
  have ho {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) : IsOpen {α | 0 < f α} :=
    isOpen_lt continuous_const hf
  refine (ho (by fun_prop)).inter ((ho (by fun_prop)).inter ((ho (by fun_prop)).inter
    ((ho (by fun_prop)).inter (ho (by fun_prop)))))

private lemma ce584Alpha0_mem_ce584CSDomain : ce584Alpha0 ∈ ce584CSDomain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [ce584Alpha0] <;> norm_num

private lemma ce584_toFun_posOrthant {α : Fin 3 → ℝ} (hα : α ∈ ce584CSDomain) :
    ![-1, 0, -1, 0, 1, 0, 0, 0] + ce584LinPart α ∈ PosOrthant 8 := by
  rcases hα with ⟨h0, h1, h2, h3, h4⟩
  rw [ce584LinPart_apply, mem_posOrthant_iff]
  intro j; fin_cases j <;> simp <;> linarith

private lemma ce584_linPart_ker (α : Fin 3 → ℝ) :
    ce584Network.stoichiometricMatrixRing ℝ *ᵥ ce584LinPart α = 0 := by
  rw [ce584_stoich_mulVec, ce584LinPart_apply]
  ext i; fin_cases i <;> simp <;> ring

private lemma ce584_basePoint_ker :
    ce584Network.stoichiometricMatrixRing ℝ *ᵥ ![-1, 0, -1, 0, 1, 0, 0, 0] = 0 := by
  rw [ce584_stoich_mulVec]
  ext i; fin_cases i <;> simp; norm_num

private lemma ce584_linPart_injective : Function.Injective ce584LinPart := by
  intro α β h
  have h1 := congrFun h 1
  have h3 := congrFun h 3
  have h6 := congrFun h 6
  rw [ce584LinPart_apply, ce584LinPart_apply] at h1 h3 h6
  ext i; fin_cases i <;> simp at h1 h3 h6 ⊢ <;> linarith

/-- Flat affine cross-section `ce584CS` of the positive flux cone of `ce584Network`. -/
def ce584CS : FluxCrossSection ce584Network ce584Partition 3 where
  domain := ce584CSDomain
  isOpen_domain := isOpen_ce584CSDomain
  domain_nonempty := ⟨ce584Alpha0, ce584Alpha0_mem_ce584CSDomain⟩
  basePoint := ![-1, 0, -1, 0, 1, 0, 0, 0]
  linPart := ce584LinPart
  mapsTo_posFluxCone := fun α hα ↦ mem_posFluxCone_iff.mpr ⟨ce584_toFun_posOrthant hα, by
    rw [Matrix.mulVec_add, ce584_basePoint_ker, zero_add, ce584_linPart_ker]⟩
  linPart_injective := ce584_linPart_injective
  range_linPart_le_ker := by
    rintro _ ⟨α, rfl⟩
    exact ce584_linPart_ker α
  factors_linPart := subspaceFactorsOver_trivial (by decide) _
  ray_decomp := fun c hc ↦ by
    obtain ⟨hc_pos, hc_ker⟩ := mem_posFluxCone_iff.mp hc
    rw [ce584_stoich_mulVec] at hc_ker
    have he0 : c 2 + c 4 - c 5 + 3 * c 7 = 0 := congrFun hc_ker 0
    have he1 : c 6 - c 7 = 0 := congrFun hc_ker 1
    have he2 : c 1 + c 3 - c 5 + 2 * c 6 = 0 := congrFun hc_ker 2
    have he3 : -c 0 - c 1 + 2 * c 2 + c 4 + c 7 = 0 := congrFun hc_ker 3
    have he4 : c 0 - c 2 - c 3 = 0 := congrFun hc_ker 4
    have hc0_pos := mem_posOrthant_iff.mp hc_pos 0
    have hc1_pos := mem_posOrthant_iff.mp hc_pos 1
    have hc2_pos := mem_posOrthant_iff.mp hc_pos 2
    have hc3_pos := mem_posOrthant_iff.mp hc_pos 3
    have hc4_pos := mem_posOrthant_iff.mp hc_pos 4
    have hc6_pos := mem_posOrthant_iff.mp hc_pos 6
    let lam : Fin 1 → ℝ := ![c 4]
    let α : Fin 3 → ℝ := ![c 1 / (2 * c 4), c 3 / c 4, c 6 / c 4]
    have hα_dom : α ∈ ce584CSDomain := by
      have hc2_eq : c 2 = c 1 + c 3 - c 4 - c 6 := by linarith
      have hc0_eq : c 0 = c 1 + 2 * c 3 - c 4 - c 6 := by linarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change 0 < 2 * (c 1 / (2 * c 4))
        rw [show 2 * (c 1 / (2 * c 4)) = c 1 / c 4 by field_simp]
        exact div_pos hc1_pos hc4_pos
      · exact div_pos hc3_pos hc4_pos
      · exact div_pos hc6_pos hc4_pos
      · change 0 < 2 * (c 1 / (2 * c 4)) + 2 * (c 3 / c 4) - 1 - c 6 / c 4
        rw [show 2 * (c 1 / (2 * c 4)) + 2 * (c 3 / c 4) - 1 - c 6 / c 4 = c 0 / c 4 by
          rw [hc0_eq]; field_simp]
        exact div_pos hc0_pos hc4_pos
      · change 0 < 2 * (c 1 / (2 * c 4)) + (c 3 / c 4) - 1 - c 6 / c 4
        rw [show 2 * (c 1 / (2 * c 4)) + (c 3 / c 4) - 1 - c 6 / c 4 = c 2 / c 4 by
          rw [hc2_eq]; field_simp]
        exact div_pos hc2_pos hc4_pos
    have hlam_pos : lam ∈ PosOrthant 1 := mem_posOrthant_iff.mpr fun i ↦ by
      rw [Fin.eq_zero i]; exact hc4_pos
    have hpart_val : ∀ (t : Fin 1 → ℝ) (j : Fin 8),
        (ce584Partition.partMatrix *ᵥ t) j = t 0 := fun t j ↦ by
      rw [ReactionPartition.partMatrix_mulVec_apply, Fin.eq_zero (ce584Partition.blockOf j)]
    have hc_eq : c = (ce584Partition.partMatrix *ᵥ lam) *
        (![-1, 0, -1, 0, 1, 0, 0, 0] + ce584LinPart α) := by
      ext j
      rw [Pi.mul_apply, hpart_val lam j, ce584LinPart_apply]
      fin_cases j <;> simp [lam, α] <;> field_simp <;> linarith
    refine ⟨(α, lam), ⟨hα_dom, hlam_pos, hc_eq⟩, ?_⟩
    rintro ⟨α', lam'⟩ ⟨_, -, hc'⟩
    have h4 : c 4 = lam' 0 := by
      have h := congrFun hc' 4
      rw [Pi.mul_apply, hpart_val lam' 4, Pi.add_apply, ce584LinPart_apply] at h
      simpa using h
    have hlam_eq : lam' = lam := funext fun i ↦ by rw [Fin.eq_zero i]; exact h4.symm
    subst hlam_eq
    have hpart_ne : ∀ j : Fin 8, (ce584Partition.partMatrix *ᵥ lam) j ≠ 0 := fun j ↦ by
      rw [hpart_val lam j]; exact hc4_pos.ne'
    have hbase : ![-1, 0, -1, 0, 1, 0, 0, 0] + ce584LinPart α' =
        ![-1, 0, -1, 0, 1, 0, 0, 0] + ce584LinPart α := by
      ext j; exact mul_left_cancel₀ (hpart_ne j) (congrFun (hc'.symm.trans hc_eq) j)
    exact Prod.ext (ce584_linPart_injective (add_left_cancel hbase)) rfl

/-- Domain membership characterization for `ce584CS`. -/
@[simp, grind =] theorem ce584CS_domain_iff (α : Fin 3 → ℝ) :
    α ∈ ce584CS.domain ↔
      0 < 2 * α 0 ∧ 0 < α 1 ∧ 0 < α 2 ∧
        0 < 2 * α 0 + 2 * α 1 - 1 - α 2 ∧ 0 < 2 * α 0 + α 1 - 1 - α 2 := Iff.rfl

/-- Evaluation of `ce584CS.toFun` at any parameter vector `α`. -/
@[simp, grind =] theorem ce584CS_toFun_apply (α : Fin 3 → ℝ) (j : Fin 8) :
    ce584CS.toFun α j =
      ![2 * α 0 + 2 * α 1 - α 2 - 1, 2 * α 0, 2 * α 0 + α 1 - α 2 - 1, α 1, 1,
        2 * α 0 + α 1 + 2 * α 2, α 2, α 2] j := by
  have hb : ce584CS.basePoint = ![-1, 0, -1, 0, 1, 0, 0, 0] := rfl
  have hl : ce584CS.linPart = ce584LinPart := rfl
  rw [FluxCrossSection.toFun_def, Pi.add_apply, hb, hl, ce584LinPart_apply]
  fin_cases j <;> simp <;> ring

/-- Evaluation of `ce584CS.linPart` at any tangent vector `u`. -/
@[simp, grind =] theorem ce584CS_linPart_apply (u : Fin 3 → ℝ) (j : Fin 8) :
    ce584CS.linPart u j =
      ![2 * u 0 + 2 * u 1 - u 2, 2 * u 0, 2 * u 0 + u 1 - u 2, u 1, 0,
        2 * u 0 + u 1 + 2 * u 2, u 2, u 2] j := by
  change ce584LinPart u j = _
  rw [ce584LinPart_apply]

/-- The $13$ complexes of `ce584Network` have pairwise distinct stoichiometric vectors. -/
theorem hasDistinctComplexes_ce584 : ce584Network.HasDistinctComplexes := by
  rw [MassActionNetwork.hasDistinctComplexes_iff_forall]
  intro u v huv
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; revert huv; decide)

/-- `ce584Network` has no self-loop reactions. -/
theorem isLoopless_ce584 : ce584Network.IsLoopless := fun j ↦ by
  fin_cases j <;> decide

/-- `ce584Network` has strictly positive reaction rate constants. -/
theorem hasPosRates_ce584 : ce584Network.HasPosRates := fun j ↦ by
  fin_cases j <;> simp [ce584Network]

/-- `ce584Network` is a quadratic mass-action network (every source molecularity is at most $2$).
-/
theorem isQuadraticNetwork_ce584 : IsQuadraticNetwork ce584Network := by
  rw [isQuadraticNetwork_iff]
  intro j; fin_cases j <;> simp [ce584Network, Fin.sum_univ_succ]

/-- `ce584X0` lies in `PosOrthant 5`. -/
theorem ce584X0_mem_posOrthant : ce584X0 ∈ PosOrthant 5 :=
  mem_posOrthant_iff.mpr fun i ↦ by simp

/-- `ce584K0` lies in `PosOrthant 8`. -/
theorem ce584K0_mem_posOrthant : ce584K0 ∈ PosOrthant 8 :=
  mem_posOrthant_iff.mpr fun j ↦ by fin_cases j <;> simp

/-- `ce584Alpha0` lies in `ce584CS.domain`. -/
theorem ce584Alpha0_mem_domain : ce584Alpha0 ∈ ce584CS.domain := ce584Alpha0_mem_ce584CSDomain

/-- `ce584CS.toFun ce584Alpha0 = ce584K0`. -/
theorem ce584CS_toFun_ce584Alpha0 : ce584CS.toFun ce584Alpha0 = ce584K0 := by
  ext j; fin_cases j <;> simp <;> norm_num

/-- `ce584Z *ᵥ ce584X0 = ce584K`. -/
theorem ce584Z_mulVec_ce584X0 : ce584Z *ᵥ ce584X0 = ce584K := by
  ext i; rw [Fin.eq_zero i]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num

/-- `(ce584X0, ce584K0)` is a positive equilibrium of `ce584Network`. -/
theorem massActionMap_ce584_eq_zero : massActionMap ce584Network (ce584X0, ce584K0) = 0 := by
  rw [massActionMap_eq_mulVec]
  have hpow : vecMatPow ce584X0 (exponentMatrixReal ce584Network) = 1 := by
    ext j; simp [vecMatPow_apply, powerLawMonomial_def]
  rw [hpow, mul_one, ce584_stoich_mulVec]
  ext i; fin_cases i <;> simp <;> norm_num

private def ce584StoichEquiv : ce584Network.stoichiometricSubspace ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun u := ![u.1 0, u.1 1, u.1 3, u.1 4]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun y :=
    ⟨![y 0, y 1, y 0 + 2 * y 1 - y 2 - y 3, y 2, y 3], by
      rw [MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin]
      refine ⟨![y 3 + y 0, y 0 + 2 * y 1 - y 2 - y 3 - 2 * y 1, y 0, 0, 0, 0, y 1, 0], ?_⟩
      rw [Matrix.mulVecLin_apply, ce584_stoich_mulVec]
      ext i; fin_cases i <;> simp; ring⟩
  left_inv u := by
    obtain ⟨v, hv⟩ := u
    rw [MassActionNetwork.stoichiometricSubspace_eq_range_mulVecLin] at hv
    obtain ⟨z, hz⟩ := hv
    have hz_eq : ce584Network.stoichiometricMatrixRing ℝ *ᵥ z = v := hz
    rw [ce584_stoich_mulVec] at hz_eq
    have hv0 : v 0 = z 2 + z 4 - z 5 + 3 * z 7 := (congrFun hz_eq 0).symm
    have hv1 : v 1 = z 6 - z 7 := (congrFun hz_eq 1).symm
    have hv2 : v 2 = z 1 + z 3 - z 5 + 2 * z 6 := (congrFun hz_eq 2).symm
    have hv3 : v 3 = -z 0 - z 1 + 2 * z 2 + z 4 + z 7 := (congrFun hz_eq 3).symm
    have hv4 : v 4 = z 0 - z 2 - z 3 := (congrFun hz_eq 4).symm
    apply Subtype.ext; ext i
    fin_cases i <;> simp; linarith
  right_inv y := by ext i; fin_cases i <;> rfl

/-- `ce584Network` has stoichiometric rank $4$. -/
theorem hasRank_ce584 : HasRank ce584Network 4 := by
  rw [hasRank_def, MassActionNetwork.stoichiometricRank_def, ce584StoichEquiv.finrank_eq,
    Module.finrank_fin_fun]

/-- `ce584Z` is a conservation matrix for `ce584Network`. -/
theorem isConservationMatrix_ce584 : IsConservationMatrix ce584Network ce584Z := by
  rw [isConservationMatrix_iff]
  have hli : LinearIndependent ℝ (ce584Z : Fin 1 → Fin 5 → ℝ) := by
    change LinearIndependent ℝ fun i ↦ ce584Z i
    rw [Fintype.linearIndependent_iff]
    intro c hc i; rw [Fin.eq_zero i]
    have h0 := congrFun hc 0
    simpa [Finset.sum_apply] using h0
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; rw [Fin.eq_zero i]
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j; fin_cases j <;>
      simp [ce584Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · have hrn := (ce584Network.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have hrk : ce584Network.stoichiometricRank ℝ = 4 := (hasRank_def _ 4) ▸ hasRank_ce584
    rw [← Matrix.rank, Matrix.rank_transpose, ← stoichiometricRank_eq_rank, hrk,
      Module.finrank_fin_fun] at hrn
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega

private lemma ce584_augSource_mulVec_eq_zero_iff (v : Fin 5 ⊕ Fin 1 → ℝ) :
    augSourceMatrix ce584Network ce584Partition *ᵥ v = 0 ↔
      ∃ t : ℝ, v = t • ce584Q.col 0 := by
  constructor
  · intro hv
    have hj (j : Fin 8) :
        (exponentMatrixReal ce584Network *ᵥ (v ∘ Sum.inl) +
          ce584Partition.partMatrix *ᵥ (v ∘ Sum.inr)) j = 0 := by
      simpa [augSourceMatrix_mulVec] using congrFun hv j
    have h4 := hj 4
    have h0 := hj 0
    have h3 := hj 3
    have h5 := hj 5
    have h7 := hj 7
    simp only [ce584Partition, Pi.add_apply, Matrix.mulVec, dotProduct,
      exponentMatrixReal_apply, Fin.sum_univ_succ, ce584Network, Matrix.of_apply,
      Matrix.cons_val_zero] at h4 h0 h3 h5 h7
    norm_num at h4 h0 h3 h5 h7
    refine ⟨-(v (Sum.inl 0)), ?_⟩
    ext (i | k)
    · fin_cases i <;> simp [ce584Q, Matrix.col_apply] <;> linarith
    · rw [Fin.eq_zero k]; simp [ce584Q, Matrix.col_apply]; linarith
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul]
    ext j; fin_cases j <;>
      simp [augSourceMatrix_mulVec, ce584Partition, ce584Network, ce584Q,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `ce584Q` is a source-kernel matrix for `(ce584Network, ce584Partition)`. -/
theorem isSourceKernelMatrix_ce584 : IsSourceKernelMatrix ce584Network ce584Partition ce584Q := by
  rw [isSourceKernelMatrix_iff]
  have hli : LinearIndependent ℝ ce584Q.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l; rw [Fin.eq_zero l]
    have h0 := congrFun hc (Sum.inl 0)
    simpa [ce584Q, Matrix.col_apply] using h0
  refine ⟨hli, ?_⟩
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ce584_augSource_mulVec_eq_zero_iff]
  simp [Submodule.mem_span_singleton, Set.range_unique, eq_comm]

/-- The $\mathcal{P}$-reduced source rank of `(ce584Network, ce584Partition)` is $4$. -/
theorem sourceRank_ce584 : sourceRank ce584Network ce584Partition = 4 := by
  have hQ := isSourceKernelMatrix_ce584
  have hrn :=
    (augSourceMatrix ce584Network ce584Partition).mulVecLin.finrank_range_add_finrank_ker
  have hker : Module.finrank ℝ
      (LinearMap.ker (augSourceMatrix ce584Network ce584Partition).mulVecLin) = 1 := by
    rw [← ((isSourceKernelMatrix_iff ce584Network ce584Partition).mp hQ).2,
      finrank_span_eq_card ((isSourceKernelMatrix_iff ce584Network ce584Partition).mp hQ).1,
      Fintype.card_fin]
  rw [← Matrix.rank, ← sourceRank_add_eq ce584Network ce584Partition, hker,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hrn
  omega

/-- `(ce584Network, ce584Partition)` is $\mathcal{P}$-toric ($s_{\mathcal{P}} = r = 4$). -/
theorem isPToric_ce584 : IsPToric ce584Network ce584Partition := by
  rw [isPToric_iff, sourceRank_ce584, eq_comm, ← hasRank_def]
  exact hasRank_ce584

/-- `ce584W` is a solvability matrix for `(ce584Network, ce584Partition)`. -/
theorem isSolvabilityMatrix_ce584 : IsSolvabilityMatrix ce584Network ce584Partition ce584W := by
  rw [isSolvabilityMatrix_iff]
  have hli : LinearIndependent ℝ (ce584W : Fin 3 → Fin 8 → ℝ) := by
    change LinearIndependent ℝ fun i ↦ ce584W i
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 := congrFun hc 2
    have h1 := congrFun hc 1
    have h6 := congrFun hc 6
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three] at h2 h1 h6
    norm_num at h2 h1 h6
    intro i; fin_cases i <;> assumption
  refine ⟨hli, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext (i | k)
    · fin_cases r <;> fin_cases i <;>
        simp [augSourceMatrix_def, ce584Network, ce584Partition,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · rw [Fin.eq_zero k]
      fin_cases r <;>
        simp [augSourceMatrix_def, ce584Network, ce584Partition,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  · have hrn :=
      (augSourceMatrix ce584Network ce584Partition)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Matrix.rank_transpose, ← sourceRank_add_eq ce584Network ce584Partition,
      sourceRank_ce584, Module.finrank_fin_fun] at hrn
    rw [finrank_span_eq_card hli, Fintype.card_fin]; omega

end CounterexampleData

/-! ## Section 2: Simple Degeneracy (`SatisfiesB1`) of $\tilde{g}_K$ at $(0, \kappa_0)$ -/

section StoichRestrictedB1

private def ce584Jtilde : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-13, -13, 12, 12],
      ![-1, -1, 0, 0],
      ![1, 1, -4, 8],
      ![0, 0, 4, -8]]

private lemma ce584_stateJac_g (v : Fin 5 → ℝ) :
    stateJac (massActionMap ce584Network) (ce584X0, ce584K0) v =
      ![-5 * v 0 + 3 * v 1 - 8 * v 2 + 4 * v 3 + 4 * v 4,
        -v 0 - v 1,
        -8 * v 0 - 8 * v 2 + 4 * v 3 + 4 * v 4,
        v 0 + v 1 - 4 * v 3 + 8 * v 4,
        4 * v 3 - 8 * v 4] := by
  rw [stateJac_massActionMap ce584Network ce584X0_mem_posOrthant ce584K0 v]
  have hpow : vecMatPow ce584X0 (exponentMatrixReal ce584Network) = 1 := by
    ext j; simp [vecMatPow_apply, powerLawMonomial_def]
  have hdiv : v / ce584X0 = v := by ext i; simp
  rw [hpow, mul_one, hdiv, ce584_stoich_mulVec]
  ext i
  fin_cases i <;>
    simp [ce584Network, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma ce584StoichEquiv_conj :
    ce584StoichEquiv.conj
        (stateJac (stoichRestrictedMap ce584Network ce584X0) (0, ce584K0)).toLinearMap =
      ce584Jtilde.toLin' := by
  refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
  change (ce584StoichEquiv (stateJac (stoichRestrictedMap ce584Network ce584X0) (0, ce584K0)
    (ce584StoichEquiv.symm y))) i = (ce584Jtilde *ᵥ y) i
  fin_cases i <;>
    simp [ce584StoichEquiv, ce584Jtilde, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      ce584_stateJac_g] <;> ring

private lemma charpoly_ce584Jtilde :
    ce584Jtilde.charpoly = X * (X + 12) * (X ^ 2 + 14 * X - 12) := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp [ce584Jtilde, map_ofNat]
  ring

/-- The stoichiometrically restricted system $\tilde{g}_K$ of `ce584Network` is simply
degenerate (`SatisfiesB1`) at $(0, \kappa_0)$, with Jacobian characteristic polynomial
$X (X + 12)(X^2 + 14 X - 12)$. -/
theorem satisfiesB1_stoichRestrictedMap_ce584 :
    SatisfiesB1 (stoichRestrictedMap ce584Network ce584X0) (0, ce584K0) := by
  have hcp : (stateJac (stoichRestrictedMap ce584Network ce584X0)
        (0, ce584K0)).toLinearMap.charpoly =
      X * (X + 12) * (X ^ 2 + 14 * X - 12) := by
    rw [← LinearEquiv.charpoly_conj ce584StoichEquiv, ce584StoichEquiv_conj,
      Matrix.charpoly_toLin', charpoly_ce584Jtilde]
  rw [satisfiesB1_iff, rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative, hcp]
  refine ⟨⟨by simp, fun hd ↦ ?_⟩, fun w hw haev ↦ ?_⟩
  · have hder : (X * (X + 12) * (X ^ 2 + 14 * X - 12) : ℝ[X]).derivative =
        (X + 12 + X) * (X ^ 2 + 14 * X - 12) + X * (X + 12) * (2 * X + 14) := by
      simp only [derivative_mul, derivative_add, derivative_sub, derivative_X_pow, derivative_X,
        derivative_ofNat, C_eq_natCast]
      ring
    rw [hder] at hd
    simp only [eval_add, eval_mul, eval_X, eval_ofNat] at hd
    norm_num at hd
  · simp only [map_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat] at haev
    rcases mul_eq_zero.mp haev with h12 | hq
    · rcases mul_eq_zero.mp h12 with h0 | h12'
      · exact hw (by simpa using congrArg Complex.im h0)
      · exact hw (by simpa using congrArg Complex.im h12')
    · have him := congrArg Complex.im hq
      have hsq : (Complex.I * (w : ℂ)) ^ 2 = ((-w ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      rw [hsq] at him
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_add] at him
      have him' : (14 : ℝ) * w = 0 := by simpa using him
      exact hw (by linarith)

end StoichRestrictedB1

/-! ## Section 3: Unfolded Cusp Bifurcation of $f_1$ at $(\alpha_0, \kappa_0)$ -/

section SolvabilityUnfoldedCusp

section SolvabilityFormulas

variable {n m p dα dW : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
  (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)

private def solvInEquiv (dα : ℕ) : (Fin dα → ℝ) ≃L[ℝ] ((Fin dα → ℝ) × (Fin 0 → ℝ)) where
  toFun α := (α, 0)
  invFun p := p.1
  map_add' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_smul' _ _ := Prod.ext rfl (Subsingleton.elim _ _)
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  continuous_toFun := continuous_id.prodMk continuous_const
  continuous_invFun := continuous_fst

private def solvOutEquiv (dW : ℕ) : ((Fin dW → ℝ) × (Fin 0 → ℝ)) ≃L[ℝ] (Fin dW → ℝ) where
  toFun p := p.1
  invFun w := (w, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_fst
  continuous_invFun := continuous_id.prodMk continuous_const

private lemma quadForm_solvabilityMap {α₀ : Fin dα → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hk₀ : k₀ ∈ PosOrthant m) (q h : Fin dα → ℝ) :
    quadForm (solvabilityMap CS W) (α₀, k₀) q h =
      vecMatPow (CS.toFun α₀) W *
        ((W *ᵥ (CS.linPart q / CS.toFun α₀)) * (W *ᵥ (CS.linPart h / CS.toFun α₀)) -
          W *ᵥ ((CS.linPart q / CS.toFun α₀) * (CS.linPart h / CS.toFun α₀))) := by
  let G0 : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ := 0
  let Q0 : Matrix (Fin n ⊕ Fin p) (Fin 0) ℝ := 0
  let Z0 : Matrix (Fin 0) (Fin n) ℝ := 0
  let e1 := solvInEquiv dα
  let e2 := solvOutEquiv dW
  have heq : ∀ᶠ x in 𝓝 (α₀, k₀),
      solvabilityMap CS W x = e2 (altEqBlockMap CS W G0 Q0 Z0 0 (e1 x.1, x.2)) :=
    Filter.Eventually.of_forall fun x ↦ (altEqBlockMap_fst CS W G0 Q0 Z0 0 (e1 x.1, x.2)).symm
  rw [clmEquiv_quadForm (e₁ := e1) (e₂ := e2) heq q h]
  have hμ0 : (0 : Fin 0 → ℝ) ∈ PosOrthant 0 := mem_posOrthant_iff.mpr fun i ↦ Fin.elim0 i
  change (quadForm (altEqBlockMap CS W G0 Q0 Z0 0) ((α₀, 0), k₀) (q, 0) (h, 0)).1 = _
  rw [quadForm_altEqBlockMap_general CS W G0 Q0 Z0 0 hα₀ hμ0 hk₀ (q, 0) (h, 0)]

private lemma cubicForm_solvabilityMap_diag {α₀ : Fin dα → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hk₀ : k₀ ∈ PosOrthant m)
    (hsolv : vecMatPow (CS.toFun α₀) W = vecMatPow k₀ W) {q : Fin dα → ℝ}
    (hq : stateJac (solvabilityMap CS W) (α₀, k₀) q = 0) :
    cubicForm (solvabilityMap CS W) (α₀, k₀) q q q =
      (2 : ℝ) • (vecMatPow k₀ W * (W *ᵥ ((CS.linPart q / CS.toFun α₀) ^ 3))) := by
  let G0 : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ := 0
  let Q0 : Matrix (Fin n ⊕ Fin p) (Fin 0) ℝ := 0
  let Z0 : Matrix (Fin 0) (Fin n) ℝ := 0
  let e1 := solvInEquiv dα
  let e2 := solvOutEquiv dW
  have heq : ∀ᶠ x in 𝓝 (α₀, k₀),
      solvabilityMap CS W x = e2 (altEqBlockMap CS W G0 Q0 Z0 0 (e1 x.1, x.2)) :=
    Filter.Eventually.of_forall fun x ↦ (altEqBlockMap_fst CS W G0 Q0 Z0 0 (e1 x.1, x.2)).symm
  rw [clmEquiv_cubicForm (e₁ := e1) (e₂ := e2) heq q q q]
  have hμ0 : (0 : Fin 0 → ℝ) ∈ PosOrthant 0 := mem_posOrthant_iff.mpr fun i ↦ Fin.elim0 i
  have hq' : stateJac (altEqBlockMap CS W G0 Q0 Z0 0) ((α₀, 0), k₀) (q, 0) = 0 := by
    rw [stateJac_altEqBlockMap CS W G0 Q0 Z0 0 hα₀ hμ0 hk₀ (q, 0)]
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    simpa [stateJac_solvabilityMap CS W hα₀ q] using hq
  change (cubicForm (altEqBlockMap CS W G0 Q0 Z0 0) ((α₀, 0), k₀) (q, 0) (q, 0) (q, 0)).1 = _
  rw [cubicForm_altEqBlockMap_diag CS W G0 Q0 Z0 0 hα₀ hμ0 hk₀ hsolv hq']

private lemma dirParamStateJac_solvabilityMap {α₀ : Fin dα → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (k₀ : Fin m → ℝ) (i j : Fin m) (K₁ K₂ : ℝ) (q : Fin dα → ℝ) :
    dirParamStateJac (solvabilityMap CS W) (α₀, k₀) i j K₁ K₂ q = 0 := by
  have hconst : (fun β : Fin m → ℝ ↦ stateJac (solvabilityMap CS W) (α₀, β) q) =
      fun _ ↦ vecMatPow (CS.toFun α₀) W * (W *ᵥ (CS.linPart q / CS.toFun α₀)) :=
    funext fun _ ↦ stateJac_solvabilityMap CS W hα₀ q
  simp [dirParamStateJac_def, hconst, fderiv_const_apply]

end SolvabilityFormulas

private lemma rpow_neg_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ^ (-1 : ℝ) = x⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_one]

private lemma vecMatPow_ce584K0_ce584W :
    vecMatPow ce584K0 ce584W = ![1 / 8, 1 / 32, 1] := by
  ext r; fin_cases r <;>
    simp [vecMatPow_apply, powerLawMonomial_def, Fin.prod_univ_succ,
      rpow_neg_one_of_nonneg]; norm_num

private def ce584J1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 / 32, -1 / 32, -1 / 64],
      ![1 / 64, -1 / 64, 1 / 128],
      ![0, 0, 1]]

private lemma ce584_stateJac_f1 (u : Fin 3 → ℝ) :
    stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) u = ce584J1 *ᵥ u := by
  rw [stateJac_solvabilityMap ce584CS ce584W ce584Alpha0_mem_domain u,
    ce584CS_toFun_ce584Alpha0, vecMatPow_ce584K0_ce584W]
  ext r
  fin_cases r <;>
    simp [ce584J1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private lemma ce584_lt_dot_stateJac (u : Fin 3 → ℝ) :
    (![32, -64, 1] : Fin 3 → ℝ) ⬝ᵥ
      stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) u = 0 := by
  rw [ce584_stateJac_f1]
  simp [ce584J1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private lemma ce584_not_mem_range_f1 {y : Fin 3 → ℝ}
    (hy : (![32, -64, 1] : Fin 3 → ℝ) ⬝ᵥ y ≠ 0) :
    y ∉ LinearMap.range
      (stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0)).toLinearMap := by
  rintro ⟨u, hu⟩
  apply hy
  rw [← hu]
  exact ce584_lt_dot_stateJac u

private lemma charpoly_ce584J1 :
    ce584J1.charpoly = X * (X - 1) * (X - C (1 / 64)) := by
  have h1 : (C (32⁻¹ : ℝ) : ℝ[X]) = 2 * C 64⁻¹ := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have h2 : (C (-1 / 32 : ℝ) : ℝ[X]) = -(2 * C 64⁻¹) := by
    rw [← map_ofNat C 2, ← map_mul, ← map_neg]; norm_num
  have h3 : (C (-1 / 64 : ℝ) : ℝ[X]) = -C 64⁻¹ := by
    rw [← map_neg]; norm_num
  have hsub : ce584J1.charpoly =
      (X - C 32⁻¹) * (X - C (-1 / 64)) * (X - 1) - C (-1 / 32) * C 64⁻¹ * (X - 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [ce584J1]
  rw [hsub, h1, h2, h3, one_div]
  ring

/-- The solvability map `solvabilityMap ce584CS ce584W` is simply degenerate (`SatisfiesB1`) at
$(\alpha_0, \kappa_0)$. -/
theorem satisfiesB1_solvabilityMap_ce584 :
    SatisfiesB1 (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) := by
  have hlin : (stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0)).toLinearMap =
      ce584J1.toLin' := by
    refine LinearMap.ext fun u ↦ funext fun r ↦ ?_
    change (stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) u) r =
      (ce584J1 *ᵥ u) r
    rw [ce584_stateJac_f1]
  have hcp : (stateJac (solvabilityMap ce584CS ce584W)
        (ce584Alpha0, ce584K0)).toLinearMap.charpoly =
      X * (X - 1) * (X - C (1 / 64)) := by
    rw [hlin, Matrix.charpoly_toLin', charpoly_ce584J1]
  rw [satisfiesB1_iff, rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative, hcp]
  refine ⟨⟨by simp, fun hd ↦ ?_⟩, fun w hw haev ↦ ?_⟩
  · have hder : (X * (X - 1) * (X - C (1 / 64)) : ℝ[X]).derivative =
        (X - 1 + X) * (X - C (1 / 64)) + X * (X - 1) := by
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_C]
      ring
    rw [hder] at hd
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C] at hd
    norm_num at hd
  · simp only [map_mul, map_sub, aeval_X, map_one, aeval_C] at haev
    rcases mul_eq_zero.mp haev with h01 | h64
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact hw (by simpa using congrArg Complex.im h0)
      · exact hw (by simpa using congrArg Complex.im h1)
    · exact hw (by simpa using congrArg Complex.im h64)

private lemma ce584_v_mem_ker :
    (![1, 1, 0] : Fin 3 → ℝ) ∈ LinearMap.ker
      (stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0)).toLinearMap := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ce584_stateJac_f1]
  ext r; fin_cases r <;> simp [ce584J1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

private lemma ce584_v_ne_zero : (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
  simpa using congrFun h 0

private lemma ce584_quadForm_vv :
    quadForm (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) ![1, 1, 0] ![1, 1, 0] =
      ![-1 / 32, -1 / 64, 0] := by
  rw [quadForm_solvabilityMap ce584CS ce584W ce584Alpha0_mem_domain ce584K0_mem_posOrthant,
    ce584CS_toFun_ce584Alpha0, vecMatPow_ce584K0_ce584W]
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

private lemma ce584_stateJac_hPre :
    stateJac (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) ![-1, 0, 0] =
      quadForm (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) ![1, 1, 0] ![1, 1, 0] := by
  rw [ce584_stateJac_f1, ce584_quadForm_vv]
  ext r; fin_cases r <;> simp [ce584J1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- `solvabilityMap ce584CS ce584W` satisfies Condition B2 at $(\alpha_0, \kappa_0)$. -/
theorem satisfiesB2_solvabilityMap_ce584 :
    SatisfiesB2 (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) :=
  (satisfiesB2_iff_of_ne_zero satisfiesB1_solvabilityMap_ce584.satisfiesB0
    ce584_v_mem_ker ce584_v_ne_zero).mpr ⟨![-1, 0, 0], ce584_stateJac_hPre⟩

private lemma ce584_quadForm_vhPre :
    quadForm (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) ![1, 1, 0] ![-1, 0, 0] =
      ![1 / 32, 3 / 128, 0] := by
  rw [quadForm_solvabilityMap ce584CS ce584W ce584Alpha0_mem_domain ce584K0_mem_posOrthant,
    ce584CS_toFun_ce584Alpha0, vecMatPow_ce584K0_ce584W]
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

private lemma ce584_cubicForm_vvv :
    cubicForm (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0)
        ![1, 1, 0] ![1, 1, 0] ![1, 1, 0] =
      ![9 / 128, 3 / 64, 0] := by
  have hsolv : vecMatPow (ce584CS.toFun ce584Alpha0) ce584W = vecMatPow ce584K0 ce584W := by
    rw [ce584CS_toFun_ce584Alpha0]
  rw [cubicForm_solvabilityMap_diag ce584CS ce584W ce584Alpha0_mem_domain
      ce584K0_mem_posOrthant hsolv ce584_v_mem_ker,
    vecMatPow_ce584K0_ce584W, ce584CS_toFun_ce584Alpha0]
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- `solvabilityMap ce584CS ce584W` satisfies Condition B4 at $(\alpha_0, \kappa_0)$. -/
theorem satisfiesB4_solvabilityMap_ce584 :
    SatisfiesB4 (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) := by
  rw [satisfiesB4_iff_of_ne_zero satisfiesB1_solvabilityMap_ce584.satisfiesB0
    satisfiesB2_solvabilityMap_ce584 ce584_v_mem_ker ce584_v_ne_zero ce584_stateJac_hPre]
  refine ce584_not_mem_range_f1 ?_
  rw [ce584_cubicForm_vvv, ce584_quadForm_vhPre]
  simp [dotProduct, Fin.sum_univ_succ]
  norm_num

private lemma ce584_dirParamDeriv_01 (K₁ K₂ : ℝ) :
    dirParamDeriv (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) 0 1 K₁ K₂ =
      ![K₁ / 64, K₁ / 128 - K₂ / 64, 0] := by
  rw [dirParamDeriv_eq_paramDeriv,
    paramDeriv_solvabilityMap ce584CS ce584W ce584Alpha0 ce584K0_mem_posOrthant,
    vecMatPow_ce584K0_ce584W]
  ext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply] <;> ring

/-- `solvabilityMap ce584CS ce584W` satisfies Condition B5 witnessed by rate parameters
$(\kappa_0, \kappa_1)$ at $(\alpha_0, \kappa_0)$. -/
theorem satisfiesB5By_solvabilityMap_ce584 :
    SatisfiesB5By (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) 0 1 := by
  rw [satisfiesB5By_iff_of_ne_zero satisfiesB1_solvabilityMap_ce584.satisfiesB0
    satisfiesB2_solvabilityMap_ce584 ce584_v_mem_ker ce584_v_ne_zero 0 1]
  intro K₁ K₂ hK
  by_cases hK2 : K₂ = 0
  · have hK1 : K₁ ≠ 0 := fun h1 ↦ hK (Prod.ext h1 hK2)
    subst hK2
    refine Or.inr ⟨![K₁ / 2, 0, 0], ?_, ?_⟩
    · rw [ce584_stateJac_f1, ce584_dirParamDeriv_01]
      ext r; fin_cases r <;>
        simp [ce584J1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    · have hh : (![K₁ / 2, 0, 0] : Fin 3 → ℝ) = (-K₁ / 2) • (![-1, 0, 0] : Fin 3 → ℝ) := by
        ext i; fin_cases i <;> simp; ring
      rw [dirParamStateJac_solvabilityMap ce584CS ce584W ce584Alpha0_mem_domain, hh,
        quadForm_smul_right, ce584_quadForm_vhPre]
      refine ce584_not_mem_range_f1 ?_
      intro h0
      exact hK1 (by simp [dotProduct, Fin.sum_univ_succ] at h0; linarith)
  · refine Or.inl (ce584_not_mem_range_f1 ?_)
    rw [ce584_dirParamDeriv_01]
    intro h0
    exact hK2 (by simp [dotProduct, Fin.sum_univ_succ] at h0; linarith)

/-- `solvabilityMap ce584CS ce584W` has a nondegenerate cusp bifurcation unfolded by
$(\kappa_0, \kappa_1)$ at $(\alpha_0, \kappa_0)$. -/
theorem hasUnfoldedCuspByAt_solvabilityMap_ce584 :
    HasUnfoldedCuspByAt (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) 0 1 := by
  have h0 : solvabilityMap ce584CS ce584W (ce584Alpha0, ce584K0) = 0 := by
    rw [solvabilityMap_eq_zero_iff, ce584CS_toFun_ce584Alpha0]
  rw [hasUnfoldedCuspByAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff]
  exact ⟨⟨⟨h0, satisfiesB1_solvabilityMap_ce584, satisfiesB2_solvabilityMap_ce584⟩,
      satisfiesB4_solvabilityMap_ce584⟩,
    satisfiesB5By_solvabilityMap_ce584⟩

/-- `solvabilityMap ce584CS ce584W` has an unfolded cusp bifurcation at $(\alpha_0, \kappa_0)$. -/
theorem hasUnfoldedCuspAt_solvabilityMap_ce584 :
    HasUnfoldedCuspAt (solvabilityMap ce584CS ce584W) (ce584Alpha0, ce584K0) := by
  rw [hasUnfoldedCuspAt_iff, satisfiesB5_iff]
  exact ⟨(hasUnfoldedCuspByAt_iff.mp hasUnfoldedCuspByAt_solvabilityMap_ce584).1,
    0, 1, satisfiesB5By_solvabilityMap_ce584⟩

end SolvabilityUnfoldedCusp

/-! ## Section 4: Vanishing $\partial_\mu f_2 = 0$, Cusp Obstruction, and Counterexample -/

section CounterexampleMain

/-- For any augmented generalized inverse $G$ of `[A | 1_P]` and any $\mu_0 \in \mathbb{R}^1_+$
satisfying `equilibriumParam ce584CS G ce584Q (ce584Alpha0, μ₀) ce584K0 = ce584X0`, the
$\mu$-block derivative $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0)$ vanishes identically. -/
theorem paramDerivSnd_ce584_eq_zero {G : Matrix (Fin 5 ⊕ Fin 1) (Fin 8) ℝ}
    {μ₀ : Fin 1 → ℝ} (hμ₀ : μ₀ ∈ PosOrthant 1)
    (hx₀ : equilibriumParam ce584CS G ce584Q (ce584Alpha0, μ₀) ce584K0 = ce584X0) :
    paramDerivSnd ce584CS ce584W G ce584Q ce584Z ce584K ((ce584Alpha0, μ₀), ce584K0) = 0 := by
  ext w₂ i
  have hst := congrArg Prod.snd (stateJac_altEqBlockMap_zero_fst ce584CS ce584W G ce584Q ce584Z
    ce584K ce584Alpha0_mem_domain hμ₀ ce584K0_mem_posOrthant w₂)
  rw [stateJac_altEqBlockMap ce584CS ce584W G ce584Q ce584Z ce584K
    ce584Alpha0_mem_domain hμ₀ ce584K0_mem_posOrthant (0, w₂)] at hst
  have h0 : ce584CS.linPart 0 / ce584CS.toFun ce584Alpha0 = 0 := by
    ext j; simp
  simp only [h0, Matrix.mulVec_zero, zero_add, hx₀] at hst
  change paramDerivSnd ce584CS ce584W G ce584Q ce584Z ce584K ((ce584Alpha0, μ₀), ce584K0) w₂ i = 0
  rw [← hst, Fin.eq_zero i]
  simp [ce584Q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private lemma ce584_factorsOver : NetworkFactorsOver ce584Network ce584Partition :=
  ce584Partition_def ▸ networkFactorsOver_trivial ce584Network (by decide : 0 < 8)

private lemma ce584_exists_aug_witness :
    ∃ (G : Matrix (Fin 5 ⊕ Fin 1) (Fin 8) ℝ) (μ₀ : Fin 1 → ℝ),
      IsAugGenInverse ce584Network ce584Partition G ∧
      μ₀ ∈ PosOrthant 1 ∧
      altEqBlockMap ce584CS ce584W G ce584Q ce584Z ce584K ((ce584Alpha0, μ₀), ce584K0) = 0 ∧
      equilibriumParam ce584CS G ce584Q (ce584Alpha0, μ₀) ce584K0 = ce584X0 ∧
      paramDerivSnd ce584CS ce584W G ce584Q ce584Z ce584K ((ce584Alpha0, μ₀), ce584K0) = 0 := by
  obtain ⟨G, hG⟩ := exists_isAugGenInverse ce584Network ce584Partition
  have hx₀_sc : ce584X0 ∈ posStoichClass ce584Z ce584K :=
    (mem_posStoichClass_iff ce584Z ce584K ce584X0).mpr
      ⟨ce584X0_mem_posOrthant, ce584Z_mulVec_ce584X0⟩
  obtain ⟨⟨hα₀_dom, hμ₀⟩, hzero, hx₀_eq⟩ := equilibriumParamInv_rightInv ce584_factorsOver
    ce584CS ce584K isSolvabilityMatrix_ce584 isSourceKernelMatrix_ce584 hG ce584K0_mem_posOrthant
    hx₀_sc massActionMap_ce584_eq_zero
  set α₀ := (equilibriumParamInv ce584CS G ce584Q ce584K0 ce584X0).1
  set μ₀ := (equilibriumParamInv ce584CS G ce584Q ce584K0 ce584X0).2
  have hsolv : vecMatPow (ce584CS.toFun α₀) ce584W = vecMatPow ce584K0 ce584W :=
    ((altEqBlockMap_eq_zero_iff ce584CS ce584W G ce584Q ce584Z ce584K (α₀, μ₀)
      ce584K0).mp hzero).1
  obtain ⟨lam₀, hlam₀_pos, hflux⟩ := exists_flux_ray_at_zero ce584CS isSolvabilityMatrix_ce584
    isSourceKernelMatrix_ce584 hG hα₀_dom hμ₀ ce584K0_mem_posOrthant hsolv
  have hpow : vecMatPow ce584X0 (exponentMatrixReal ce584Network) = 1 := by
    ext j; simp [vecMatPow_apply, powerLawMonomial_def]
  rw [hx₀_eq, hpow, mul_one] at hflux
  have hK0_cone : ce584K0 ∈ posFluxCone ce584Network := by
    rw [← ce584CS_toFun_ce584Alpha0]
    exact ce584CS.toFun_mem_posFluxCone ce584Alpha0_mem_domain
  obtain ⟨_, -, huniq⟩ := ce584CS.ray_decomp_toFun hK0_cone
  have hα₀_eq : α₀ = ce584Alpha0 := congrArg Prod.fst <|
    (huniq (α₀, lam₀) ⟨hα₀_dom, hlam₀_pos, hflux⟩).trans
      (huniq (ce584Alpha0, 1) ⟨ce584Alpha0_mem_domain, one_mem_posOrthant 1, by
        rw [ce584Partition.partMatrix_mulVec_one, one_mul, ce584CS_toFun_ce584Alpha0]⟩).symm
  have hpair : equilibriumParamInv ce584CS G ce584Q ce584K0 ce584X0 = (ce584Alpha0, μ₀) :=
    Prod.ext hα₀_eq rfl
  rw [hpair] at hzero hx₀_eq
  exact ⟨G, μ₀, hG, hμ₀, hzero, hx₀_eq, paramDerivSnd_ce584_eq_zero hμ₀ hx₀_eq⟩

private lemma ce584_two_nonzero_values :
    ∃ l : Fin 1, ∃ a b : ℝ, ∀ i : Fin 5,
      topSourceKernel ce584Q i l = 0 ∨
        topSourceKernel ce584Q i l = a ∨ topSourceKernel ce584Q i l = b :=
  ⟨0, -1, 1, fun i ↦ by rw [topSourceKernel_ce584Q_apply]; fin_cases i <;> simp⟩

/-- `stoichRestrictedMap ce584Network ce584X0` has no nondegenerate cusp bifurcation at
$(0, \kappa_0)$. -/
theorem ce584_not_hasNondegenerateCuspAt :
    ¬ HasNondegenerateCuspAt (stoichRestrictedMap ce584Network ce584X0) (0, ce584K0) := by
  obtain ⟨G, μ₀, hG, hμ₀, hzero, hx₀_eq, hsing⟩ := ce584_exists_aug_witness
  have hnot := not_hasNondegenerateCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values
    ce584_factorsOver ce584CS ce584K isSolvabilityMatrix_ce584 isSourceKernelMatrix_ce584 hG
    isConservationMatrix_ce584 isPToric_ce584 hasRank_ce584 (by decide) ce584Alpha0_mem_domain
    hμ₀ ce584K0_mem_posOrthant hzero hsing ce584_two_nonzero_values
  rwa [hx₀_eq] at hnot

/-- `stoichRestrictedMap ce584Network ce584X0` has no unfolded cusp bifurcation at
$(0, \kappa_0)$. -/
theorem ce584_not_hasUnfoldedCuspAt :
    ¬ HasUnfoldedCuspAt (stoichRestrictedMap ce584Network ce584X0) (0, ce584K0) :=
  fun h ↦ ce584_not_hasNondegenerateCuspAt (hasUnfoldedCuspAt_iff.mp h).1

/-- **Sharpness counterexample to the converse of Proposition `\label{thmPtoricquad}`**:
there exists a genuine non-looping $(5, 8, 4)$ integer quadratic `MassActionNetwork` with distinct
complexes and positive rates that is $\mathcal{P}$-toric for the trivial partition
$\mathcal{P}$, together with a positive equilibrium $(x_0, \kappa_0)$, flat cross-section `CS`,
and dual data `(W, G, Q, Z, K)` such that:
1. $\tilde{g}_K$ is simply degenerate (`SatisfiesB1`) at $(0, \kappa_0)$,
2. the solvability map `solvabilityMap CS W` has an unfolded cusp bifurcation at
   $(\alpha_0, \kappa_0)$ (hence satisfies Conditions B2, B4, and B5),
3. $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) = 0$ (Situation (iii)), and
4. $\tilde{g}_K$ admits neither a nondegenerate nor an unfolded cusp bifurcation at
   $(0, \kappa_0)$.
-/
theorem thmPtoricquad_converse_counterexample :
    ∃ (M : MassActionNetwork (Fin 5) (Fin 13) (Fin 8) ℝ)
      (P : ReactionPartition 8 1)
      (CS : FluxCrossSection M P 3)
      (W : Matrix (Fin 3) (Fin 8) ℝ)
      (G : Matrix (Fin 5 ⊕ Fin 1) (Fin 8) ℝ)
      (Q : Matrix (Fin 5 ⊕ Fin 1) (Fin 1) ℝ)
      (Z : Matrix (Fin 1) (Fin 5) ℝ)
      (K : Fin 1 → ℝ)
      (x₀ : Fin 5 → ℝ) (α₀ : Fin 3 → ℝ) (μ₀ : Fin 1 → ℝ) (k₀ : Fin 8 → ℝ),
      P = trivialReactionPartition 8 (by decide) ∧
      M.HasDistinctComplexes ∧ M.IsLoopless ∧ M.HasPosRates ∧
      IsQuadraticNetwork M ∧ HasRank M 4 ∧ IsPToric M P ∧
      IsSolvabilityMatrix M P W ∧ IsAugGenInverse M P G ∧
      IsSourceKernelMatrix M P Q ∧ IsConservationMatrix M Z ∧
      x₀ ∈ PosOrthant 5 ∧ α₀ ∈ CS.domain ∧ μ₀ ∈ PosOrthant 1 ∧ k₀ ∈ PosOrthant 8 ∧
      massActionMap M (x₀, k₀) = 0 ∧ Z *ᵥ x₀ = K ∧
      equilibriumParam CS G Q (α₀, μ₀) k₀ = x₀ ∧
      altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0 ∧
      SatisfiesB1 (stoichRestrictedMap M x₀) (0, k₀) ∧
      HasUnfoldedCuspAt (solvabilityMap CS W) (α₀, k₀) ∧
      SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) ∧
      SatisfiesB4 (solvabilityMap CS W) (α₀, k₀) ∧
      SatisfiesB5 (solvabilityMap CS W) (α₀, k₀) ∧
      paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) = 0 ∧
      fderiv ℝ (fun μ : Fin 1 → ℝ ↦
        (altEqBlockMap CS W G Q Z K ((α₀, μ), k₀)).2) μ₀ = 0 ∧
      ¬ HasNondegenerateCuspAt (stoichRestrictedMap M x₀) (0, k₀) ∧
      ¬ HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀) := by
  obtain ⟨G, μ₀, hG, hμ₀, hzero, hx₀_eq, hsing⟩ := ce584_exists_aug_witness
  have hcusp_f1 := hasUnfoldedCuspAt_solvabilityMap_ce584
  refine ⟨ce584Network, ce584Partition, ce584CS, ce584W, G, ce584Q, ce584Z, ce584K,
    ce584X0, ce584Alpha0, μ₀, ce584K0, ce584Partition_def,
    hasDistinctComplexes_ce584, isLoopless_ce584, hasPosRates_ce584,
    isQuadraticNetwork_ce584, hasRank_ce584, isPToric_ce584,
    isSolvabilityMatrix_ce584, hG, isSourceKernelMatrix_ce584, isConservationMatrix_ce584,
    ce584X0_mem_posOrthant, ce584Alpha0_mem_domain, hμ₀, ce584K0_mem_posOrthant,
    massActionMap_ce584_eq_zero, ce584Z_mulVec_ce584X0, hx₀_eq, hzero,
    satisfiesB1_stoichRestrictedMap_ce584, hcusp_f1,
    satisfiesB2_solvabilityMap_ce584, satisfiesB4_solvabilityMap_ce584,
    satisfiesB5_iff.mpr ⟨0, 1, satisfiesB5By_solvabilityMap_ce584⟩, hsing, ?_,
    ce584_not_hasNondegenerateCuspAt, ce584_not_hasUnfoldedCuspAt⟩
  simpa [paramDerivSnd_def] using hsing

end CounterexampleMain

end Papers.arxiv_2609_07265
