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
public import Papers.arxiv_2609_07265.NaturalCoordinates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Higher-Dimensional Mass-Action Examples (`ex664`, `Ex363a`/`Ex363b`, and Example 5)

Formalization of the higher-dimensional mass-action examples of Murad Banaji, *"On the
computation of fold and cusp bifurcations in mass action networks via dual equations"*
(`arXiv:2609.07265`), under standard Lean axioms inside `namespace Papers.arxiv_2609_07265`:

- Section 2, Example `\label{ex664}`: the bimolecular $(6, 6, 4)$ phosphorylation network,
  conservation matrix $Z$, simple degeneracy (`SatisfiesB1`) at every degenerate equilibrium via
  quartic characteristic polynomial coefficients, alternative equations `\label{eq664}`, and
  reduction of fold and cusp bifurcations to the cubic `ex664Cubic`.
- Sections 2 and 4.3, Examples `\label{Ex363a}` and `\label{Ex363b}`: the $(3, 6, 3)$ network,
  explicit natural-coordinate outer matrix `ex363Mnat`, and obstruction to unfolded cusp
  bifurcations via `prop_natural_d_cusp`.
- Section 2, Example 5: the $(4, 5, 3)$ quadratic network, conservation matrix, affine dependence
  of source complexes, and obstruction to unfolded cusp bifurcations via `propnnn1_ii`.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 2 (lines
  174–245) and Section 4.3 (lines 580–608).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Polynomial Set Topology
open scoped ContDiff Matrix

/-! ## Part 1: Example `\label{ex664}` — `(6, 6, 4)` Phosphorylation Network -/

section Example664

/-- The bimolecular $6$-species, $6$-reaction phosphorylation network of Example `\label{ex664}`:
$\mathfrak{X}_1 \to \mathfrak{X}_2 \to \mathfrak{X}_3 \to \mathfrak{X}_4$,
$\mathfrak{X}_3 + \mathfrak{X}_5 \to \mathfrak{X}_1 + \mathfrak{X}_6$,
$\mathfrak{X}_4 + \mathfrak{X}_5 \to \mathfrak{X}_2 + \mathfrak{X}_6$, and
$\mathfrak{X}_6 \to \mathfrak{X}_5$. -/
def ex664Network : MassActionNetwork (Fin 6) (Fin 10) (Fin 6) ℝ where
  complexMatrix := Matrix.of
    ![![1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, 0, 1, 0, 1, 1, 0]]
  sourceComplex := ![0, 1, 2, 4, 6, 8]
  targetComplex := ![1, 2, 3, 5, 7, 9]
  rate := fun _ ↦ 1

/-- Definitional unfolding of `ex664Network`. -/
theorem ex664Network_def : ex664Network = {
    complexMatrix := Matrix.of
      ![![1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
        ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
        ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1],
        ![0, 0, 0, 0, 0, 1, 0, 1, 1, 0]]
    sourceComplex := ![0, 1, 2, 4, 6, 8]
    targetComplex := ![1, 2, 3, 5, 7, 9]
    rate := fun _ ↦ 1 } := by rfl

private lemma ex664_stoich_mulVec (z : Fin 6 → ℝ) :
    ex664Network.stoichiometricMatrixRing ℝ *ᵥ z =
      ![-z 0 + z 3, z 0 - z 1 + z 4, z 1 - z 2 - z 3, z 2 - z 4,
        -z 3 - z 4 + z 5, z 3 + z 4 - z 5] := by
  ext i; fin_cases i <;>
    simp [ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- Exact mass-action ODE vector field for `ex664Network`. -/
theorem ex664_massActionMap_eq (x k : Fin 6 → ℝ) :
    massActionMap ex664Network (x, k) =
      ![-k 0 * x 0 + k 3 * x 2 * x 4,
        k 0 * x 0 - k 1 * x 1 + k 4 * x 3 * x 4,
        k 1 * x 1 - k 2 * x 2 - k 3 * x 2 * x 4,
        k 2 * x 2 - k 4 * x 3 * x 4,
        -k 3 * x 2 * x 4 - k 4 * x 3 * x 4 + k 5 * x 5,
        k 3 * x 2 * x 4 + k 4 * x 3 * x 4 - k 5 * x 5] := by
  rw [massActionMap_eq_mulVec, ex664_stoich_mulVec]
  ext i; fin_cases i <;>
    simp [ex664Network, exponentMatrixReal_def, exponentMatrix_def, vecMatPow_apply,
      powerLawMonomial_def, Fin.prod_univ_succ] <;> ring

/-- `ex664Network` is bimolecular (hence quadratic). -/
theorem isBimolecularNetwork_ex664 : IsBimolecularNetwork ex664Network := by
  rw [isBimolecularNetwork_iff, isQuadraticNetwork_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    (fin_cases j <;> simp [ex664Network, Fin.sum_univ_succ])

/-- `ex664Network` is a quadratic network. -/
theorem isQuadraticNetwork_ex664 : IsQuadraticNetwork ex664Network :=
  isBimolecularNetwork_ex664.isQuadraticNetwork

/-- Conservation matrix $Z$ for `ex664Network`, corresponding to $K_1 = x_5 + x_6$ and
$K_2 = x_1 + x_2 + x_3 + x_4$. -/
def ex664Z : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of ![![0, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0]]

theorem ex664Z_def :
    ex664Z = Matrix.of ![![0, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0]] := by rfl

@[simp, grind =] theorem ex664Z_apply (i : Fin 2) (j : Fin 6) :
    ex664Z i j = (![![0, 0, 0, 0, 1, 1], ![1, 1, 1, 1, 0, 0]] : Fin 2 → Fin 6 → ℝ) i j := by rfl

/-- `ex664Z` is a conservation matrix for `ex664Network`. -/
theorem isConservationMatrix_ex664 : IsConservationMatrix ex664Network ex664Z := by
  rw [isConservationMatrix_iff]
  let Zrows : Fin 2 → Fin 6 → ℝ := fun i j ↦ ex664Z i j
  change LinearIndependent ℝ Zrows ∧
    Submodule.span ℝ (Set.range Zrows) =
      LinearMap.ker (ex664Network.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin
  have hli : LinearIndependent ℝ Zrows := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h4 := congrFun hc 4; have h0 := congrFun hc 0
    simp only [Zrows, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, ex664Z_apply] at h4 h0
    fin_cases i
    · simpa using h4
    · simpa using h0
  refine ⟨hli, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j; fin_cases i <;> fin_cases j <;>
      simp [Zrows, ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have h0 : -v 0 + v 1 = 0 := by
      have h := congrFun hv 0
      simp [ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have h1 : -v 1 + v 2 = 0 := by
      have h := congrFun hv 1
      simp [ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have h2 : -v 2 + v 3 = 0 := by
      have h := congrFun hv 2
      simp [ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have h5 : v 4 - v 5 = 0 := by
      have h := congrFun hv 5
      simp [ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have hv_eq : v = v 4 • Zrows 0 + v 0 • Zrows 1 := by
      ext j; fin_cases j <;> simp [Zrows] <;> linarith
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- `ex664Network` has stoichiometric rank $4$. -/
theorem hasRank_ex664 : HasRank ex664Network 4 := by
  have hc := isConservationMatrix_ex664.card_eq
  have hle := stoichiometricRank_le_species ex664Network
  rw [hasRank_def]; omega

private lemma ex664_mem_stoich_iff (v : Fin 6 → ℝ) :
    v ∈ ex664Network.stoichiometricSubspace ℝ ↔ v 4 + v 5 = 0 ∧ v 0 + v 1 + v 2 + v 3 = 0 := by
  rw [← isConservationMatrix_ex664.mulVec_eq_zero_iff]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, ex664Z_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add,
      add_zero] at h0 h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨h45, h0123⟩
    ext i; fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using h45
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using show v 0 + v 1 + v 2 + v 3 = 0 by
        linarith

private noncomputable def ex664StoichEquiv :
    ex664Network.stoichiometricSubspace ℝ ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ![v.1 0, v.1 1, v.1 2, v.1 4]
      invFun := fun u ↦ ⟨![u 0, u 1, u 2, -u 0 - u 1 - u 2, u 3, -u 3],
        (ex664_mem_stoich_iff _).mpr ⟨by simp, by simp⟩⟩
      left_inv := fun v ↦ by
        obtain ⟨h45, h0123⟩ := (ex664_mem_stoich_iff v.1).mp v.2
        ext i; fin_cases i <;> simp <;> linarith
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private lemma coe_ex664StoichEquiv_symm (u : Fin 4 → ℝ) :
    (ex664StoichEquiv.symm u : Fin 6 → ℝ) = ![u 0, u 1, u 2, -u 0 - u 1 - u 2, u 3, -u 3] := rfl

private lemma ex664_stateJac_eval {x₀ : Fin 6 → ℝ} (hx₀ : x₀ ∈ PosOrthant 6) (k v : Fin 6 → ℝ) :
    stateJac (massActionMap ex664Network) (x₀, k) v =
      ![-k 0 * v 0 + k 3 * x₀ 4 * v 2 + k 3 * x₀ 2 * v 4,
        k 0 * v 0 - k 1 * v 1 + k 4 * x₀ 4 * v 3 + k 4 * x₀ 3 * v 4,
        k 1 * v 1 - (k 2 + k 3 * x₀ 4) * v 2 - k 3 * x₀ 2 * v 4,
        k 2 * v 2 - k 4 * x₀ 4 * v 3 - k 4 * x₀ 3 * v 4,
        -k 3 * x₀ 4 * v 2 - k 4 * x₀ 4 * v 3 - (k 3 * x₀ 2 + k 4 * x₀ 3) * v 4 + k 5 * v 5,
        k 3 * x₀ 4 * v 2 + k 4 * x₀ 4 * v 3 + (k 3 * x₀ 2 + k 4 * x₀ 3) * v 4 - k 5 * v 5] := by
  have hx0 := posOrthant_ne_zero hx₀ 0; have hx1 := posOrthant_ne_zero hx₀ 1
  have hx2 := posOrthant_ne_zero hx₀ 2; have hx3 := posOrthant_ne_zero hx₀ 3
  have hx4 := posOrthant_ne_zero hx₀ 4; have hx5 := posOrthant_ne_zero hx₀ 5
  rw [stateJac_massActionMap _ hx₀ k v]
  ext i; fin_cases i <;>
    (simp [ex664Network, MassActionNetwork.stoichiometricMatrixRing_apply, exponentMatrixReal_def,
      exponentMatrix_def, vecMatPow_apply, powerLawMonomial_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Fin.prod_univ_six]; field_simp; ring)

private def ex664Jred (x k : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-k 0, 0, k 3 * x 4, k 3 * x 2],
      ![k 0 - k 4 * x 4, -k 1 - k 4 * x 4, -k 4 * x 4, k 4 * x 3],
      ![0, k 1, -k 2 - k 3 * x 4, -k 3 * x 2],
      ![k 4 * x 4, k 4 * x 4, -k 3 * x 4 + k 4 * x 4, -k 3 * x 2 - k 4 * x 3 - k 5]]

private lemma ex664_stoichRestrictedMap_toMatrix {x₀ : Fin 6 → ℝ} (hx₀ : x₀ ∈ PosOrthant 6)
    (k₀ : Fin 6 → ℝ) :
    let b := (Pi.basisFun ℝ (Fin 4)).map ex664StoichEquiv.symm.toLinearEquiv
    LinearMap.toMatrix b b (stateJac (stoichRestrictedMap ex664Network x₀) (0, k₀)).toLinearMap =
      ex664Jred x₀ k₀ := by
  intro b
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hrep : ∀ v : ex664Network.stoichiometricSubspace ℝ,
      b.repr v = ex664StoichEquiv v := fun v ↦ rfl
  have hbj : (b j : ex664Network.stoichiometricSubspace ℝ) =
      ex664StoichEquiv.symm (Pi.single j 1) := by
    simp [b, Module.Basis.map_apply, Pi.basisFun_apply]
  rw [hrep, hbj]
  change (![(stateJac (stoichRestrictedMap ex664Network x₀) (0, k₀)
      (ex664StoichEquiv.symm (Pi.single j 1))).1 0,
    (stateJac (stoichRestrictedMap ex664Network x₀) (0, k₀)
      (ex664StoichEquiv.symm (Pi.single j 1))).1 1,
    (stateJac (stoichRestrictedMap ex664Network x₀) (0, k₀)
      (ex664StoichEquiv.symm (Pi.single j 1))).1 2,
    (stateJac (stoichRestrictedMap ex664Network x₀) (0, k₀)
      (ex664StoichEquiv.symm (Pi.single j 1))).1 4] : Fin 4 → ℝ) i = ex664Jred x₀ k₀ i j
  simp only [coe_stateJac_stoichRestrictedMap]
  rw [ex664_stateJac_eval hx₀ k₀, coe_ex664StoichEquiv_symm]
  fin_cases j <;> fin_cases i <;> simp [ex664Jred]
  all_goals ring

private lemma charpoly_fin_four_of_zeros (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h01 : M 0 1 = 0) (h20 : M 2 0 = 0) :
    let a₁ := -(M 0 0 + M 1 1 + M 2 2 + M 3 3)
    let a₂ := M 0 0 * M 1 1 + M 0 0 * M 2 2 + (M 0 0 * M 3 3 - M 0 3 * M 3 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) + (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
      (M 2 2 * M 3 3 - M 2 3 * M 3 2)
    let a₃ := -((M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) + M 0 2 * M 1 0 * M 2 1) +
      (M 0 0 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) + M 0 3 * (M 1 0 * M 3 1 - M 1 1 * M 3 0)) +
      (M 0 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) + M 0 2 * M 2 3 * M 3 0 - M 0 3 * M 2 2 * M 3 0) +
      (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)))
    M.charpoly = X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C M.det := by
  intro a₁ a₂ a₃
  rw [Matrix.charpoly, Matrix.det_fin_four (Matrix.charmatrix M), Matrix.det_fin_four M]
  simp [h01, h20]
  simp only [a₁, a₂, a₃, map_add, map_sub, map_mul, map_neg]
  ring

private lemma satisfiesB1_of_quartic_coeffs_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    {f : E × (Fin m → ℝ) → E} {p₀ : E × (Fin m → ℝ)} {a₁ a₂ a₃ : ℝ}
    (hcp : (stateJac f p₀).toLinearMap.charpoly =
      X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X)
    (ha₃ : 0 < a₃) (hur : 0 < a₁ * a₂ - a₃) :
    SatisfiesB1 f p₀ := by
  rw [satisfiesB1_iff, rootMultiplicity_zero_charpoly_eq_one_iff_eval_derivative, hcp]
  refine ⟨⟨by simp, ?_⟩, fun w hw h0 ↦ ?_⟩
  · have hd : (X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X).derivative.eval 0 = a₃ := by simp
    rw [hd]
    exact ha₃.ne'
  · have hi2 : (Complex.I * (w : ℂ)) ^ 2 = -((w ^ 2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hi3 : (Complex.I * (w : ℂ)) ^ 3 = -(Complex.I * ((w ^ 3 : ℝ) : ℂ)) := by
      rw [pow_succ, hi2]; push_cast; ring
    have hi4 : (Complex.I * (w : ℂ)) ^ 4 = ((w ^ 4 : ℝ) : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hi2, neg_sq]; push_cast; ring
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at h0
    rw [hi2, hi3, hi4] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
    have hw2 : w ^ 2 = a₂ := by
      have hfac : w ^ 2 * (w ^ 2 - a₂) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hw))
    have ha3_eq : a₁ * w ^ 2 = a₃ := by
      have hfac : w * (a₃ - a₁ * w ^ 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left hw]
    rw [hw2] at ha3_eq
    linarith

/-- Every degenerate positive equilibrium of `ex664Network` is simply degenerate with respect to
its stoichiometric compatibility class (`SatisfiesB1`). -/
theorem ex664_satisfiesB1_of_degenerate {x₀ k₀ : Fin 6 → ℝ}
    (hdeg : IsDegenerateEquilibrium ex664Network x₀ k₀) :
    SatisfiesB1 (stoichRestrictedMap ex664Network x₀) (0, k₀) := by
  rcases (isDegenerateEquilibrium_iff ex664Network).mp hdeg with ⟨hx₀, hk₀, -, q, hq_ne, hq_ker⟩
  let b := (Pi.basisFun ℝ (Fin 4)).map ex664StoichEquiv.symm.toLinearEquiv
  set L := (stateJac (stoichRestrictedMap ex664Network x₀) (0, k₀)).toLinearMap
  let M := ex664Jred x₀ k₀
  have hM : LinearMap.toMatrix b b L = M := ex664_stoichRestrictedMap_toMatrix hx₀ k₀
  have hdet0 : M.det = 0 := by
    by_contra hdet
    have hmul : M *ᵥ ⇑(b.repr q) = 0 := by
      rw [← hM, LinearMap.toMatrix_mulVec_repr b b L q]
      have hLq : L q = 0 := by
        ext i; simpa [L, coe_stateJac_stoichRestrictedMap] using congrFun hq_ker i
      rw [hLq, map_zero]; rfl
    have hinj : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hbq : ⇑(b.repr q) = 0 := hinj (hmul.trans (Matrix.mulVec_zero M).symm)
    exact hq_ne (b.repr.injective (Finsupp.ext fun i ↦ by simpa using congrFun hbq i))
  have hcp0 := charpoly_fin_four_of_zeros M (by rfl : M 0 1 = 0) (by rfl : M 2 0 = 0)
  dsimp only at hcp0
  rw [hdet0, map_zero, add_zero] at hcp0
  let s1 := k₀ 1 + k₀ 2 + k₀ 3 * x₀ 2 + k₀ 3 * x₀ 4 + k₀ 4 * x₀ 3 + k₀ 4 * x₀ 4 + k₀ 5
  let s2 := k₀ 2 + k₀ 3 * x₀ 2 + k₀ 3 * x₀ 4 + k₀ 4 * x₀ 3 + k₀ 4 * x₀ 4 + k₀ 5
  let b2 := k₀ 2 * (k₀ 3 * x₀ 2 + k₀ 4 * x₀ 3 + k₀ 4 * x₀ 4 + k₀ 5) +
    x₀ 4 * (k₀ 3 * k₀ 4 * x₀ 2 + k₀ 3 * k₀ 4 * x₀ 3 + k₀ 3 * k₀ 4 * x₀ 4 +
      k₀ 3 * k₀ 5 + k₀ 4 * k₀ 5)
  let b2' := k₀ 2 * (k₀ 3 * x₀ 2 + k₀ 4 * x₀ 3 + k₀ 4 * x₀ 4 + k₀ 5) +
    x₀ 4 * (k₀ 3 * k₀ 4 * x₀ 2 + k₀ 3 * k₀ 4 * x₀ 3 + k₀ 3 * k₀ 4 * x₀ 4 + k₀ 3 * k₀ 5)
  let a1 := k₀ 0 + s1
  let a2 := k₀ 0 * s1 + k₀ 1 * s2 + b2
  let a3 := k₀ 0 * (k₀ 1 * (k₀ 2 + k₀ 3 * x₀ 2 + k₀ 4 * x₀ 3 + k₀ 4 * x₀ 4 + k₀ 5) + b2) +
    k₀ 1 * (k₀ 2 * k₀ 3 * x₀ 2 + k₀ 2 * k₀ 4 * x₀ 3 + k₀ 2 * k₀ 5 + k₀ 3 * k₀ 4 * x₀ 2 * x₀ 4 +
      2 * k₀ 3 * k₀ 4 * x₀ 3 * x₀ 4 + k₀ 3 * k₀ 4 * x₀ 4 ^ 2 + k₀ 3 * k₀ 5 * x₀ 4 +
      k₀ 4 * k₀ 5 * x₀ 4) + (k₀ 2 + k₀ 3 * x₀ 4) * k₀ 4 * k₀ 5 * x₀ 4
  have ha1_eq : -(M 0 0 + M 1 1 + M 2 2 + M 3 3) = a1 := by
    simp only [M, ex664Jred, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, s1, a1]
    ring
  have ha2_eq : M 0 0 * M 1 1 + M 0 0 * M 2 2 + (M 0 0 * M 3 3 - M 0 3 * M 3 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) + (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
      (M 2 2 * M 3 3 - M 2 3 * M 3 2) = a2 := by
    simp only [M, ex664Jred, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, s1, s2, b2, a2]
    ring
  have ha3_eq : -((M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) + M 0 2 * M 1 0 * M 2 1) +
      (M 0 0 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) + M 0 3 * (M 1 0 * M 3 1 - M 1 1 * M 3 0)) +
      (M 0 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) + M 0 2 * M 2 3 * M 3 0 - M 0 3 * M 2 2 * M 3 0) +
      (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))) = a3 := by
    simp only [M, ex664Jred, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, b2, a3]
    ring
  have hLcp : L.charpoly = X ^ 4 + C a1 * X ^ 3 + C a2 * X ^ 2 + C a3 * X := by
    rw [← LinearMap.charpoly_toMatrix L b, hM, hcp0, ha1_eq, ha2_eq, ha3_eq]
  rw [mem_posOrthant_iff] at hx₀ hk₀
  have hx0 : 0 < x₀ 0 := hx₀ 0; have hx1 : 0 < x₀ 1 := hx₀ 1; have hx2 : 0 < x₀ 2 := hx₀ 2
  have hx3 : 0 < x₀ 3 := hx₀ 3; have hx4 : 0 < x₀ 4 := hx₀ 4; have hx5 : 0 < x₀ 5 := hx₀ 5
  have hk0 : 0 < k₀ 0 := hk₀ 0; have hk1 : 0 < k₀ 1 := hk₀ 1; have hk2 : 0 < k₀ 2 := hk₀ 2
  have hk3 : 0 < k₀ 3 := hk₀ 3; have hk4 : 0 < k₀ 4 := hk₀ 4; have hk5 : 0 < k₀ 5 := hk₀ 5
  have ha3_pos : 0 < a3 := by dsimp [a3, b2]; positivity
  have hhur_eq : a1 * a2 - a3 = k₀ 0 ^ 2 * s1 + k₀ 0 * (s1 ^ 2 + k₀ 1 * k₀ 3 * x₀ 4) +
      k₀ 1 ^ 2 * s2 +
      k₀ 1 * ((k₀ 2 + k₀ 3 * x₀ 2 + k₀ 4 * x₀ 4 + k₀ 5) ^ 2 +
        2 * (k₀ 2 + k₀ 3 * x₀ 2 + k₀ 4 * x₀ 4 + k₀ 5) * (k₀ 3 * x₀ 4 + k₀ 4 * x₀ 3) +
        k₀ 3 ^ 2 * x₀ 4 ^ 2 + k₀ 4 ^ 2 * x₀ 3 ^ 2 + k₀ 3 * k₀ 4 * x₀ 3 * x₀ 4 +
        k₀ 2 * k₀ 4 * x₀ 4) +
      (k₀ 2 + k₀ 3 * x₀ 4) * b2' +
      (k₀ 3 * x₀ 2 + k₀ 4 * x₀ 3 + k₀ 4 * x₀ 4 + k₀ 5) * b2 := by
    dsimp [a1, a2, a3, s1, s2, b2, b2']; ring
  have hhur_pos : 0 < a1 * a2 - a3 := by
    rw [hhur_eq]; dsimp [s1, s2, b2, b2']; positivity
  exact satisfiesB1_of_quartic_coeffs_pos hLcp ha3_pos hhur_pos

end Example664

/-! ## Part 2: Examples `\label{Ex363a}` and `\label{Ex363b}` — `(3, 6, 3)` Network -/

section Example363

/-- Natural-coordinate parameter combinations
$\theta = (\theta_1, \theta_2, \theta_3, \theta_4, \theta_5)$ for `ex363Network` from
`\label{Ex363b}`. -/
def ex363Thetas (k : Fin 6 → ℝ) : Fin 5 → ℝ :=
  ![k 0 * k 1 ^ 2 * k 4 / (k 2 ^ 2 * k 3 * k 5),
    k 0 * k 1 / (k 2 * k 5),
    k 2 * k 5 / k 1,
    k 3 * k 5 / k 1,
    k 5]

theorem ex363Thetas_def (k : Fin 6 → ℝ) :
    ex363Thetas k = ![k 0 * k 1 ^ 2 * k 4 / (k 2 ^ 2 * k 3 * k 5),
      k 0 * k 1 / (k 2 * k 5), k 2 * k 5 / k 1, k 3 * k 5 / k 1, k 5] := by rfl

@[simp, grind =] theorem ex363Thetas_apply (k : Fin 6 → ℝ) (i : Fin 5) :
    ex363Thetas k i = (![k 0 * k 1 ^ 2 * k 4 / (k 2 ^ 2 * k 3 * k 5),
      k 0 * k 1 / (k 2 * k 5), k 2 * k 5 / k 1, k 3 * k 5 / k 1, k 5] : Fin 5 → ℝ) i := by rfl

/-- Outer transformation matrix $M(\theta)$ of Example `\label{Ex363b}` (`FoldCusp.tex`:605). -/
def ex363Mnat (θ : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![θ 2 * θ 1, θ 2 * (1 - θ 1), 0],
      ![0, θ 3, 0],
      ![0, θ 4 * (θ 1 - 1), θ 4 * θ 1]]

theorem ex363Mnat_def (θ : Fin 5 → ℝ) :
    ex363Mnat θ = Matrix.of
      ![![θ 2 * θ 1, θ 2 * (1 - θ 1), 0],
        ![0, θ 3, 0],
        ![0, θ 4 * (θ 1 - 1), θ 4 * θ 1]] := by rfl

@[simp, grind =] theorem ex363Mnat_apply (θ : Fin 5 → ℝ) (i j : Fin 3) :
    ex363Mnat θ i j =
      (![![θ 2 * θ 1, θ 2 * (1 - θ 1), 0],
        ![0, θ 3, 0],
        ![0, θ 4 * (θ 1 - 1), θ 4 * θ 1]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Explicit natural-coordinate outer transformation matrix $M(\kappa)$ for Example `\label{Ex363b}`
(`FoldCusp.tex`:605):
`naturalOuterMatrix ex363Network ex363Partition ex363G ex363GammaStar k =`
`ex363Mnat (ex363Thetas k)`. -/
theorem ex363_naturalOuterMatrix_eq {k : Fin 6 → ℝ} (hk : k ∈ PosOrthant 6) :
    naturalOuterMatrix ex363Network ex363Partition ex363G ex363GammaStar k =
      ex363Mnat (ex363Thetas k) := by
  have hk0 : k 0 ≠ 0 := posOrthant_ne_zero hk 0
  have hk1 : k 1 ≠ 0 := posOrthant_ne_zero hk 1
  have hk2 : k 2 ≠ 0 := posOrthant_ne_zero hk 2
  have hk3 : k 3 ≠ 0 := posOrthant_ne_zero hk 3
  have hk4 : k 4 ≠ 0 := posOrthant_ne_zero hk 4
  have hk5 : k 5 ≠ 0 := posOrthant_ne_zero hk 5
  have hGtop : ∀ r : Fin 3, vecMatPow k (topGenInverse ex363G) r =
      ![k 2 ^ 2 / (k 0 * k 1), k 2 * k 3 / (k 0 * k 1), k 2 / k 0] r := by
    intro r; fin_cases r <;>
      (simp only [vecMatPow_apply, powerLawMonomial_def, topGenInverse_apply, ex363G_inl,
        Fin.prod_univ_six]; norm_num; simp only [Real.rpow_neg_one]; field_simp)
  have hpart : ex363Partition.partMatrix =
      Matrix.of ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] :=
    ex363Partition_partMatrix
  have hV : ∀ r : Fin 6, (ex363Partition.partMatrix *ᵥ vecMatPow k (botGenInverse ex363G)) r =
      ![k 0 ^ 2 * k 1 / k 2 ^ 2, k 0 ^ 2 * k 1 / k 2 ^ 2, k 0 ^ 2 * k 1 / k 2 ^ 2,
        k 0 ^ 2 * k 1 / k 2 ^ 2, k 0 * k 5 / k 2, k 0 * k 5 / k 2] r := by
    intro r
    have hbot0 : vecMatPow k (botGenInverse ex363G) 0 = k 0 ^ 2 * k 1 / k 2 ^ 2 := by
      simp only [vecMatPow_apply, powerLawMonomial_def, botGenInverse_apply, ex363G_inr,
        Fin.prod_univ_six]
      norm_num; field_simp
    have hbot1 : vecMatPow k (botGenInverse ex363G) 1 = k 0 * k 5 / k 2 := by
      simp only [vecMatPow_apply, powerLawMonomial_def, botGenInverse_apply, ex363G_inr,
        Fin.prod_univ_six]
      norm_num; simp only [Real.rpow_neg_one]; field_simp
    fin_cases r <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpart, Matrix.of_apply,
        hbot0, hbot1]; norm_num)
  have hΓ : ex363Network.stoichiometricMatrixRing ℝ =
      Matrix.of ![![-1, 1, 0, 0, -1, 1], ![0, 0, 0, 0, -1, 1], ![2, -1, -1, -1, 1, -1]] :=
    ex363Network_stoichiometricMatrixRing
  have hΓstar : ∀ a b, ex363GammaStar a b =
      (![![0, 0, 0], ![1, -1, 0], ![-1, 0, -1], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0]] :
        Fin 6 → Fin 3 → ℝ) a b := ex363GammaStar_apply
  ext i j
  rw [naturalOuterMatrix_def]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_six, Fin.sum_univ_three,
    hGtop, hV, hΓ, hΓstar, ex363Mnat_apply, ex363Thetas_apply]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Examples `\label{Ex363a}` and `\label{Ex363b}`: `ex363Network` admits no unfolded cusp
bifurcations at any positive equilibrium $(x_0, \kappa_0) \in \mathbb{R}^3_+ \times \mathbb{R}^6_+$,
by Proposition `\label{prop:natural}`(d) applied to the nontrivial $2$-partition
$\{\{1,2,3,4\}, \{5,6\}\}$. -/
theorem ex363_no_unfolded_cusp :
    ∀ x₀ ∈ PosOrthant 3, ∀ k₀ ∈ PosOrthant 6,
      ¬ HasUnfoldedCuspAt (massActionMap ex363Network) (x₀, k₀) :=
  fun _ hx₀ _ hk₀ ↦ prop_natural_d_cusp isFullRankNetwork_ex363 networkFactorsOver_ex363
    (by decide : 6 ≤ 3 + 2 + 1) hx₀ hk₀

end Example363

/-! ## Part 3: Section 2 Example 5 — `(4, 5, 3)` Quadratic Network -/

section Example5

/-- The $4$-species, $5$-reaction mass-action network of Section 2, Example 5:
$\mathfrak{W} \to \mathfrak{X} + \mathfrak{Y}$,
$2\mathfrak{X} \to \mathfrak{W} + \mathfrak{X}$,
$\mathfrak{W} + \mathfrak{Y} \to \mathfrak{W} + \mathfrak{Z}$,
$\mathfrak{Z} \to 2\mathfrak{Z}$,
$\mathfrak{Y} + \mathfrak{Z} \to \mathsf{0}$. -/
def ex5Network : MassActionNetwork (Fin 4) (Fin 10) (Fin 5) ℝ where
  complexMatrix := Matrix.of
    ![![1, 0, 0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 1, 2, 1, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, 0, 1, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1, 1, 2, 1, 0]]
  sourceComplex := ![0, 2, 4, 6, 8]
  targetComplex := ![1, 3, 5, 7, 9]
  rate := fun _ ↦ 1

/-- Exact mass-action ODE vector field for `ex5Network`. -/
theorem ex5_massActionMap_eq (x : Fin 4 → ℝ) (k : Fin 5 → ℝ) :
    massActionMap ex5Network (x, k) =
      ![-k 0 * x 0 + k 1 * x 1 ^ 2,
        k 0 * x 0 - k 1 * x 1 ^ 2,
        k 0 * x 0 - k 2 * x 0 * x 2 - k 4 * x 2 * x 3,
        k 2 * x 0 * x 2 + k 3 * x 3 - k 4 * x 2 * x 3] := by
  rw [massActionMap_eq_mulVec]
  ext i; fin_cases i <;>
    simp [ex5Network, MassActionNetwork.stoichiometricMatrixRing_apply, exponentMatrixReal_def,
      exponentMatrix_def, vecMatPow_apply, powerLawMonomial_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring

/-- `ex5Network` is a quadratic network. -/
theorem isQuadraticNetwork_ex5 : IsQuadraticNetwork ex5Network := by
  rw [isQuadraticNetwork_iff]; intro j; fin_cases j <;> simp [ex5Network, Fin.sum_univ_succ]

/-- Conservation matrix $Z = (1, 1, 0, 0)$ for `ex5Network` ($w + x = K$). -/
def ex5Z : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 0]]

theorem ex5Z_def : ex5Z = Matrix.of ![![1, 1, 0, 0]] := by rfl

@[simp, grind =] theorem ex5Z_apply (i : Fin 1) (j : Fin 4) :
    ex5Z i j = (![![1, 1, 0, 0]] : Fin 1 → Fin 4 → ℝ) i j := by rfl

/-- `ex5Z` is a conservation matrix for `ex5Network`. -/
theorem isConservationMatrix_ex5 : IsConservationMatrix ex5Network ex5Z := by
  rw [isConservationMatrix_iff]
  let Zrows : Fin 1 → Fin 4 → ℝ := fun i j ↦ ex5Z i j
  change LinearIndependent ℝ Zrows ∧
    Submodule.span ℝ (Set.range Zrows) =
      LinearMap.ker (ex5Network.stoichiometricMatrixRing ℝ)ᵀ.mulVecLin
  have hli : LinearIndependent ℝ Zrows := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simpa [Zrows, ex5Z_apply] using congrFun hc 0
  refine ⟨hli, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j; fin_cases j <;>
      simp [Zrows, ex5Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; norm_num
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have h1 : v 0 - v 1 = 0 := by
      have h := congrFun hv 1
      simp [ex5Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have h2 : -v 2 + v 3 = 0 := by
      have h := congrFun hv 2
      simp [ex5Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      linarith
    have h3 : v 3 = 0 := by
      have h := congrFun hv 3
      simp [ex5Network, MassActionNetwork.stoichiometricMatrixRing_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
      norm_num at h
      linarith
    have hv_eq : v = v 0 • Zrows 0 := by
      ext j; fin_cases j <;> simp [Zrows] <;> linarith
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- `ex5Network` has stoichiometric rank $3$. -/
theorem hasRank_ex5 : HasRank ex5Network 3 := by
  have hc := isConservationMatrix_ex5.card_eq
  have hle := stoichiometricRank_le_species ex5Network
  rw [hasRank_def]; omega

/-- The sources of `ex5Network` are not $\mathcal{P}$-independent for the trivial partition
(witnessed by $(1, 0, -1, -1, 1)^\top \in \ker [A \mid \mathbf{1}]^\top$). -/
theorem not_isPIndependentSources_ex5 :
    ¬ IsPIndependentSources ex5Network (trivialReactionPartition 5 (by decide)) := by
  let P := trivialReactionPartition 5 (by decide)
  change ¬ IsPIndependentSources ex5Network P
  rw [isPIndependentSources_iff, sourceRank_add_eq]
  let w : Fin 5 → ℝ := ![1, 0, -1, -1, 1]
  have hw_mem : w ∈ LinearMap.ker (augSourceMatrix ex5Network P)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext (i | k)
    · fin_cases i <;>
        simp [w, augSourceMatrix_def, ex5Network, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · fin_cases k
      simp [w, P, augSourceMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hw_ne : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h 0
  have hker_pos :
      0 < Module.finrank ℝ (LinearMap.ker (augSourceMatrix ex5Network P)ᵀ.mulVecLin) := by
    have hge :
        1 ≤ Module.finrank ℝ (LinearMap.ker (augSourceMatrix ex5Network P)ᵀ.mulVecLin) := by
      simpa [finrank_span_singleton hw_ne] using
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
    omega
  have hrn := (augSourceMatrix ex5Network P)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, Module.finrank_fin_fun] at hrn
  dsimp only [P]
  intro heq
  change (augSourceMatrix ex5Network P).rank = 5 at heq
  omega

/-- The source complex vectors of `ex5Network` are affinely dependent. -/
theorem not_affineIndependent_ex5 :
    ¬ AffineIndependent ℝ (fun j : Fin 5 ↦ fun i : Fin 4 ↦ exponentMatrixReal ex5Network j i) :=
  (not_isPIndependentSources_trivial_iff_not_affineIndependent ex5Network (by decide)).mp
    not_isPIndependentSources_ex5

/-- Section 2 Example 5: `ex5Network` admits no unfolded cusp bifurcations on any positive
stoichiometric compatibility class $S_K = \{(w, x, y, z) \in \mathbb{R}^4_+ \mid w + x = K\}$,
by Corollary `\label{propnnn1}`(ii). -/
theorem ex5_no_unfolded_cusp :
    ∀ x₀ ∈ PosOrthant 4, ∀ k₀ ∈ PosOrthant 5,
      ¬ HasUnfoldedCuspAt (stoichRestrictedMap ex5Network x₀) (0, k₀) :=
  fun _ hx₀ _ hk₀ ↦ propnnn1_ii isQuadraticNetwork_ex5 rfl hasRank_ex5
    not_isPIndependentSources_ex5 hx₀ hk₀

end Example5

end Papers.arxiv_2609_07265
