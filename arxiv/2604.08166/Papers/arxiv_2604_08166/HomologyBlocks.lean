module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2604_08166.ChainReduction
public import Papers.arxiv_2604_08166.PIDStructure

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# `(U | T | R | F)` Block Decomposition and Simplicial Homology Coordinates

This module formalizes under standard Lean axioms the `(U | T | R | F)` basis-block
decomposition of reduced chain complexes over a principal ideal domain `D` in
`arXiv:2604.08166v1` (Section 7, lines 1011–1155):

1. Partitioning the homology-adapted coordinate matrix `M_DH d = (M_HD d)⁻¹` into its four
   column blocks `(U_d | T_d | R_d | F_d)` (`n_U`, `n_T`, `n_R`, `n_F` summing to `n_d`),
   where `U_d` corresponds to unit invariant factors of `D_{d+1}`, `T_d` to nonunit invariant
   factors `a^d_1 ∣ ⋯ ∣ a^d_{n_T}`, `R_d` to nonzero columns of `D_d`, and `F_d` to free
   generators of `H_d`.
2. Coordinate characterization of chains, cycles (`ρ_z = 0`), and boundaries
   (`ρ_b = 0`, `φ_b = 0`, and `τ_b = A_d τ'`), together with `D_d * D_{d+1} = 0`.
3. Explicit `D`-linear homology isomorphism
   `H_d ≃ₗ[D] (∀ i : Fin n_T, D ⧸ (a^d_i)) × (Fin n_F → D)` (and its `DirectSum` version),
   matching `pidBettiNumber D (C.homology d) = n_F`.
4. A concrete, non-degenerate benchmark complex `benchmarkMixedComplex` over `ℤ` simultaneously
   exhibiting all four blocks `n_U > 0`, `n_T > 0`, `n_R > 0`, and `n_F > 0` (`H₁ ≅ ℤ/2ℤ × ℤ`).

## Main declarations

* `Papers.arxiv_2604_08166.ChainReductionData.M_DH`,
  `Papers.arxiv_2604_08166.ChainReductionData.nU`,
  `Papers.arxiv_2604_08166.ChainReductionData.nT`,
  `Papers.arxiv_2604_08166.ChainReductionData.nR`,
  `Papers.arxiv_2604_08166.ChainReductionData.nF`,
  `Papers.arxiv_2604_08166.ChainReductionData.torsionFactors`,
  `Papers.arxiv_2604_08166.ChainReductionData.UBlock`,
  `Papers.arxiv_2604_08166.ChainReductionData.TBlock`,
  `Papers.arxiv_2604_08166.ChainReductionData.RBlock`,
  `Papers.arxiv_2604_08166.ChainReductionData.FBlock`.
* `Papers.arxiv_2604_08166.ChainReductionData.reduced_mul_succ`,
  `Papers.arxiv_2604_08166.ChainReductionData.chain_eq_four_blocks_iff`,
  `Papers.arxiv_2604_08166.ChainReductionData.mem_cycles_iff`,
  `Papers.arxiv_2604_08166.ChainReductionData.mem_boundaries_iff`,
  `Papers.arxiv_2604_08166.ChainReductionData.homologyEquiv`,
  `Papers.arxiv_2604_08166.ChainReductionData.homologyDirectSumEquiv`,
  `Papers.arxiv_2604_08166.ChainReductionData.pidBettiNumber_homology`.
* `Papers.arxiv_2604_08166.benchmarkMixedComplex`: concrete `ℤ`-chain complex simultaneously
  inhabiting nonzero `U`, `T`, `R`, and `F` generator blocks (`H₁ ≅ ℤ/2ℤ × ℤ`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
* `\label{prop:diagonals-product-zero}` (`D_d D_{d+1} = 0`) and lines 1011–1155 ->
  `ChainReductionData.reduced_mul_succ`, `ChainReductionData.nU`, `ChainReductionData.nT`,
  `ChainReductionData.nR`, `ChainReductionData.nF`, `ChainReductionData.UBlock`,
  `ChainReductionData.TBlock`, `ChainReductionData.RBlock`, `ChainReductionData.FBlock`,
  `ChainReductionData.chain_eq_four_blocks_iff`, `ChainReductionData.mem_cycles_iff`,
  `ChainReductionData.mem_boundaries_iff`, `ChainReductionData.homologyEquiv`,
  `ChainReductionData.homologyDirectSumEquiv`, `ChainReductionData.pidBettiNumber_homology`.
-/

@[expose] public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2604_08166

namespace ChainReductionData

section BlockDecomposition

variable {D : Type*} [CommRing D] {C : MatrixChainComplex D} (R : ChainReductionData C)
include R

/-- Inverse change-of-basis matrix `M_DH d = (M_HD d)⁻¹ ∈ GL_{n_d}(D)`. -/
def M_DH (d : ℤ) : GL (Fin (C.dim d)) D :=
  (R.M_HD d)⁻¹

/-- Definitional equation for `ChainReductionData.M_DH`. -/
theorem M_DH_def (d : ℤ) : R.M_DH d = (R.M_HD d)⁻¹ :=
  rfl

/-- `M_HD d * M_DH d = 1`. -/
@[simp]
theorem M_HD_mul_M_DH (d : ℤ) :
    (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
      (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) = 1 := by
  simp [M_DH]

/-- `M_DH d * M_HD d = 1`. -/
@[simp]
theorem M_DH_mul_M_HD (d : ℤ) :
    (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
      (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) = 1 := by
  simp [M_DH]

/-- Reduced boundary matrix `D_d = M_HD (d - 1) * M_d * M_DH d`. -/
noncomputable def reducedBoundary (d : ℤ) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim d)) D :=
  (R.M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) * C.boundary d *
    (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)

/-- Conformable reduced boundary matrix `D'_{d+1}` with rows reindexed to `C.dim d`. -/
noncomputable def reducedBoundarySucc (d : ℤ) : Matrix (Fin (C.dim d)) (Fin (C.dim (d + 1))) D :=
  (R.reducedBoundary (d + 1)).reindex
    (finCongr (by ring_nf : C.dim (d + 1 - 1) = C.dim d)) (Equiv.refl _)

/-- `reducedBoundary d` equals `[0_{n_{d-1} × r_{d+1}} | rectDiagonal (invFactors d)]`. -/
theorem reducedBoundary_eq_zeroPadLeft (d : ℤ) :
    R.reducedBoundary d =
      zeroPadLeft (by have := R.rk_succ_add_rk_le d; omega : C.rk (d + 1) ≤ C.dim d)
        (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (R.invFactors d)) :=
  R.reduced_eq d

/-- `R.reducedBoundarySucc d` equals `M_HD d * C.boundarySucc d * M_DH (d + 1)`. -/
theorem reducedBoundarySucc_eq (d : ℤ) :
    R.reducedBoundarySucc d =
      (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) * C.boundarySucc d *
        (R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) := by
  have hre : d + 1 - 1 = d := by omega
  ext u v
  simp only [reducedBoundarySucc, reducedBoundary, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Equiv.refl_symm]
  rw [MatrixChainComplex.boundarySucc_def]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ congrArg (· * _) ?_
  have he : C.dim (d + 1 - 1) = C.dim d := by rw [hre]
  conv_rhs => rw [← Equiv.sum_comp (finCongr he)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  have hk : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂) (u₀ : Fin (C.dim d₂)) (j₀ : Fin (C.dim d₁)),
      (R.M_HD d₁ : Matrix (Fin (C.dim d₁)) (Fin (C.dim d₁)) D)
          (finCongr (by rw [hd]) u₀) j₀ =
        (R.M_HD d₂ : Matrix (Fin (C.dim d₂)) (Fin (C.dim d₂)) D) u₀
          (finCongr (by rw [hd]) j₀) := by
    rintro d₁ _ rfl u₀ j₀; rfl
  exact hk (d + 1 - 1) d hre u j

/-- The reduced boundary matrices satisfy `D_d * D_{d+1} = 0` in every degree `d : ℤ`. -/
@[simp]
theorem reduced_mul_succ (d : ℤ) :
    R.reducedBoundary d * R.reducedBoundarySucc d = 0 := by
  rw [reducedBoundary, R.reducedBoundarySucc_eq d]
  calc
    ((R.M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
        C.boundary d * (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) *
        ((R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
          C.boundarySucc d *
          (R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D))
        = (R.M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
            (C.boundary d *
              ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
                (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) *
              C.boundarySucc d) *
            (R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) := by
          simp only [Matrix.mul_assoc]
    _ = (R.M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
          (C.boundary d * C.boundarySucc d) *
          (R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) := by
        rw [R.M_DH_mul_M_HD d, Matrix.mul_one]
    _ = 0 := by rw [C.boundary_mul_boundarySucc d, Matrix.mul_zero, Matrix.zero_mul]

/-- Number `n_U(d)` of generators in group `(U)`: unit invariant factors of `D_{d+1}`. -/
noncomputable def nU (d : ℤ) : ℕ :=
  unitPrefixLen (R.invFactors (d + 1))

/-- Number `n_T(d)` of generators in group `(T)`: nonunit invariant factors of `D_{d+1}`. -/
noncomputable def nT (d : ℤ) : ℕ :=
  C.rk (d + 1) - R.nU d

/-- Number `n_R(d)` of generators in group `(R)`: non-cycle generators (`rk d`). -/
noncomputable def nR (d : ℤ) : ℕ :=
  let _ := R
  C.rk d

/-- Definitional equation for `ChainReductionData.nR`. -/
theorem nR_def (d : ℤ) : R.nR d = C.rk d :=
  rfl

/-- Number `n_F(d)` of generators in group `(F)`: free homology classes `n_d - r_{d+1} - r_d`. -/
noncomputable def nF (d : ℤ) : ℕ :=
  let _ := R
  C.dim d - C.rk (d + 1) - C.rk d

/-- Definitional equation for `ChainReductionData.nF`. -/
theorem nF_def (d : ℤ) : R.nF d = C.dim d - C.rk (d + 1) - C.rk d :=
  rfl

/-- `n_U(d) ≤ r_{d+1}`. -/
lemma nU_le_rk_succ (d : ℤ) : R.nU d ≤ C.rk (d + 1) :=
  unitPrefixLen_le (R.invFactors (d + 1))

/-- `n_U(d) + n_T(d) = r_{d+1}`. -/
lemma nU_add_nT (d : ℤ) : R.nU d + R.nT d = C.rk (d + 1) := by
  have := R.nU_le_rk_succ d
  dsimp [nT]
  omega

/-- `n_U(d) + n_T(d) + n_R(d) + n_F(d) = n_d`. -/
lemma nU_add_nT_add_nR_add_nF (d : ℤ) :
    R.nU d + R.nT d + R.nR d + R.nF d = C.dim d := by
  have hsum := R.rk_succ_add_rk_le d
  have hUT := R.nU_add_nT d
  dsimp [nR, nF]
  omega

/-- Nonzero, nonunit invariant factors `a^d_0 ∣ ⋯ ∣ a^d_{n_T - 1}` of `H_d`. -/
noncomputable def torsionFactors (d : ℤ) : Fin (R.nT d) → D :=
  fun i ↦ R.invFactors (d + 1) ⟨R.nU d + i, by
    have := R.nU_add_nT d; omega⟩

/-- Every `R.torsionFactors d i` is nonzero. -/
lemma torsionFactors_ne_zero (d : ℤ) (i : Fin (R.nT d)) : R.torsionFactors d i ≠ 0 :=
  R.invFactors_ne_zero (d + 1) _

/-- Every `R.torsionFactors d i` is a nonunit. -/
lemma torsionFactors_not_isUnit (d : ℤ) (i : Fin (R.nT d)) : ¬ IsUnit (R.torsionFactors d i) := by
  intro hunit
  have hlt := (isUnit_iff_lt_unitPrefixLen (R.invFactors_dvd (d + 1)) _).mp hunit
  dsimp [torsionFactors, nU] at hlt
  omega

/-- `R.torsionFactors d` forms a divisibility chain `i ≤ j → a^d_i ∣ a^d_j`. -/
lemma torsionFactors_dvd (d : ℤ) (i j : Fin (R.nT d)) (hij : i ≤ j) :
    R.torsionFactors d i ∣ R.torsionFactors d j :=
  R.invFactors_dvd (d + 1) _ _ (Fin.le_def.mpr (by dsimp; exact Nat.add_le_add_left hij _))

/-- Diagonal matrix `A_d = diag(a^d_1, …, a^d_{n_T})`. -/
noncomputable def torsionDiag (d : ℤ) : Matrix (Fin (R.nT d)) (Fin (R.nT d)) D :=
  Matrix.diagonal (R.torsionFactors d)

/-- Block `U_d ∈ D^{n_d × n_U}` of `M_DH d` (columns `0 .. n_U - 1`). -/
noncomputable def UBlock (d : ℤ) : Matrix (Fin (C.dim d)) (Fin (R.nU d)) D :=
  Matrix.of fun i j ↦ (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i
    ⟨j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩

/-- Block `T_d ∈ D^{n_d × n_T}` of `M_DH d` (columns `n_U .. n_U + n_T - 1`). -/
noncomputable def TBlock (d : ℤ) : Matrix (Fin (C.dim d)) (Fin (R.nT d)) D :=
  Matrix.of fun i j ↦ (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i
    ⟨R.nU d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩

/-- Block `R_d ∈ D^{n_d × n_R}` of `M_DH d` (columns `n_U + n_T .. n_U + n_T + n_R - 1`). -/
noncomputable def RBlock (d : ℤ) : Matrix (Fin (C.dim d)) (Fin (R.nR d)) D :=
  Matrix.of fun i j ↦ (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i
    ⟨R.nU d + R.nT d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩

/-- Block `F_d ∈ D^{n_d × n_F}` of `M_DH d` (columns `n_U + n_T + n_R .. n_d - 1`). -/
noncomputable def FBlock (d : ℤ) : Matrix (Fin (C.dim d)) (Fin (R.nF d)) D :=
  Matrix.of fun i j ↦ (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i
    ⟨R.nU d + R.nT d + R.nR d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩

/-- Coordinate packing `(υ, τ, ρ, φ) ↦ z^H` assembling the four blocks `(U | T | R | F)`. -/
noncomputable def packCoords (d : ℤ) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D)
    (ρ : Fin (R.nR d) → D) (φ : Fin (R.nF d) → D) : Fin (C.dim d) → D :=
  fun k ↦
    if hk1 : (k : ℕ) < R.nU d then υ ⟨k, hk1⟩
    else if hk2 : (k : ℕ) < R.nU d + R.nT d then τ ⟨(k : ℕ) - R.nU d, by omega⟩
    else if hk3 : (k : ℕ) < R.nU d + R.nT d + R.nR d then
      ρ ⟨(k : ℕ) - (R.nU d + R.nT d), by omega⟩
    else φ ⟨(k : ℕ) - (R.nU d + R.nT d + R.nR d), by
      have := R.nU_add_nT_add_nR_add_nF d; omega⟩

/-- Linear equivalence `(Fin n_U → D) × (Fin n_T → D) × (Fin n_R → D) × (Fin n_F → D) ≃ₗ[D]
(Fin n_d → D)` partitioning the `H`-basis coordinates into `(U | T | R | F)`. -/
noncomputable def fourBlockEquiv (d : ℤ) :
    ((Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nR d) → D) × (Fin (R.nF d) → D)) ≃ₗ[D]
      (Fin (C.dim d) → D) where
  toFun x := R.packCoords d x.1 x.2.1 x.2.2.1 x.2.2.2
  invFun y :=
    (fun j ↦ y ⟨j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩,
     fun j ↦ y ⟨R.nU d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩,
     fun j ↦ y ⟨R.nU d + R.nT d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩,
     fun j ↦ y ⟨R.nU d + R.nT d + R.nR d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩)
  map_add' x₁ x₂ := by
    ext k
    dsimp [packCoords]
    split_ifs <;> rfl
  map_smul' s x := by
    ext k
    dsimp [packCoords]
    split_ifs <;> rfl
  left_inv x := by
    rcases x with ⟨υ, τ, ρ, φ⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · ext j; dsimp [packCoords]; rw [dite_eq_left j.isLt]
    · ext j
      have h1 : ¬ (R.nU d + (j : ℕ) < R.nU d) := by omega
      have h2 : R.nU d + (j : ℕ) < R.nU d + R.nT d := by omega
      dsimp [packCoords]
      rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg τ (Fin.ext (by dsimp; omega))
    · ext j
      have h1 : ¬ (R.nU d + R.nT d + (j : ℕ) < R.nU d) := by omega
      have h2 : ¬ (R.nU d + R.nT d + (j : ℕ) < R.nU d + R.nT d) := by omega
      have h3 : R.nU d + R.nT d + (j : ℕ) < R.nU d + R.nT d + R.nR d := by omega
      dsimp [packCoords]
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
      exact congrArg ρ (Fin.ext (by dsimp; omega))
    · ext j
      have h1 : ¬ (R.nU d + R.nT d + R.nR d + (j : ℕ) < R.nU d) := by omega
      have h2 : ¬ (R.nU d + R.nT d + R.nR d + (j : ℕ) < R.nU d + R.nT d) := by omega
      have h3 : ¬ (R.nU d + R.nT d + R.nR d + (j : ℕ) < R.nU d + R.nT d + R.nR d) := by omega
      dsimp [packCoords]
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
      exact congrArg φ (Fin.ext (by dsimp; omega))
  right_inv y := by
    ext k
    dsimp [packCoords]
    by_cases hk1 : (k : ℕ) < R.nU d
    · rw [dite_eq_left hk1]
    · rw [dite_eq_right hk1]
      by_cases hk2 : (k : ℕ) < R.nU d + R.nT d
      · rw [dite_eq_left hk2]; exact congrArg y (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right hk2]
        by_cases hk3 : (k : ℕ) < R.nU d + R.nT d + R.nR d
        · rw [dite_eq_left hk3]; exact congrArg y (Fin.ext (by dsimp; omega))
        · rw [dite_eq_right hk3]; exact congrArg y (Fin.ext (by dsimp; omega))

/-- Multiplication by `M_DH d` splits into the four block columns
`M_DH d *ᵥ packCoords d υ τ ρ φ = U_d *ᵥ υ + T_d *ᵥ τ + R_d *ᵥ ρ + F_d *ᵥ φ`. -/
theorem M_DH_mulVec_packCoords (d : ℤ) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D)
    (ρ : Fin (R.nR d) → D) (φ : Fin (R.nF d) → D) :
    (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ R.packCoords d υ τ ρ φ =
      R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.RBlock d *ᵥ ρ + R.FBlock d *ᵥ φ := by
  have h1 : R.nU d + (C.dim d - R.nU d) = C.dim d := by
    have := R.nU_add_nT_add_nR_add_nF d; omega
  have h2 : R.nT d + (R.nR d + R.nF d) = C.dim d - R.nU d := by
    have := R.nU_add_nT_add_nR_add_nF d; omega
  have h3 : R.nR d + R.nF d = R.nR d + R.nF d := rfl
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [sum_fin_add_split h1]
  have hsU : (∑ a : Fin (R.nU d),
        (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i ⟨a, by omega⟩ *
          R.packCoords d υ τ ρ φ ⟨a, by omega⟩) =
      ∑ a : Fin (R.nU d), R.UBlock d i a * υ a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [packCoords, UBlock]
    rw [dite_eq_left a.isLt]
  have hrest : (∑ b : Fin (C.dim d - R.nU d),
        (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i ⟨R.nU d + b, by omega⟩ *
          R.packCoords d υ τ ρ φ ⟨R.nU d + b, by omega⟩) =
      (∑ b : Fin (R.nT d), R.TBlock d i b * τ b) +
        ((∑ b : Fin (R.nR d), R.RBlock d i b * ρ b) +
          (∑ b : Fin (R.nF d), R.FBlock d i b * φ b)) := by
    rw [sum_fin_add_split h2, sum_fin_add_split h3]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [packCoords, TBlock]
      have hn1 : ¬ (R.nU d + (a : ℕ) < R.nU d) := by omega
      have h2a : R.nU d + (a : ℕ) < R.nU d + R.nT d := by omega
      rw [dite_eq_right hn1, dite_eq_left h2a]
      exact congrArg₂ (· * ·) rfl (congrArg τ (Fin.ext (by dsimp; omega)))
    · congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [packCoords, RBlock]
        have hn1 : ¬ (R.nU d + (R.nT d + (a : ℕ)) < R.nU d) := by omega
        have hn2 : ¬ (R.nU d + (R.nT d + (a : ℕ)) < R.nU d + R.nT d) := by omega
        have h3a : R.nU d + (R.nT d + (a : ℕ)) < R.nU d + R.nT d + R.nR d := by omega
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3a]
        refine congrArg₂ (· * ·)
          (congrArg ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i)
            (Fin.ext (Nat.add_assoc _ _ _).symm))
          (congrArg ρ (Fin.ext (by dsimp; omega)))
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [packCoords, FBlock]
        have hn1 : ¬ (R.nU d + (R.nT d + (R.nR d + (a : ℕ))) < R.nU d) := by omega
        have hn2' : ¬ (R.nU d + (R.nT d + (R.nR d + (a : ℕ))) < R.nU d + R.nT d) := by omega
        have hn3 : ¬ (R.nU d + (R.nT d + (R.nR d + (a : ℕ))) < R.nU d + R.nT d + R.nR d) := by omega
        rw [dite_eq_right hn1, dite_eq_right hn2', dite_eq_right hn3]
        refine congrArg₂ (· * ·)
          (congrArg ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) i)
            (Fin.ext (by dsimp; omega)))
          (congrArg φ (Fin.ext (by dsimp; omega)))
  rw [hsU, hrest]
  ring

/-- Any `d`-chain `c : Fin (C.dim d) → D` decomposes uniquely as
`c = U_d *ᵥ υ + T_d *ᵥ τ + R_d *ᵥ ρ + F_d *ᵥ φ`. -/
theorem chain_eq_four_blocks_iff (d : ℤ) (c : Fin (C.dim d) → D) :
    (∃ υ τ ρ φ, c = R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.RBlock d *ᵥ ρ + R.FBlock d *ᵥ φ) ∧
    (∀ υ₁ υ₂ τ₁ τ₂ ρ₁ ρ₂ φ₁ φ₂,
      R.UBlock d *ᵥ υ₁ + R.TBlock d *ᵥ τ₁ + R.RBlock d *ᵥ ρ₁ + R.FBlock d *ᵥ φ₁ =
        R.UBlock d *ᵥ υ₂ + R.TBlock d *ᵥ τ₂ + R.RBlock d *ᵥ ρ₂ + R.FBlock d *ᵥ φ₂ →
      υ₁ = υ₂ ∧ τ₁ = τ₂ ∧ ρ₁ = ρ₂ ∧ φ₁ = φ₂) := by
  constructor
  · let y := (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ c
    obtain ⟨⟨υ, τ, ρ, φ⟩, hy⟩ := (R.fourBlockEquiv d).surjective y
    refine ⟨υ, τ, ρ, φ, ?_⟩
    rw [← R.M_DH_mulVec_packCoords, show R.packCoords d υ τ ρ φ = y from hy,
      Matrix.mulVec_mulVec, R.M_DH_mul_M_HD, Matrix.one_mulVec]
  · intro υ₁ υ₂ τ₁ τ₂ ρ₁ ρ₂ φ₁ φ₂ heq
    rw [← R.M_DH_mulVec_packCoords, ← R.M_DH_mulVec_packCoords] at heq
    have hpack : (R.fourBlockEquiv d) (υ₁, τ₁, ρ₁, φ₁) =
        (R.fourBlockEquiv d) (υ₂, τ₂, ρ₂, φ₂) := by
      have h2 := congrArg ((R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ ·) heq
      change R.packCoords d υ₁ τ₁ ρ₁ φ₁ = R.packCoords d υ₂ τ₂ ρ₂ φ₂
      simpa [Matrix.mulVec_mulVec] using h2
    have h4 := (R.fourBlockEquiv d).injective hpack
    exact ⟨congrArg Prod.fst h4, congrArg (Prod.fst ∘ Prod.snd) h4,
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h4,
      congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h4⟩

/-- Change-of-basis `D`-linear equivalence `M_DH d : (Fin n_d → D) ≃ₗ[D] (Fin n_d → D)`
taking `H`-basis coordinates `z^H` to standard simplex coordinates `z^Δ = M_DH d *ᵥ z^H`. -/
noncomputable def equivΔOfH (d : ℤ) : (Fin (C.dim d) → D) ≃ₗ[D] (Fin (C.dim d) → D) :=
  LinearEquiv.ofLinearMap
    (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D).mulVecLin
    (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D).mulVecLin
    (LinearMap.ext fun v ↦ by
      change (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
        ((R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, R.M_DH_mul_M_HD, Matrix.one_mulVec])
    (LinearMap.ext fun v ↦ by
      change (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
        ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, R.M_HD_mul_M_DH, Matrix.one_mulVec])

/-- In `H`-coordinates `z = M_DH d *ᵥ (packCoords d υ τ ρ φ)`, `z` is a `d`-cycle
(`z ∈ Z_d`) if and only if `ρ = 0`. -/
theorem mem_cycles_packCoords_iff [IsDomain D] (d : ℤ) (υ : Fin (R.nU d) → D)
    (τ : Fin (R.nT d) → D) (ρ : Fin (R.nR d) → D) (φ : Fin (R.nF d) → D) :
    ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
      R.packCoords d υ τ ρ φ) ∈ C.cycles d ↔ ρ = 0 := by
  have hker :
      (C.boundary d).mulVecLin ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
        R.packCoords d υ τ ρ φ) = 0 ↔
      R.reducedBoundary d *ᵥ R.packCoords d υ τ ρ φ = 0 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, reducedBoundary]
    constructor
    · intro h
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    · intro h
      have h2 := congrArg ((R.M_DH (d - 1) : Matrix (Fin (C.dim (d - 1)))
        (Fin (C.dim (d - 1))) D) *ᵥ ·) h
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
      have h3 : (R.M_DH (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
          ((R.M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
            C.boundary d * (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) =
          C.boundary d * (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) := by
        simp only [← Matrix.mul_assoc, R.M_DH_mul_M_HD, Matrix.one_mul]
      rw [h3] at h2
      exact h2
  rw [MatrixChainComplex.mem_cycles_ker_iff, ← Matrix.mulVecLin_apply, hker,
    R.reducedBoundary_eq_zeroPadLeft d]
  have hmul (i : Fin (C.dim (d - 1))) :
      (zeroPadLeft (by have := R.rk_succ_add_rk_le d; omega : C.rk (d + 1) ≤ C.dim d)
          (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (R.invFactors d)) *ᵥ
        R.packCoords d υ τ ρ φ) i =
      if hi : (i : ℕ) < C.rk d then R.invFactors d ⟨i, hi⟩ * ρ ⟨i, hi⟩ else 0 := by
    rw [Matrix.mulVec, dotProduct]
    have hadd : C.rk (d + 1) + (C.dim d - C.rk (d + 1)) = C.dim d := by
      have := R.rk_succ_add_rk_le d; omega
    rw [sum_fin_add_split hadd]
    have hs1 : (∑ a : Fin (C.rk (d + 1)),
        zeroPadLeft (by have := R.rk_succ_add_rk_le d; omega : C.rk (d + 1) ≤ C.dim d)
          (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (R.invFactors d))
          i ⟨a, by omega⟩ * R.packCoords d υ τ ρ φ ⟨a, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have hj : ((⟨(a : ℕ), by omega⟩ : Fin (C.dim d)) : ℕ) < C.rk (d + 1) := a.isLt
        rw [zeroPadLeft_apply_lt _ _ i hj, zero_mul]
    rw [hs1, zero_add]
    have htail (b : Fin (C.dim d - C.rk (d + 1))) :
        zeroPadLeft (by have := R.rk_succ_add_rk_le d; omega : C.rk (d + 1) ≤ C.dim d)
            (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (R.invFactors d))
            i ⟨C.rk (d + 1) + b, by omega⟩ *
          R.packCoords d υ τ ρ φ ⟨C.rk (d + 1) + b, by omega⟩ =
        if h : (i : ℕ) = (b : ℕ) ∧ (i : ℕ) < C.rk d then
          R.invFactors d ⟨i, h.2⟩ * R.packCoords d υ τ ρ φ ⟨C.rk (d + 1) + b, by omega⟩
        else 0 := by
      rw [zeroPadLeft_apply_ge _ _ i (j := ⟨C.rk (d + 1) + b, by omega⟩) (by dsimp; omega)]
      by_cases hi : (i : ℕ) < C.rk d
      · by_cases hib : (i : ℕ) = (b : ℕ)
        · have hb : (⟨C.rk (d + 1) + (b : ℕ) - C.rk (d + 1), by omega⟩ :
              Fin (C.dim d - C.rk (d + 1))) = b := Fin.ext (by dsimp; omega)
          rw [dite_eq_left ⟨hib, hi⟩]
          rw [Matrix.rectDiagonal_apply_same _ _ _ i _ (by dsimp; omega) hi]
        · rw [dite_eq_right (fun h ↦ hib h.1),
            Matrix.rectDiagonal_apply_ne _ _ _ (by dsimp; omega), zero_mul]
      · rw [dite_eq_right (fun h ↦ hi h.2),
          Matrix.rectDiagonal_apply_of_ge _ _ _ (Nat.le_of_not_lt hi), zero_mul]
    simp_rw [htail]
    by_cases hi : (i : ℕ) < C.rk d
    · rw [dite_eq_left hi]
      have hbi : (i : ℕ) < C.dim d - C.rk (d + 1) := by
        have := R.rk_succ_add_rk_le d; omega
      rw [Finset.sum_eq_single (⟨i, hbi⟩ : Fin (C.dim d - C.rk (d + 1)))]
      · rw [dite_eq_left ⟨rfl, hi⟩]
        congr 1
        dsimp [packCoords]
        have hUT := R.nU_add_nT d
        have hn1 : ¬ (C.rk (d + 1) + (i : ℕ) < R.nU d) := by omega
        have hn2 : ¬ (C.rk (d + 1) + (i : ℕ) < R.nU d + R.nT d) := by omega
        have h3 : C.rk (d + 1) + (i : ℕ) < R.nU d + R.nT d + R.nR d := by
          dsimp [nR]; omega
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]
        exact congrArg ρ (Fin.ext (by dsimp; omega))
      · intro b _ hb
        rw [dite_eq_right (fun h ↦ hb (Fin.ext h.1.symm))]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hi]
      exact Finset.sum_eq_zero fun b _ ↦ dite_eq_right fun h ↦ hi h.2
  constructor
  · intro hz
    ext j
    have hj_rk : (j : ℕ) < C.rk d := by simpa [nR] using j.isLt
    let j' : Fin (C.rk d) := ⟨j, hj_rk⟩
    have hj := congrFun hz ⟨j, lt_of_lt_of_le hj_rk (C.rk_le_prev d)⟩
    rw [hmul, dite_eq_left hj_rk] at hj
    exact (mul_eq_zero.mp hj).resolve_left (R.invFactors_ne_zero d j')
  · intro hρ
    subst hρ
    ext i
    rw [hmul]
    by_cases hi : (i : ℕ) < C.rk d
    · rw [dite_eq_left hi]; simp
    · rw [dite_eq_right hi]; rfl

/-- Coordinate characterization of `d`-cycles (`Z_d`): `z ∈ C.cycles d` iff
`z = U_d *ᵥ υ + T_d *ᵥ τ + F_d *ᵥ φ`. -/
theorem mem_cycles_iff [IsDomain D] (d : ℤ) (z : Fin (C.dim d) → D) :
    z ∈ C.cycles d ↔ ∃ υ τ φ, z = R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ := by
  constructor
  · intro hz
    obtain ⟨υ, τ, ρ, φ, rfl⟩ := (R.chain_eq_four_blocks_iff d z).1
    rw [← R.M_DH_mulVec_packCoords, R.mem_cycles_packCoords_iff] at hz
    subst hz
    refine ⟨υ, τ, φ, ?_⟩
    rw [Matrix.mulVec_zero, add_zero]
  · rintro ⟨υ, τ, φ, rfl⟩
    rw [show R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ =
        R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.RBlock d *ᵥ 0 + R.FBlock d *ᵥ φ by
      rw [Matrix.mulVec_zero, add_zero], ← R.M_DH_mulVec_packCoords, R.mem_cycles_packCoords_iff]

/-- In `H`-coordinates, `b = M_DH d *ᵥ (packCoords d υ τ ρ φ)` is a `d`-boundary (`b ∈ B_d`)
if and only if `ρ = 0`, `φ = 0`, and `∀ i : Fin n_T, a^d_i ∣ τ i`. -/
theorem mem_boundaries_packCoords_iff (d : ℤ) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D)
    (ρ : Fin (R.nR d) → D) (φ : Fin (R.nF d) → D) :
    ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
      R.packCoords d υ τ ρ φ) ∈ C.boundaries d ↔
      ρ = 0 ∧ φ = 0 ∧ ∀ i : Fin (R.nT d), R.torsionFactors d i ∣ τ i := by
  have hsucc := R.reducedBoundarySucc_eq d
  have heq_range :
      ((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
          R.packCoords d υ τ ρ φ ∈ C.boundaries d) ↔
        ∃ w' : Fin (C.dim (d + 1)) → D,
          R.reducedBoundarySucc d *ᵥ w' = R.packCoords d υ τ ρ φ := by
    rw [MatrixChainComplex.mem_boundaries_range_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨(R.M_HD (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *ᵥ w,
        ?_⟩
      rw [hsucc, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        R.M_DH_mul_M_HD (d + 1), Matrix.mul_one, ← Matrix.mulVec_mulVec,
        hw, Matrix.mulVec_mulVec, R.M_HD_mul_M_DH, Matrix.one_mulVec]
    · rintro ⟨w', hw'⟩
      refine ⟨(R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *ᵥ w',
        ?_⟩
      rw [Matrix.mulVec_mulVec]
      calc
        (C.boundarySucc d *
            (R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D)) *ᵥ w'
            = (((R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
                  (R.M_HD d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) *
                (C.boundarySucc d *
                  (R.M_DH (d + 1) : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D))) *ᵥ
                w' := by
              rw [R.M_DH_mul_M_HD, Matrix.one_mul]
        _ = (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
              (R.reducedBoundarySucc d *ᵥ w') := by
              rw [hsucc, Matrix.mul_assoc _ (C.boundarySucc d) _]
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
              R.packCoords d υ τ ρ φ := by rw [hw']
  rw [heq_range]
  have hcol_pad (w' : Fin (C.dim (d + 1)) → D) (u : Fin (C.dim d)) :
      (R.reducedBoundarySucc d *ᵥ w') u =
        if hu : (u : ℕ) < C.rk (d + 1) then
          R.invFactors (d + 1) ⟨u, hu⟩ *
            w' ⟨C.rk (d + 1 + 1) + u, by have := R.rk_succ_add_rk_le (d + 1); omega⟩
        else 0 := by
    have hdim : C.dim (d + 1 - 1) = C.dim d := by ring_nf
    simp only [Matrix.mulVec, dotProduct, reducedBoundarySucc, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm]
    have hadd : C.rk (d + 1 + 1) + (C.dim (d + 1) - C.rk (d + 1 + 1)) = C.dim (d + 1) := by
      have := R.rk_succ_add_rk_le (d + 1); omega
    rw [sum_fin_add_split hadd]
    simp only [Equiv.refl_apply]
    have hs1 : (∑ a : Fin (C.rk (d + 1 + 1)),
        R.reducedBoundary (d + 1) ((finCongr hdim).symm u) ⟨a, by omega⟩ *
          w' ⟨a, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        have h0 : zeroPadLeft
            (by have := R.rk_succ_add_rk_le (d + 1); omega : C.rk (d + 1 + 1) ≤ C.dim (d + 1))
            (Matrix.rectDiagonal (C.dim (d + 1 - 1)) (C.dim (d + 1) - C.rk (d + 1 + 1))
              (R.invFactors (d + 1)))
            ((finCongr hdim).symm u) ⟨a, by omega⟩ = 0 :=
          zeroPadLeft_apply_lt _ _ _ a.isLt
        rw [R.reducedBoundary_eq_zeroPadLeft (d + 1), h0, zero_mul]
    rw [hs1, zero_add]
    have htail (b : Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) :
        R.reducedBoundary (d + 1) ((finCongr hdim).symm u) ⟨C.rk (d + 1 + 1) + b, by omega⟩ *
          w' ⟨C.rk (d + 1 + 1) + b, by omega⟩ =
        if h : (u : ℕ) = (b : ℕ) ∧ (u : ℕ) < C.rk (d + 1) then
          R.invFactors (d + 1) ⟨u, h.2⟩ * w' ⟨C.rk (d + 1 + 1) + b, by omega⟩
        else 0 := by
      rw [R.reducedBoundary_eq_zeroPadLeft (d + 1),
        zeroPadLeft_apply_ge _ _ _ (j := ⟨C.rk (d + 1 + 1) + b, by omega⟩) (by dsimp; omega)]
      by_cases hu : (u : ℕ) < C.rk (d + 1)
      · by_cases hub : (u : ℕ) = (b : ℕ)
        · rw [dite_eq_left ⟨hub, hu⟩,
            Matrix.rectDiagonal_apply_same _ _ _ _ _ (by simp [hub]) (by simpa using hu)]
          rfl
        · rw [dite_eq_right (fun h ↦ hub h.1),
            Matrix.rectDiagonal_apply_ne _ _ _ (by simp [hub]), zero_mul]
      · rw [dite_eq_right (fun h ↦ hu h.2),
          Matrix.rectDiagonal_apply_of_ge _ _ _ (by simpa using Nat.le_of_not_lt hu), zero_mul]
    simp_rw [htail]
    by_cases hu : (u : ℕ) < C.rk (d + 1)
    · rw [dite_eq_left hu]
      have hbu : (u : ℕ) < C.dim (d + 1) - C.rk (d + 1 + 1) := by
        have := R.rk_succ_add_rk_le (d + 1); omega
      rw [Finset.sum_eq_single (⟨u, hbu⟩ : Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))]
      · rw [dite_eq_left ⟨rfl, hu⟩]
      · intro b _ hb
        rw [dite_eq_right (fun h ↦ hb (Fin.ext h.1.symm))]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hu]
      exact Finset.sum_eq_zero fun b _ ↦ dite_eq_right fun h ↦ hu h.2
  constructor
  · rintro ⟨w', hw'⟩
    refine ⟨?_, ?_, ?_⟩
    · ext j
      have hu := congrFun hw' ⟨R.nU d + R.nT d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩
      rw [hcol_pad, dite_eq_right (by have := R.nU_add_nT d; dsimp; omega)] at hu
      have hcoord : R.packCoords d υ τ ρ φ
          ⟨R.nU d + R.nT d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩ = ρ j := by
        dsimp [packCoords]
        have hn1 : ¬ (R.nU d + R.nT d + (j : ℕ) < R.nU d) := by omega
        have hn2 : ¬ (R.nU d + R.nT d + (j : ℕ) < R.nU d + R.nT d) := by omega
        have h3 : R.nU d + R.nT d + (j : ℕ) < R.nU d + R.nT d + R.nR d := by omega
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3]
        exact congrArg ρ (Fin.ext (by dsimp; omega))
      rw [hcoord] at hu
      exact hu.symm
    · ext j
      have hu := congrFun hw' ⟨R.nU d + R.nT d + R.nR d + j,
        by have := R.nU_add_nT_add_nR_add_nF d; omega⟩
      rw [hcol_pad, dite_eq_right (by have := R.nU_add_nT d; dsimp; omega)] at hu
      have hcoord : R.packCoords d υ τ ρ φ
          ⟨R.nU d + R.nT d + R.nR d + j, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩ = φ j := by
        dsimp [packCoords]
        have hn1 : ¬ (R.nU d + R.nT d + R.nR d + (j : ℕ) < R.nU d) := by omega
        have hn2 : ¬ (R.nU d + R.nT d + R.nR d + (j : ℕ) < R.nU d + R.nT d) := by omega
        have hn3 : ¬ (R.nU d + R.nT d + R.nR d + (j : ℕ) < R.nU d + R.nT d + R.nR d) := by omega
        rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
        exact congrArg φ (Fin.ext (by dsimp; omega))
      rw [hcoord] at hu
      exact hu.symm
    · intro i
      have hu := congrFun hw' ⟨R.nU d + i, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩
      have hlt : R.nU d + (i : ℕ) < C.rk (d + 1) := by have := R.nU_add_nT d; omega
      rw [hcol_pad, dite_eq_left hlt] at hu
      have hcoord : R.packCoords d υ τ ρ φ
          ⟨R.nU d + i, by have := R.nU_add_nT_add_nR_add_nF d; omega⟩ = τ i := by
        dsimp [packCoords]
        have hn1 : ¬ (R.nU d + (i : ℕ) < R.nU d) := by omega
        have h2 : R.nU d + (i : ℕ) < R.nU d + R.nT d := by omega
        rw [dite_eq_right hn1, dite_eq_left h2]
        exact congrArg τ (Fin.ext (by dsimp; omega))
      rw [hcoord] at hu
      exact ⟨_, hu.symm⟩
  · rintro ⟨rfl, rfl, hdvd⟩
    choose q hq using hdvd
    have hunit : ∀ k : Fin (R.nU d), ∃ s : D, R.invFactors (d + 1) ⟨k, by
        have := R.nU_add_nT d; omega⟩ * s = υ k := by
      intro k
      have hk : IsUnit (R.invFactors (d + 1) ⟨k, by have := R.nU_add_nT d; omega⟩) :=
        (isUnit_iff_lt_unitPrefixLen (R.invFactors_dvd (d + 1)) _).mpr k.isLt
      obtain ⟨u, hu⟩ := hk
      exact ⟨↑u⁻¹ * υ k, by
        rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]⟩
    choose s hs using hunit
    refine ⟨fun t : Fin (C.dim (d + 1)) ↦
      if ht1 : C.rk (d + 1 + 1) ≤ (t : ℕ) ∧ (t : ℕ) < C.rk (d + 1 + 1) + R.nU d then
        s ⟨(t : ℕ) - C.rk (d + 1 + 1), by omega⟩
      else if ht2 : C.rk (d + 1 + 1) + R.nU d ≤ (t : ℕ) ∧
          (t : ℕ) < C.rk (d + 1 + 1) + C.rk (d + 1) then
        q ⟨(t : ℕ) - (C.rk (d + 1 + 1) + R.nU d), by have := R.nU_add_nT d; omega⟩
      else 0, ?_⟩
    ext u
    rw [hcol_pad]
    by_cases hu : (u : ℕ) < C.rk (d + 1)
    · rw [dite_eq_left hu]
      by_cases huU : (u : ℕ) < R.nU d
      · have h1 : C.rk (d + 1 + 1) ≤ C.rk (d + 1 + 1) + (u : ℕ) ∧
            C.rk (d + 1 + 1) + (u : ℕ) < C.rk (d + 1 + 1) + R.nU d := ⟨by omega, by omega⟩
        dsimp only
        rw [dite_eq_left h1]
        have hcoord : R.packCoords d υ τ 0 0 u = υ ⟨u, huU⟩ := by
          dsimp [packCoords]; rw [dite_eq_left huU]
        rw [hcoord]
        simpa [Nat.add_sub_cancel_left] using hs ⟨u, huU⟩
      · have h1 : ¬ (C.rk (d + 1 + 1) ≤ C.rk (d + 1 + 1) + (u : ℕ) ∧
            C.rk (d + 1 + 1) + (u : ℕ) < C.rk (d + 1 + 1) + R.nU d) := fun h ↦ huU (by omega)
        have h2 : C.rk (d + 1 + 1) + R.nU d ≤ C.rk (d + 1 + 1) + (u : ℕ) ∧
            C.rk (d + 1 + 1) + (u : ℕ) < C.rk (d + 1 + 1) + C.rk (d + 1) :=
          ⟨by omega, by omega⟩
        dsimp only
        rw [dite_eq_right h1, dite_eq_left h2]
        have hcoord : R.packCoords d υ τ 0 0 u = τ ⟨(u : ℕ) - R.nU d, by
            have := R.nU_add_nT d; omega⟩ := by
          dsimp [packCoords]
          have h2' : (u : ℕ) < R.nU d + R.nT d := by have := R.nU_add_nT d; omega
          rw [dite_eq_right huU, dite_eq_left h2']
        rw [hcoord, hq ⟨(u : ℕ) - R.nU d, by have := R.nU_add_nT d; omega⟩]
        dsimp [torsionFactors]
        refine congrArg₂ (· * ·)
          (congrArg (R.invFactors (d + 1)) (Fin.ext (by dsimp; omega)))
          (congrArg q (Fin.ext (by dsimp; omega)))
    · rw [dite_eq_right hu]
      have hUT := R.nU_add_nT d
      by_cases huR : (u : ℕ) < R.nU d + R.nT d + R.nR d
      · dsimp [packCoords]
        have hn1 : ¬ (u : ℕ) < R.nU d := by omega
        have hn2 : ¬ (u : ℕ) < R.nU d + R.nT d := by omega
        simp [hn1, hn2, huR]
      · dsimp [packCoords]
        have hn1 : ¬ (u : ℕ) < R.nU d := by omega
        have hn2 : ¬ (u : ℕ) < R.nU d + R.nT d := by omega
        simp [hn1, hn2, huR]

/-- Coordinate characterization of `d`-boundaries (`B_d`): `b ∈ C.boundaries d` iff
`b = U_d *ᵥ υ + T_d *ᵥ (A_d *ᵥ τ')` for some `υ : Fin n_U → D` and `τ' : Fin n_T → D`. -/
theorem mem_boundaries_iff (d : ℤ) (b : Fin (C.dim d) → D) :
    b ∈ C.boundaries d ↔
      ∃ υ : Fin (R.nU d) → D, ∃ τ' : Fin (R.nT d) → D,
        b = R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ') := by
  constructor
  · intro hb
    obtain ⟨υ, τ, ρ, φ, rfl⟩ := (R.chain_eq_four_blocks_iff d b).1
    rw [← R.M_DH_mulVec_packCoords, R.mem_boundaries_packCoords_iff] at hb
    rcases hb with ⟨rfl, rfl, hdvd⟩
    choose τ' hτ' using hdvd
    refine ⟨υ, τ', ?_⟩
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero]
    congr 1
    congr 1
    ext i
    rw [torsionDiag, Matrix.mulVec_diagonal]
    exact hτ' i
  · rintro ⟨υ, τ', rfl⟩
    rw [show R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ') =
        R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ') + R.RBlock d *ᵥ 0 +
          R.FBlock d *ᵥ 0 by rw [Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero],
      ← R.M_DH_mulVec_packCoords, R.mem_boundaries_packCoords_iff]
    refine ⟨rfl, rfl, fun i ↦ ?_⟩
    rw [torsionDiag, Matrix.mulVec_diagonal]
    exact dvd_mul_right _ _

/-- **Explicit homology coordinate isomorphism (`H_d ≅ (∀ i, D ⧸ (a^d_i)) × D^{n_F}`)**
induced by the `(U | T | R | F)` reduction basis. -/
noncomputable def homologyEquiv [IsDomain D] (d : ℤ) :
    C.homology d ≃ₗ[D] (∀ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) ×
      (Fin (R.nF d) → D) := by
  let eH : (Fin (C.dim d) → D) ≃ₗ[D]
      (Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nR d) → D) × (Fin (R.nF d) → D) :=
    (R.equivΔOfH d).symm.trans (R.fourBlockEquiv d).symm
  let eZ : C.cycles d ≃ₗ[D] (Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D) :=
    { toFun := fun z ↦ ((eH z.1).1, (eH z.1).2.1, (eH z.1).2.2.2)
      invFun := fun p ↦ ⟨R.equivΔOfH d (R.packCoords d p.1 p.2.1 0 p.2.2),
        (R.mem_cycles_packCoords_iff d p.1 p.2.1 0 p.2.2).mpr rfl⟩
      map_add' := fun z₁ z₂ ↦ by
        ext <;> simp [eH]
      map_smul' := fun s z ↦ by
        ext <;> simp [eH]
      left_inv := fun z ↦ by
        ext1
        have hρ : (eH z.1).2.2.1 = 0 := by
          have hz' := z.2
          have hz_eq : z.1 = (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
              R.packCoords d (eH z.1).1 (eH z.1).2.1 (eH z.1).2.2.1 (eH z.1).2.2.2 := by
            have he := (R.fourBlockEquiv d).apply_symm_apply ((R.equivΔOfH d).symm z.1)
            exact ((R.equivΔOfH d).eq_symm_apply.mp he).symm
          rw [hz_eq, R.mem_cycles_packCoords_iff] at hz'
          exact hz'
        have hpack : R.packCoords d (eH z.1).1 (eH z.1).2.1 0 (eH z.1).2.2.2 =
            (R.equivΔOfH d).symm z.1 := by
          rw [← hρ]
          exact (R.fourBlockEquiv d).apply_symm_apply ((R.equivΔOfH d).symm z.1)
        change R.equivΔOfH d (R.packCoords d (eH z.1).1 (eH z.1).2.1 0 (eH z.1).2.2.2) = z.1
        rw [hpack, LinearEquiv.apply_symm_apply]
      right_inv := fun p ↦ by
        rcases p with ⟨υ, τ, φ⟩
        have hpack : eH (R.equivΔOfH d (R.packCoords d υ τ 0 φ)) = (υ, τ, 0, φ) := by
          dsimp [eH]
          rw [LinearEquiv.symm_apply_apply]
          exact (R.fourBlockEquiv d).symm_apply_apply (υ, τ, 0, φ)
        change ((eH (R.equivΔOfH d (R.packCoords d υ τ 0 φ))).1,
          (eH (R.equivΔOfH d (R.packCoords d υ τ 0 φ))).2.1,
          (eH (R.equivΔOfH d (R.packCoords d υ τ 0 φ))).2.2.2) = (υ, τ, φ)
        rw [hpack] }
  let π : ((Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D)) →ₗ[D]
      (∀ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) × (Fin (R.nF d) → D) :=
    { toFun := fun p ↦
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {R.torsionFactors d i}) (p.2.1 i), p.2.2)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun s x ↦ by
        ext i
        · dsimp; rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
        · simp }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨q, φ⟩
    choose liftQ hliftQ using fun i : Fin (R.nT d) ↦ Ideal.Quotient.mk_surjective (q i)
    refine ⟨(0, liftQ, φ), Prod.ext (funext hliftQ) rfl⟩
  have hker :
      (C.boundaries d).comap (C.cycles d).subtype = LinearMap.ker (π.comp eZ.toLinearMap) := by
    ext z
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    have hz_eq : z.1 = (R.M_DH d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *ᵥ
        R.packCoords d (eZ z).1 (eZ z).2.1 0 (eZ z).2.2 :=
      congrArg (fun x : C.cycles d ↦ x.1) (eZ.symm_apply_apply z).symm
    conv_lhs => rw [hz_eq]
    rw [R.mem_boundaries_packCoords_iff]
    constructor
    · rintro ⟨_, hφ, hdvd⟩
      refine Prod.ext (funext fun i ↦ ?_) hφ
      dsimp [π]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hdvd i
    · intro hp
      refine ⟨rfl, congrArg Prod.snd hp, fun i ↦ ?_⟩
      have hi := congrFun (congrArg Prod.fst hp) i
      dsimp [π] at hi
      rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hi
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    ((π.comp eZ.toLinearMap).quotKerEquivOfSurjective
      (hπ_surj.comp eZ.surjective))

/-- Direct-sum form of the homology isomorphism
`H_d ≃ₗ[D] (Fin n_F → D) × ⨁ i : Fin n_T, D ⧸ (a^d_i)`. -/
noncomputable def homologyDirectSumEquiv [IsDomain D] (d : ℤ) :
    C.homology d ≃ₗ[D]
      (Fin (R.nF d) → D) × (⨁ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) :=
  (R.homologyEquiv d).trans
    ((LinearEquiv.prodComm D _ _).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl D _)
        (DirectSum.linearEquivFunOnFintype D (Fin (R.nT d)) _).symm))

/-- The Betti number of `C.homology d` equals `n_F(d) = n_d - r_{d+1} - r_d`. -/
theorem pidBettiNumber_homology [IsDomain D] (d : ℤ) :
    pidBettiNumber D (C.homology d) = R.nF d :=
  pidBettiNumber_eq_of_decomposition (R.torsionFactors_ne_zero d)
    (R.homologyDirectSumEquiv d)

end BlockDecomposition

end ChainReductionData

/-! ### Concrete benchmark complex exhibiting all four `(U | T | R | F)` blocks -/

/-- Chain dimension function for `benchmarkMixedComplex`: `dim 0 = 1`, `dim 1 = 4`, `dim 2 = 2`,
and `0` elsewhere. -/
def benchDim (d : ℤ) : ℕ :=
  if d = 0 then 1 else if d = 1 then 4 else if d = 2 then 2 else 0

private lemma benchDim_neg1 : benchDim (-1) = 0 := by decide
private lemma benchDim_0 : benchDim 0 = 1 := by decide
private lemma benchDim_1 : benchDim 1 = 4 := by decide
private lemma benchDim_2 : benchDim 2 = 2 := by decide

/-- Boundary matrix function for `benchmarkMixedComplex`:
`M_2 = diag(1, 2, 0, 0)ᵀ` and `M_1 = [[0, 0, 1, 0]]`, and `0` elsewhere. -/
def benchBoundary (d : ℤ) : Matrix (Fin (benchDim (d - 1))) (Fin (benchDim d)) ℤ :=
  if d = 2 then
    Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 2
      else 0
  else if d = 1 then
    Matrix.of fun _ j ↦ if (j : ℕ) = 2 then 1 else 0
  else 0

private lemma benchBoundary_1_apply (i : Fin (benchDim (1 - 1))) (j : Fin (benchDim 1)) :
    benchBoundary 1 i j = if (j : ℕ) = 2 then 1 else 0 := by
  rfl

private lemma benchBoundary_2_apply (i : Fin (benchDim (2 - 1))) (j : Fin (benchDim 2)) :
    benchBoundary 2 i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 2
      else 0 := by
  rfl

private lemma benchBoundary_eq_zero {d : ℤ} (hd1 : d ≠ 1) (hd2 : d ≠ 2) :
    benchBoundary d = 0 := by
  dsimp [benchBoundary]
  rw [ite_eq_right hd2, ite_eq_right hd1]

/-- A concrete `ℤ`-chain complex in degrees `0..2` with `C_2 = ℤ²`, `C_1 = ℤ⁴`, `C_0 = ℤ`,
`M_2 = diag(1, 2, 0, 0)ᵀ` (and `M_1 = [[0, 0, 1, 0]]`), simultaneously exhibiting nonzero
`U`, `T`, `R`, and `F` generator blocks in degree `1` (`n_U = 1`, `n_T = 1` with torsion factor `2`,
`n_R = 1`, `n_F = 1`, so `H_1 ≅ ℤ/2ℤ × ℤ`). -/
def benchmarkMixedComplex : MatrixChainComplex ℤ where
  topDim := 2
  dim := benchDim
  dim_neg d hd := by dsimp [benchDim]; split_ifs <;> omega
  dim_gt d hd := by dsimp [benchDim]; split_ifs <;> omega
  boundary := benchBoundary
  boundary_mul_succ d := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, Matrix.mulVecLin_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    by_cases hd0 : d = 0
    · subst hd0
      exact (finCongr benchDim_neg1 i).elim0
    · by_cases hd1 : d = 1
      · subst hd1
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨2, by decide⟩]
        · have h2 : ((LinearMap.funLeft ℤ ℤ (finCongr (by ring_nf :
              benchDim (1 + 1 - 1) = benchDim 1)).symm) (benchBoundary (1 + 1) *ᵥ v))
                ⟨2, by decide⟩ = 0 := by
            simp only [LinearMap.funLeft_apply, Matrix.mulVec, dotProduct]
            exact Finset.sum_eq_zero fun k _ ↦ by
              change benchBoundary 2 (finCongr (by decide : benchDim (1 + 1 - 1) = benchDim 1)
                ⟨2, by decide⟩) k * v k = 0
              rw [benchBoundary_2_apply]
              simp [finCongr]
          change benchBoundary 1 i ⟨2, by decide⟩ *
              ((LinearMap.funLeft ℤ ℤ (finCongr (by ring_nf :
                benchDim (1 + 1 - 1) = benchDim 1)).symm) (benchBoundary (1 + 1) *ᵥ v))
                ⟨2, by decide⟩ = 0
          rw [h2, mul_zero]
        · intro k _ hk
          have hkne : (k : ℕ) ≠ 2 := fun h ↦ hk (Fin.ext h)
          rw [benchBoundary_1_apply, ite_eq_right hkne, zero_mul]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · by_cases hd2 : d = 2
        · subst hd2
          have h3 : benchBoundary (2 + 1) = 0 := benchBoundary_eq_zero (by omega) (by omega)
          rw [h3, Matrix.zero_mulVec]
          simp
        · rw [benchBoundary_eq_zero hd1 hd2, Matrix.zero_mulVec]
          rfl

/-- `benchmarkMixedComplex` admits a `ChainReductionData` over `ℤ` whose degree-1 homology
has Betti number `n_F(1) = 1`, `n_U(1) = 1`, `n_T(1) = 1`, `n_R(1) = 1`, and torsion invariant
factor ideal `Ideal.span {(2 : ℤ)}`. -/
theorem benchmarkMixedComplex_blocks :
    ∃ R : ChainReductionData benchmarkMixedComplex,
      R.nU 1 = 1 ∧ R.nT 1 = 1 ∧ R.nR 1 = 1 ∧ R.nF 1 = 1 ∧
      pidBettiNumber ℤ (benchmarkMixedComplex.homology 1) = 1 ∧
      ∃ hnt : 0 < R.nT 1,
        Ideal.span {R.torsionFactors 1 ⟨0, hnt⟩} = Ideal.span {(2 : ℤ)} := by
  obtain ⟨R⟩ := exists_chainComplexReduction benchmarkMixedComplex
  have hr2 : benchmarkMixedComplex.rk 2 = 2 := by
    rw [MatrixChainComplex.rk_def]
    change (benchBoundary 2).rank = 2
    let d₂ : Fin 2 → ℤ := ![1, 2]
    have heq : benchBoundary 2 =
        (Matrix.rectDiagonal 4 2 d₂).reindex
          (finCongr (by decide : 4 = benchDim (2 - 1)))
          (finCongr (by decide : 2 = benchDim 2)) := by
      ext i j
      rw [benchBoundary_2_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have hi4 : i < 4 := by simpa [show (2 - 1 : ℤ) = 1 by rfl, benchDim_1] using hi
      have hj2 : j < 2 := by simpa [benchDim_2] using hj
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ (by dsimp [finCongr])
          (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_ne _ _ _ (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_ne _ _ _ (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_same _ _ _ _ _ (by dsimp [finCongr])
          (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (by dsimp [finCongr]; omega)]; rfl
      · rw [Matrix.rectDiagonal_apply_of_ge _ _ _ (by dsimp [finCongr]; omega)]; rfl
    rw [heq, Matrix.rank_reindex, rank_rectDiagonal (by omega) (by omega)
      (fun i ↦ by fin_cases i <;> decide)]
  have hr1 : benchmarkMixedComplex.rk 1 = 1 := by
    rw [MatrixChainComplex.rk_def, Matrix.rank]
    change Module.finrank ℤ (LinearMap.range (benchBoundary 1).mulVecLin) = 1
    have hrange : LinearMap.range (benchBoundary 1).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine ⟨fun k ↦ if (k : ℕ) = 2 then y ⟨0, by decide⟩ else 0, ?_⟩
      ext i
      rcases i with ⟨i, hi⟩
      have hi0 : i = 0 := by
        have h' : i < 1 := by simpa [show (1 - 1 : ℤ) = 0 by rfl, benchDim_0] using hi
        omega
      subst hi0
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (⟨2, by decide⟩ : Fin (benchDim 1))]
      · rw [benchBoundary_1_apply]
        simp
      · intro k _ hk
        have hkne : (k : ℕ) ≠ 2 := fun h ↦ hk (Fin.ext h)
        rw [benchBoundary_1_apply, ite_eq_right hkne, zero_mul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin]
    exact benchDim_0
  let a₀ : Fin 1 → ℤ := ![2]
  have hmemZ (z : Fin (benchmarkMixedComplex.dim 1) → ℤ) :
      z ∈ benchmarkMixedComplex.cycles 1 ↔
        (z : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩ = 0 := by
    rw [MatrixChainComplex.mem_cycles_ker_iff]
    change benchBoundary 1 *ᵥ (z : Fin (benchDim 1) → ℤ) = 0 ↔
      (z : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩ = 0
    constructor
    · intro h
      have h0 := congrFun h ⟨0, by decide⟩
      dsimp only [Matrix.mulVec, dotProduct] at h0
      rw [Finset.sum_eq_single (⟨2, by decide⟩ : Fin (benchDim 1))] at h0
      · rw [benchBoundary_1_apply, ite_eq_left rfl, one_mul] at h0
        exact h0
      · intro k _ hk
        have hkne : (k : ℕ) ≠ 2 := fun h ↦ hk (Fin.ext h)
        rw [benchBoundary_1_apply, ite_eq_right hkne, zero_mul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · intro hz
      ext i
      rcases i with ⟨i, hi⟩
      have hi0 : i = 0 := by
        have h' : i < 1 := by simpa [show (1 - 1 : ℤ) = 0 by rfl, benchDim_0] using hi
        omega
      subst hi0
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (⟨2, by decide⟩ : Fin (benchDim 1))]
      · change benchBoundary 1 ⟨0, hi⟩ ⟨2, by decide⟩ *
          (z : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩ = 0
        rw [hz, mul_zero]
      · intro k _ hk
        have hkne : (k : ℕ) ≠ 2 := fun h ↦ hk (Fin.ext h)
        rw [benchBoundary_1_apply, ite_eq_right hkne, zero_mul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  have hmemB (b : Fin (benchmarkMixedComplex.dim 1) → ℤ) :
      b ∈ benchmarkMixedComplex.boundaries 1 ↔
        (b : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩ = 0 ∧
          2 ∣ (b : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩ ∧
          (b : Fin (benchDim 1) → ℤ) ⟨3, by decide⟩ = 0 := by
    rw [MatrixChainComplex.mem_boundaries_range_iff, MatrixChainComplex.boundarySucc_def]
    change (∃ w : Fin (benchDim 2) → ℤ,
      (benchBoundary 2).reindex (finCongr (by decide : benchDim (1 + 1 - 1) = benchDim 1))
        (Equiv.refl _) *ᵥ w = b) ↔
      (b : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩ = 0 ∧
        2 ∣ (b : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩ ∧
        (b : Fin (benchDim 1) → ℤ) ⟨3, by decide⟩ = 0
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun k _ ↦ by
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨2, by decide⟩ k * w k = 0
          rw [benchBoundary_2_apply]
          simp
      · dsimp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin (benchDim 2))]
        · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change 2 ∣ benchBoundary 2 ⟨1, by decide⟩ ⟨1, by decide⟩ * w ⟨1, by decide⟩
          rw [benchBoundary_2_apply]
          simp [dvd_mul_right]
        · intro k _ hk
          have hkne : (k : ℕ) ≠ 1 := fun h ↦ hk (Fin.ext h)
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨1, by decide⟩ k * w k = 0
          rw [benchBoundary_2_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · dsimp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun k _ ↦ by
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨3, by decide⟩ k * w k = 0
          rw [benchBoundary_2_apply]
          simp
    · rintro ⟨hb2, ⟨q, hq⟩, hb3⟩
      refine ⟨![b ⟨0, by decide⟩, q], ?_⟩
      ext i
      rcases i with ⟨i, hi⟩
      have hi4 : i < 4 := by simpa [benchDim_1] using hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · dsimp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin (benchDim 2))]
        · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨0, by decide⟩ ⟨0, by decide⟩ *
            (![b ⟨0, by decide⟩, q] : Fin 2 → ℤ) 0 = b ⟨0, hi⟩
          rw [benchBoundary_2_apply]
          simp
        · intro k _ hk
          have hkne : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨0, by decide⟩ k * _ = 0
          rw [benchBoundary_2_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · dsimp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin (benchDim 2))]
        · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨1, by decide⟩ ⟨1, by decide⟩ *
            (![b ⟨0, by decide⟩, q] : Fin 2 → ℤ) 1 = b ⟨1, hi⟩
          rw [benchBoundary_2_apply]
          simp [hq]
        · intro k _ hk
          have hkne : (k : ℕ) ≠ 1 := fun h ↦ hk (Fin.ext h)
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨1, by decide⟩ k * _ = 0
          rw [benchBoundary_2_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      · dsimp only [Matrix.mulVec, dotProduct]
        change _ = (b : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩
        rw [hb2]
        exact Finset.sum_eq_zero fun k _ ↦ by
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨2, by decide⟩ k * _ = 0
          rw [benchBoundary_2_apply]
          simp
      · dsimp only [Matrix.mulVec, dotProduct]
        change _ = (b : Fin (benchDim 1) → ℤ) ⟨3, by decide⟩
        rw [hb3]
        exact Finset.sum_eq_zero fun k _ ↦ by
          dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          change benchBoundary 2 ⟨3, by decide⟩ k * _ = 0
          rw [benchBoundary_2_apply]
          simp
  let Φ : benchmarkMixedComplex.cycles 1 →ₗ[ℤ]
      (Fin 1 → ℤ) × (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a₀ j}) :=
    { toFun := fun z ↦
        (fun _ ↦ (z.1 : Fin (benchDim 1) → ℤ) ⟨3, by decide⟩,
         DirectSum.lof ℤ (Fin 1) (fun j : Fin 1 ↦ ℤ ⧸ Ideal.span {a₀ j}) 0
           (Ideal.Quotient.mk (Ideal.span {a₀ 0}) ((z.1 : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩)))
      map_add' := fun z₁ z₂ ↦ by
        ext j
        · rfl
        · change (DirectSum.lof ℤ (Fin 1) (fun j : Fin 1 ↦ ℤ ⧸ Ideal.span {a₀ j}) 0
              (Ideal.Quotient.mk (Ideal.span {a₀ 0})
                ((z₁.1 : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩) +
               Ideal.Quotient.mk (Ideal.span {a₀ 0})
                ((z₂.1 : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩))) j = _
          rw [map_add]
          rfl
      map_smul' := fun c z ↦ by
        ext j
        · rfl
        · change (DirectSum.lof ℤ (Fin 1) (fun j : Fin 1 ↦ ℤ ⧸ Ideal.span {a₀ j}) 0
              (c • Ideal.Quotient.mk (Ideal.span {a₀ 0})
                ((z.1 : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩))) j = _
          rw [map_smul]
          rfl }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨w, q⟩
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q 0)
    let zvec : Fin (benchDim 1) → ℤ := ![0, x, 0, w 0]
    have hz : zvec ∈ benchmarkMixedComplex.cycles 1 := (hmemZ zvec).mpr rfl
    refine ⟨⟨zvec, hz⟩, Prod.ext ?_ ?_⟩
    · ext j; fin_cases j; rfl
    · ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change DirectSum.lof ℤ (Fin 1) (fun j : Fin 1 ↦ ℤ ⧸ Ideal.span {a₀ j}) 0
        (Ideal.Quotient.mk (Ideal.span {a₀ 0}) (zvec ⟨1, by decide⟩)) 0 = q 0
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      exact hx
  have hΦ_ker : (benchmarkMixedComplex.boundaries 1).comap
      (benchmarkMixedComplex.cycles 1).subtype = LinearMap.ker Φ := by
    ext z
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker]
    have hz2 : (z.1 : Fin (benchDim 1) → ℤ) ⟨2, by decide⟩ = 0 := (hmemZ z.1).mp z.2
    rw [hmemB z.1]
    constructor
    · rintro ⟨_, hdvd, hz3⟩
      refine Prod.ext (funext fun _ ↦ hz3) ?_
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change DirectSum.lof ℤ (Fin 1) (fun j : Fin 1 ↦ ℤ ⧸ Ideal.span {a₀ j}) 0
        (Ideal.Quotient.mk (Ideal.span {a₀ 0})
          ((z.1 : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩)) 0 = 0
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      exact hdvd
    · intro h
      refine ⟨hz2, ?_, congrFun (congrArg Prod.fst h) 0⟩
      have h0 := DFunLike.congr_fun (congrArg Prod.snd h) 0
      change DirectSum.lof ℤ (Fin 1) (fun j : Fin 1 ↦ ℤ ⧸ Ideal.span {a₀ j}) 0
        (Ideal.Quotient.mk (Ideal.span {a₀ 0})
          ((z.1 : Fin (benchDim 1) → ℤ) ⟨1, by decide⟩)) 0 = 0 at h0
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at h0
      exact h0
  let eDirect : benchmarkMixedComplex.homology 1 ≃ₗ[ℤ]
      (Fin 1 → ℤ) × (⨁ j : Fin 1, ℤ ⧸ Ideal.span {a₀ j}) :=
    (Submodule.quotEquivOfEq _ _ hΦ_ker).trans (Φ.quotKerEquivOfSurjective hΦ_surj)
  obtain ⟨hF_eq, hT_eq, hassoc⟩ := invariantFactor_decomposition_unique
    (R.torsionFactors_ne_zero 1) (R.torsionFactors_not_isUnit 1) (R.torsionFactors_dvd 1)
    (fun j ↦ by fin_cases j; decide)
    (fun j hu ↦ by
      fin_cases j
      dsimp [a₀] at hu
      rw [Int.isUnit_iff] at hu
      omega)
    (fun i j _ ↦ by rw [Subsingleton.elim i j])
    ((R.homologyDirectSumEquiv 1).symm.trans eDirect)
  have hR_eq : R.nR 1 = 1 := hr1
  have hF_val : R.nF 1 = 1 := hF_eq
  have hT_val : R.nT 1 = 1 := hT_eq
  have hU_val : R.nU 1 = 1 := by
    have hUT := R.nU_add_nT 1
    change R.nU 1 + R.nT 1 = benchmarkMixedComplex.rk 2 at hUT
    rw [hr2, hT_val] at hUT
    omega
  have hBetti : pidBettiNumber ℤ (benchmarkMixedComplex.homology 1) = 1 := by
    rw [R.pidBettiNumber_homology 1, hF_val]
  refine ⟨R, hU_val, hT_val, hR_eq, hF_val, hBetti, by omega, ?_⟩
  have heq_idx := (hassoc ⟨0, by omega⟩).2
  dsimp [a₀] at heq_idx
  simpa using heq_idx

end arxiv_2604_08166

end Papers
