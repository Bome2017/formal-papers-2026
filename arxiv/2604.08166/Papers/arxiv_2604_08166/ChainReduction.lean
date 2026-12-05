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

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2604_08166.SmithNormalFormPID

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# Finite Matrix Chain Complexes and Simultaneous Downward Smith Reduction

This module formalizes under standard Lean axioms finite matrix chain complexes over a
principal ideal domain `D` and the simultaneous downward Smith reduction algorithm of
`arXiv:2604.08166v1`, constructing change-of-basis matrices `M_HD d` and `M_DH d = (M_HD d)⁻¹`
putting every boundary matrix simultaneously into the reduced block form `[0 | D`_d]`.

## Main declarations

* `Papers.arxiv_2604_08166.zeroPadLeft`,
  `Papers.arxiv_2604_08166.MatrixChainComplex`,
  `Papers.arxiv_2604_08166.ChainReductionData`,
  `Papers.arxiv_2604_08166.exists_chainComplexReduction`: downward chain-complex reduction
  over any PID `D`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
* `\label{prop:diagonals-product-zero}` and lines 916–1010 ->
  `MatrixChainComplex`, `ChainReductionData`, `exists_chainComplexReduction`.

## Formalization Notes

* In `\label{prop:diagonals-product-zero}` (`arXiv:2604.08166v1`, line 938),
  `D_d := M_HD_d M_d M_DH_d` is a subscript shorthand for `(M_HD (d - 1)) * M_d * (M_DH d)`,
  matching `M_d ∈ D^{n_{d-1} × n_d}` and the proof on lines 948–1010
  (`M_HD_{d-1} = Q_{d-1}⁻¹ P_{d-1}`, `M_DH_d = P_d⁻¹ Q_d`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_08166

/-! ### Finite matrix chain complexes, downward Smith reduction, and `(U | T | R | F)` homology -/

/-- Horizontal block matrix `[0_{m × p} | B]` of shape `m × n` (`p ≤ n`), whose first `p` columns
vanish and whose remaining `n - p` columns equal `B`. -/
def zeroPadLeft {R : Type*} [Zero R] {m n p : ℕ} (hp : p ≤ n)
    (B : Matrix (Fin m) (Fin (n - p)) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if hj : (j : ℕ) < p then 0 else B i ⟨(j : ℕ) - p, by omega⟩

/-- Definitional equation for `zeroPadLeft`. -/
theorem zeroPadLeft_def {R : Type*} [Zero R] {m n p : ℕ} (hp : p ≤ n)
    (B : Matrix (Fin m) (Fin (n - p)) R) :
    zeroPadLeft hp B =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if hj : (j : ℕ) < p then 0 else B i ⟨(j : ℕ) - p, by omega⟩ :=
  rfl

/-- Leading `p` columns of `zeroPadLeft hp B` vanish. -/
@[simp]
theorem zeroPadLeft_apply_lt {R : Type*} [Zero R] {m n p : ℕ} (hp : p ≤ n)
    (B : Matrix (Fin m) (Fin (n - p)) R) (i : Fin m) {j : Fin n} (hj : (j : ℕ) < p) :
    zeroPadLeft hp B i j = 0 := by
  simp [zeroPadLeft, hj]

/-- Columns `p ≤ j` of `zeroPadLeft hp B` evaluate `B` at `j - p`. -/
@[simp]
theorem zeroPadLeft_apply_ge {R : Type*} [Zero R] {m n p : ℕ} (hp : p ≤ n)
    (B : Matrix (Fin m) (Fin (n - p)) R) (i : Fin m) {j : Fin n} (hj : p ≤ (j : ℕ)) :
    zeroPadLeft hp B i j = B i ⟨(j : ℕ) - p, by omega⟩ := by
  simp [zeroPadLeft, Nat.not_lt.mpr hj]

private lemma rank_zeroPadLeft {R : Type*} [CommSemiring R] {m n p : ℕ} (hp : p ≤ n)
    (B : Matrix (Fin m) (Fin (n - p)) R) :
    (zeroPadLeft hp B).rank = B.rank := by
  have hadd : p + (n - p) = n := by omega
  have hrange : LinearMap.range (zeroPadLeft hp B).mulVecLin = LinearMap.range B.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨fun j ↦ v ⟨p + j, by omega⟩, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_add_split hadd]
      have hs1 : (∑ a : Fin p, zeroPadLeft hp B i ⟨a, by omega⟩ * v ⟨a, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [zeroPadLeft_apply_lt hp B i a.isLt, zero_mul]
      have hs2 : (∑ b : Fin (n - p),
            zeroPadLeft hp B i ⟨p + b, by omega⟩ * v ⟨p + b, by omega⟩) =
          ∑ b : Fin (n - p), B i b * v ⟨p + b, by omega⟩ := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hge : p ≤ p + (b : ℕ) := by omega
        rw [zeroPadLeft_apply_ge hp B i (j := ⟨p + b, by omega⟩) hge]
        congr 2
        ext
        dsimp
        omega
      rw [hs1, zero_add, hs2]
    · rintro ⟨w, rfl⟩
      refine ⟨fun j ↦ if hj : (j : ℕ) < p then 0 else w ⟨(j : ℕ) - p, by omega⟩, ?_⟩
      ext i
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_add_split hadd]
      have hs1 : (∑ a : Fin p, zeroPadLeft hp B i ⟨a, by omega⟩ *
          (if hj : (a : ℕ) < p then 0 else w ⟨(a : ℕ) - p, by omega⟩)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by
          rw [zeroPadLeft_apply_lt hp B i a.isLt, zero_mul]
      have hs2 : (∑ b : Fin (n - p), zeroPadLeft hp B i ⟨p + b, by omega⟩ *
          (if hj : p + (b : ℕ) < p then 0 else w ⟨(p + (b : ℕ)) - p, by omega⟩)) =
          ∑ b : Fin (n - p), B i b * w b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hnot : ¬ (p + (b : ℕ) < p) := by omega
        have hge : p ≤ p + (b : ℕ) := by omega
        rw [zeroPadLeft_apply_ge hp B i (j := ⟨p + b, by omega⟩) hge, dite_eq_right hnot]
        congr 2 <;> ext <;> dsimp <;> omega
      rw [hs1, zero_add, hs2]
  rw [Matrix.rank, Matrix.rank, hrange]

private lemma mul_zeroPadLeft_mul_blockDiag {R : Type*} [Semiring R] {m n p : ℕ}
    (hp : p ≤ n) (hadd : p + (n - p) = n)
    (P : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin (n - p)) R)
    (Q' : Matrix (Fin (n - p)) (Fin (n - p)) R) :
    P * zeroPadLeft hp B * blockDiagMat hadd 1 Q' = zeroPadLeft hp (P * B * Q') := by
  have hright : zeroPadLeft hp B * blockDiagMat hadd 1 Q' = zeroPadLeft hp (B * Q') := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_add_split hadd]
    by_cases hj : (j : ℕ) < p
    · have hs1 : (∑ a : Fin p, zeroPadLeft hp B i ⟨a, by omega⟩ *
          blockDiagMat hadd (1 : Matrix (Fin p) (Fin p) R) Q' ⟨a, by omega⟩ j) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [zeroPadLeft_apply_lt hp B i a.isLt, zero_mul]
      have hs2 : (∑ b : Fin (n - p), zeroPadLeft hp B i ⟨p + b, by omega⟩ *
          blockDiagMat hadd (1 : Matrix (Fin p) (Fin p) R) Q' ⟨p + b, by omega⟩ j) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          have hge : p ≤ p + (b : ℕ) := by omega
          rw [blockDiagMat_apply_ge_lt hadd _ _ (i := ⟨p + b, by omega⟩) hge hj, mul_zero]
      rw [zeroPadLeft_apply_lt hp _ i hj, hs1, hs2, add_zero]
    · have hge : p ≤ (j : ℕ) := Nat.le_of_not_lt hj
      have hs1 : (∑ a : Fin p, zeroPadLeft hp B i ⟨a, by omega⟩ *
          blockDiagMat hadd (1 : Matrix (Fin p) (Fin p) R) Q' ⟨a, by omega⟩ j) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [zeroPadLeft_apply_lt hp B i a.isLt, zero_mul]
      have hs2 : (∑ b : Fin (n - p), zeroPadLeft hp B i ⟨p + b, by omega⟩ *
          blockDiagMat hadd (1 : Matrix (Fin p) (Fin p) R) Q' ⟨p + b, by omega⟩ j) =
          ∑ b : Fin (n - p), B i b * Q' b ⟨(j : ℕ) - p, by omega⟩ := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb_ge : p ≤ p + (b : ℕ) := by omega
        rw [zeroPadLeft_apply_ge hp B i (j := ⟨p + b, by omega⟩) hb_ge,
          blockDiagMat_apply_ge_ge hadd _ _ (i := ⟨p + b, by omega⟩) hb_ge hge]
        refine congrArg₂ (· * ·)
          (congrArg (B i) (Fin.ext (by dsimp; omega)))
          (congrArg₂ Q' (Fin.ext (by dsimp; omega)) rfl)
      rw [zeroPadLeft_apply_ge hp _ i hge, hs1, zero_add, Matrix.mul_apply, hs2]
  rw [Matrix.mul_assoc, hright]
  ext i j
  by_cases hj : (j : ℕ) < p
  · rw [zeroPadLeft_apply_lt hp _ i hj, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [zeroPadLeft_apply_lt hp _ t hj, mul_zero]
  · have hge : p ≤ (j : ℕ) := Nat.le_of_not_lt hj
    rw [zeroPadLeft_apply_ge hp _ i hge, Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [zeroPadLeft_apply_ge hp _ t hge]

private lemma blockDiag_one_mul_zeroPadLeft_rectDiagonal {R : Type*} [Semiring R]
    {m n p r : ℕ} (hp : p ≤ n) (hrm : r + (m - r) = m)
    (M : Matrix (Fin (m - r)) (Fin (m - r)) R) (d : Fin r → R) :
    blockDiagMat hrm 1 M * zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) =
      zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_add_split hrm]
  by_cases hi : (i : ℕ) < r
  · have hs2 : (∑ b : Fin (m - r),
        blockDiagMat hrm (1 : Matrix (Fin r) (Fin r) R) M i ⟨r + b, by omega⟩ *
          zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) ⟨r + b, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hge : r ≤ r + (b : ℕ) := by omega
        rw [blockDiagMat_apply_lt_ge hrm _ _ (j := ⟨r + b, by omega⟩) hi hge, zero_mul]
    have hs1 : (∑ a : Fin r,
        blockDiagMat hrm (1 : Matrix (Fin r) (Fin r) R) M i ⟨a, by omega⟩ *
          zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) ⟨a, by omega⟩ j) =
        zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) i j := by
      rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin r)]
      · rw [blockDiagMat_apply_lt_lt hrm _ _ hi hi, Matrix.one_apply_eq, one_mul]
      · intro a _ ha
        have hne : (⟨i, hi⟩ : Fin r) ≠ a := fun h ↦ ha h.symm
        rw [blockDiagMat_apply_lt_lt hrm _ _ hi a.isLt, Matrix.one_apply_ne hne, zero_mul]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    rw [hs1, hs2, add_zero]
  · have hge : r ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have hrhs : zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) i j = 0 := by
      by_cases hj : (j : ℕ) < p
      · exact zeroPadLeft_apply_lt hp _ i hj
      · rw [zeroPadLeft_apply_ge hp _ i (Nat.le_of_not_lt hj),
          Matrix.rectDiagonal_apply_of_ge m (n - p) d hge]
    have hs1 : (∑ a : Fin r,
        blockDiagMat hrm (1 : Matrix (Fin r) (Fin r) R) M i ⟨a, by omega⟩ *
          zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) ⟨a, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [blockDiagMat_apply_ge_lt hrm _ _ hge a.isLt, zero_mul]
    have hs2 : (∑ b : Fin (m - r),
        blockDiagMat hrm (1 : Matrix (Fin r) (Fin r) R) M i ⟨r + b, by omega⟩ *
          zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d)
            ⟨r + b, by omega⟩ j) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by
        have hb_ge : r ≤ r + (b : ℕ) := by omega
        have h0 : zeroPadLeft hp (Matrix.rectDiagonal m (n - p) d) ⟨r + b, by omega⟩ j = 0 := by
          by_cases hj : (j : ℕ) < p
          · exact zeroPadLeft_apply_lt hp _ _ hj
          · rw [zeroPadLeft_apply_ge hp _ _ (Nat.le_of_not_lt hj),
              Matrix.rectDiagonal_apply_of_ge m (n - p) d hb_ge]
        rw [h0, mul_zero]
    rw [hrhs, hs1, hs2, add_zero]

/-- A finite matrix chain complex over `D` supported in degrees `0 ≤ d ≤ topDim`, representing
`0 = C_{topDim+1} → C_{topDim} → ⋯ → C_d →^{∂_d} C_{d-1} → ⋯ → C_0 → C_{-1} = 0` by
matrices `boundary d : Matrix (Fin (dim (d - 1))) (Fin (dim d)) D` with `∂_d ∘ ∂_{d+1} = 0`. -/
structure MatrixChainComplex (D : Type*) [CommSemiring D] where
  /-- Highest non-negative degree bounding the non-zero chain modules of the complex. -/
  topDim : ℕ
  /-- Basis cardinality `n_d` of the free chain module `C_d ≅ D^{n_d}` in integer degree `d`. -/
  dim : ℤ → ℕ
  /-- Chain modules in negative degrees vanish (`n_d = 0` for `d < 0`). -/
  dim_neg : ∀ d : ℤ, d < 0 → dim d = 0 := by intro d hd; omega
  /-- Chain modules strictly above `topDim` vanish (`n_d = 0` for `topDim < d`). -/
  dim_gt : ∀ d : ℤ, (topDim : ℤ) < d → dim d = 0 := by intro d hd; omega
  /-- Matrix `M_d ∈ D^{n_{d-1} × n_d}` of the boundary operator `∂_d : C_d → C_{d-1}`. -/
  boundary : ∀ d : ℤ, Matrix (Fin (dim (d - 1))) (Fin (dim d)) D
  /-- Chain-complex relation `∂_d ∘ ∂_{d+1} = 0`:
  `(boundary d).mulVecLin.comp (boundary (d + 1)).mulVecLin = 0`. -/
  boundary_mul_succ : ∀ d : ℤ,
    (boundary d).mulVecLin.comp
      ((LinearEquiv.funCongrLeft D D
        (finCongr (by ring_nf : dim (d + 1 - 1) = dim d)).symm).toLinearMap.comp
        (boundary (d + 1)).mulVecLin) = 0

namespace MatrixChainComplex

section ModuleStructure

variable {D : Type*} [CommRing D] (C : MatrixChainComplex D)

/-- Conformable matrix form `M_d * M'_{d+1} = 0` of the chain-complex relation `∂_d ∘ ∂_{d+1} = 0`,
reindexing the row dimension `dim (d + 1 - 1)` of `C.boundary (d + 1)` to `dim d`. -/
def boundarySucc (d : ℤ) : Matrix (Fin (C.dim d)) (Fin (C.dim (d + 1))) D :=
  (C.boundary (d + 1)).reindex (finCongr (by ring_nf : C.dim (d + 1 - 1) = C.dim d)) (Equiv.refl _)

/-- Definitional equation for `MatrixChainComplex.boundarySucc`. -/
theorem boundarySucc_def (d : ℤ) :
    C.boundarySucc d =
      (C.boundary (d + 1)).reindex
        (finCongr (by ring_nf : C.dim (d + 1 - 1) = C.dim d)) (Equiv.refl _) :=
  rfl

/-- Matrix product `C.boundary d * C.boundarySucc d = 0` in every degree `d : ℤ`. -/
@[simp]
theorem boundary_mul_boundarySucc (d : ℤ) : C.boundary d * C.boundarySucc d = 0 := by
  ext i j
  have hcomp := C.boundary_mul_succ d
  have hij := congrFun (congrArg (fun (φ : (Fin (C.dim (d + 1)) → D) →ₗ[D]
      (Fin (C.dim (d - 1)) → D)) ↦ φ (Pi.single j 1)) hcomp) i
  simpa [boundarySucc, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, LinearEquiv.funCongrLeft_apply, finCongr] using hij

/-- Rank `r_d = (C.boundary d).rank` of the `d`-th boundary matrix (over a commutative ring). -/
noncomputable def rk (d : ℤ) : ℕ :=
  (C.boundary d).rank

/-- Definitional equation for `MatrixChainComplex.rk`. -/
theorem rk_def (d : ℤ) : C.rk d = (C.boundary d).rank :=
  rfl

/-- Rank of `C.boundarySucc d` equals `C.rk (d + 1)`. -/
lemma rk_boundarySucc (d : ℤ) : (C.boundarySucc d).rank = C.rk (d + 1) := by
  rw [boundarySucc, Matrix.rank_reindex, rk_def]

/-- Submodule `Z_d = ker M_d ⊆ D^{n_d}` of `d`-cycles in coordinate space. -/
def cycles (d : ℤ) : Submodule D (Fin (C.dim d) → D) :=
  LinearMap.ker (C.boundary d).mulVecLin

/-- Definitional equation for `MatrixChainComplex.cycles`. -/
theorem cycles_def (d : ℤ) : C.cycles d = LinearMap.ker (C.boundary d).mulVecLin :=
  rfl

/-- Membership criterion for `MatrixChainComplex.cycles`:
`z ∈ C.cycles d ↔ C.boundary d *ᵥ z = 0`. -/
@[simp, grind =]
theorem mem_cycles_ker_iff (d : ℤ) (z : Fin (C.dim d) → D) :
    z ∈ C.cycles d ↔ C.boundary d *ᵥ z = 0 := by
  rw [cycles_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Submodule `B_d = range M_{d+1} ⊆ D^{n_d}` of `d`-boundaries in coordinate space. -/
def boundaries (d : ℤ) : Submodule D (Fin (C.dim d) → D) :=
  LinearMap.range (C.boundarySucc d).mulVecLin

/-- Definitional equation for `MatrixChainComplex.boundaries`. -/
theorem boundaries_def (d : ℤ) :
    C.boundaries d = LinearMap.range (C.boundarySucc d).mulVecLin :=
  rfl

/-- Membership criterion for `MatrixChainComplex.boundaries`:
`b ∈ C.boundaries d ↔ ∃ w, C.boundarySucc d *ᵥ w = b`. -/
@[simp, grind =]
theorem mem_boundaries_range_iff (d : ℤ) (b : Fin (C.dim d) → D) :
    b ∈ C.boundaries d ↔ ∃ w : Fin (C.dim (d + 1)) → D, C.boundarySucc d *ᵥ w = b := by
  rw [boundaries_def, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]

/-- Every `d`-boundary is a `d`-cycle (`B_d ≤ Z_d`). -/
theorem boundaries_le_cycles (d : ℤ) : C.boundaries d ≤ C.cycles d := by
  rintro _ ⟨w, rfl⟩
  rw [cycles, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, C.boundary_mul_boundarySucc d, Matrix.zero_mulVec]

/-- The `d`-th homology `D`-module `H_d = Z_d ⧸ B_d` of `C`. -/
abbrev homology (d : ℤ) : Type _ :=
  C.cycles d ⧸ (C.boundaries d).comap (C.cycles d).subtype

/-- Boundary rank `r_d` is bounded by `dim (d - 1)`. -/
lemma rk_le_prev [IsDomain D] (d : ℤ) : C.rk d ≤ C.dim (d - 1) :=
  ((C.boundary d).rank_le_card_height).trans_eq (Fintype.card_fin _)

/-- Boundary rank `r_d` is bounded by `dim d`. -/
lemma rk_le_curr [IsDomain D] (d : ℤ) : C.rk d ≤ C.dim d :=
  (C.boundary d).rank_le_width

/-- Boundary rank `r_d` vanishes for `d ≤ 0`. -/
lemma rk_eq_zero_of_le_zero [IsDomain D] {d : ℤ} (hd : d ≤ 0) : C.rk d = 0 := by
  have hle := C.rk_le_prev d
  have h0 := C.dim_neg (d - 1) (by omega)
  omega

/-- Boundary rank `r_d` vanishes for `topDim < d`. -/
lemma rk_eq_zero_of_gt_topDim [IsDomain D] {d : ℤ} (hd : (C.topDim : ℤ) < d) : C.rk d = 0 := by
  have hle := C.rk_le_curr d
  have h0 := C.dim_gt d hd
  omega

end ModuleStructure

end MatrixChainComplex

/-- Simultaneous downward Smith-normal-form reduction data for a `MatrixChainComplex` over a PID
`D`, bundling the invertible change-of-basis matrices `M_HD d`, the inverse `M_DH d = (M_HD d)⁻¹`,
and the invariant factors `invFactors d : Fin (C.rk d) → D`. -/
structure ChainReductionData {D : Type*} [CommRing D] (C : MatrixChainComplex D) where
  /-- Change-of-basis matrix `M_HD d ∈ GL_{n_d}(D)` from the standard simplex basis `E^Δ_d` to the
  homology-adapted basis `E^H_d`. -/
  M_HD : ∀ d : ℤ, GL (Fin (C.dim d)) D
  /-- Rank inequality `r_{d+1} + r_d ≤ n_d` (`B_d ≤ Z_d` dimension bound) in every degree `d`. -/
  rk_succ_add_rk_le : ∀ d : ℤ, C.rk (d + 1) + C.rk d ≤ C.dim d
  /-- Nonzero Smith invariant factors `d_1, …, d_{r_d}` of the reduced boundary block `D'_d`. -/
  invFactors : ∀ d : ℤ, Fin (C.rk d) → D
  /-- Every invariant factor `invFactors d i` is nonzero. -/
  invFactors_ne_zero : ∀ (d : ℤ) (i : Fin (C.rk d)), invFactors d i ≠ 0
  /-- Invariant factors form a divisibility chain `i ≤ j → invFactors d i ∣ invFactors d j`. -/
  invFactors_dvd : ∀ (d : ℤ) (i j : Fin (C.rk d)), i ≤ j → invFactors d i ∣ invFactors d j
  /-- Reduced block-diagonal equation `(M_HD (d - 1)) * M_d * (M_HD d)⁻¹ = [0 | D'_d]`. -/
  reduced_eq : ∀ d : ℤ,
    (M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) * C.boundary d *
      (↑(M_HD d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) =
      zeroPadLeft (by have := rk_succ_add_rk_le d; omega : C.rk (d + 1) ≤ C.dim d)
        (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (invFactors d))

private lemma rk_succ_le_dim {D : Type*} [CommRing D] [IsDomain D] (C : MatrixChainComplex D)
    (d : ℤ) : C.rk (d + 1) ≤ C.dim d := by
  have h := C.rk_le_prev (d + 1)
  rwa [show d + 1 - 1 = d from by omega] at h

private def glCongr {R : Type*} [Semiring R] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (U : GL (Fin n₁) R) : GL (Fin n₂) R :=
  ⟨(U : Matrix (Fin n₁) (Fin n₁) R).reindex (finCongr h) (finCongr h),
    (↑U⁻¹ : Matrix (Fin n₁) (Fin n₁) R).reindex (finCongr h) (finCongr h),
    by subst h; simp,
    by subst h; simp⟩

private lemma glCongr_coe {R : Type*} [Semiring R] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (U : GL (Fin n₁) R) :
    (glCongr h U : Matrix (Fin n₂) (Fin n₂) R) =
      (U : Matrix (Fin n₁) (Fin n₁) R).reindex (finCongr h) (finCongr h) :=
  rfl

private lemma step_succ_annihilates {D : Type*} [CommRing D] [IsDomain D]
    (C : MatrixChainComplex D) (d : ℤ) (P₀ : ∀ k : ℤ, GL (Fin (C.dim k)) D)
    (Q' : GL (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D)
    (invF : Fin (C.rk (d + 1)) → D) (hne : ∀ i, invF i ≠ 0)
    (hsum : C.rk (d + 1 + 1) + C.rk (d + 1) ≤ C.dim (d + 1))
    (hstep :
      (P₀ (d + 1 - 1) : Matrix (Fin (C.dim (d + 1 - 1))) (Fin (C.dim (d + 1 - 1))) D) *
          C.boundary (d + 1) *
          (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
        blockDiagMat (by have := rk_succ_le_dim C (d + 1); omega :
          C.rk (d + 1 + 1) + (C.dim (d + 1) - C.rk (d + 1 + 1)) = C.dim (d + 1))
          1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
            (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D) =
        zeroPadLeft (rk_succ_le_dim C (d + 1))
          (Matrix.rectDiagonal (C.dim (d + 1 - 1)) (C.dim (d + 1) - C.rk (d + 1 + 1)) invF)) :
    ∀ (i : Fin (C.dim (d - 1))) (j : Fin (C.rk (d + 1))),
      (C.boundary d *
        (↑(P₀ d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) i
        ⟨j, lt_of_lt_of_le j.isLt (rk_succ_le_dim C d)⟩ = 0 := by
  intro i j
  have hre : d + 1 - 1 = d := by omega
  let hadd : C.rk (d + 1 + 1) + (C.dim (d + 1) - C.rk (d + 1 + 1)) = C.dim (d + 1) := by
    have := rk_succ_le_dim C (d + 1); omega
  let N : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim d)) D :=
    C.boundary d * (↑(P₀ d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)
  let D_succ : Matrix (Fin (C.dim d)) (Fin (C.dim (d + 1))) D :=
    zeroPadLeft (rk_succ_le_dim C (d + 1))
      (Matrix.rectDiagonal (C.dim d) (C.dim (d + 1) - C.rk (d + 1 + 1)) invF)
  have hD_succ_eq :
      (P₀ d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) * C.boundarySucc d *
          (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
        blockDiagMat hadd 1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
          (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D) = D_succ := by
    ext u v
    have huv := congrFun (congrFun hstep (finCongr (by rw [hre]) u)) v
    have hlhs : ((P₀ d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) * C.boundarySucc d *
          (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
        blockDiagMat hadd 1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
          (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D)) u v =
        ((P₀ (d + 1 - 1) : Matrix (Fin (C.dim (d + 1 - 1))) (Fin (C.dim (d + 1 - 1))) D) *
            C.boundary (d + 1) *
            (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
          blockDiagMat hadd 1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
            (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D)) (finCongr (by rw [hre]) u) v := by
      simp only [Matrix.mul_apply, MatrixChainComplex.boundarySucc, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      refine congrArg (· * _) (Finset.sum_congr rfl fun k₂ _ ↦ ?_)
      refine congrArg (· * _) ?_
      have he : C.dim (d + 1 - 1) = C.dim d := by rw [hre]
      rw [← Equiv.sum_comp (finCongr he)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      have hk₃ : ∀ (d₁ : ℤ) (hd₁ : d₁ = d) (u₀ : Fin (C.dim d)) (k : Fin (C.dim d₁)),
          (P₀ d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) u₀ (finCongr (by rw [hd₁]) k) =
            (P₀ d₁ : Matrix (Fin (C.dim d₁)) (Fin (C.dim d₁)) D)
              (finCongr (by rw [hd₁]) u₀) k := by
        intro d₁ hd₁ u₀ k
        subst hd₁
        rfl
      exact hk₃ (d + 1 - 1) hre u j
    have hrhs : D_succ u v =
        zeroPadLeft (rk_succ_le_dim C (d + 1))
          (Matrix.rectDiagonal (C.dim (d + 1 - 1)) (C.dim (d + 1) - C.rk (d + 1 + 1)) invF)
          (finCongr (by rw [hre]) u) v := by
      dsimp only [D_succ]
      by_cases hv : (v : ℕ) < C.rk (d + 1 + 1)
      · rw [zeroPadLeft_apply_lt _ _ _ hv, zeroPadLeft_apply_lt _ _ _ hv]
      · have hge : C.rk (d + 1 + 1) ≤ (v : ℕ) := Nat.le_of_not_lt hv
        rw [zeroPadLeft_apply_ge _ _ _ hge, zeroPadLeft_apply_ge _ _ _ hge]
        by_cases hu : (u : ℕ) < C.rk (d + 1)
        · by_cases heq : (u : ℕ) = (v : ℕ) - C.rk (d + 1 + 1)
          · rw [Matrix.rectDiagonal_apply_same _ _ _ u _ heq hu,
              Matrix.rectDiagonal_apply_same _ _ _ (finCongr (by rw [hre]) u) _
                (by simpa using heq) (by simpa using hu)]
            rfl
          · rw [Matrix.rectDiagonal_apply_ne _ _ _ heq,
              Matrix.rectDiagonal_apply_ne _ _ _ (by simpa using heq)]
        · have hu_ge : C.rk (d + 1) ≤ (u : ℕ) := Nat.le_of_not_lt hu
          rw [Matrix.rectDiagonal_apply_of_ge _ _ _ hu_ge,
            Matrix.rectDiagonal_apply_of_ge _ _ _ (by simpa using hu_ge)]
    rw [hlhs, huv, hrhs]
  have hPinvP : (↑(P₀ d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
      (P₀ d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) = 1 := by simp
  have hND : N * D_succ = 0 := by
    rw [← hD_succ_eq]
    calc
      (C.boundary d * (↑(P₀ d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) *
          ((P₀ d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) * C.boundarySucc d *
            (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
            blockDiagMat hadd 1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
              (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D))
          = (C.boundary d *
              ((↑(P₀ d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
                (P₀ d : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)) *
              C.boundarySucc d) *
              (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
              blockDiagMat hadd 1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
                (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D) := by
            simp only [Matrix.mul_assoc]
      _ = (C.boundary d * C.boundarySucc d) *
            (↑(P₀ (d + 1))⁻¹ : Matrix (Fin (C.dim (d + 1))) (Fin (C.dim (d + 1))) D) *
            blockDiagMat hadd 1 (Q' : Matrix (Fin (C.dim (d + 1) - C.rk (d + 1 + 1)))
              (Fin (C.dim (d + 1) - C.rk (d + 1 + 1))) D) := by
            rw [hPinvP, Matrix.mul_one]
      _ = 0 := by rw [C.boundary_mul_boundarySucc d, Matrix.zero_mul, Matrix.zero_mul]
  let col_j : Fin (C.dim (d + 1)) := ⟨C.rk (d + 1 + 1) + j, by omega⟩
  have hentry := congrFun (congrFun hND i) col_j
  simp only [Matrix.zero_apply] at hentry
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, lt_of_lt_of_le j.isLt (rk_succ_le_dim C d)⟩]
    at hentry
  · have hDj : D_succ ⟨j, lt_of_lt_of_le j.isLt (rk_succ_le_dim C d)⟩ col_j = invF j := by
      dsimp only [D_succ]
      rw [zeroPadLeft_apply_ge (rk_succ_le_dim C (d + 1))
          (Matrix.rectDiagonal (C.dim d) (C.dim (d + 1) - C.rk (d + 1 + 1)) invF)
          ⟨j, lt_of_lt_of_le j.isLt (rk_succ_le_dim C d)⟩ (by dsimp [col_j]; omega)]
      exact Matrix.rectDiagonal_apply_same (C.dim d) (C.dim (d + 1) - C.rk (d + 1 + 1)) invF
        ⟨j, lt_of_lt_of_le j.isLt (rk_succ_le_dim C d)⟩
        ⟨(col_j : ℕ) - C.rk (d + 1 + 1), by dsimp [col_j]; omega⟩
        (by dsimp [col_j]; omega) j.isLt
    rw [hDj] at hentry
    exact (mul_eq_zero.mp hentry).resolve_right (hne j)
  · intro t _ ht
    have hDt : D_succ t col_j = 0 := by
      simp only [D_succ, col_j]
      rw [zeroPadLeft_apply_ge _ _ _ (by dsimp; omega),
        Matrix.rectDiagonal_apply_ne _ _ _ (by
          intro heq
          apply ht
          ext
          dsimp at heq ⊢
          omega)]
    rw [hDt, mul_zero]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- **Simultaneous downward Smith reduction of a finite matrix chain complex over a PID.** For
every `C : MatrixChainComplex D` over a principal ideal domain `D`, there exist invertible
change-of-basis matrices `M_HD d ∈ GL (Fin (C.dim d)) D` putting all boundary matrices
simultaneously into the reduced block-diagonal form `[0_{n_{d-1} × r_{d+1}} | D'_d]`. -/
theorem exists_chainComplexReduction {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (C : MatrixChainComplex D) :
    Nonempty (ChainReductionData C) := by
  classical
  have hdown : ∀ s : ℕ, s ≤ C.topDim + 2 →
      ∃ (P : ∀ d : ℤ, GL (Fin (C.dim d)) D)
        (Q' : ∀ d : ℤ, GL (Fin (C.dim d - C.rk (d + 1))) D)
        (invF : ∀ d : ℤ, Fin (C.rk d) → D)
        (hr_sum : ∀ d : ℤ, (C.topDim : ℤ) + 1 - (s : ℤ) < d →
          C.rk (d + 1) + C.rk d ≤ C.dim d),
        (∀ d : ℤ, (C.topDim : ℤ) + 1 - (s : ℤ) < d → ∀ i, invF d i ≠ 0) ∧
        (∀ d : ℤ, (C.topDim : ℤ) + 1 - (s : ℤ) < d →
          ∀ i j, i ≤ j → invF d i ∣ invF d j) ∧
        (∀ d : ℤ, (C.topDim : ℤ) + 1 - (s : ℤ) < d →
          (P (d - 1) : Matrix _ _ D) * C.boundary d * (↑(P d)⁻¹ : Matrix _ _ D) *
            blockDiagMat (by have := rk_succ_le_dim C d; omega :
              C.rk (d + 1) + (C.dim d - C.rk (d + 1)) = C.dim d)
              1 (Q' d : Matrix _ _ D) =
            zeroPadLeft (rk_succ_le_dim C d)
              (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (invF d))) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun d hd ↦ ?_,
        fun d hd i ↦ ?_, fun d hd i ↦ ?_, fun d hd ↦ ?_⟩
      · have hd_gt : (C.topDim : ℤ) < d := by omega
        rw [C.rk_eq_zero_of_gt_topDim (by omega), C.rk_eq_zero_of_gt_topDim hd_gt]
        omega
      · have hr0 : C.rk d = 0 := C.rk_eq_zero_of_gt_topDim (by omega)
        exact (finCongr hr0 i).elim0
      · have hr0 : C.rk d = 0 := C.rk_eq_zero_of_gt_topDim (by omega)
        exact (finCongr hr0 i).elim0
      · have hn0 : C.dim d = 0 := C.dim_gt d (by omega)
        ext i j
        exact (finCongr hn0 j).elim0
    | succ s ih =>
      obtain ⟨P₀, Q'₀, invF₀, hr_sum₀, hne₀, hdvd₀, hPQ₀⟩ := ih (by omega)
      let d₀ : ℤ := (C.topDim : ℤ) + 1 - (s : ℤ)
      have hr_le_d₀ : C.rk (d₀ + 1) ≤ C.dim d₀ := rk_succ_le_dim C d₀
      have hadd_d₀ : C.rk (d₀ + 1) + (C.dim d₀ - C.rk (d₀ + 1)) = C.dim d₀ := by omega
      let N : Matrix (Fin (C.dim (d₀ - 1))) (Fin (C.dim d₀)) D :=
        C.boundary d₀ * (↑(P₀ d₀)⁻¹ : Matrix _ _ D)
      have hN_zero (i : Fin (C.dim (d₀ - 1))) (j : Fin (C.rk (d₀ + 1))) :
          N i ⟨j, lt_of_lt_of_le j.isLt hr_le_d₀⟩ = 0 :=
        step_succ_annihilates C d₀ P₀ (Q'₀ (d₀ + 1)) (invF₀ (d₀ + 1))
          (hne₀ (d₀ + 1) (by omega)) (hr_sum₀ (d₀ + 1) (by omega))
          (hPQ₀ (d₀ + 1) (by omega)) i j
      let N' : Matrix (Fin (C.dim (d₀ - 1))) (Fin (C.dim d₀ - C.rk (d₀ + 1))) D :=
        Matrix.of fun i j ↦ N i ⟨C.rk (d₀ + 1) + j, by omega⟩
      have hN_pad : N = zeroPadLeft hr_le_d₀ N' := by
        ext i j
        by_cases hj : (j : ℕ) < C.rk (d₀ + 1)
        · rw [zeroPadLeft_apply_lt hr_le_d₀ N' i hj]
          exact hN_zero i ⟨j, hj⟩
        · rw [zeroPadLeft_apply_ge hr_le_d₀ N' i (Nat.le_of_not_lt hj)]
          simp only [N', Matrix.of_apply]
          congr 1
          ext
          dsimp
          omega
      have hN'_rank : N'.rank = C.rk d₀ := by
        rw [← rank_zeroPadLeft hr_le_d₀ N', ← hN_pad]
        exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (gl_isUnit_det (P₀ d₀)⁻¹)
      have hr_sum_d₀ : C.rk (d₀ + 1) + C.rk d₀ ≤ C.dim d₀ := by
        have hle := N'.rank_le_width
        rw [hN'_rank] at hle
        omega
      obtain ⟨P_prev, Q'_curr, d_curr₀, hd_curr_ne, hd_curr_dvd, hSNF_N'⟩ :=
        exists_pid_smithNormalForm N'
      let d_curr : Fin (C.rk d₀) → D := d_curr₀ ∘ finCongr hN'_rank.symm
      let P₁ : ∀ d : ℤ, GL (Fin (C.dim d)) D := fun d ↦
        if hd : d = d₀ - 1 then
          glCongr (by rw [hd]) P_prev
        else P₀ d
      let Q'₁ : ∀ d : ℤ, GL (Fin (C.dim d - C.rk (d + 1))) D := fun d ↦
        if hd : d = d₀ then
          glCongr (by rw [hd]) Q'_curr
        else Q'₀ d
      let invF₁ : ∀ d : ℤ, Fin (C.rk d) → D := fun d ↦
        if hd : d = d₀ then
          d_curr ∘ finCongr (by rw [hd])
        else invF₀ d
      have hP₁_ne (d : ℤ) (hd : d ≠ d₀ - 1) : P₁ d = P₀ d := dite_eq_right hd
      have hQ'₁_ne (d : ℤ) (hd : d ≠ d₀) : Q'₁ d = Q'₀ d := dite_eq_right hd
      have hinvF₁_ne (d : ℤ) (hd : d ≠ d₀) : invF₁ d = invF₀ d := dite_eq_right hd
      refine ⟨P₁, Q'₁, invF₁, fun d hd ↦ ?_, fun d hd i ↦ ?_, fun d hd i j hij ↦ ?_,
        fun d hd ↦ ?_⟩
      · by_cases heq : d = d₀
        · exact heq ▸ hr_sum_d₀
        · exact hr_sum₀ d (by omega)
      · by_cases heq : d = d₀
        · subst heq
          have hinv : invF₁ d₀ = d_curr := by
            dsimp [invF₁]
            rw [dite_eq_left rfl]
            rfl
          rw [hinv]
          exact hd_curr_ne _
        · rw [hinvF₁_ne d heq]
          exact hne₀ d (by omega) i
      · by_cases heq : d = d₀
        · subst heq
          have hinv : invF₁ d₀ = d_curr := by
            dsimp [invF₁]
            rw [dite_eq_left rfl]
            rfl
          rw [hinv]
          exact hd_curr_dvd _ _ hij
        · rw [hinvF₁_ne d heq]
          exact hdvd₀ d (by omega) i j hij
      · by_cases heq : d = d₀
        · subst heq
          have hP_prev_eq : P₁ (d₀ - 1) = P_prev := by
            dsimp [P₁]
            rw [dite_eq_left rfl]
            ext u v
            rfl
          have hP_curr_eq : P₁ d₀ = P₀ d₀ := dite_eq_right (by omega)
          have hQ'_eq : Q'₁ d₀ = Q'_curr := by
            dsimp [Q'₁]
            rw [dite_eq_left rfl]
            ext u v
            rfl
          have hinv_eq : invF₁ d₀ = d_curr := by
            dsimp [invF₁]
            rw [dite_eq_left rfl]
            rfl
          rw [hP_prev_eq, hP_curr_eq, hQ'_eq, hinv_eq]
          rw [Matrix.mul_assoc (P_prev : Matrix (Fin (C.dim (d₀ - 1))) (Fin (C.dim (d₀ - 1))) D)
              (C.boundary d₀) (↑(P₀ d₀)⁻¹ : Matrix (Fin (C.dim d₀)) (Fin (C.dim d₀)) D),
            show C.boundary d₀ *
                (↑(P₀ d₀)⁻¹ : Matrix (Fin (C.dim d₀)) (Fin (C.dim d₀)) D) = N from rfl,
            hN_pad, mul_zeroPadLeft_mul_blockDiag hr_le_d₀ hadd_d₀, hSNF_N',
            rectDiagonal_finCongr (C.dim (d₀ - 1)) (C.dim d₀ - C.rk (d₀ + 1))
              hN'_rank.symm d_curr₀]
        · have hd_gt : (C.topDim : ℤ) + 1 - (s : ℤ) < d := by omega
          have hP_prev_eq : P₁ (d - 1) = P₀ (d - 1) := dite_eq_right (by omega)
          have hP_curr_eq : P₁ d = P₀ d := dite_eq_right (by omega)
          have hQ'_eq : Q'₁ d = Q'₀ d := dite_eq_right heq
          have hinv_eq : invF₁ d = invF₀ d := dite_eq_right heq
          rw [hP_prev_eq, hP_curr_eq, hQ'_eq, hinv_eq]
          exact hPQ₀ d hd_gt
  obtain ⟨P, Q', invF, hr_sum, hne, hdvd, hPQ⟩ := hdown (C.topDim + 2) le_rfl
  have hQ'_add (d : ℤ) : C.rk (d + 1) + (C.dim d - C.rk (d + 1)) = C.dim d := by
    have := rk_succ_le_dim C d
    omega
  let M_HD : ∀ d : ℤ, GL (Fin (C.dim d)) D := fun d ↦
    (blockDiagGL (hQ'_add d) 1 (Q' d))⁻¹ * P d
  have hrank_sum_all (d : ℤ) : C.rk (d + 1) + C.rk d ≤ C.dim d := by
    by_cases hd : d < 0
    · have h0 : C.rk d = 0 := C.rk_eq_zero_of_le_zero (by omega)
      rw [h0, add_zero]
      exact rk_succ_le_dim C d
    · exact hr_sum d (by omega)
  have hne_all (d : ℤ) (i : Fin (C.rk d)) : invF d i ≠ 0 := by
    by_cases hd : d ≤ 0
    · exact (finCongr (C.rk_eq_zero_of_le_zero hd) i).elim0
    · exact hne d (by omega) i
  have hdvd_all (d : ℤ) (i j : Fin (C.rk d)) (hij : i ≤ j) : invF d i ∣ invF d j := by
    by_cases hd : d ≤ 0
    · exact (finCongr (C.rk_eq_zero_of_le_zero hd) i).elim0
    · exact hdvd d (by omega) i j hij
  have hred_all (d : ℤ) :
      (M_HD (d - 1) : Matrix _ _ D) * C.boundary d * (↑(M_HD d)⁻¹ : Matrix _ _ D) =
        zeroPadLeft (by have := hrank_sum_all d; omega : C.rk (d + 1) ≤ C.dim d)
          (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (invF d)) := by
    by_cases hd : d ≤ 0
    · have hdneg : d - 1 < 0 := by omega
      have h0 : C.dim (d - 1) = 0 := C.dim_neg (d - 1) hdneg
      ext i j
      exact (finCongr h0 i).elim0
    · have hstep := hPQ d (by omega)
      have hQ'_inv_mul :
          (↑(M_HD d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) =
            (↑(P d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
              blockDiagMat (hQ'_add d) 1
                (Q' d : Matrix (Fin (C.dim d - C.rk (d + 1)))
                  (Fin (C.dim d - C.rk (d + 1))) D) := by
        simp only [M_HD, mul_inv_rev, inv_inv, Units.val_mul, blockDiagGL_coe, Units.val_one]
      have hM_prev :
          (M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) =
            blockDiagMat (hQ'_add (d - 1)) 1
              (↑(Q' (d - 1))⁻¹ : Matrix (Fin (C.dim (d - 1) - C.rk (d - 1 + 1)))
                (Fin (C.dim (d - 1) - C.rk (d - 1 + 1))) D) *
              (P (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) := by
        simp only [M_HD, Units.val_mul, blockDiagGL_inv_coe, Units.val_one, inv_one]
      have hsum_prev := hrank_sum_all (d - 1)
      have hr_prev : C.rk d ≤ C.dim (d - 1) := by
        have h1 : C.rk (d - 1 + 1) = C.rk d := by congr 1; omega
        omega
      have hadd_prev : C.rk d + (C.dim (d - 1) - C.rk d) = C.dim (d - 1) := by omega
      have hdim : C.rk (d - 1 + 1) = C.rk d := by congr 1; omega
      let M_tail : Matrix (Fin (C.dim (d - 1) - C.rk d)) (Fin (C.dim (d - 1) - C.rk d)) D :=
        (glCongr (by rw [hdim]) (Q' (d - 1))⁻¹ :
          Matrix (Fin (C.dim (d - 1) - C.rk d)) (Fin (C.dim (d - 1) - C.rk d)) D)
      have hbd :
          blockDiagMat (hQ'_add (d - 1)) 1
              (↑(Q' (d - 1))⁻¹ : Matrix (Fin (C.dim (d - 1) - C.rk (d - 1 + 1)))
                (Fin (C.dim (d - 1) - C.rk (d - 1 + 1))) D) =
            blockDiagMat hadd_prev 1 M_tail := by
        ext u v
        by_cases hu : (u : ℕ) < C.rk (d - 1 + 1) <;>
          by_cases hv : (v : ℕ) < C.rk (d - 1 + 1)
        · have hu' : (u : ℕ) < C.rk d := hdim ▸ hu
          have hv' : (v : ℕ) < C.rk d := hdim ▸ hv
          rw [blockDiagMat_apply_lt_lt _ _ _ hu hv, blockDiagMat_apply_lt_lt _ _ _ hu' hv']
          simp only [Matrix.one_apply, Fin.ext_iff]
        · have hu' : (u : ℕ) < C.rk d := hdim ▸ hu
          have hv' : C.rk d ≤ (v : ℕ) := Nat.le_of_not_lt fun h ↦ hv (hdim ▸ h)
          rw [blockDiagMat_apply_lt_ge _ _ _ hu (Nat.le_of_not_lt hv),
            blockDiagMat_apply_lt_ge _ _ _ hu' hv']
        · have hu' : C.rk d ≤ (u : ℕ) := Nat.le_of_not_lt fun h ↦ hu (hdim ▸ h)
          have hv' : (v : ℕ) < C.rk d := hdim ▸ hv
          rw [blockDiagMat_apply_ge_lt _ _ _ (Nat.le_of_not_lt hu) hv,
            blockDiagMat_apply_ge_lt _ _ _ hu' hv']
        · have hu' : C.rk d ≤ (u : ℕ) := Nat.le_of_not_lt fun h ↦ hu (hdim ▸ h)
          have hv' : C.rk d ≤ (v : ℕ) := Nat.le_of_not_lt fun h ↦ hv (hdim ▸ h)
          rw [blockDiagMat_apply_ge_ge _ _ _ (Nat.le_of_not_lt hu) (Nat.le_of_not_lt hv),
            blockDiagMat_apply_ge_ge _ _ _ hu' hv']
          simp only [M_tail, glCongr_coe, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
          refine congrArg₂ (↑(Q' (d - 1))⁻¹ :
            Matrix (Fin (C.dim (d - 1) - C.rk (d - 1 + 1)))
              (Fin (C.dim (d - 1) - C.rk (d - 1 + 1))) D) ?_ ?_ <;>
            exact Fin.ext (by dsimp; omega)
      calc
        (M_HD (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
            C.boundary d *
            (↑(M_HD d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D)
            = blockDiagMat (hQ'_add (d - 1)) 1
                (↑(Q' (d - 1))⁻¹ : Matrix (Fin (C.dim (d - 1) - C.rk (d - 1 + 1)))
                  (Fin (C.dim (d - 1) - C.rk (d - 1 + 1))) D) *
                ((P (d - 1) : Matrix (Fin (C.dim (d - 1))) (Fin (C.dim (d - 1))) D) *
                  C.boundary d *
                  (↑(P d)⁻¹ : Matrix (Fin (C.dim d)) (Fin (C.dim d)) D) *
                  blockDiagMat (hQ'_add d) 1
                    (Q' d : Matrix (Fin (C.dim d - C.rk (d + 1)))
                      (Fin (C.dim d - C.rk (d + 1))) D)) := by
                rw [hM_prev, hQ'_inv_mul]
                simp only [Matrix.mul_assoc]
        _ = blockDiagMat hadd_prev 1 M_tail *
              zeroPadLeft (rk_succ_le_dim C d)
                (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (invF d)) := by
              rw [hbd, hstep]
        _ = zeroPadLeft _
              (Matrix.rectDiagonal (C.dim (d - 1)) (C.dim d - C.rk (d + 1)) (invF d)) :=
            blockDiag_one_mul_zeroPadLeft_rectDiagonal (rk_succ_le_dim C d) hadd_prev _ (invF d)
  exact ⟨⟨M_HD, hrank_sum_all, invF, hne_all, hdvd_all, hred_all⟩⟩

end arxiv_2604_08166

end Papers
