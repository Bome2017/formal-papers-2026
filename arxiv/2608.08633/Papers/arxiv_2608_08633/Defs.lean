module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Polemitis, Nicholas Christakis,
   Dimitris Drikakis, "Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in
   Coarse Upwind Finite-Volume Prediction", arXiv:2608.08633, https://arxiv.org/abs/2608.08633.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Tactic

/-!
# Core Definitions and Algebraic API for Coarse Upwind Finite-Volume Prediction

Shared operators, matrix representations, and algebraic identities for the periodic scalar upwind
hierarchy of Polemitis, Christakis, and Drikakis (`arXiv:2608.08633`), inside
`namespace Papers.arxiv_2608_08633`.

## Main declarations

- `parentAvgMatrix`, `parentAvg`: coarse restriction $R : \mathbb{R}^{Pr} \to \mathbb{R}^P$.
- `fineShiftMatrix`, `fineShift`: downstream cyclic shift $S$ on fine cells.
- `upwindMatrix`, `upwindOp`: first-order upwind operator $A_\lambda = (1-\lambda)I + \lambda S$.
- `obsMatrix`, `obsMap`: finite-horizon observation matrix $\mathcal{O}_L$.
- `periodicDiffMatrix`, `periodicDiff`: periodic flux divergence
  $B : \mathbb{R}^P \to \mathbb{R}^P$.
- `anchorDropMatrix`, `anchorDrop`, `anchorLift`: coordinate-dropping map $J$ deleting the
  $0$-th component and zero-sum inverse lift.
- `outflowFlux`: right-face flux $\Phi_{K,t} = \lambda (A_\lambda^t x)_{K,r-1}$.
- `parentShiftMatrix`, `parentShift`: parent-level cyclic shift $\Pi_P$.
- `collarToQueueMatrix`: lower-triangular collar-to-queue map $T_q$.
- `meanProjMatrix`, `meanProj`, `spatialMean`, `decayRate`: fine-grid spatial mean projection $P_0$
  and Fourier contraction rate $\rho_N$.
- `obsGramian`, `effectiveRank`: finite-horizon observability Gramian $W_L$ and numerical effective
  rank $\mathrm{rank}_\tau(\mathcal{O}_L)$.

## Source correspondence

- `sn-article.tex`, Sections 2–6.

## Formalization Notes

None for the core definitions; see `README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2608_08633

open scoped Matrix RealInnerProductSpace

section FineGridOperators

/-- Parent-average restriction matrix $R \in \mathbb{R}^{P \times Pr}$ mapping fine cell values
indexed via `Fin (P * r)` (corresponding to $(K, j)$ via `finProdFinEquiv`) to parent averages
$(R x)_K = r^{-1} \sum_{j=0}^{r-1} x_{K,j}$. -/
noncomputable def parentAvgMatrix (P r : ℕ) : Matrix (Fin P) (Fin (P * r)) ℝ :=
  Matrix.of fun K idx ↦
    if (finProdFinEquiv.symm idx).1 = K then (r : ℝ)⁻¹ else 0

/-- Definitional unfolding of `parentAvgMatrix`. -/
theorem parentAvgMatrix_def (P r : ℕ) :
    parentAvgMatrix P r = Matrix.of fun K idx ↦
      if (finProdFinEquiv.symm idx).1 = K then (r : ℝ)⁻¹ else 0 := rfl

/-- Entrywise formula for `parentAvgMatrix`. -/
@[simp, grind =]
theorem parentAvgMatrix_apply (P r : ℕ) (K : Fin P) (idx : Fin (P * r)) :
    parentAvgMatrix P r K idx =
      if (finProdFinEquiv.symm idx).1 = K then (r : ℝ)⁻¹ else 0 := rfl

/-- Parent-average restriction linear map $R : \mathbb{R}^{Pr} \to \mathbb{R}^P$. -/
noncomputable def parentAvg (P r : ℕ) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  Matrix.toEuclideanLin (parentAvgMatrix P r)

/-- Definitional unfolding of `parentAvg`. -/
theorem parentAvg_def (P r : ℕ) :
    parentAvg P r = Matrix.toEuclideanLin (parentAvgMatrix P r) := rfl

/-- Coordinatewise action of `parentAvg`. -/
@[simp, grind =]
theorem parentAvg_apply (P r : ℕ) (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) :
    (parentAvg P r x).ofLp K = (r : ℝ)⁻¹ * ∑ j : Fin r, x.ofLp (finProdFinEquiv (K, j)) := by
  have hr_sum :
      ∑ idx : Fin (P * r), parentAvgMatrix P r K idx * x.ofLp idx =
        ∑ p : Fin P × Fin r,
          (if p.1 = K then (r : ℝ)⁻¹ else 0) * x.ofLp (finProdFinEquiv p) := by
    refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_).symm
    rw [parentAvgMatrix_apply, Equiv.symm_apply_apply]
  change (parentAvgMatrix P r *ᵥ x.ofLp) K = _
  rw [Matrix.mulVec, dotProduct, hr_sum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single K]
  · simp [Finset.mul_sum]
  · intro K' _ hK'
    simp [hK']
  · intro hm; exact absurd (Finset.mem_univ K) hm

/-- Cyclic index predecessor on `Fin N`, equal to `idx - 1`. -/
def finePred {N : ℕ} [NeZero N] (idx : Fin N) : Fin N := idx - 1

/-- Definitional unfolding of `finePred`. -/
theorem finePred_def {N : ℕ} [NeZero N] (idx : Fin N) : finePred idx = idx - 1 := rfl

/-- Cyclic predecessor in `Fin (P * r)` equals shifting `(K, j)` downstream by one cell:
`(K, j - 1)` when `j.1 ≥ 1`, and `(K - 1, r - 1)` when `j.1 = 0`. -/
theorem finePred_finProdFinEquiv {P r : ℕ} [NeZero P] [NeZero r] (K : Fin P) (j : Fin r) :
    finePred (finProdFinEquiv (K, j)) =
      if 0 < (j : ℕ) then
        finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩)
      else
        finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩) := by
  have hP : 0 < P := NeZero.pos P
  have hr : 0 < r := NeZero.pos r
  have hN : 0 < P * r := Nat.mul_pos hP hr
  have hadd :
      (if 0 < (j : ℕ) then
        finProdFinEquiv (K, (⟨j.1 - 1, by omega⟩ : Fin r))
      else
        finProdFinEquiv (K - 1, (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r))) + 1 =
        finProdFinEquiv (K, j) := by
    apply Fin.ext
    split_ifs with hj
    · rw [Fin.val_add, Fin.val_one' (n := P * r)]
      change (j.1 - 1 + r * K.1 + 1 % (P * r)) % (P * r) = j.1 + r * K.1
      have hj_sub : j.1 - 1 + 1 = j.1 := Nat.sub_add_cancel hj
      have hlt_sum : j.1 + r * K.1 < P * r := by
        have hK_le : K.1 + 1 ≤ P := K.isLt
        calc j.1 + r * K.1 < r + r * K.1 := Nat.add_lt_add_right j.isLt _
          _ = r * (K.1 + 1) := by ring
          _ ≤ r * P := Nat.mul_le_mul_left r hK_le
          _ = P * r := mul_comm r P
      have hNgt : 1 < P * r := by omega
      rw [Nat.mod_eq_of_lt hNgt]
      have heq : j.1 - 1 + r * K.1 + 1 = j.1 + r * K.1 := by omega
      rw [heq, Nat.mod_eq_of_lt hlt_sum]
    · rw [Fin.val_add, Fin.val_one' (n := P * r)]
      change (r - 1 + r * ((K - 1 : Fin P) : ℕ) + 1 % (P * r)) % (P * r) = j.1 + r * K.1
      have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hj
      rw [hj0, zero_add]
      rcases Nat.eq_zero_or_pos K.1 with hK0 | hKpos
      · have hK_eq : K = 0 := Fin.ext hK0
        subst hK_eq
        have hKpred : ((0 - 1 : Fin P) : ℕ) = P - 1 := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP) with hP1 | hPgt
          · have hlt := (0 - 1 : Fin P).isLt; omega
          · rw [zero_sub, Fin.val_neg', Fin.val_one' (n := P), Nat.mod_eq_of_lt hPgt]
            exact Nat.mod_eq_of_lt (Nat.sub_lt hP Nat.one_pos)
        rw [hKpred, Fin.val_zero, mul_zero]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hNgt
        · have hPr1 : P * r = 1 := hN1.symm
          have hP1 : P = 1 := by nlinarith
          have hr1 : r = 1 := by nlinarith
          simp [hP1, hr1]
        · rw [Nat.mod_eq_of_lt hNgt]
          have hsum : (r - 1) + r * (P - 1) + 1 = P * r := by
            calc (r - 1) + r * (P - 1) + 1
                = ((r - 1) + 1) + r * (P - 1) := by ring
              _ = r + r * (P - 1) := by rw [Nat.sub_add_cancel hr]
              _ = r * (1 + (P - 1)) := by ring
              _ = r * P := by rw [add_comm 1 (P - 1), Nat.sub_add_cancel hP]
              _ = P * r := mul_comm r P
          rw [hsum, Nat.mod_self]
      · have hKpred : ((K - 1 : Fin P) : ℕ) = K.1 - 1 :=
          Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (Nat.ne_of_gt hKpos))
        rw [hKpred]
        have hNgt : 1 < P * r := by
          have : 2 ≤ P := by omega
          nlinarith
        rw [Nat.mod_eq_of_lt hNgt]
        have hsum : (r - 1) + r * (K.1 - 1) + 1 = r * K.1 := by
          calc (r - 1) + r * (K.1 - 1) + 1
              = ((r - 1) + 1) + r * (K.1 - 1) := by ring
            _ = r + r * (K.1 - 1) := by rw [Nat.sub_add_cancel hr]
            _ = r * (1 + (K.1 - 1)) := by ring
            _ = r * K.1 := by rw [add_comm 1 (K.1 - 1), Nat.sub_add_cancel hKpos]
        have hlt : r * K.1 < P * r := by
          calc r * K.1 < r * P := Nat.mul_lt_mul_of_pos_left K.isLt hr
            _ = P * r := mul_comm r P
        rw [hsum, Nat.mod_eq_of_lt hlt]
  rw [finePred_def]
  exact (eq_sub_of_add_eq hadd).symm

/-- Downstream cyclic shift matrix $S \in \mathbb{R}^{N \times N}$ with `(S x)_i = x_{i-1}`
modulo `N` (specifically `Matrix.rowCirculant (Pi.single (-1 : Fin N) (1 : ℝ))`). -/
noncomputable def fineShiftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (Pi.single (-1) 1)

/-- Definitional unfolding of `fineShiftMatrix`. -/
theorem fineShiftMatrix_def (N : ℕ) [NeZero N] :
    fineShiftMatrix N = Matrix.rowCirculant (Pi.single (-1) 1) := rfl

/-- Entrywise formula for `fineShiftMatrix`. -/
@[simp, grind =]
theorem fineShiftMatrix_apply {N : ℕ} [NeZero N] (i j : Fin N) :
    fineShiftMatrix N i j = if j = i - 1 then 1 else 0 := by
  rw [fineShiftMatrix_def, Matrix.rowCirculant_apply, Pi.single_apply]
  have heq : (j - i = (-1 : Fin N)) ↔ (j = i - 1) := by
    rw [sub_eq_iff_eq_add, neg_add_eq_sub]
  simp only [heq]

/-- Action of `fineShiftMatrix` on vectors: `(S *ᵥ x) i = x (i - 1)`. -/
@[simp, grind =]
theorem fineShiftMatrix_mulVec {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    (fineShiftMatrix N *ᵥ x) i = x (i - 1) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ (i - 1)) hm

/-- Downstream cyclic shift linear map $S : \mathbb{R}^N \to \mathbb{R}^N$. -/
noncomputable def fineShift (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (fineShiftMatrix N)

/-- Definitional unfolding of `fineShift`. -/
theorem fineShift_def (N : ℕ) [NeZero N] :
    fineShift N = Matrix.toEuclideanLin (fineShiftMatrix N) := rfl

/-- Coordinatewise action of `fineShift`. -/
@[simp, grind =]
theorem fineShift_apply {N : ℕ} [NeZero N] (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (fineShift N x).ofLp i = x.ofLp (i - 1) := by
  change (fineShiftMatrix N *ᵥ x.ofLp) i = _
  exact fineShiftMatrix_mulVec x.ofLp i

/-- Parent-child coordinate form of `fineShift` on `Fin (P * r)`: `(S x)_{K, j} = x_{K, j-1}`
for `j ≥ 1` and `x_{K-1, r-1}` for `j = 0`. -/
theorem fineShift_finProdFinEquiv {P r : ℕ} [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) (j : Fin r) :
    (fineShift (P * r) x).ofLp (finProdFinEquiv (K, j)) =
      if 0 < (j : ℕ) then
        x.ofLp (finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩))
      else
        x.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩)) := by
  rw [fineShift_apply]
  have hp := finePred_finProdFinEquiv K j
  rw [finePred_def] at hp
  rw [hp]
  by_cases hj : 0 < (j : ℕ)
  · simp [hj]
  · simp [hj]

/-- Transpose of `fineShiftMatrix` is the inverse cyclic shift `x_{i+1}`. -/
theorem fineShiftMatrix_transpose_mulVec {N : ℕ} [NeZero N] (x : Fin N → ℝ) (i : Fin N) :
    ((fineShiftMatrix N)ᵀ *ᵥ x) i = x (i + 1) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i + 1)]
  · simp [Matrix.transpose_apply]
  · intro j _ hj
    have hne : i ≠ j - 1 := by
      intro h; apply hj; rw [h, sub_add_cancel]
    simp [Matrix.transpose_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ (i + 1)) hm

/-- `fineShiftMatrix N` is orthogonal (`Sᵀ * S = 1`). -/
theorem fineShiftMatrix_transpose_mul_self (N : ℕ) [NeZero N] :
    (fineShiftMatrix N)ᵀ * fineShiftMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + 1)]
  · simp [Matrix.transpose_apply, eq_comm]
  · intro k _ hk
    have hne : i ≠ k - 1 := fun h ↦ hk (by rw [h, sub_add_cancel])
    simp [Matrix.transpose_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ (i + 1)) hm

/-- `fineShiftMatrix N` satisfies `S * Sᵀ = 1`. -/
theorem fineShiftMatrix_mul_transpose_self (N : ℕ) [NeZero N] :
    fineShiftMatrix N * (fineShiftMatrix N)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · simp [Matrix.transpose_apply, sub_left_inj]
  · intro k _ hk
    simp [Matrix.transpose_apply, hk]
  · intro hm; exact absurd (Finset.mem_univ (i - 1)) hm

/-- First-order upwind forward-Euler matrix $A_\lambda = (1 - \lambda)I + \lambda S$. -/
noncomputable def upwindMatrix (N : ℕ) [NeZero N] (lam : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 - lam) • (1 : Matrix (Fin N) (Fin N) ℝ) + lam • fineShiftMatrix N

/-- Definitional unfolding of `upwindMatrix`. -/
theorem upwindMatrix_def (N : ℕ) [NeZero N] (lam : ℝ) :
    upwindMatrix N lam =
      (1 - lam) • (1 : Matrix (Fin N) (Fin N) ℝ) + lam • fineShiftMatrix N := rfl

/-- `upwindMatrix` is a row-circulant matrix. -/
theorem upwindMatrix_eq_rowCirculant (N : ℕ) [NeZero N] (lam : ℝ) :
    upwindMatrix N lam =
      Matrix.rowCirculant (Pi.single 0 (1 - lam) + Pi.single (-1) lam) := by
  rw [upwindMatrix_def, fineShiftMatrix_def,
    ← Matrix.rowCirculant_single_one (R := ℝ) (n := N), Matrix.rowCirculant_add,
    ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_smul]
  congr 1
  · ext i j; simp [Pi.single_apply, mul_ite]
  · ext i j; simp [Pi.single_apply, mul_ite]

/-- Action of `upwindMatrix` on vectors:
`(A_\lambda *ᵥ x) i = (1 - \lambda) x i + \lambda x (i - 1)`. -/
@[simp, grind =]
theorem upwindMatrix_mulVec {N : ℕ} [NeZero N] (lam : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    (upwindMatrix N lam *ᵥ x) i = (1 - lam) * x i + lam * x (i - 1) := by
  rw [upwindMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  simp

/-- Upwind forward-Euler linear operator $A_\lambda : \mathbb{R}^N \to \mathbb{R}^N$. -/
noncomputable def upwindOp (N : ℕ) [NeZero N] (lam : ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (upwindMatrix N lam)

/-- Definitional unfolding of `upwindOp`. -/
theorem upwindOp_def (N : ℕ) [NeZero N] (lam : ℝ) :
    upwindOp N lam = Matrix.toEuclideanLin (upwindMatrix N lam) := rfl

/-- Coordinatewise action of `upwindOp`. -/
@[simp, grind =]
theorem upwindOp_apply {N : ℕ} [NeZero N] (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (upwindOp N lam x).ofLp i = (1 - lam) * x.ofLp i + lam * x.ofLp (i - 1) := by
  change (upwindMatrix N lam *ᵥ x.ofLp) i = _
  exact upwindMatrix_mulVec lam x.ofLp i

/-- Powers of `upwindOp` correspond to matrix powers of `upwindMatrix`. -/
theorem upwindOp_pow_eq (N : ℕ) [NeZero N] (lam : ℝ) (t : ℕ) :
    (upwindOp N lam) ^ t = Matrix.toEuclideanLin ((upwindMatrix N lam) ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x i
    simp [Matrix.toEuclideanLin]
  | succ t ih =>
    rw [pow_succ, pow_succ, ih, upwindOp_def]
    ext x i
    rw [mul_apply_eq_comp]
    change (((upwindMatrix N lam) ^ t) *ᵥ ((upwindMatrix N lam) *ᵥ x.ofLp)) i =
      (((upwindMatrix N lam) ^ t * upwindMatrix N lam) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec]

/-- Observation matrix $\mathcal{O}_L \in \mathbb{R}^{(L+1)P \times Pr}$ stacking blocks
$R A_\lambda^t$ for $t = 0, \dots, L$. -/
noncomputable def obsMatrix (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    Matrix (Fin ((L + 1) * P)) (Fin (P * r)) ℝ :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm row
    (parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (p.1 : ℕ)) p.2 col

/-- Definitional unfolding of `obsMatrix`. -/
theorem obsMatrix_def (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    obsMatrix P r L lam = Matrix.of fun row col ↦
      let p := finProdFinEquiv.symm row
      (parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (p.1 : ℕ)) p.2 col := rfl

/-- Entrywise formula for `obsMatrix` at block `(t, K)`. -/
@[simp, grind =]
theorem obsMatrix_apply (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (t : Fin (L + 1)) (K : Fin P) (col : Fin (P * r)) :
    obsMatrix P r L lam (finProdFinEquiv (t, K)) col =
      (parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (t : ℕ)) K col := by
  rw [obsMatrix_def, Matrix.of_apply]
  have hsymm : finProdFinEquiv.symm (finProdFinEquiv (t, K)) = (t, K) :=
    Equiv.symm_apply_apply finProdFinEquiv (t, K)
  simp [hsymm]

/-- Observation linear map $\mathcal{O}_L : \mathbb{R}^{Pr} \to \mathbb{R}^{(L+1)P}$. -/
noncomputable def obsMap (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin ((L + 1) * P)) :=
  Matrix.toEuclideanLin (obsMatrix P r L lam)

/-- Definitional unfolding of `obsMap`. -/
theorem obsMap_def (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    obsMap P r L lam = Matrix.toEuclideanLin (obsMatrix P r L lam) := rfl

/-- Block `(t, K)` coordinate of `obsMap`: `(O_L x)_{t, K} = (R A_\lambda^t x)_K`. -/
@[simp, grind =]
theorem obsMap_apply (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) (t : Fin (L + 1)) (K : Fin P) :
    (obsMap P r L lam x).ofLp (finProdFinEquiv (t, K)) =
      (parentAvg P r ((upwindOp (P * r) lam ^ (t : ℕ)) x)).ofLp K := by
  change (obsMatrix P r L lam *ᵥ x.ofLp) (finProdFinEquiv (t, K)) = _
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ col, obsMatrix P r L lam (finProdFinEquiv (t, K)) col =
      (parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (t : ℕ)) K col :=
    fun col ↦ obsMatrix_apply P r L lam t K col
  simp_rw [hrow]
  change ((parentAvgMatrix P r * (upwindMatrix (P * r) lam) ^ (t : ℕ)) *ᵥ x.ofLp) K = _
  rw [← Matrix.mulVec_mulVec, parentAvg_def, upwindOp_pow_eq]
  rfl

/-- Periodic backward difference operator matrix $B \in \mathbb{R}^{P \times P}$ with
$(B \phi)_K = \phi_K - \phi_{K-1}$. -/
noncomputable def periodicDiffMatrix (P : ℕ) [NeZero P] : Matrix (Fin P) (Fin P) ℝ :=
  (1 : Matrix (Fin P) (Fin P) ℝ) - fineShiftMatrix P

/-- Definitional unfolding of `periodicDiffMatrix`. -/
theorem periodicDiffMatrix_def (P : ℕ) [NeZero P] :
    periodicDiffMatrix P = (1 : Matrix (Fin P) (Fin P) ℝ) - fineShiftMatrix P := rfl

/-- `periodicDiffMatrix` is row-circulant: `rowCirculant (Pi.single 0 1 - Pi.single (-1) 1)`. -/
theorem periodicDiffMatrix_eq_rowCirculant (P : ℕ) [NeZero P] :
    periodicDiffMatrix P = Matrix.rowCirculant (Pi.single 0 1 - Pi.single (-1) 1) := by
  rw [periodicDiffMatrix_def, fineShiftMatrix_def, Matrix.rowCirculant_sub,
    Matrix.rowCirculant_single_one]

/-- Action of `periodicDiffMatrix`: `(B *ᵥ \phi) K = \phi K - \phi (K - 1)`. -/
@[simp, grind =]
theorem periodicDiffMatrix_mulVec {P : ℕ} [NeZero P] (phi : Fin P → ℝ) (K : Fin P) :
    (periodicDiffMatrix P *ᵥ phi) K = phi K - phi (K - 1) := by
  rw [periodicDiffMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    fineShiftMatrix_mulVec]

/-- Periodic divergence linear operator $B : \mathbb{R}^P \to \mathbb{R}^P$. -/
noncomputable def periodicDiff (P : ℕ) [NeZero P] :
    EuclideanSpace ℝ (Fin P) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  Matrix.toEuclideanLin (periodicDiffMatrix P)

/-- Definitional unfolding of `periodicDiff`. -/
theorem periodicDiff_def (P : ℕ) [NeZero P] :
    periodicDiff P = Matrix.toEuclideanLin (periodicDiffMatrix P) := rfl

/-- Coordinatewise action of `periodicDiff`. -/
@[simp, grind =]
theorem periodicDiff_apply {P : ℕ} [NeZero P] (phi : EuclideanSpace ℝ (Fin P)) (K : Fin P) :
    (periodicDiff P phi).ofLp K = phi.ofLp K - phi.ofLp (K - 1) := by
  change (periodicDiffMatrix P *ᵥ phi.ofLp) K = _
  exact periodicDiffMatrix_mulVec phi.ofLp K

/-- Sum of entries of `periodicDiff P phi` is zero (`∑ K, (B \phi)_K = 0`). -/
theorem sum_periodicDiff {P : ℕ} [NeZero P] (phi : EuclideanSpace ℝ (Fin P)) :
    ∑ K : Fin P, (periodicDiff P phi).ofLp K = 0 := by
  simp_rw [periodicDiff_apply, Finset.sum_sub_distrib]
  have hshift : ∑ K : Fin P, phi.ofLp (K - 1) = ∑ K : Fin P, phi.ofLp K :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin P)) _ _ fun K ↦ rfl
  rw [hshift, sub_self]

/-- Anchor coordinate-dropping matrix $J \in \mathbb{R}^{(P-1) \times P}$ deleting index `0` and
retaining indices `1, ..., P-1`. -/
noncomputable def anchorDropMatrix (P : ℕ) : Matrix (Fin (P - 1)) (Fin P) ℝ :=
  Matrix.of fun (K : Fin (P - 1)) (L : Fin P) ↦ if (K : ℕ) + 1 = (L : ℕ) then 1 else 0

/-- Definitional unfolding of `anchorDropMatrix`. -/
theorem anchorDropMatrix_def (P : ℕ) :
    anchorDropMatrix P =
      Matrix.of fun (K : Fin (P - 1)) (L : Fin P) ↦ if (K : ℕ) + 1 = (L : ℕ) then 1 else 0 := rfl

/-- Coordinate-dropping linear map $J : \mathbb{R}^P \to \mathbb{R}^{P-1}$. -/
noncomputable def anchorDrop (P : ℕ) :
    EuclideanSpace ℝ (Fin P) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P - 1)) :=
  Matrix.toEuclideanLin (anchorDropMatrix P)

/-- Definitional unfolding of `anchorDrop`. -/
theorem anchorDrop_def (P : ℕ) :
    anchorDrop P = Matrix.toEuclideanLin (anchorDropMatrix P) := rfl

/-- Coordinatewise action of `anchorDrop`: `(J v)_K = v_{K+1}`. -/
@[simp, grind =]
theorem anchorDrop_apply {P : ℕ} (v : EuclideanSpace ℝ (Fin P)) (K : Fin (P - 1)) :
    (anchorDrop P v).ofLp K = v.ofLp ⟨K.1 + 1, by omega⟩ := by
  change (anchorDropMatrix P *ᵥ v.ofLp) K = _
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨K.1 + 1, by omega⟩ : Fin P)]
  · simp [anchorDropMatrix_def]
  · intro L _ hL
    have hne : (K : ℕ) + 1 ≠ (L : ℕ) := fun h ↦ hL (Fin.ext h.symm)
    simp [anchorDropMatrix_def, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Zero-sum inverse lift recovering `v : EuclideanSpace ℝ (Fin P)` from `anchorDrop P v`
via `v 0 = - ∑ K : Fin (P - 1), (J v)_K`. -/
noncomputable def anchorLift (P : ℕ) :
    EuclideanSpace ℝ (Fin (P - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  Matrix.toEuclideanLin <| Matrix.of fun (L : Fin P) (K : Fin (P - 1)) ↦
    if (L : ℕ) = 0 then (-1 : ℝ) else if (K : ℕ) + 1 = (L : ℕ) then 1 else 0

/-- Definitional unfolding of `anchorLift`. -/
theorem anchorLift_def (P : ℕ) :
    anchorLift P = Matrix.toEuclideanLin (Matrix.of fun (L : Fin P) (K : Fin (P - 1)) ↦
      if (L : ℕ) = 0 then (-1 : ℝ) else if (K : ℕ) + 1 = (L : ℕ) then 1 else 0) := rfl

/-- Coordinatewise evaluation of `anchorLift` at `L = 0`. -/
@[simp, grind =]
theorem anchorLift_apply_zero {P : ℕ} [NeZero P] (w : EuclideanSpace ℝ (Fin (P - 1))) :
    (anchorLift P w).ofLp 0 = - ∑ K : Fin (P - 1), w.ofLp K := by
  change ((Matrix.of fun (L : Fin P) (K : Fin (P - 1)) ↦
    if (L : ℕ) = 0 then (-1 : ℝ) else if (K : ℕ) + 1 = (L : ℕ) then 1 else 0) *ᵥ w.ofLp) 0 = _
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Coordinatewise evaluation of `anchorLift` at nonzero parent indices `⟨K.1 + 1, _⟩`. -/
@[simp, grind =]
theorem anchorLift_apply_succ {P : ℕ} (w : EuclideanSpace ℝ (Fin (P - 1)))
    (K : Fin (P - 1)) :
    (anchorLift P w).ofLp ⟨K.1 + 1, by omega⟩ = w.ofLp K := by
  change ((Matrix.of fun (L : Fin P) (M : Fin (P - 1)) ↦
    if (L : ℕ) = 0 then (-1 : ℝ) else if (M : ℕ) + 1 = (L : ℕ) then 1 else 0) *ᵥ w.ofLp)
      ⟨K.1 + 1, by omega⟩ = _
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single K]
  · simp
  · intro M _ hM
    have hne : (M : ℕ) ≠ (K : ℕ) := Fin.val_ne_of_ne hM
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ K) hm

/-- `anchorLift` exactly reconstructs any zero-sum vector `v : EuclideanSpace ℝ (Fin P)` from
`anchorDrop P v`. -/
theorem anchorLift_anchorDrop_of_sum_eq_zero {P : ℕ} [NeZero P]
    {v : EuclideanSpace ℝ (Fin P)} (hv : ∑ L : Fin P, v.ofLp L = 0) :
    anchorLift P (anchorDrop P v) = v := by
  ext L
  rcases Nat.eq_zero_or_pos L.1 with hL0 | hLpos
  · have hL : L = 0 := Fin.ext hL0
    subst hL
    rw [anchorLift_apply_zero]
    have hP : (P - 1) + 1 = P := Nat.sub_add_cancel (NeZero.pos P)
    have hsplit : ∑ i : Fin P, v.ofLp i =
        v.ofLp 0 + ∑ K : Fin (P - 1), v.ofLp ⟨K.1 + 1, by omega⟩ := by
      let f1 : Fin P → ℝ := fun i ↦ v.ofLp i
      let f2 : Fin ((P - 1) + 1) → ℝ := fun i ↦ v.ofLp (Fin.cast hP i)
      have heq : ∑ i : Fin P, f1 i = ∑ i : Fin ((P - 1) + 1), f2 i :=
        Fintype.sum_equiv (Fin.castOrderIso hP.symm).toEquiv f1 f2 fun i ↦ by
          simp [f1, f2]
      rw [heq, Fin.sum_univ_succ]
      change v.ofLp (Fin.cast hP 0) +
          ∑ x : Fin (P - 1), v.ofLp (Fin.cast hP x.succ) =
        v.ofLp 0 + ∑ K : Fin (P - 1), v.ofLp ⟨K.1 + 1, by omega⟩
      have h0 : Fin.cast hP (0 : Fin ((P - 1) + 1)) = (0 : Fin P) := by ext; rfl
      rw [h0]
      congr 1
    have hdrop : ∑ K : Fin (P - 1), (anchorDrop P v).ofLp K =
        ∑ K : Fin (P - 1), v.ofLp ⟨K.1 + 1, by omega⟩ :=
      Finset.sum_congr rfl fun K _ ↦ anchorDrop_apply v K
    rw [hdrop]
    linarith [hsplit, hv]
  · have hL_sub : (L : ℕ) - 1 < P - 1 := by omega
    let K : Fin (P - 1) := ⟨(L : ℕ) - 1, hL_sub⟩
    have hL_eq : L = ⟨K.1 + 1, by omega⟩ := Fin.ext (by simp [K]; omega)
    rw [hL_eq, anchorLift_apply_succ, anchorDrop_apply]

/-- Outgoing right-face flux extraction map $\Phi_t : \mathbb{R}^{Pr} \to \mathbb{R}^P$
at time step $t$: $\Phi_{K,t}(x) = \lambda (A_\lambda^t x)_{K, r-1}$. -/
noncomputable def outflowFlux (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  Matrix.toEuclideanLin <| Matrix.of fun K col ↦
    lam * ((upwindMatrix (P * r) lam) ^ t)
      (finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩)) col

/-- Definitional unfolding of `outflowFlux`. -/
theorem outflowFlux_def (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (t : ℕ) :
    outflowFlux P r lam t = Matrix.toEuclideanLin (Matrix.of fun K col ↦
      lam * ((upwindMatrix (P * r) lam) ^ t)
        (finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩)) col) := rfl

/-- Coordinatewise action of `outflowFlux`:
$(\Phi_t(x))_K = \lambda (A_\lambda^t x)_{K, r-1}$. -/
@[simp, grind =]
theorem outflowFlux_apply {P r : ℕ} [NeZero P] [NeZero r] (lam : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) :
    (outflowFlux P r lam t x).ofLp K =
      lam * ((upwindOp (P * r) lam ^ t) x).ofLp
        (finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩)) := by
  change ((Matrix.of fun K col ↦
    lam * ((upwindMatrix (P * r) lam) ^ t)
      (finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩)) col) *ᵥ x.ofLp) K = _
  rw [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  rw [upwindOp_pow_eq]
  rfl

/-- Exact one-step coarse parent update via realized outgoing interface fluxes:
$R A_\lambda^{t+1} x = R A_\lambda^t x - r^{-1} B \Phi_t(x)$. -/
theorem parentAvg_upwindOp_succ (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    parentAvg P r ((upwindOp (P * r) lam ^ (t + 1)) x) =
      parentAvg P r ((upwindOp (P * r) lam ^ t) x) -
        (r : ℝ)⁻¹ • periodicDiff P (outflowFlux P r lam t x) := by
  set z := (upwindOp (P * r) lam ^ t) x
  have hz_succ : (upwindOp (P * r) lam ^ (t + 1)) x = upwindOp (P * r) lam z := by
    rw [pow_succ', mul_apply_eq_comp]
  ext K
  rw [hz_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, parentAvg_apply, parentAvg_apply,
    periodicDiff_apply, outflowFlux_apply, outflowFlux_apply]
  have hr : 0 < r := NeZero.pos r
  have hstep : ∀ j : Fin r,
      (upwindOp (P * r) lam z).ofLp (finProdFinEquiv (K, j)) =
        z.ofLp (finProdFinEquiv (K, j)) -
          lam * (z.ofLp (finProdFinEquiv (K, j)) -
            if 0 < (j : ℕ) then
              z.ofLp (finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩))
            else
              z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))) := by
    intro j
    rw [upwindOp_apply]
    have hp := finePred_finProdFinEquiv K j
    rw [finePred_def] at hp
    rw [hp]
    by_cases hj : 0 < (j : ℕ)
    · simp only [hj, ↓reduceIte]; ring
    · simp only [hj, ↓reduceIte]; ring
  have htele :
      ∑ j : Fin r,
        (z.ofLp (finProdFinEquiv (K, j)) -
          if 0 < (j : ℕ) then
            z.ofLp (finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩))
          else
            z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))) =
        z.ofLp (finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) -
          z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) := by
    have hcast : ∀ n (hn : n < r),
        ∑ j : Fin (n + 1),
          (z.ofLp (finProdFinEquiv (K, ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩)) -
            if 0 < (j : ℕ) then
              z.ofLp (finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩))
            else
              z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))) =
          z.ofLp (finProdFinEquiv (K, ⟨n, hn⟩)) -
            z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        have him : ∑ x : Fin (m + 1),
            (z.ofLp (finProdFinEquiv (K, ⟨x.1, by omega⟩)) -
              if 0 < (x : ℕ) then
                z.ofLp (finProdFinEquiv (K, ⟨x.1 - 1, by omega⟩))
              else
                z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))) =
            z.ofLp (finProdFinEquiv (K, ⟨m, by omega⟩)) -
              z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) :=
          ih (by omega)
        simp only [Fin.val_castSucc]
        rw [him]
        simp only [Fin.val_last, Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]
        ring
    have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
    let g1 : Fin r → ℝ := fun j ↦
      z.ofLp (finProdFinEquiv (K, j)) -
        if 0 < (j : ℕ) then
          z.ofLp (finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩))
        else
          z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))
    let g2 : Fin ((r - 1) + 1) → ℝ := fun j ↦
      z.ofLp (finProdFinEquiv (K, ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩)) -
        if 0 < (j : ℕ) then
          z.ofLp (finProdFinEquiv (K, ⟨j.1 - 1, by omega⟩))
        else
          z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))
    have heq_sum : ∑ j : Fin r, g1 j = ∑ j : Fin ((r - 1) + 1), g2 j := by
      refine Fintype.sum_equiv (Fin.castOrderIso hr1.symm).toEquiv g1 g2 fun j ↦ ?_
      simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, g1, g2]
      have hfin : (⟨(Fin.cast hr1.symm j).1,
          Nat.lt_of_lt_of_le (Fin.cast hr1.symm j).isLt (by omega)⟩ : Fin r) = j := by
        ext; simp
      have hjv : ((Fin.cast hr1.symm j : Fin ((r - 1) + 1)) : ℕ) = (j : ℕ) := rfl
      rw [hfin]
      by_cases hj : 0 < (j : ℕ)
      · simp [hj]
      · simp [hj]
    change ∑ j : Fin r, g1 j = _
    rw [heq_sum]
    exact hcast (r - 1) (Nat.sub_lt hr Nat.one_pos)
  have hsum :
      ∑ j : Fin r, (upwindOp (P * r) lam z).ofLp (finProdFinEquiv (K, j)) =
        (∑ j : Fin r, z.ofLp (finProdFinEquiv (K, j))) -
          (lam * z.ofLp (finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) -
            lam * z.ofLp (finProdFinEquiv (K - 1, ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩))) := by
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, htele]
    ring
  rw [hsum]
  ring

/-- Parent-level downstream cyclic shift matrix $\Pi_P = S_P$ on $\mathbb{R}^P$. -/
noncomputable def parentShiftMatrix (P : ℕ) [NeZero P] : Matrix (Fin P) (Fin P) ℝ :=
  fineShiftMatrix P

/-- Definitional unfolding of `parentShiftMatrix`. -/
theorem parentShiftMatrix_def (P : ℕ) [NeZero P] :
    parentShiftMatrix P = fineShiftMatrix P := rfl

/-- Parent-level cyclic shift linear operator $\Pi_P : \mathbb{R}^P \to \mathbb{R}^P$ with
$(\Pi_P y)_K = y_{K-1}$. -/
noncomputable def parentShift (P : ℕ) [NeZero P] :
    EuclideanSpace ℝ (Fin P) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  fineShift P

/-- Definitional unfolding of `parentShift`. -/
theorem parentShift_def (P : ℕ) [NeZero P] : parentShift P = fineShift P := rfl

/-- Coordinatewise action of `parentShift`. -/
@[simp, grind =]
theorem parentShift_apply {P : ℕ} [NeZero P] (y : EuclideanSpace ℝ (Fin P)) (K : Fin P) :
    (parentShift P y).ofLp K = y.ofLp (K - 1) :=
  fineShift_apply y K

/-- Shifting `r` times at the fine level shifts by one full parent cell:
`(S ^ r) x` has `(K, j)` entry equal to `x_{K-1, j}`. -/
theorem fineShift_pow_r_finProdFinEquiv (P r : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) (j : Fin r) :
    ((fineShift (P * r) ^ r) x).ofLp (finProdFinEquiv (K, j)) =
      x.ofLp (finProdFinEquiv (K - 1, j)) := by
  have hpow : ∀ (m : ℕ) (idx : Fin (P * r)),
      ((fineShift (P * r) ^ m) x).ofLp idx = x.ofLp (idx - Fin.ofNat (P * r) m) := by
    intro m
    induction m with
    | zero =>
      intro idx
      have hz : Fin.ofNat (P * r) 0 = 0 := Fin.ext (Nat.zero_mod (P * r))
      rw [pow_zero, one_apply_eq_self, hz, sub_zero]
    | succ m ih =>
      intro idx
      rw [pow_succ', mul_apply_eq_comp, fineShift_apply, ih (idx - 1)]
      refine congrArg x.ofLp ?_
      have hsucc : Fin.ofNat (P * r) (m + 1) = Fin.ofNat (P * r) m + 1 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one' (n := P * r)]
        change (m + 1) % (P * r) = (m % (P * r) + 1 % (P * r)) % (P * r)
        simp [Nat.add_mod]
      rw [hsucc, sub_sub, add_comm (1 : Fin (P * r))]
  rw [hpow r (finProdFinEquiv (K, j))]
  have hP : 0 < P := NeZero.pos P
  have hr : 0 < r := NeZero.pos r
  have h_add :
      finProdFinEquiv (K - 1, j) + Fin.ofNat (P * r) r = finProdFinEquiv (K, j) := by
    apply Fin.ext
    rw [Fin.val_add]
    change ((j : ℕ) + r * ((K - 1 : Fin P) : ℕ) + r % (P * r)) % (P * r) =
      (j : ℕ) + r * (K : ℕ)
    rcases Nat.eq_zero_or_pos K.1 with hK0 | hKpos
    · have hK_eq : K = 0 := Fin.ext hK0
      subst hK_eq
      have hKpred : ((0 - 1 : Fin P) : ℕ) = P - 1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP) with hP1 | hPgt
        · have hlt := (0 - 1 : Fin P).isLt; omega
        · rw [zero_sub, Fin.val_neg', Fin.val_one' (n := P), Nat.mod_eq_of_lt hPgt]
          exact Nat.mod_eq_of_lt (Nat.sub_lt hP Nat.one_pos)
      rw [hKpred, Fin.val_zero, mul_zero, add_zero]
      have hcong : ((j : ℕ) + r * (P - 1) + r % (P * r)) % (P * r) =
          ((j : ℕ) + P * r) % (P * r) := by
        have h1 : (j : ℕ) + r * (P - 1) + r = (j : ℕ) + P * r := by
          calc (j : ℕ) + r * (P - 1) + r
              = (j : ℕ) + r * ((P - 1) + 1) := by ring
            _ = (j : ℕ) + r * P := by rw [Nat.sub_add_cancel hP]
            _ = (j : ℕ) + P * r := by ring
        calc ((j : ℕ) + r * (P - 1) + r % (P * r)) % (P * r)
            = ((j : ℕ) + r * (P - 1) + r) % (P * r) := by simp [Nat.add_mod]
          _ = ((j : ℕ) + P * r) % (P * r) := by rw [h1]
      rw [hcong, Nat.add_mod_right, Nat.mod_eq_of_lt (j.isLt.trans_le
        (Nat.le_mul_of_pos_left r hP))]
    · have hK_pred : ((K - 1 : Fin P) : ℕ) = K.1 - 1 :=
        Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (Nat.ne_of_gt hKpos))
      rw [hK_pred]
      have hcong : ((j : ℕ) + r * (K.1 - 1) + r % (P * r)) % (P * r) =
          ((j : ℕ) + r * K.1) % (P * r) := by
        have h1 : (j : ℕ) + r * (K.1 - 1) + r = (j : ℕ) + r * K.1 := by
          calc (j : ℕ) + r * (K.1 - 1) + r
              = (j : ℕ) + r * ((K.1 - 1) + 1) := by ring
            _ = (j : ℕ) + r * K.1 := by rw [Nat.sub_add_cancel hKpos]
        calc ((j : ℕ) + r * (K.1 - 1) + r % (P * r)) % (P * r)
            = ((j : ℕ) + r * (K.1 - 1) + r) % (P * r) := by simp [Nat.add_mod]
          _ = ((j : ℕ) + r * K.1) % (P * r) := by rw [h1]
      rw [hcong]
      have hlt : (j : ℕ) + r * K.1 < P * r := by
        have hK_le : K.1 + 1 ≤ P := K.isLt
        calc (j : ℕ) + r * K.1 < r + r * K.1 := Nat.add_lt_add_right j.isLt _
          _ = r * (K.1 + 1) := by ring
          _ ≤ r * P := Nat.mul_le_mul_left r hK_le
          _ = P * r := mul_comm r P
      exact Nat.mod_eq_of_lt hlt
  exact congrArg x.ofLp (eq_sub_of_add_eq h_add).symm

/-- `R ∘ₗ S^r = \Pi_P ∘ₗ R`: shifting `r` times at the fine level shifts parent averages by one
parent cell. -/
theorem parentAvg_comp_fineShift_pow_r (P r : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    parentAvg P r ((fineShift (P * r) ^ r) x) = parentShift P (parentAvg P r x) := by
  ext K
  rw [parentAvg_apply, parentShift_apply, parentAvg_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ fineShift_pow_r_finProdFinEquiv P r x K j

/-- Collar-to-queue matrix $T_q \in \mathbb{R}^{q \times q}$ defined by
$(T_q)_{t,j} = \binom{t}{j} (1 - \lambda)^{t-j} \lambda^{j+1}$ for $j \le t$ and $0$ for $j > t$. -/
noncomputable def collarToQueueMatrix (q : ℕ) (lam : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun (t j : Fin q) ↦
    if (j : ℕ) ≤ (t : ℕ) then
      (Nat.choose t j : ℝ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)) * lam ^ ((j : ℕ) + 1)
    else 0

/-- Definitional unfolding of `collarToQueueMatrix`. -/
theorem collarToQueueMatrix_def (q : ℕ) (lam : ℝ) :
    collarToQueueMatrix q lam = Matrix.of fun (t j : Fin q) ↦
      if (j : ℕ) ≤ (t : ℕ) then
        (Nat.choose t j : ℝ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)) * lam ^ ((j : ℕ) + 1)
      else 0 := rfl

/-- Entrywise formula for `collarToQueueMatrix` when `j ≤ t`. -/
@[simp, grind =]
theorem collarToQueueMatrix_apply_le {q : ℕ} (lam : ℝ) {t j : Fin q} (hjt : (j : ℕ) ≤ (t : ℕ)) :
    collarToQueueMatrix q lam t j =
      (Nat.choose t j : ℝ) * (1 - lam) ^ ((t : ℕ) - (j : ℕ)) * lam ^ ((j : ℕ) + 1) := by
  rw [collarToQueueMatrix_def, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hjt h

/-- Entrywise formula for `collarToQueueMatrix` when `t < j` (strictly upper triangle is `0`). -/
@[simp, grind =]
theorem collarToQueueMatrix_apply_gt {q : ℕ} (lam : ℝ) {t j : Fin q} (htj : (t : ℕ) < (j : ℕ)) :
    collarToQueueMatrix q lam t j = 0 := by
  rw [collarToQueueMatrix_def, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr htj)

/-- Spatial mean $\bar z = N^{-1} \sum_{i=0}^{N-1} z_i$ on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def spatialMean {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, z.ofLp i

/-- Definitional unfolding of `spatialMean`. -/
theorem spatialMean_def {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    spatialMean z = (N : ℝ)⁻¹ * ∑ i : Fin N, z.ofLp i := rfl

/-- Spatial mean projection matrix $P_0 \in \mathbb{R}^{N \times N}$ with entries $N^{-1}$. -/
noncomputable def meanProjMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ (N : ℝ)⁻¹

/-- Definitional unfolding of `meanProjMatrix`. -/
theorem meanProjMatrix_def (N : ℕ) :
    meanProjMatrix N = Matrix.of fun _ _ ↦ (N : ℝ)⁻¹ := rfl

/-- Spatial mean projection linear operator $P_0 : \mathbb{R}^N \to \mathbb{R}^N$ mapping $z$ to
$\bar z \mathbf{1}_N$. -/
noncomputable def meanProj (N : ℕ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanLin (meanProjMatrix N)

/-- Definitional unfolding of `meanProj`. -/
theorem meanProj_def (N : ℕ) :
    meanProj N = Matrix.toEuclideanLin (meanProjMatrix N) := rfl

/-- Coordinatewise action of `meanProj`: `(P_0 z)_i = \bar z`. -/
@[simp, grind =]
theorem meanProj_apply {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (meanProj N z).ofLp i = spatialMean z := by
  change (meanProjMatrix N *ᵥ z.ofLp) i = _
  rw [Matrix.mulVec, dotProduct, spatialMean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [meanProjMatrix_def]

/-- Fourier contraction rate $\rho_N(\lambda) = \sqrt{1 - 4\lambda(1-\lambda)\sin^2(\pi/N)}$
for the zero-mean subspace under periodic upwind forward Euler. -/
noncomputable def decayRate (N : ℕ) (lam : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2)

/-- Definitional unfolding of `decayRate`. -/
theorem decayRate_def (N : ℕ) (lam : ℝ) :
    decayRate N lam =
      Real.sqrt (1 - 4 * lam * (1 - lam) * (Real.sin (Real.pi / (N : ℝ))) ^ 2) := rfl

/-- Finite-horizon observability Gramian $W_L = \mathcal{O}_L^\top \mathcal{O}_L$. -/
noncomputable def obsGramian (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    Matrix (Fin (P * r)) (Fin (P * r)) ℝ :=
  (obsMatrix P r L lam)ᵀ * obsMatrix P r L lam

/-- Definitional unfolding of `obsGramian`. -/
theorem obsGramian_def (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    obsGramian P r L lam = (obsMatrix P r L lam)ᵀ * obsMatrix P r L lam := rfl

/-- Effective numerical rank $\mathrm{rank}_\tau(\mathcal{O}_L)$ at SVD threshold
$\tau = C_{\mathrm{svd}} \epsilon_{\mathrm{mach}} \max\{(L+1)P, Pr\} \|\mathcal{O}_L\|_2$
using `Matrix.numericalRank` from `PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank`. -/
noncomputable def effectiveRank (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (C_svd eps_mach : ℝ) : ℕ :=
  open scoped Matrix.Norms.L2Operator in
  let O := obsMatrix P r L lam
  let tau := C_svd * eps_mach * (max ((L + 1) * P) (P * r) : ℝ) * ‖O‖
  O.numericalRank tau

/-- Definitional unfolding of `effectiveRank`. -/
theorem effectiveRank_def (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (C_svd eps_mach : ℝ) :
    effectiveRank P r L lam C_svd eps_mach =
      open scoped Matrix.Norms.L2Operator in
      let O := obsMatrix P r L lam
      let tau := C_svd * eps_mach * (max ((L + 1) * P) (P * r) : ℝ) * ‖O‖
      O.numericalRank tau := rfl

end FineGridOperators

end Papers.arxiv_2608_08633
