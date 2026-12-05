module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Swart, Johannes Brust, "A Nonmonotone
   Gradient-Based Algorithm for Symmetric Nonnegative Matrix Factorization and Graph
   Clustering", arXiv:2606.02887 (v1), https://arxiv.org/abs/2606.02887. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02887.SNMPBB

/-!
# Low-Rank Approximate Input SNMPBB (LAI-SNMPBB)

Formalization of Low-Rank Approximate Input SNMPBB (Sections 2.3, 3.2, and 3.3): the thin QR +
eigendecomposition sketch `A B = U E Uᵀ = Q Qᵀ V Q Qᵀ`, the residual gap bound from Hayashi et al.
Proposition 3.1 (Eq. (17)), the LAI gradient bias `(V - A B) Hᵀ` and error bound `≤ μ ‖H‖_F`
(Eqs. (19)–(20)), exact Barzilai-Borwein secant/step curvature invariance (Eq. (21)), and global
convergence on the sketched objective.

## Main declarations

* `Papers.«arxiv-2606.02887».laiFactorA`, `Papers.«arxiv-2606.02887».laiFactorB`,
  `Papers.«arxiv-2606.02887».laiFactorA_transpose_mul_self`, and
  `Papers.«arxiv-2606.02887».laiApprox_eq_proj`: orthonormal factor `U = Q P`, factor `B = E Uᵀ`,
  and sketch projection identity `A B = Q Qᵀ V Q Qᵀ`.
* `Papers.«arxiv-2606.02887».optNmfResidual` and
  `Papers.«arxiv-2606.02887».lai_residual_gap_bounds`: optimal rank-`r` nonnegative NMF residual
  and Hayashi et al. Proposition 3.1 residual gap bound
  `0 ≤ ‖V - W* H*‖_F - optNmfResidual V r ≤ 2 ‖V - A B‖_F`.
* `Papers.«arxiv-2606.02887».laiSnmpbbObj`, `Papers.«arxiv-2606.02887».laiSnmpbbGradW`,
  `Papers.«arxiv-2606.02887».laiSnmpbbGradW_bias`, and
  `Papers.«arxiv-2606.02887».laiSnmpbbGradW_error_le`: LAI-SNMPBB objective, partial gradients,
  exact gradient bias `(V - A B) Hᵀ`, and norm bound `≤ μ ‖H‖_F`.
* `Papers.«arxiv-2606.02887».laiSnmpbb_secantY_eq` and
  `Papers.«arxiv-2606.02887».laiSnmpbb_clampedBBStep_eq`: exact Barzilai-Borwein curvature and
  step-size invariance between `f_LAI` and the full-rank objective `f`.
* `Papers.«arxiv-2606.02887».laiSnmpbb_convergence_W` and
  `Papers.«arxiv-2606.02887».laiSnmpbb_convergence_H`: global convergence of LAI-SNMPBB.
* `Papers.«arxiv-2606.02887».exists_lai_stationary_violates_residual_gap` and
  `Papers.«arxiv-2606.02887».exists_rawBBStep_not_minimizer_sub_smul`: concrete genuine-carrier
  counterexamples documented in `README.md#formalization-notes`.

## Source correspondence

* Section 2.3 (`sec:laisnmpbb`, `eq:laiapprox`, Eq. (10)): thin QR + eigendecomposition LAI sketch
  `A B = U E Uᵀ = Q Qᵀ V Q Qᵀ` and fast associative multiply.
* Section 3.2 (lines 1010–1018, Eq. (17)): LAI-SNMPBB global convergence and Hayashi et al.
  Proposition 3.1 residual gap bound.
* Section 3.3 (lines 1028–1053, Eqs. (18)–(21)): LAI gradient bias, error bound, and exact
  Barzilai-Borwein curvature invariance.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2606_02887

section LAISketch

/-- Left LAI factor `A = U = Q P ∈ ℝ^{n × ℓ}` formed from thin orthonormal `Q` and small
orthogonal eigenvector matrix `P`. -/
def laiFactorA {n ℓ : Type*} [Fintype ℓ] (Q : Matrix n ℓ ℝ) (P : Matrix ℓ ℓ ℝ) : Matrix n ℓ ℝ :=
  Q * P

/-- Right LAI factor `B = E Uᵀ = diag(e) (Q P)ᵀ ∈ ℝ^{ℓ × n}`. -/
def laiFactorB {n ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    (Q : Matrix n ℓ ℝ) (P : Matrix ℓ ℓ ℝ) (e : ℓ → ℝ) : Matrix ℓ n ℝ :=
  Matrix.diagonal e * (laiFactorA Q P)ᵀ

theorem laiFactorA_def {n ℓ : Type*} [Fintype ℓ] (Q : Matrix n ℓ ℝ) (P : Matrix ℓ ℓ ℝ) :
    laiFactorA Q P = Q * P := by
  unfold laiFactorA; rfl

theorem laiFactorB_def {n ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    (Q : Matrix n ℓ ℝ) (P : Matrix ℓ ℓ ℝ) (e : ℓ → ℝ) :
    laiFactorB Q P e = Matrix.diagonal e * (laiFactorA Q P)ᵀ := by
  unfold laiFactorB; rfl

/-- Orthonormality of `U = Q P` when `Q` has orthonormal columns (`Qᵀ Q = I_ℓ`) and `P` is
orthogonal (`Pᵀ P = I_ℓ`). -/
theorem laiFactorA_transpose_mul_self {n ℓ : Type*} [Fintype n] [Fintype ℓ] [DecidableEq ℓ]
    {Q : Matrix n ℓ ℝ} {P : Matrix ℓ ℓ ℝ} (hQ : Qᵀ * Q = 1) (hP : Pᵀ * P = 1) :
    (laiFactorA Q P)ᵀ * laiFactorA Q P = 1 := by
  rw [laiFactorA_def, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q P,
    hQ, Matrix.one_mul, hP]

/-- Exact sketch projection identity `A B = U E Uᵀ = Q P E Pᵀ Qᵀ = Q Qᵀ V Q Qᵀ` whenever
`Qᵀ V Q = P E Pᵀ`. -/
theorem laiApprox_eq_proj {n ℓ : Type*} [Fintype n] [Fintype ℓ] [DecidableEq ℓ]
    (V : Matrix n n ℝ) (Q : Matrix n ℓ ℝ) (P : Matrix ℓ ℓ ℝ) (e : ℓ → ℝ)
    (heig : Qᵀ * V * Q = P * Matrix.diagonal e * Pᵀ) :
    laiFactorA Q P * laiFactorB Q P e = Q * Qᵀ * V * Q * Qᵀ := by
  rw [laiFactorB_def, laiFactorA_def, Matrix.transpose_mul]
  calc
    (Q * P) * (Matrix.diagonal e * (Pᵀ * Qᵀ))
      = Q * (P * Matrix.diagonal e * Pᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Qᵀ * V * Q) * Qᵀ := by rw [← heig]
    _ = Q * Qᵀ * V * Q * Qᵀ := by simp only [Matrix.mul_assoc]

/-- Associative fast multiply identity `(A B) X = U (E (Uᵀ X))` avoiding the dense `n × n`
product. -/
theorem laiApprox_mul_eq {n ℓ r : Type*} [Fintype n] [Fintype ℓ] [DecidableEq ℓ]
    (Q : Matrix n ℓ ℝ) (P : Matrix ℓ ℓ ℝ) (e : ℓ → ℝ) (X : Matrix n r ℝ) :
    (laiFactorA Q P * laiFactorB Q P e) * X =
      laiFactorA Q P * (Matrix.diagonal e * ((laiFactorA Q P)ᵀ * X)) := by
  rw [laiFactorB_def]
  simp only [Matrix.mul_assoc]

/-- LAI approximation error `μ = ‖V - A B‖_F`. -/
def laiApproxError {m n ℓ : Type*} [Fintype m] [Fintype n] [Fintype ℓ]
    (V : Matrix m n ℝ) (A : Matrix m ℓ ℝ) (B : Matrix ℓ n ℝ) : ℝ :=
  frobeniusNorm (V - A * B)

theorem laiApproxError_def {m n ℓ : Type*} [Fintype m] [Fintype n] [Fintype ℓ]
    (V : Matrix m n ℝ) (A : Matrix m ℓ ℝ) (B : Matrix ℓ n ℝ) :
    laiApproxError V A B = frobeniusNorm (V - A * B) := by
  unfold laiApproxError; rfl

/-- Optimal nonnegative rank-`r` NMF Frobenius residual
`inf_{W ≥ 0, H ≥ 0} ‖V - W H‖_F`. -/
def optNmfResidual {m n : Type*} [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (r : Type*) [Fintype r] : ℝ :=
  sInf {x : ℝ | ∃ (W : Matrix m r ℝ) (H : Matrix r n ℝ),
    IsNonnegMatrix W ∧ IsNonnegMatrix H ∧ x = frobeniusNorm (V - W * H)}

theorem optNmfResidual_def {m n : Type*} [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (r : Type*) [Fintype r] :
    optNmfResidual V r =
      sInf {x : ℝ | ∃ (W : Matrix m r ℝ) (H : Matrix r n ℝ),
        IsNonnegMatrix W ∧ IsNonnegMatrix H ∧ x = frobeniusNorm (V - W * H)} := by
  unfold optNmfResidual; rfl

theorem optNmfResidual_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (r : Type*) [Fintype r] :
    0 ≤ optNmfResidual V r := by
  rw [optNmfResidual_def]
  refine Real.sInf_nonneg ?_
  rintro x ⟨W, H, _, _, rfl⟩
  exact frobeniusNorm_nonneg _

theorem optNmfResidual_le {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (V : Matrix m n ℝ) {W : Matrix m r ℝ} {H : Matrix r n ℝ}
    (hW : IsNonnegMatrix W) (hH : IsNonnegMatrix H) :
    optNmfResidual V r ≤ frobeniusNorm (V - W * H) := by
  rw [optNmfResidual_def]
  refine csInf_le ⟨0, ?_⟩ ⟨W, H, hW, hH, rfl⟩
  rintro x ⟨W', H', _, _, rfl⟩
  exact frobeniusNorm_nonneg _

/-- **Residual gap bound (Hayashi et al. Proposition 3.1)**:
if `(W*, H*)` is a global minimizer of the sketched NMF residual `‖A B - W H‖_F` over nonnegative
factors `W ≥ 0, H ≥ 0`, then
`0 ≤ ‖V - W* H*‖_F - optNmfResidual V r ≤ 2 ‖V - A B‖_F = 2 μ`. -/
theorem lai_residual_gap_bounds {m n r ℓ : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype ℓ]
    (V : Matrix m n ℝ) (A : Matrix m ℓ ℝ) (B : Matrix ℓ n ℝ)
    {WStar : Matrix m r ℝ} {HStar : Matrix r n ℝ}
    (hStarFeas : IsNonnegMatrix WStar ∧ IsNonnegMatrix HStar)
    (hSketchOpt : ∀ (W : Matrix m r ℝ) (H : Matrix r n ℝ),
      IsNonnegMatrix W → IsNonnegMatrix H →
      frobeniusNorm (A * B - WStar * HStar) ≤ frobeniusNorm (A * B - W * H)) :
    0 ≤ frobeniusNorm (V - WStar * HStar) - optNmfResidual V r ∧
    frobeniusNorm (V - WStar * HStar) - optNmfResidual V r ≤
      2 * laiApproxError V A B := by
  refine ⟨sub_nonneg.mpr (optNmfResidual_le V hStarFeas.1 hStarFeas.2), ?_⟩
  rw [laiApproxError_def]
  have hle_opt : frobeniusNorm (V - WStar * HStar) - 2 * frobeniusNorm (V - A * B) ≤
      optNmfResidual V r := by
    rw [optNmfResidual_def]
    refine le_csInf ⟨frobeniusNorm V, 0, 0, isNonnegMatrix_zero, isNonnegMatrix_zero, by simp⟩ ?_
    rintro x ⟨W, H, hW, hH, rfl⟩
    have hopt := hSketchOpt W H hW hH
    have htri1 : frobeniusNorm (V - WStar * HStar) ≤
        frobeniusNorm (V - A * B) + frobeniusNorm (A * B - WStar * HStar) := by
      have hsplit : V - WStar * HStar = (V - A * B) + (A * B - WStar * HStar) := by abel
      rw [hsplit]
      exact frobeniusNorm_add_le _ _
    have htri2 : frobeniusNorm (A * B - W * H) ≤
        frobeniusNorm (V - A * B) + frobeniusNorm (V - W * H) := by
      have hsplit : A * B - W * H = -(V - A * B) + (V - W * H) := by abel
      rw [hsplit]
      calc
        frobeniusNorm (-(V - A * B) + (V - W * H))
          ≤ frobeniusNorm (-(V - A * B)) + frobeniusNorm (V - W * H) :=
            frobeniusNorm_add_le _ _
        _ = frobeniusNorm (V - A * B) + frobeniusNorm (V - W * H) := by
            rw [frobeniusNorm_neg]
    linarith
  linarith

end LAISketch

section LAICurvatureAndConvergence

/-- LAI-SNMPBB objective `f_LAI(W, H; λ) = f(A B, W, H; λ)` replacing `V` by `A B`. -/
def laiSnmpbbObj {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) : ℝ :=
  snmpbbObj (A * B) W H lam

/-- LAI-SNMPBB `W`-gradient `∇_W f_LAI(W) = W H Hᵀ - A B Hᵀ + λ W - λ Hᵀ`. -/
def laiSnmpbbGradW {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    Matrix n r ℝ :=
  snmpbbGradW (A * B) W H lam

/-- LAI-SNMPBB `H`-gradient `∇_H f_LAI(H) = Wᵀ W H - Wᵀ A B + λ H - λ Wᵀ`. -/
def laiSnmpbbGradH {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    Matrix r n ℝ :=
  snmpbbGradH (A * B) W H lam

theorem laiSnmpbbObj_def {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    laiSnmpbbObj A B W H lam = snmpbbObj (A * B) W H lam := by
  unfold laiSnmpbbObj; rfl

theorem laiSnmpbbGradW_def {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    laiSnmpbbGradW A B W H lam = W * H * Hᵀ - (A * B) * Hᵀ + lam • W - lam • Hᵀ := by
  unfold laiSnmpbbGradW
  exact snmpbbGradW_def (A * B) W H lam

theorem laiSnmpbbGradH_def {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    laiSnmpbbGradH A B W H lam = Wᵀ * W * H - Wᵀ * (A * B) + lam • H - lam • Wᵀ := by
  unfold laiSnmpbbGradH
  exact snmpbbGradH_def (A * B) W H lam

/-- **LAI gradient bias identity**:
`∇_W f_LAI(W) - ∇_W f(W) = (V - A B) Hᵀ`, independent of `W`. -/
theorem laiSnmpbbGradW_bias {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (V : Matrix n n ℝ) (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ)
    (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    laiSnmpbbGradW A B W H lam - snmpbbGradW V W H lam = (V - A * B) * Hᵀ := by
  rw [laiSnmpbbGradW_def, snmpbbGradW_def, Matrix.sub_mul]
  abel

/-- **LAI gradient error bound**:
`‖∇_W f_LAI(W) - ∇_W f(W)‖_F ≤ μ ‖H‖_F` for all `W`, where `μ = ‖V - A B‖_F`. -/
theorem laiSnmpbbGradW_error_le {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (V : Matrix n n ℝ) (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ)
    (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    frobeniusNorm (laiSnmpbbGradW A B W H lam - snmpbbGradW V W H lam) ≤
      laiApproxError V A B * frobeniusNorm H := by
  rw [laiSnmpbbGradW_bias, laiApproxError_def]
  calc
    frobeniusNorm ((V - A * B) * Hᵀ)
      ≤ frobeniusNorm (V - A * B) * frobeniusNorm Hᵀ := frobeniusNorm_mul_le _ _
    _ = frobeniusNorm (V - A * B) * frobeniusNorm H := by rw [frobeniusNorm_transpose]

/-- Symmetric counterpart of `laiSnmpbbGradW_bias` for the `H`-gradient:
`∇_H f_LAI(H) - ∇_H f(H) = Wᵀ (V - A B)`. -/
theorem laiSnmpbbGradH_bias {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (V : Matrix n n ℝ) (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ)
    (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    laiSnmpbbGradH A B W H lam - snmpbbGradH V W H lam = Wᵀ * (V - A * B) := by
  rw [laiSnmpbbGradH_def, snmpbbGradH_def, Matrix.mul_sub]
  abel

/-- Symmetric counterpart of `laiSnmpbbGradW_error_le` for the `H`-gradient:
`‖∇_H f_LAI(H) - ∇_H f(H)‖_F ≤ μ ‖W‖_F` for all `H`. -/
theorem laiSnmpbbGradH_error_le {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (V : Matrix n n ℝ) (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ)
    (W : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    frobeniusNorm (laiSnmpbbGradH A B W H lam - snmpbbGradH V W H lam) ≤
      laiApproxError V A B * frobeniusNorm W := by
  rw [laiSnmpbbGradH_bias, laiApproxError_def]
  calc
    frobeniusNorm (Wᵀ * (V - A * B))
      ≤ frobeniusNorm Wᵀ * frobeniusNorm (V - A * B) := frobeniusNorm_mul_le _ _
    _ = frobeniusNorm (V - A * B) * frobeniusNorm W := by
        rw [frobeniusNorm_transpose, mul_comm]

/-- **Barzilai-Borwein secant curvature invariance for LAI-SNMPBB**:
the gradient difference `Y_{k-1}^{LAI}` on the sketched objective equals
`(W_k - W_{k-1})(H Hᵀ + λ I_r)`, matching the exact full-matrix gradient difference
`Y_{k-1}^{true}` because the constant bias `(V - A B) Hᵀ` cancels. -/
theorem laiSnmpbb_secantY_eq {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ] [DecidableEq r]
    (V : Matrix n n ℝ) (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ)
    (W₁ W₂ : Matrix n r ℝ) (H : Matrix r n ℝ) (lam : ℝ) :
    laiSnmpbbGradW A B W₁ H lam - laiSnmpbbGradW A B W₂ H lam =
      (W₁ - W₂) * (H * Hᵀ + lam • 1) ∧
    laiSnmpbbGradW A B W₁ H lam - laiSnmpbbGradW A B W₂ H lam =
      snmpbbGradW V W₁ H lam - snmpbbGradW V W₂ H lam := by
  unfold laiSnmpbbGradW
  exact ⟨snmpbbGradW_sub_eq (A * B) W₁ W₂ H lam,
    (snmpbbGradW_sub_eq (A * B) W₁ W₂ H lam).trans (snmpbbGradW_sub_eq V W₁ W₂ H lam).symm⟩

/-- **Exact Barzilai-Borwein step-size invariance for LAI-SNMPBB**:
at any pair of iterates `(W_{k-1}, W_k)`, both the unclamped and clamped Barzilai-Borwein step
sizes computed from `f_LAI` equal those computed from the exact full-rank objective `f`. -/
theorem laiSnmpbb_clampedBBStep_eq {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (V : Matrix n n ℝ) (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ)
    (WPrev WCurr : Matrix n r ℝ) (H : Matrix r n ℝ) (lam αMin αMax : ℝ) :
    let S := WCurr - WPrev
    let YLAI := laiSnmpbbGradW A B WCurr H lam - laiSnmpbbGradW A B WPrev H lam
    let YTrue := snmpbbGradW V WCurr H lam - snmpbbGradW V WPrev H lam
    rawBBStep S YLAI = rawBBStep S YTrue ∧
    clampedBBStep αMin αMax S YLAI = clampedBBStep αMin αMax S YTrue := by
  classical
  intro S YLAI YTrue
  have hY : YLAI = YTrue := (laiSnmpbb_secantY_eq V A B WCurr WPrev H lam).2
  rw [hY]
  exact ⟨rfl, rfl⟩

/-- **Global convergence of LAI-SNMPBB (`W`-subproblem)**:
applying NMPBB to `f_LAI(W, H; λ)` converges globally to first-order stationary points of the
sketched objective. -/
theorem laiSnmpbb_convergence_W {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (H : Matrix r n ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {W₀ : Matrix n r ℝ} (hW₀ : IsNonnegMatrix W₀)
    {α₀ αMin αMax ρ₀ φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    (hρ₀ : 0 < ρ₀) (hLρStrict : spectralNorm (H * Hᵀ) + lam < 2 * ρ₀)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : Matrix n r ℝ → ℝ := fun W ↦ laiSnmpbbObj A B W H lam
    let g : Matrix n r ℝ → Matrix n r ℝ := fun W ↦ laiSnmpbbGradW A B W H lam
    let W := nmpbbIterate f g W₀ α₀ αMin αMax ρ₀ φ τ η θ
    let D := nmpbbDir f g W₀ α₀ αMin αMax ρ₀ φ τ η θ
    let F := nmpbbRef f g W₀ α₀ αMin αMax ρ₀ φ τ η θ
    (∀ k, IsNonnegMatrix (W k)) ∧
    Tendsto (fun k ↦ frobeniusNorm (D k)) atTop (𝓝 0) ∧
    (∃ FStar : ℝ, 0 ≤ FStar ∧ Tendsto F atTop (𝓝 FStar) ∧
      Tendsto (fun k ↦ f (W k)) atTop (𝓝 FStar)) ∧
    (∀ {ψ : ℕ → ℕ} {WStar : Matrix n r ℝ}, StrictMono ψ →
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := r) (α := ℝ)
       Tendsto (fun j ↦ W (ψ j)) atTop (𝓝 WStar)) →
      IsFirstOrderStationary g WStar) :=
  snmpbb_convergence_W (A * B) H hlam hW₀ hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφ1 hφθ hτ0 hτ1

/-- **Global convergence of LAI-SNMPBB (`H`-subproblem)**:
symmetric counterpart of `laiSnmpbb_convergence_W` when updating `H` with `W` held fixed. -/
theorem laiSnmpbb_convergence_H {n r ℓ : Type*} [Fintype n] [Fintype r] [Fintype ℓ]
    (A : Matrix n ℓ ℝ) (B : Matrix ℓ n ℝ) (W : Matrix n r ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {H₀ : Matrix r n ℝ} (hH₀ : IsNonnegMatrix H₀)
    {α₀ αMin αMax ρ₀ φ τ : ℝ}
    (hαMin : 0 < αMin) (hα₀ : αMin ≤ α₀ ∧ α₀ ≤ αMax)
    (hρ₀ : 0 < ρ₀) (hLρStrict : spectralNorm (Wᵀ * W) + lam < 2 * ρ₀)
    {η θ : ℕ → ℝ} {ηMax : ℝ} (hη0 : ∀ k, 0 ≤ η k) (hηhi : ∀ k, η k ≤ ηMax) (hηMax : ηMax < 1)
    {θMin θMax : ℝ} (hθMin : 0 < θMin) (hθlo : ∀ k, θMin ≤ θ k) (hθhi : ∀ k, θ k ≤ θMax)
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hφθ : θMax < φ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let f : Matrix r n ℝ → ℝ := fun H ↦ laiSnmpbbObj A B W H lam
    let g : Matrix r n ℝ → Matrix r n ℝ := fun H ↦ laiSnmpbbGradH A B W H lam
    let Hseq := nmpbbIterate f g H₀ α₀ αMin αMax ρ₀ φ τ η θ
    let D := nmpbbDir f g H₀ α₀ αMin αMax ρ₀ φ τ η θ
    let F := nmpbbRef f g H₀ α₀ αMin αMax ρ₀ φ τ η θ
    (∀ k, IsNonnegMatrix (Hseq k)) ∧
    Tendsto (fun k ↦ frobeniusNorm (D k)) atTop (𝓝 0) ∧
    (∃ FStar : ℝ, 0 ≤ FStar ∧ Tendsto F atTop (𝓝 FStar) ∧
      Tendsto (fun k ↦ f (Hseq k)) atTop (𝓝 FStar)) ∧
    (∀ {ψ : ℕ → ℕ} {HStar : Matrix r n ℝ}, StrictMono ψ →
      (let _ := Matrix.frobeniusSeminormedAddCommGroup (m := r) (n := n) (α := ℝ)
       Tendsto (fun j ↦ Hseq (ψ j)) atTop (𝓝 HStar)) →
      IsFirstOrderStationary g HStar) :=
  snmpbb_convergence_H (A * B) W hlam hH₀ hαMin hα₀ hρ₀ hLρStrict
    hη0 hηhi hηMax hθMin hθlo hθhi hφ0 hφ1 hφθ hτ0 hτ1

/-- Genuine-carrier `2 × 2` counterexample showing that the residual gap inequality
`‖V - W* H*‖_F - optNmfResidual V r ≤ 2 ‖V - A B‖_F` requires global optimality on the sketched NMF
problem rather than mere first-order stationarity / algorithmic fixed-point convergence of
LAI-SNMPBB: on `V = diag(4, 1)` with exact sketch `A = I_2, B = V` (`laiApproxError V A B = 0`) and
`λ = 1`, the nonzero symmetric nonnegative pair `W* = E_{22}, H* = E_{22}` has vanishing partial
gradients `∇_W f_LAI(W*, H*) = 0` and `∇_H f_LAI(W*, H*) = 0` (hence is a fixed point of
`nmpbbIterate` in both variables), yet `‖V - W* H*‖_F - optNmfResidual V (Fin 2) = 4 > 0`. -/
theorem exists_lai_stationary_violates_residual_gap :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 4 else 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := V
    let WStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 0 else 1
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := WStarᵀ
    V.IsSymm ∧ IsNonnegMatrix V ∧
    IsNonnegMatrix WStar ∧ IsNonnegMatrix HStar ∧ WStar ≠ 0 ∧
    laiSnmpbbGradW A B WStar HStar 1 = 0 ∧
    laiSnmpbbGradH A B WStar HStar 1 = 0 ∧
    IsFirstOrderStationary (fun W ↦ laiSnmpbbGradW A B W HStar 1) WStar ∧
    IsFirstOrderStationary (fun H ↦ laiSnmpbbGradH A B WStar H 1) HStar ∧
    (∀ k, nmpbbIterate (fun W ↦ laiSnmpbbObj A B W HStar 1)
      (fun W ↦ laiSnmpbbGradW A B W HStar 1)
      WStar 1 (1 / 10) 10 2 (4 / 5) (1 / 2)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000) k = WStar) ∧
    laiApproxError V A B = 0 ∧
    optNmfResidual V (Fin 2) = 0 ∧
    2 * laiApproxError V A B < frobeniusNorm (V - WStar * HStar) - optNmfResidual V (Fin 2) := by
  intro V A B WStar HStar
  have hSymmV : V.IsSymm := Matrix.isSymm_diagonal _
  have hNonnegV : IsNonnegMatrix V := by
    rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hNonnegW : IsNonnegMatrix WStar := by
    rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [WStar]
  have hNonnegH : IsNonnegMatrix HStar := by
    rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [HStar, WStar]
  have hWne : WStar ≠ 0 := by
    intro h0
    have h11 := congr_fun (congr_fun h0 1) 1
    simp [WStar] at h11
  have hGradW : laiSnmpbbGradW A B WStar HStar 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [laiSnmpbbGradW_def, A, B, V, WStar, HStar]
  have hGradH : laiSnmpbbGradH A B WStar HStar 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [laiSnmpbbGradH_def, A, B, V, WStar, HStar]
  have hStatW : IsFirstOrderStationary (fun W ↦ laiSnmpbbGradW A B W HStar 1) WStar := by
    rw [isFirstOrderStationary_iff_kkt]
    exact ⟨hNonnegW, fun i j ↦ by simp [hGradW], fun i j ↦ by simp [hGradW]⟩
  have hStatH : IsFirstOrderStationary (fun H ↦ laiSnmpbbGradH A B WStar H 1) HStar := by
    rw [isFirstOrderStationary_iff_kkt]
    exact ⟨hNonnegH, fun i j ↦ by simp [hGradH], fun i j ↦ by simp [hGradH]⟩
  have hFixed : ∀ k, nmpbbIterate (fun W ↦ laiSnmpbbObj A B W HStar 1)
      (fun W ↦ laiSnmpbbGradW A B W HStar 1)
      WStar 1 (1 / 10) 10 2 (4 / 5) (1 / 2)
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000) k = WStar := by
    intro k
    induction k with
    | zero => exact nmpbbIterate_zero _ _ _ _ _ _ _ _ _ _ _
    | succ k ih =>
      rw [nmpbbIterate_succ, nmpbbDir_def]
      have hTrial : nmpbbTrial (fun W ↦ laiSnmpbbObj A B W HStar 1)
          (fun W ↦ laiSnmpbbGradW A B W HStar 1) WStar 1 (1 / 10) 10 2 (4 / 5) (1 / 2)
          (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000) k = WStar := by
        rw [nmpbbTrial_def, ih]
        have hD0 : scaledProjGrad (fun W ↦ laiSnmpbbGradW A B W HStar 1) (1 / 2) WStar = 0 :=
          (scaledProjGrad_eq_zero_iff hNonnegW (by norm_num)).mpr hStatW
        rw [hD0, add_zero]
      rw [hTrial]
      set αk := nmpbbBBStep (fun W ↦ laiSnmpbbObj A B W HStar 1)
        (fun W ↦ laiSnmpbbGradW A B W HStar 1) WStar 1 (1 / 10) 10 2 (4 / 5) (1 / 2)
        (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 1000) k
      have hαk : 0 < αk := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10)
        (nmpbbBBStep_mem_Icc ⟨by norm_num, by norm_num⟩ _ _ k).1
      have hDk : scaledProjGrad (fun W ↦ laiSnmpbbGradW A B W HStar 1) αk WStar = 0 :=
        (scaledProjGrad_eq_zero_iff hNonnegW hαk).mpr hStatW
      rw [hDk, smul_zero, add_zero]
  have hErr0 : laiApproxError V A B = 0 := by
    rw [laiApproxError_def]
    simp [A, B]
  have hOpt0 : optNmfResidual V (Fin 2) = 0 := by
    let WOpt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 2 else 1
    have hWOpt : IsNonnegMatrix WOpt := by
      rw [isNonnegMatrix_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [WOpt]
    have hFac : V - WOpt * WOpt = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, WOpt]; norm_num
    refine le_antisymm ?_ (optNmfResidual_nonneg V (Fin 2))
    calc
      optNmfResidual V (Fin 2) ≤ frobeniusNorm (V - WOpt * WOpt) :=
        optNmfResidual_le V hWOpt hWOpt
      _ = 0 := by rw [hFac, frobeniusNorm_zero]
  have hRes : frobeniusNorm (V - WStar * HStar) = 4 := by
    simp only [frobeniusNorm_def, frobeniusInner_def, Fin.sum_univ_two, V, WStar, HStar,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    have h16 : ((4 - (0 * 0 + 0 * 0)) * (4 - (0 * 0 + 0 * 0)) +
        (0 - (0 * 0 + 0 * 1)) * (0 - (0 * 0 + 0 * 1)) +
        ((0 - (0 * 0 + 1 * 0)) * (0 - (0 * 0 + 1 * 0)) +
          (1 - (0 * 0 + 1 * 1)) * (1 - (0 * 0 + 1 * 1))) : ℝ) = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  refine ⟨hSymmV, hNonnegV, hNonnegW, hNonnegH, hWne, hGradW, hGradH, hStatW, hStatH,
    hFixed, hErr0, hOpt0, ?_⟩
  rw [hErr0, hOpt0, hRes]
  norm_num

/-- Genuine-carrier `2 × 2` counterexample showing that on non-collinear matrices `S, Y` with
`⟪S, Y⟫_F > 0`, the primary Barzilai–Borwein step `α_BB1 = ⟪S, S⟫_F / ⟪S, Y⟫_F` (`rawBBStep S Y`)
strictly exceeds the least-squares residual of `α_BB2 = ⟪S, Y⟫_F / ⟪Y, Y⟫_F` (`rawBB2Step S Y`)
for `min_α ‖S - α Y‖_F²`. -/
theorem exists_rawBBStep_not_minimizer_sub_smul :
    ∃ S Y : Matrix (Fin 2) (Fin 2) ℝ,
      0 < frobeniusInner S Y ∧
      frobeniusNorm (S - rawBB2Step S Y • Y) ^ 2 <
        frobeniusNorm (S - rawBBStep S Y • Y) ^ 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ ↦ 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 2
  refine ⟨S, Y, ?_, ?_⟩
  · simp only [frobeniusInner_def, S, Y, Fin.sum_univ_two, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    norm_num
  · simp only [rawBB2Step_def, rawBBStep_def, frobeniusNorm_def, frobeniusInner_def,
      S, Y, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num

end LAICurvatureAndConvergence

end Papers.arxiv_2606_02887
