module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Real Skew-Symmetric Canonical Block Form and the Fermionic Covariance Spectrahedron

This module formalizes the canonical $2 \times 2$ orthogonal block diagonalization of real
antisymmetric $2n \times 2n$ matrices (Supplemental Material §SI, Eq. (S2)) and the equivalence
between the operator-norm and spectrahedral descriptions of the physical fermionic covariance
body $\mathcal{K}_n$ (Main text Eq. (2), Supplemental Material Eq. (S3)), together with its
orthogonal invariance, Frobenius bound, and spectral-ray feasibility characterization (Eq. (S33))
from Stuart Hadfield, *"No Free Compression in Quantum Relaxations for Optimization"*
(`arXiv:2608.25151`).

## Main definitions

* `skewBlock2x2`: the $2n \times 2n$ real block-diagonal skew-symmetric matrix
  $\bigoplus_{j=0}^{n-1} \begin{pmatrix} 0 & \lambda_j \\ -\lambda_j & 0 \end{pmatrix}$.
* `covarianceBody`: the fermionic covariance spectrahedron
  $\mathcal{K}_n = \{ \Gamma \in \mathbb{R}^{2n \times 2n} : \Gamma^T = -\Gamma,
  \|\Gamma\|_{\mathrm{op}} \le 1 \}$.

## Main results

* `exists_orthogonal_skewBlock2x2`: orthogonal block diagonalization $O \Gamma O^T =
  \bigoplus_j \begin{pmatrix} 0 & \lambda_j \\ -\lambda_j & 0 \end{pmatrix}$ with
  $O \in O(2n)$ and $\lambda_j \ge 0$.
* `exists_specialOrthogonal_skewBlock2x2`: special-orthogonal block diagonalization with
  $O \in SO(2n)$ (for $n \ge 1$).
* `mem_covarianceBody_iff_posSemidef`: $\Gamma \in \mathcal{K}_n \iff \Gamma^T = -\Gamma \land
  I + i \Gamma \succeq 0$.
* `covarianceBody_orthogonal_conj`: orthogonal conjugation preserves $\mathcal{K}_n$.
* `sum_sq_le_two_mul_of_mem_covarianceBody`: Frobenius bound $\|\Gamma\|_F^2 \le 2n$.
* `smul_mem_covarianceBody_iff`: covariance ray feasibility $\tau T \in \mathcal{K}_n \iff
  \tau \|T\|_{\mathrm{op}} \le 1$.
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Canonical $2 \times 2$ skew-symmetric block matrices -/

/-- The canonical $2n \times 2n$ real skew-symmetric block-diagonal matrix
$\bigoplus_{j=0}^{n-1} \begin{pmatrix} 0 & \lambda_j \\ -\lambda_j & 0 \end{pmatrix}$. -/
def skewBlock2x2 (n : ℕ) (lam : Fin n → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b =>
    if a.val % 2 = 0 ∧ b.val = a.val + 1 then
      lam ⟨a.val / 2, by omega⟩
    else if b.val % 2 = 0 ∧ a.val = b.val + 1 then
      -lam ⟨b.val / 2, by omega⟩
    else 0

/-- The $(2j, 2j+1)$ entry of `skewBlock2x2 n lam` is `lam j`. -/
@[simp]
theorem skewBlock2x2_even_odd {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    skewBlock2x2 n lam ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = lam j := by
  have h1 : (2 * j.val) % 2 = 0 ∧ 2 * j.val + 1 = 2 * j.val + 1 := ⟨by omega, rfl⟩
  simp only [skewBlock2x2, of_apply, h1]
  exact congrArg lam (Fin.ext (by dsimp; omega))

/-- The $(2j+1, 2j)$ entry of `skewBlock2x2 n lam` is `-lam j`. -/
@[simp]
theorem skewBlock2x2_odd_even {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    skewBlock2x2 n lam ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ = -lam j := by
  have h1 : ¬ ((2 * j.val + 1) % 2 = 0 ∧ 2 * j.val = 2 * j.val + 1 + 1) := by omega
  have h2 : (2 * j.val) % 2 = 0 ∧ 2 * j.val + 1 = 2 * j.val + 1 := ⟨by omega, rfl⟩
  simp only [skewBlock2x2, of_apply, h1, h2, ↓reduceIte]
  exact congrArg (fun x => -lam x) (Fin.ext (by dsimp; omega))

/-- Off-block entries of `skewBlock2x2 n lam` vanish. -/
theorem skewBlock2x2_apply_eq_zero {n : ℕ} (lam : Fin n → ℝ) {a b : Fin (2 * n)}
    (h1 : ¬ (a.val % 2 = 0 ∧ b.val = a.val + 1))
    (h2 : ¬ (b.val % 2 = 0 ∧ a.val = b.val + 1)) :
    skewBlock2x2 n lam a b = 0 := by
  simp only [skewBlock2x2, of_apply, h1, h2, ↓reduceIte]

/-- `skewBlock2x2 n lam` is real antisymmetric. -/
theorem skewBlock2x2_transpose {n : ℕ} (lam : Fin n → ℝ) :
    (skewBlock2x2 n lam)ᵀ = -skewBlock2x2 n lam := by
  ext a b
  rw [transpose_apply, Matrix.neg_apply]
  simp only [skewBlock2x2, of_apply]
  split_ifs <;> first | omega | ring

/-- Action of `skewBlock2x2 n lam` on a vector at an even coordinate `2j`. -/
theorem skewBlock2x2_mulVec_even {n : ℕ} (lam : Fin n → ℝ) (v : Fin (2 * n) → ℝ) (j : Fin n) :
    (skewBlock2x2 n lam *ᵥ v) ⟨2 * j.val, by omega⟩ = lam j * v ⟨2 * j.val + 1, by omega⟩ := by
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨2 * j.val + 1, by omega⟩]
  · rw [skewBlock2x2_even_odd]
  · intro b _ hb
    have hb' : b.val ≠ 2 * j.val + 1 := fun h => hb (Fin.ext h)
    rw [skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega), zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Action of `skewBlock2x2 n lam` on a vector at an odd coordinate `2j + 1`. -/
theorem skewBlock2x2_mulVec_odd {n : ℕ} (lam : Fin n → ℝ) (v : Fin (2 * n) → ℝ) (j : Fin n) :
    (skewBlock2x2 n lam *ᵥ v) ⟨2 * j.val + 1, by omega⟩ = -lam j * v ⟨2 * j.val, by omega⟩ := by
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨2 * j.val, by omega⟩]
  · rw [skewBlock2x2_odd_even]
  · intro b _ hb
    have hb' : b.val ≠ 2 * j.val := fun h => hb (Fin.ext h)
    rw [skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega), zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Helper equivalence pairing `Fin n × Fin 2` with `Fin (2 * n)` via `(j, 0) ↦ 2j`,
`(j, 1) ↦ 2j + 1`. -/
def evenOddEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun a := (⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv a := by ext; dsimp; omega

/-- Splitting a sum over `Fin (2 * n)` into even and odd pairs. -/
theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ a : Fin (2 * n), f a =
      ∑ j : Fin n, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (evenOddEquiv n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Norm squared of `skewBlock2x2 n lam *ᵥ v` in terms of pair coordinates. -/
theorem norm_sq_skewBlock2x2_mulVec {n : ℕ} (lam : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖(EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm (skewBlock2x2 n lam *ᵥ v.ofLp)‖ ^ 2 =
      ∑ j : Fin n, (lam j) ^ 2 *
        (v.ofLp ⟨2 * j.val, by omega⟩ ^ 2 + v.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  change ∑ a : Fin (2 * n), ((skewBlock2x2 n lam *ᵥ v.ofLp) a) ^ 2 = _
  rw [sum_fin_two_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [skewBlock2x2_mulVec_even, skewBlock2x2_mulVec_odd]
  ring

/-- Operator norm bound for `skewBlock2x2 n lam`: bounded by `c ≥ 0` iff all `|lam j| ≤ c`. -/
theorem l2_opNorm_skewBlock2x2_le_iff {n : ℕ} (lam : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ‖skewBlock2x2 n lam‖ ≤ c ↔ ∀ j : Fin n, |lam j| ≤ c := by
  constructor
  · intro h j
    have h1 := Matrix.norm_apply_le_l2_opNorm (skewBlock2x2 n lam)
      ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩
    rw [skewBlock2x2_even_odd, Real.norm_eq_abs] at h1
    exact h1.trans h
  · intro h
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
    change ‖(skewBlock2x2 n lam).toEuclideanLin v‖ ≤ c * ‖v‖
    have hv_sq : ‖v‖ ^ 2 =
        ∑ j : Fin n, (v.ofLp ⟨2 * j.val, by omega⟩ ^ 2 +
          v.ofLp ⟨2 * j.val + 1, by omega⟩ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact sum_fin_two_mul n (fun a => v.ofLp a ^ 2)
    have hsq : ‖(skewBlock2x2 n lam).toEuclideanLin v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      change ‖(EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm (skewBlock2x2 n lam *ᵥ v.ofLp)‖ ^ 2 ≤ _
      rw [norm_sq_skewBlock2x2_mulVec, mul_pow, hv_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : (lam j) ^ 2 ≤ c ^ 2 := by
        nlinarith [h j, abs_nonneg (lam j), sq_abs (lam j)]
      exact mul_le_mul_of_nonneg_right hj (by positivity)
    nlinarith [norm_nonneg ((skewBlock2x2 n lam).toEuclideanLin v),
      mul_nonneg hc (norm_nonneg v)]

/-- Each block magnitude `|lam j|` is bounded by `‖skewBlock2x2 n lam‖`. -/
theorem abs_le_l2_opNorm_skewBlock2x2 {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    |lam j| ≤ ‖skewBlock2x2 n lam‖ :=
  (l2_opNorm_skewBlock2x2_le_iff lam (norm_nonneg _)).mp le_rfl j

/-- For `n ≥ 1`, `‖skewBlock2x2 n lam‖` equals the maximum of `|lam j|`. -/
theorem l2_opNorm_skewBlock2x2_eq_sup' {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) :
    ‖skewBlock2x2 n lam‖ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        (fun j => |lam j|) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  apply le_antisymm
  · refine (l2_opNorm_skewBlock2x2_le_iff lam ?_).mpr fun j =>
      Finset.le_sup' (fun k => |lam k|) (Finset.mem_univ j)
    exact le_trans (abs_nonneg (lam ⟨0, by omega⟩))
      (Finset.le_sup' (fun k => |lam k|) (Finset.mem_univ ⟨0, by omega⟩))
  · exact Finset.sup'_le hne _ fun j _ => abs_le_l2_opNorm_skewBlock2x2 lam j

/-- Squared Frobenius sum of `skewBlock2x2 n lam`. -/
theorem sum_sq_skewBlock2x2 {n : ℕ} (lam : Fin n → ℝ) :
    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (skewBlock2x2 n lam a b) ^ 2 =
      2 * ∑ j : Fin n, (lam j) ^ 2 := by
  rw [sum_fin_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∑ b : Fin (2 * n), (skewBlock2x2 n lam ⟨2 * j.val, by omega⟩ b) ^ 2 =
      (lam j) ^ 2 := by
    rw [Finset.sum_eq_single ⟨2 * j.val + 1, by omega⟩]
    · rw [skewBlock2x2_even_odd]
    · intro b _ hb
      have hb' : b.val ≠ 2 * j.val + 1 := fun h => hb (Fin.ext h)
      rw [skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega)]
      norm_num
    · intro h; exact absurd (mem_univ _) h
  have h2 : ∑ b : Fin (2 * n), (skewBlock2x2 n lam ⟨2 * j.val + 1, by omega⟩ b) ^ 2 =
      (lam j) ^ 2 := by
    rw [Finset.sum_eq_single ⟨2 * j.val, by omega⟩]
    · rw [skewBlock2x2_odd_even]; ring
    · intro b _ hb
      have hb' : b.val ≠ 2 * j.val := fun h => hb (Fin.ext h)
      rw [skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega)]
      norm_num
    · intro h; exact absurd (mem_univ _) h
  rw [h1, h2]; ring

/-! ### Orthogonal invariance of operator norm and Frobenius sum -/

private theorem orthogonal_mul_transpose {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) : O * Oᵀ = 1 := by
  simpa [Matrix.mem_orthogonalGroup_iff] using hO

private theorem orthogonal_transpose_mul {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Oᵀ * O = 1 := by
  simpa [Matrix.mem_orthogonalGroup_iff'] using hO

private theorem transpose_mem_orthogonalGroup {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Oᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
  exact orthogonal_transpose_mul hO

private theorem map_ofReal_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

/-- Multiplying a Euclidean vector by an orthogonal matrix preserves its `ℓ²` norm. -/
theorem norm_orthogonal_mulVec {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : ∀ w : Fin d → ℝ, ∑ i, w i ^ 2 = w ⬝ᵥ w := by
      intro w; simp [dotProduct, sq]
    change ∑ i, (O *ᵥ v.ofLp) i ^ 2 = ∑ i, v.ofLp i ^ 2
    rw [h1, h1, Matrix.dotProduct_mulVec]
    have hvm : (O *ᵥ v.ofLp) ᵥ* O = Oᵀ *ᵥ (O *ᵥ v.ofLp) := by
      simpa only [transpose_transpose] using Matrix.vecMul_transpose Oᵀ (O *ᵥ v.ofLp)
    rw [hvm, Matrix.mulVec_mulVec, orthogonal_transpose_mul hO, Matrix.one_mulVec]
  nlinarith [norm_nonneg (O.toEuclideanLin v), norm_nonneg v]

/-- Orthogonal conjugation preserves the real `ℓ²` operator norm of a matrix. -/
theorem l2_opNorm_orthogonal_conj {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖O * A * Oᵀ‖ = ‖A‖ := by
  have hOt : Oᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := transpose_mem_orthogonalGroup hO
  have hle : ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (_ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      (B : Matrix (Fin d) (Fin d) ℝ), ‖Q * B * Qᵀ‖ ≤ ‖B‖ := by
    intro Q hQ B
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
    change ‖(Q * B * Qᵀ).toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖
    have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := transpose_mem_orthogonalGroup hQ
    have hcomp : (Q * B * Qᵀ).toEuclideanLin v =
        Q.toEuclideanLin (B.toEuclideanLin (Qᵀ.toEuclideanLin v)) := by
      ext i
      change ((Q * B * Qᵀ) *ᵥ v.ofLp) i = (Q *ᵥ (B *ᵥ (Qᵀ *ᵥ v.ofLp))) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hcomp, norm_orthogonal_mulVec hQ]
    calc
      ‖B.toEuclideanLin (Qᵀ.toEuclideanLin v)‖ ≤ ‖B‖ * ‖Qᵀ.toEuclideanLin v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact ContinuousLinearMap.le_opNorm
          ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B) (Qᵀ.toEuclideanLin v)
      _ = ‖B‖ * ‖v‖ := by rw [norm_orthogonal_mulVec hQt]
  apply le_antisymm (hle O hO A)
  have hback : Oᵀ * (O * A * Oᵀ) * Oᵀᵀ = A := by
    rw [transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, orthogonal_transpose_mul hO,
      Matrix.mul_one, ← Matrix.mul_assoc, orthogonal_transpose_mul hO, Matrix.one_mul]
  calc
    ‖A‖ = ‖Oᵀ * (O * A * Oᵀ) * Oᵀᵀ‖ := by rw [hback]
    _ ≤ ‖O * A * Oᵀ‖ := hle Oᵀ hOt (O * A * Oᵀ)

/-- Orthogonal conjugation preserves the squared Frobenius sum of a real matrix. -/
theorem sum_sq_orthogonal_conj {d : ℕ} {O : Matrix (Fin d) (Fin d) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, (O * A * Oᵀ) i j ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  have htr : ∀ B : Matrix (Fin d) (Fin d) ℝ, ∑ i, ∑ j, (B i j) ^ 2 = (Bᵀ * B).trace := by
    intro B
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.diag, Matrix.mul_apply, sq]
  rw [htr, htr]
  have hcalc : (O * A * Oᵀ)ᵀ * (O * A * Oᵀ) = O * (Aᵀ * A) * Oᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O, orthogonal_transpose_mul hO, Matrix.one_mul]
  rw [hcalc, Matrix.trace_mul_cycle, orthogonal_transpose_mul hO, Matrix.one_mul]

/-! ### Canonical $2 \times 2$ block diagonalization of real skew-symmetric operators -/

private theorem exists_orthonormalBasis_skew_block :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = 2 * n →
      ∀ (T : E →ₗ[ℝ] E), (∀ x y, inner ℝ (T x) y = -inner ℝ x (T y)) →
      ∃ (b : OrthonormalBasis (Fin (2 * n)) ℝ E) (lam : Fin n → ℝ),
        (∀ j, 0 ≤ lam j) ∧
        ∀ j : Fin n,
          T (b ⟨2 * j.val, by omega⟩) = -lam j • b ⟨2 * j.val + 1, by omega⟩ ∧
          T (b ⟨2 * j.val + 1, by omega⟩) = lam j • b ⟨2 * j.val, by omega⟩
  | 0, E, _, _, _, hdim, _T, _ => by
    refine ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr hdim), Fin.elim0,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | n + 1, E, _, _, _, hdim, T, hT => by
    have hex_pair : ∃ (e0 e1 : E) (μ : ℝ),
        ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ inner ℝ e0 e1 = 0 ∧ 0 ≤ μ ∧
        T e0 = -μ • e1 ∧ T e1 = μ • e0 := by
      let S : E →ₗ[ℝ] E := -(T.comp T)
      have hSsymm : S.IsSymmetric := by
        intro x y
        simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_left, inner_neg_right,
          hT (T x) y, hT x (T y), neg_neg]
      have hinner_S : ∀ x : E, inner ℝ x (S x) = inner ℝ (T x) (T x) := by
        intro x
        simp only [S, LinearMap.neg_apply, LinearMap.comp_apply, inner_neg_right]
        exact (hT x (T x)).symm
      have hSnneg : ∀ x : E, 0 ≤ inner ℝ x (S x) := fun x => by
        rw [hinner_S x]; exact real_inner_self_nonneg
      let bS := hSsymm.eigenvectorBasis hdim
      let ev := hSsymm.eigenvalues hdim
      let i0 : Fin (2 * (n + 1)) := ⟨0, by omega⟩
      have hev_nn : 0 ≤ ev i0 := by
        have h1 := hSnneg (bS i0)
        rw [hSsymm.apply_eigenvectorBasis hdim i0, inner_smul_right,
          real_inner_self_eq_norm_sq, bS.orthonormal.1 i0] at h1
        simpa [ev] using h1
      by_cases hμ0 : ev i0 = 0
      · have hTzero : ∀ x : E, T x = 0 := by
          intro x
          have hSx : inner ℝ x (S x) = 0 := by
            have hle : inner ℝ x (S x) ≤ 0 := by
              rw [← bS.sum_repr' x]
              simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
                inner_smul_right, RCLike.conj_to_real]
              have hdiag : ∀ i : Fin (2 * (n + 1)),
                  inner ℝ (bS i) x *
                      (∑ j : Fin (2 * (n + 1)), inner ℝ (bS j) x * inner ℝ (bS j) (S (bS i))) =
                    (inner ℝ (bS i) x) ^ 2 * ev i := by
                intro i
                rw [Finset.sum_eq_single i]
                · rw [hSsymm.apply_eigenvectorBasis hdim i, inner_smul_right,
                    real_inner_self_eq_norm_sq, bS.orthonormal.1 i]
                  change inner ℝ (bS i) x * (inner ℝ (bS i) x * (ev i * 1 ^ 2)) =
                    (inner ℝ (bS i) x) ^ 2 * ev i
                  ring
                · intro j _ hji
                  rw [hSsymm.apply_eigenvectorBasis hdim i, inner_smul_right]
                  have hor : inner ℝ (bS j) (bS i) = 0 := bS.orthonormal.2 hji
                  rw [hor, mul_zero, mul_zero]
                · intro h; exact absurd (mem_univ _) h
              have hsum_eq :
                  ∑ i : Fin (2 * (n + 1)),
                      inner ℝ (bS i) x *
                        (∑ j : Fin (2 * (n + 1)), inner ℝ (bS j) x * inner ℝ (bS j) (S (bS i))) =
                    ∑ i : Fin (2 * (n + 1)), (inner ℝ (bS i) x) ^ 2 * ev i :=
                Finset.sum_congr rfl fun i _ => hdiag i
              rw [hsum_eq]
              refine Finset.sum_nonpos fun i _ => ?_
              have hi_le : ev i ≤ 0 := by
                have hanti := hSsymm.eigenvalues_antitone hdim (show i0 ≤ i from Fin.zero_le i)
                change ev i ≤ ev i0 at hanti
                linarith
              exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hi_le
            exact le_antisymm hle (hSnneg x)
          have hnorm : ‖T x‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq, ← hinner_S x, hSx]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
        have h01 : (⟨0, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (by norm_num)
        refine ⟨bS ⟨0, by omega⟩, bS ⟨1, by omega⟩, 0,
          bS.orthonormal.1 _, bS.orthonormal.1 _,
          bS.orthonormal.2 h01, le_rfl,
          by rw [hTzero]; simp, by rw [hTzero]; simp⟩
      · have hev_pos : 0 < ev i0 := lt_of_le_of_ne hev_nn (Ne.symm hμ0)
        let μ : ℝ := Real.sqrt (ev i0)
        have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hev_pos
        have hμ_sq : μ ^ 2 = ev i0 := Real.sq_sqrt hev_nn
        let e0 : E := bS i0
        let e1 : E := -(μ⁻¹) • T e0
        have he0_norm : ‖e0‖ = 1 := bS.orthonormal.1 i0
        have hTe0_norm_sq : ‖T e0‖ ^ 2 = ev i0 := by
          rw [← real_inner_self_eq_norm_sq, ← hinner_S e0,
            hSsymm.apply_eigenvectorBasis hdim i0, inner_smul_right,
            real_inner_self_eq_norm_sq, he0_norm]
          simp [ev]
        have he1_norm : ‖e1‖ = 1 := by
          have hsq : ‖e1‖ ^ 2 = 1 := by
            simp only [e1, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
              abs_of_pos hμ_pos, mul_pow, inv_pow, hTe0_norm_sq, hμ_sq]
            field_simp [hev_pos.ne']
          nlinarith [norm_nonneg e1]
        have horth : inner ℝ e0 e1 = 0 := by
          have hself : inner ℝ e0 (T e0) = 0 := by
            have := hT e0 e0
            rw [real_inner_comm] at this
            linarith
          simp [e1, inner_smul_right, hself]
        have hTe0 : T e0 = -μ • e1 := by
          simp only [e1, smul_smul]
          have hcoef : -μ * -μ⁻¹ = 1 := by field_simp [hμ_pos.ne']
          rw [hcoef, one_smul]
        have hTe1 : T e1 = μ • e0 := by
          have hTT : T (T e0) = -ev i0 • e0 := by
            have hS0 : S e0 = ev i0 • e0 := hSsymm.apply_eigenvectorBasis hdim i0
            simp only [S, LinearMap.neg_apply, LinearMap.comp_apply] at hS0
            have := congrArg Neg.neg hS0
            simpa using this
          simp only [e1, map_smul, hTT, smul_smul]
          congr 1
          rw [← hμ_sq]
          field_simp [hμ_pos.ne']
        exact ⟨e0, e1, μ, he0_norm, he1_norm, horth, hμ_pos.le, hTe0, hTe1⟩
    rcases hex_pair with ⟨e0, e1, μ, he0_norm, he1_norm, horth, hμ_nn, hTe0, hTe1⟩
    let W : Submodule ℝ E := Submodule.span ℝ ({e0, e1} : Set E)
    let Wp : Submodule ℝ E := Wᗮ
    have hrange_pair : Set.range ![e0, e1] = ({e0, e1} : Set E) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hpair_on : Orthonormal ℝ ![e0, e1] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [he0_norm, he1_norm, horth, real_inner_comm]
    have hW_dim : Module.finrank ℝ W = 2 := by
      have hli := hpair_on.linearIndependent
      have hspan : Submodule.span ℝ (Set.range ![e0, e1]) = W := by rw [hrange_pair]
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    have hWp_dim : Module.finrank ℝ Wp = 2 * n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal W
      change Module.finrank ℝ W + Module.finrank ℝ Wp = Module.finrank ℝ E at hadd
      omega
    have hT_mem_Wp : ∀ x : Wp, T x.1 ∈ Wp := by
      intro x
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hTw_mem_W : T w ∈ W := by
        have hw' : w ∈ Submodule.span ℝ (Set.range ![e0, e1]) := by rwa [hrange_pair]
        rw [Submodule.mem_span_range_iff_exists_fun] at hw'
        rcases hw' with ⟨c, rfl⟩
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, hTe0, hTe1]
        refine W.add_mem (W.smul_mem _ (W.smul_mem _ ?_)) (W.smul_mem _ (W.smul_mem _ ?_))
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      have hxTw : inner ℝ (T w) x.1 = 0 := x.2 (T w) hTw_mem_W
      have hsym := hT w x.1
      rw [hxTw] at hsym
      linarith
    let T' : Wp →ₗ[ℝ] Wp := LinearMap.codRestrict Wp (T.comp Wp.subtype) hT_mem_Wp
    have hT' : ∀ x y : Wp, inner ℝ (T' x) y = -inner ℝ x (T' y) := fun x y => hT x.1 y.1
    obtain ⟨b', lam', hlam'_nn, hb'⟩ :=
      exists_orthonormalBasis_skew_block n hWp_dim T' hT'
    let v : Fin (2 * (n + 1)) → E := fun a =>
      if _h0 : a.val = 0 then e0
      else if _h1 : a.val = 1 then e1
      else (b' ⟨a.val - 2, by omega⟩ : E)
    have hv0 : ∀ a : Fin (2 * (n + 1)), a.val = 0 → v a = e0 := fun a h => by
      dsimp only [v]; simp only [h, ↓reduceDIte]
    have hv1 : ∀ a : Fin (2 * (n + 1)), a.val = 1 → v a = e1 := fun a h => by
      dsimp only [v]; simp only [h, Nat.one_ne_zero, ↓reduceDIte]
    have hv2 : ∀ a : Fin (2 * (n + 1)), (h0 : a.val ≠ 0) → (h1 : a.val ≠ 1) →
        v a = (b' ⟨a.val - 2, by omega⟩ : E) := fun a h0 h1 => by
      dsimp only [v]; simp only [h0, h1, ↓reduceDIte]
    have hv_orth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      have he0_mem : e0 ∈ W := Submodule.subset_span (by simp)
      have he1_mem : e1 ∈ W := Submodule.subset_span (by simp)
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · have hij : i = j := Fin.ext (by omega)
          rw [hv0 i hi0, hv0 j hj0, real_inner_self_eq_norm_sq, he0_norm]
          simp [hij]
        · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
          rw [hv0 i hi0]
          simp only [hij, ↓reduceIte]
          by_cases hj1 : j.val = 1
          · rw [hv1 j hj1, horth]
          · rw [hv2 j hj0 hj1]
            exact (b' ⟨j.val - 2, by omega⟩).2 e0 he0_mem
      · by_cases hi1 : i.val = 1
        · by_cases hj0 : j.val = 0
          · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
            rw [hv1 i hi1, hv0 j hj0]
            simp only [hij, ↓reduceIte, real_inner_comm, horth]
          · by_cases hj1 : j.val = 1
            · have hij : i = j := Fin.ext (by omega)
              rw [hv1 i hi1, hv1 j hj1, real_inner_self_eq_norm_sq, he1_norm]
              simp [hij]
            · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
              rw [hv1 i hi1, hv2 j hj0 hj1]
              simp only [hij, ↓reduceIte]
              exact (b' ⟨j.val - 2, by omega⟩).2 e1 he1_mem
        · by_cases hj0 : j.val = 0
          · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
            rw [hv2 i hi0 hi1, hv0 j hj0]
            simp only [hij, ↓reduceIte]
            rw [real_inner_comm]
            exact (b' ⟨i.val - 2, by omega⟩).2 e0 he0_mem
          · by_cases hj1 : j.val = 1
            · have hij : i ≠ j := fun h => hi1 (by rw [h]; exact hj1)
              rw [hv2 i hi0 hi1, hv1 j hj1]
              simp only [hij, ↓reduceIte]
              rw [real_inner_comm]
              exact (b' ⟨i.val - 2, by omega⟩).2 e1 he1_mem
            · rw [hv2 i hi0 hi1, hv2 j hj0 hj1]
              have hinner : inner ℝ (b' ⟨i.val - 2, by omega⟩ : E)
                  (b' ⟨j.val - 2, by omega⟩ : E) =
                  inner ℝ (b' ⟨i.val - 2, by omega⟩) (b' ⟨j.val - 2, by omega⟩) := rfl
              rw [hinner, (orthonormal_iff_ite.mp b'.orthonormal)]
              by_cases hij : i = j
              · subst hij; simp
              · have hne : (⟨i.val - 2, by omega⟩ : Fin (2 * n)) ≠ ⟨j.val - 2, by omega⟩ := by
                  intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
                simp [hij, hne]
    have hne_fin : Nonempty (Fin (2 * (n + 1))) := ⟨⟨0, by omega⟩⟩
    have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      let hb0 := basisOfOrthonormalOfCardEqFinrank hv_orth (by rw [Fintype.card_fin, hdim])
      have hcoe : (hb0 : Fin (2 * (n + 1)) → E) = v :=
        coe_basisOfOrthonormalOfCardEqFinrank hv_orth (by rw [Fintype.card_fin, hdim])
      rw [← hcoe, hb0.span_eq]
    let b : OrthonormalBasis (Fin (2 * (n + 1))) ℝ E := OrthonormalBasis.mk hv_orth hv_span
    let lam : Fin (n + 1) → ℝ := Fin.cons μ lam'
    refine ⟨b, lam, fun j => Fin.cases hμ_nn hlam'_nn j, fun j => Fin.cases ?_ ?_ j⟩
    · have hb0 : b ⟨0, by omega⟩ = e0 := by
        rw [OrthonormalBasis.coe_mk]; exact hv0 _ rfl
      have hb1 : b ⟨1, by omega⟩ = e1 := by
        rw [OrthonormalBasis.coe_mk]; exact hv1 _ rfl
      change T (b ⟨0, by omega⟩) = -lam 0 • b ⟨1, by omega⟩ ∧
        T (b ⟨1, by omega⟩) = lam 0 • b ⟨0, by omega⟩
      rw [hb0, hb1]
      exact ⟨hTe0, hTe1⟩
    · intro k
      have hkev : (⟨2 * k.succ.val, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨2 * (k.val + 1), by omega⟩ := rfl
      have hkodd : (⟨2 * k.succ.val + 1, by omega⟩ : Fin (2 * (n + 1))) =
          ⟨2 * (k.val + 1) + 1, by omega⟩ := rfl
      have hev : b ⟨2 * (k.val + 1), by omega⟩ = (b' ⟨2 * k.val, by omega⟩ : E) := by
        rw [OrthonormalBasis.coe_mk, hv2 _ (by dsimp; omega) (by dsimp; omega)]
        congr 2
      have hodd : b ⟨2 * (k.val + 1) + 1, by omega⟩ = (b' ⟨2 * k.val + 1, by omega⟩ : E) := by
        rw [OrthonormalBasis.coe_mk, hv2 _ (by dsimp; omega) (by dsimp; omega)]
        congr 2
      have hpair := hb' k
      have h1 : T (b' ⟨2 * k.val, by omega⟩ : E) =
          -lam' k • (b' ⟨2 * k.val + 1, by omega⟩ : E) :=
        congrArg Subtype.val hpair.1
      have h2 : T (b' ⟨2 * k.val + 1, by omega⟩ : E) =
          lam' k • (b' ⟨2 * k.val, by omega⟩ : E) :=
        congrArg Subtype.val hpair.2
      rw [hkev, hkodd, hev, hodd]
      simpa [lam] using And.intro h1 h2

/-- **Canonical $2 \times 2$ orthogonal block form** (Eq. (S2)): every real antisymmetric
$2n \times 2n$ matrix $\Gamma$ satisfies $O \Gamma O^T = \bigoplus_{j=0}^{n-1}
\begin{pmatrix} 0 & \lambda_j \\ -\lambda_j & 0 \end{pmatrix}$ for some $O \in O(2n)$ and
nonnegative $\lambda_j \ge 0$. -/
theorem exists_orthogonal_skewBlock2x2 {n : ℕ}
    (Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hΓ : Γᵀ = -Γ) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
      ∃ lam : Fin n → ℝ, (∀ j, 0 ≤ lam j) ∧ O * Γ * Oᵀ = skewBlock2x2 n lam := by
  let T : EuclideanSpace ℝ (Fin (2 * n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    Γ.toEuclideanLin
  have hT : ∀ x y : EuclideanSpace ℝ (Fin (2 * n)),
      inner ℝ (T x) y = -inner ℝ x (T y) := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hTx : (T x).ofLp = Γ *ᵥ x.ofLp := rfl
    have hTy : (T y).ofLp = Γ *ᵥ y.ofLp := rfl
    rw [hTx, hTy, dotProduct_comm (Γ *ᵥ y.ofLp) x.ofLp,
      Matrix.dotProduct_mulVec y.ofLp Γ x.ofLp]
    have hvm : y.ofLp ᵥ* Γ = -(Γ *ᵥ y.ofLp) := by
      calc
        y.ofLp ᵥ* Γ = y.ofLp ᵥ* Γᵀᵀ := by rw [transpose_transpose]
        _ = Γᵀ *ᵥ y.ofLp := Matrix.vecMul_transpose Γᵀ y.ofLp
        _ = -(Γ *ᵥ y.ofLp) := by rw [hΓ, Matrix.neg_mulVec]
    rw [hvm, neg_dotProduct, dotProduct_comm]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by simp
  obtain ⟨b, lam, hlam_nn, hb⟩ := exists_orthonormalBasis_skew_block n hdim T hT
  let O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := Matrix.of fun i j => (b i).ofLp j
  have hO_mem : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin (2 * n), O i k * Oᵀ k j = inner ℝ (b j) (b i) := by
      simp only [O, transpose_apply, of_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct]
    rw [hdot, (orthonormal_iff_ite.mp b.orthonormal) j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  refine ⟨O, hO_mem, lam, hlam_nn, ?_⟩
  ext i j
  have hentry : (O * Γ * Oᵀ) i j = inner ℝ (b i) (T (b j)) := by
    rw [Matrix.mul_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change ∑ k, (O * Γ) i k * O j k = ∑ k, (Γ *ᵥ (b j).ofLp) k * (b i).ofLp k
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [O, of_apply]
    ring
  rw [hentry]
  let q : Fin n := ⟨j.val / 2, by omega⟩
  by_cases hj_even : j.val % 2 = 0
  · have hj_eq : j = ⟨2 * q.val, by omega⟩ := by ext; dsimp [q]; omega
    rw [hj_eq, (hb q).1, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal)]
    by_cases hi : i = ⟨2 * q.val + 1, by omega⟩
    · subst hi
      simp [skewBlock2x2_odd_even]
    · have hi' : i.val ≠ 2 * q.val + 1 := fun h => hi (Fin.ext h)
      simp only [hi, ↓reduceIte, mul_zero]
      exact (skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega)).symm
  · have hj_eq : j = ⟨2 * q.val + 1, by omega⟩ := by ext; dsimp [q]; omega
    rw [hj_eq, (hb q).2, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal)]
    by_cases hi : i = ⟨2 * q.val, by omega⟩
    · subst hi
      simp [skewBlock2x2_even_odd]
    · have hi' : i.val ≠ 2 * q.val := fun h => hi (Fin.ext h)
      simp only [hi, ↓reduceIte, mul_zero]
      exact (skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega)).symm

/-- **Canonical $2 \times 2$ special-orthogonal block form** (Eq. (S2)): for $n \ge 1$, every real
antisymmetric $2n \times 2n$ matrix $\Gamma$ can be brought to canonical $2 \times 2$ block form
by a matrix $O \in SO(2n)$ (absorbing the sign into the first canonical block if needed). -/
theorem exists_specialOrthogonal_skewBlock2x2 {n : ℕ} (hn : 1 ≤ n)
    (Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hΓ : Γᵀ = -Γ) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ,
      ∃ lam : Fin n → ℝ, O * Γ * Oᵀ = skewBlock2x2 n lam := by
  obtain ⟨O, hO, lam, _, hform⟩ := exists_orthogonal_skewBlock2x2 Γ hΓ
  have hdet_sq : O.det * O.det = 1 := by
    calc
      O.det * O.det = O.det * Oᵀ.det := by rw [Matrix.det_transpose]
      _ = (O * Oᵀ).det := (Matrix.det_mul O Oᵀ).symm
      _ = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ).det := by rw [orthogonal_mul_transpose hO]
      _ = 1 := Matrix.det_one
  rcases mul_self_eq_one_iff.mp hdet_sq with hdet1 | hdetm1
  · exact ⟨O, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO, hdet1⟩, lam, hform⟩
  · let s : Equiv.Perm (Fin (2 * n)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    let P : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := s.permMatrix ℝ
    have hP_orth : P ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      simp only [P, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    have hP_det : P.det = -1 := by
      have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hdet := Matrix.det_permutation (R := ℝ) (σ := s)
      rw [Equiv.Perm.sign_swap hne] at hdet
      simpa [P] using hdet
    let O' : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := P * O
    have hO'_orth : O' ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ :=
      Submonoid.mul_mem _ hP_orth hO
    have hO'_det : O'.det = 1 := by
      rw [Matrix.det_mul, hP_det, hdetm1]; ring
    let lam' : Fin n → ℝ := fun j => if j.val = 0 then -lam j else lam j
    refine ⟨O', Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO'_orth, hO'_det⟩, lam', ?_⟩
    have hconj : O' * Γ * O'ᵀ = P * skewBlock2x2 n lam * Pᵀ := by
      simp only [O', transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc O Γ, ← Matrix.mul_assoc (O * Γ) Oᵀ, hform]
    rw [hconj]
    ext a b
    have hPb : (P * skewBlock2x2 n lam * Pᵀ) a b = skewBlock2x2 n lam (s a) (s b) := by
      have hcol : (P * skewBlock2x2 n lam * Pᵀ) *ᵥ Pi.single b (1 : ℝ) =
          fun i => skewBlock2x2 n lam (s i) (s b) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [P, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
        have hs_inv : s⁻¹ = s := Equiv.swap_inv _ _
        rw [hs_inv]
        ext i
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (s b)]
        · have hs_self : s (s b) = b := by simp [s]
          simp [hs_self]
        · intro k _ hk
          have hne : s k ≠ b := fun h => hk (by rw [← h]; simp [s])
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      have := congrFun hcol a
      simpa [Matrix.mulVec_single] using this
    rw [hPb]
    have hs_eq : ∀ x : Fin (2 * n),
        (s x).val = if x.val = 0 then 1 else if x.val = 1 then 0 else x.val := by
      intro x
      by_cases hx0 : x.val = 0
      · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
        simp [s, hx]
      · by_cases hx1 : x.val = 1
        · have hx : x = ⟨1, by omega⟩ := Fin.ext hx1
          simp [s, hx]
        · have hx0' : x ≠ ⟨0, by omega⟩ := fun h => hx0 (congrArg Fin.val h)
          have hx1' : x ≠ ⟨1, by omega⟩ := fun h => hx1 (congrArg Fin.val h)
          simp [s, Equiv.swap_apply_of_ne_of_ne hx0' hx1', hx0, hx1]
    have hsa := hs_eq a
    have hsb := hs_eq b
    have h_eo : ∀ (v : Fin n → ℝ) (x y : Fin (2 * n)) (j : Fin n),
        x.val = 2 * j.val → y.val = 2 * j.val + 1 → skewBlock2x2 n v x y = v j := by
      intro v x y j hx hy
      have hx' : x = ⟨2 * j.val, by omega⟩ := Fin.ext hx
      have hy' : y = ⟨2 * j.val + 1, by omega⟩ := Fin.ext hy
      rw [hx', hy', skewBlock2x2_even_odd]
    have h_oe : ∀ (v : Fin n → ℝ) (x y : Fin (2 * n)) (j : Fin n),
        x.val = 2 * j.val + 1 → y.val = 2 * j.val → skewBlock2x2 n v x y = -v j := by
      intro v x y j hx hy
      have hx' : x = ⟨2 * j.val + 1, by omega⟩ := Fin.ext hx
      have hy' : y = ⟨2 * j.val, by omega⟩ := Fin.ext hy
      rw [hx', hy', skewBlock2x2_odd_even]
    by_cases h1 : a.val % 2 = 0 ∧ b.val = a.val + 1
    · set m : ℕ := a.val / 2
      let j : Fin n := ⟨m, by omega⟩
      have hR : skewBlock2x2 n lam' a b = lam' j :=
        h_eo lam' a b j (by dsimp [j, m]; omega) (by dsimp [j, m]; omega)
      rw [hR]
      by_cases hj0 : j.val = 0
      · have hL : skewBlock2x2 n lam (s a) (s b) = -lam j :=
          h_oe lam (s a) (s b) j
            (by rw [hsa]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
            (by rw [hsb]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
        rw [hL]; simp [lam', hj0]
      · have hL : skewBlock2x2 n lam (s a) (s b) = lam j :=
          h_eo lam (s a) (s b) j
            (by rw [hsa]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
            (by rw [hsb]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
        rw [hL]; simp [lam', hj0]
    · by_cases h2 : b.val % 2 = 0 ∧ a.val = b.val + 1
      · set m : ℕ := b.val / 2
        let j : Fin n := ⟨m, by omega⟩
        have hR : skewBlock2x2 n lam' a b = -lam' j :=
          h_oe lam' a b j (by dsimp [j, m]; omega) (by dsimp [j, m]; omega)
        rw [hR]
        by_cases hj0 : j.val = 0
        · have hL : skewBlock2x2 n lam (s a) (s b) = lam j :=
            h_eo lam (s a) (s b) j
              (by rw [hsa]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
              (by rw [hsb]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
          rw [hL]; simp [lam', hj0]
        · have hL : skewBlock2x2 n lam (s a) (s b) = -lam j :=
            h_oe lam (s a) (s b) j
              (by rw [hsa]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
              (by rw [hsb]; dsimp [j, m] at hj0 ⊢; split_ifs <;> omega)
          rw [hL]; simp [lam', hj0]
      · have hs_cases : ∀ x : Fin (2 * n),
            (x.val = 0 ∧ (s x).val = 1) ∨ (x.val = 1 ∧ (s x).val = 0) ∨
            (2 ≤ x.val ∧ (s x).val = x.val) := by
          intro x
          have hx := hs_eq x
          by_cases h0 : x.val = 0
          · exact Or.inl ⟨h0, by simpa [h0] using hx⟩
          · by_cases h1' : x.val = 1
            · exact Or.inr (Or.inl ⟨h1', by simpa [h0, h1'] using hx⟩)
            · exact Or.inr (Or.inr ⟨by omega, by simpa [h0, h1'] using hx⟩)
        have hs1 : ¬ ((s a).val % 2 = 0 ∧ (s b).val = (s a).val + 1) := by
          rcases hs_cases a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
            rcases hs_cases b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;> omega
        have hs2 : ¬ ((s b).val % 2 = 0 ∧ (s a).val = (s b).val + 1) := by
          rcases hs_cases a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
            rcases hs_cases b with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;> omega
        rw [skewBlock2x2_apply_eq_zero lam hs1 hs2, skewBlock2x2_apply_eq_zero lam' h1 h2]

/-! ### Fermionic covariance spectrahedron $\mathcal{K}_n$ -/

/-- The physical fermionic covariance body $\mathcal{K}_n = \{ \Gamma \in \mathbb{R}^{2n \times 2n}
: \Gamma^T = -\Gamma, \|\Gamma\|_{\mathrm{op}} \le 1 \}$ (Eq. (2), Eq. (S3)). -/
def covarianceBody (n : ℕ) : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :=
  { Γ | Γᵀ = -Γ ∧ ‖Γ‖ ≤ 1 }

/-- Membership characterization of `covarianceBody n`. -/
theorem mem_covarianceBody_iff {n : ℕ} {Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} :
    Γ ∈ covarianceBody n ↔ Γᵀ = -Γ ∧ ‖Γ‖ ≤ 1 := Iff.rfl

/-- Orthogonal conjugation preserves the covariance body $\mathcal{K}_n$. -/
theorem covarianceBody_orthogonal_conj {n : ℕ} {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    {Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΓ : Γ ∈ covarianceBody n) :
    O * Γ * Oᵀ ∈ covarianceBody n := by
  refine ⟨?_, ?_⟩
  · simp only [transpose_mul, transpose_transpose, hΓ.1, mul_neg, neg_mul, Matrix.mul_assoc]
  · rw [l2_opNorm_orthogonal_conj hO]; exact hΓ.2

/-- Spectrahedral characterization of `skewBlock2x2`: `1 + i • skewBlock2x2 n lam ⪰ 0` iff
`|lam j| ≤ 1` for every `j`. -/
theorem posSemidef_one_add_I_smul_skewBlock2x2_iff {n : ℕ} (lam : Fin n → ℝ) :
    (1 + Complex.I • (skewBlock2x2 n lam).map Complex.ofReal).PosSemidef ↔
      ∀ j : Fin n, |lam j| ≤ 1 := by
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    1 + Complex.I • (skewBlock2x2 n lam).map Complex.ofReal
  have hHerm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext a b
    dsimp only [M]
    rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    have hsk : skewBlock2x2 n lam b a = -skewBlock2x2 n lam a b := by
      have := congrFun (congrFun (skewBlock2x2_transpose lam) a) b
      simpa using this
    rw [hsk]
    by_cases hab : a = b
    · subst hab; simp
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, ↓reduceIte, map_zero, zero_add]
      push_cast
      ring
  have hquad : ∀ v : Fin (2 * n) → ℂ,
      star v ⬝ᵥ (M *ᵥ v) =
        ∑ j : Fin n,
          ((Complex.normSq (v ⟨2 * j.val, by omega⟩) +
              Complex.normSq (v ⟨2 * j.val + 1, by omega⟩) : ℝ) +
            (-2 * lam j *
              (star (v ⟨2 * j.val, by omega⟩) * v ⟨2 * j.val + 1, by omega⟩).im : ℝ) : ℂ) := by
    intro v
    have hMv_even : ∀ j : Fin n,
        (M *ᵥ v) ⟨2 * j.val, by omega⟩ =
          v ⟨2 * j.val, by omega⟩ +
            Complex.I * (lam j : ℂ) * v ⟨2 * j.val + 1, by omega⟩ := by
      intro j
      simp only [M, add_mulVec, one_mulVec, Pi.add_apply]
      congr 1
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single ⟨2 * j.val + 1, by omega⟩]
      · simp [skewBlock2x2_even_odd, mul_assoc]
      · intro b _ hb
        have hb' : b.val ≠ 2 * j.val + 1 := fun h => hb (Fin.ext h)
        rw [map_apply, skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega),
          Complex.ofReal_zero, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    have hMv_odd : ∀ j : Fin n,
        (M *ᵥ v) ⟨2 * j.val + 1, by omega⟩ =
          v ⟨2 * j.val + 1, by omega⟩ -
            Complex.I * (lam j : ℂ) * v ⟨2 * j.val, by omega⟩ := by
      intro j
      simp only [M, add_mulVec, one_mulVec, Pi.add_apply]
      rw [sub_eq_add_neg]
      congr 1
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single ⟨2 * j.val, by omega⟩]
      · simp [skewBlock2x2_odd_even]; ring
      · intro b _ hb
        have hb' : b.val ≠ 2 * j.val := fun h => hb (Fin.ext h)
        rw [map_apply, skewBlock2x2_apply_eq_zero lam (by dsimp; omega) (by dsimp; omega),
          Complex.ofReal_zero, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    rw [dotProduct, sum_fin_two_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, hMv_even j, hMv_odd j, Complex.star_def]
    set z0 := v ⟨2 * j.val, by omega⟩
    set z1 := v ⟨2 * j.val + 1, by omega⟩
    have h1 : (starRingEnd ℂ) z0 * z0 = (Complex.normSq z0 : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h2 : (starRingEnd ℂ) z1 * z1 = (Complex.normSq z1 : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have h3 : (starRingEnd ℂ) z0 * z1 - (starRingEnd ℂ) z1 * z0 =
        2 * Complex.I * ((starRingEnd ℂ z0 * z1).im : ℂ) := by
      have hconj : (starRingEnd ℂ) ((starRingEnd ℂ) z0 * z1) = (starRingEnd ℂ) z1 * z0 := by
        simp [mul_comm]
      rw [← hconj, Complex.sub_conj]
      push_cast
      ring
    calc
      (starRingEnd ℂ) z0 * (z0 + Complex.I * (lam j : ℂ) * z1) +
          (starRingEnd ℂ) z1 * (z1 - Complex.I * (lam j : ℂ) * z0)
        = (starRingEnd ℂ) z0 * z0 + (starRingEnd ℂ) z1 * z1 +
            Complex.I * (lam j : ℂ) * ((starRingEnd ℂ) z0 * z1 - (starRingEnd ℂ) z1 * z0) := by
          ring
      _ = (Complex.normSq z0 : ℂ) + (Complex.normSq z1 : ℂ) +
            Complex.I * (lam j : ℂ) * (2 * Complex.I * ((starRingEnd ℂ z0 * z1).im : ℂ)) := by
          rw [h1, h2, h3]
      _ = _ := by
          push_cast
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination 2 * (lam j : ℂ) * ((starRingEnd ℂ z0 * z1).im : ℂ) * hI2
  constructor
  · intro hpsd j
    have htest : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ 2 - 2 * s * lam j := by
      intro s hs
      let v : Fin (2 * n) → ℂ := fun a =>
        if a = ⟨2 * j.val, by omega⟩ then 1
        else if a = ⟨2 * j.val + 1, by omega⟩ then (s : ℂ) * Complex.I
        else 0
      have hv := (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v)).1
      rw [hquad v] at hv
      have hsum :
          (∑ k : Fin n,
            ((Complex.normSq (v ⟨2 * k.val, by omega⟩) +
                Complex.normSq (v ⟨2 * k.val + 1, by omega⟩) : ℝ) +
              (-2 * lam k *
                (star (v ⟨2 * k.val, by omega⟩) * v ⟨2 * k.val + 1, by omega⟩).im : ℝ) : ℂ)).re =
            2 - 2 * s * lam j := by
        rw [Complex.re_sum, Finset.sum_eq_single j]
        · have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hns : Complex.normSq ((s : ℂ) * Complex.I) = 1 := by
            rcases hs with rfl | rfl <;> simp [Complex.normSq_I]
          simp only [v, ↓reduceIte, hne, Complex.normSq_one, hns, star_one, one_mul,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, Complex.add_re]
          ring
        · intro k _ hkj
          have h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val, by omega⟩ := by
            intro h; apply hkj; ext; have := congrArg Fin.val h; dsimp at this; omega
          have h2 : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h3 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h4 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * j.val + 1, by omega⟩ := by
            intro h; apply hkj; ext; have := congrArg Fin.val h; dsimp at this; omega
          simp [v, h1, h2, h3, h4]
        · intro h; exact absurd (mem_univ _) h
      linarith
    have hpos := htest 1 (Or.inl rfl)
    have hneg := htest (-1) (Or.inr rfl)
    rw [abs_le]
    constructor <;> linarith
  · intro hlam
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    rw [hquad v, Complex.nonneg_iff]
    constructor
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      simp only [Complex.add_re, Complex.ofReal_re]
      set z0 := v ⟨2 * j.val, by omega⟩
      set z1 := v ⟨2 * j.val + 1, by omega⟩
      have him : |(star z0 * z1).im| ≤ ‖z0‖ * ‖z1‖ := by
        calc
          |(star z0 * z1).im| ≤ ‖star z0 * z1‖ := Complex.abs_im_le_norm _
          _ = ‖z0‖ * ‖z1‖ := by simp
      have hprod : 2 * |lam j| * |(star z0 * z1).im| ≤
          Complex.normSq z0 + Complex.normSq z1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have h1 : |lam j| * |(star z0 * z1).im| ≤ ‖z0‖ * ‖z1‖ := by
          calc
            |lam j| * |(star z0 * z1).im| ≤ 1 * (‖z0‖ * ‖z1‖) :=
              mul_le_mul (hlam j) him (abs_nonneg _) zero_le_one
            _ = ‖z0‖ * ‖z1‖ := one_mul _
        nlinarith [sq_nonneg (‖z0‖ - ‖z1‖)]
      have hterm : -2 * lam j * (star z0 * z1).im ≥ -(2 * |lam j| * |(star z0 * z1).im|) := by
        have h1 : lam j * (star z0 * z1).im ≤ |lam j| * |(star z0 * z1).im| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith
      linarith
    · rw [Complex.im_sum]
      exact (Finset.sum_eq_zero fun j _ => by simp only [Complex.add_im, Complex.ofReal_im,
        add_zero]).symm

/-- **Spectrahedral equivalence of $\mathcal{K}_n$** (Main text Eq. (2), Supplemental Material
Eq. (S3)): a real $2n \times 2n$ matrix $\Gamma$ belongs to $\mathcal{K}_n$ (antisymmetric with
$\|\Gamma\|_{\mathrm{op}} \le 1$) if and only if $\Gamma^T = -\Gamma$ and
$I + i \Gamma \succeq 0$. -/
theorem mem_covarianceBody_iff_posSemidef {n : ℕ}
    {Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} :
    Γ ∈ covarianceBody n ↔ Γᵀ = -Γ ∧ (1 + Complex.I • Γ.map Complex.ofReal).PosSemidef := by
  constructor
  · rintro ⟨hΓ, hnorm⟩
    refine ⟨hΓ, ?_⟩
    obtain ⟨O, hO, lam, _, hform⟩ := exists_orthogonal_skewBlock2x2 Γ hΓ
    have hnorm_block : ‖skewBlock2x2 n lam‖ ≤ 1 := by
      rw [← hform, l2_opNorm_orthogonal_conj hO]; exact hnorm
    have hlam : ∀ j, |lam j| ≤ 1 := (l2_opNorm_skewBlock2x2_le_iff lam zero_le_one).mp hnorm_block
    have hpsd_block := (posSemidef_one_add_I_smul_skewBlock2x2_iff lam).mpr hlam
    let Oc : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := O.map Complex.ofReal
    have hOc_conj : Ocᴴ = Oᵀ.map Complex.ofReal := by ext i j; simp [Oc]
    have hOc_mul : Ocᴴ * Oc = 1 := by
      rw [hOc_conj, ← map_ofReal_mul, orthogonal_transpose_mul hO,
        Matrix.map_one _ (by simp) (by simp)]
    have hrecover : 1 + Complex.I • Γ.map Complex.ofReal =
        Ocᴴ * (1 + Complex.I • (skewBlock2x2 n lam).map Complex.ofReal) * Oc := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hOc_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      rw [← hform, hOc_conj, ← map_ofReal_mul, ← map_ofReal_mul]
      congr 1
      rw [Matrix.mul_assoc, Matrix.mul_assoc, orthogonal_transpose_mul hO, Matrix.mul_one,
        ← Matrix.mul_assoc, orthogonal_transpose_mul hO, Matrix.one_mul]
    rw [hrecover]
    exact hpsd_block.conjTranspose_mul_mul_same Oc
  · rintro ⟨hΓ, hpsd⟩
    refine ⟨hΓ, ?_⟩
    obtain ⟨O, hO, lam, _, hform⟩ := exists_orthogonal_skewBlock2x2 Γ hΓ
    let Oc : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := O.map Complex.ofReal
    have hOc_conj : Ocᴴ = Oᵀ.map Complex.ofReal := by ext i j; simp [Oc]
    have hOc_mul : Oc * Ocᴴ = 1 := by
      rw [hOc_conj, ← map_ofReal_mul, orthogonal_mul_transpose hO,
        Matrix.map_one _ (by simp) (by simp)]
    have hpush : 1 + Complex.I • (skewBlock2x2 n lam).map Complex.ofReal =
        Oc * (1 + Complex.I • Γ.map Complex.ofReal) * Ocᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hOc_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      rw [← hform, hOc_conj, ← map_ofReal_mul, ← map_ofReal_mul]
    have hpsd_block : (1 + Complex.I • (skewBlock2x2 n lam).map Complex.ofReal).PosSemidef := by
      rw [hpush]
      exact hpsd.mul_mul_conjTranspose_same Oc
    have hlam := (posSemidef_one_add_I_smul_skewBlock2x2_iff lam).mp hpsd_block
    rw [← l2_opNorm_orthogonal_conj hO, hform]
    exact (l2_opNorm_skewBlock2x2_le_iff lam zero_le_one).mpr hlam

/-! ### Frobenius bound and covariance-ray feasibility -/

/-- **Frobenius norm bound on $\mathcal{K}_n$** (Main text Eq. (9), Supplemental Material
Eq. (S19)): every $\Gamma \in \mathcal{K}_n$ satisfies $\|\Gamma\|_F^2 \le 2n$. -/
theorem sum_sq_le_two_mul_of_mem_covarianceBody {n : ℕ}
    {Γ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΓ : Γ ∈ covarianceBody n) :
    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (Γ a b) ^ 2 ≤ 2 * (n : ℝ) := by
  obtain ⟨O, hO, lam, _, hform⟩ := exists_orthogonal_skewBlock2x2 Γ hΓ.1
  have hnorm_block : ‖skewBlock2x2 n lam‖ ≤ 1 := by
    rw [← hform, l2_opNorm_orthogonal_conj hO]; exact hΓ.2
  have hlam : ∀ j, |lam j| ≤ 1 := (l2_opNorm_skewBlock2x2_le_iff lam zero_le_one).mp hnorm_block
  rw [← sum_sq_orthogonal_conj hO, hform, sum_sq_skewBlock2x2]
  have hsum : ∑ j : Fin n, (lam j) ^ 2 ≤ (n : ℝ) := by
    calc
      ∑ j : Fin n, (lam j) ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => by nlinarith [hlam j, sq_abs (lam j), abs_nonneg (lam j)]
      _ = (n : ℝ) := by simp
  linarith

/-- **Covariance ray feasibility** (Supplemental Material Eq. (S33)): for any real antisymmetric
matrix $T$ and $\tau \ge 0$, the ray point $\Gamma = \tau T$ lies in $\mathcal{K}_n$ if and only
if $\tau \|T\|_{\mathrm{op}} \le 1$. -/
theorem smul_mem_covarianceBody_iff {n : ℕ}
    {T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hT : Tᵀ = -T) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ • T ∈ covarianceBody n ↔ τ * ‖T‖ ≤ 1 := by
  constructor
  · intro h
    have hnorm := h.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ] at hnorm
    exact hnorm
  · intro h
    refine ⟨?_, ?_⟩
    · rw [transpose_smul, hT, smul_neg]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      exact h

/-- **Normalized ray feasibility** (Eq. (6) / Eq. (S7)): if $T$ is a nonzero real antisymmetric
matrix, then $T / \|T\|_{\mathrm{op}} \in \mathcal{K}_n$. -/
theorem inv_opNorm_smul_mem_covarianceBody {n : ℕ}
    {T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hT : Tᵀ = -T) (hTne : T ≠ 0) :
    ‖T‖⁻¹ • T ∈ covarianceBody n := by
  have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hTne
  rw [smul_mem_covarianceBody_iff hT (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

end Papers.arxiv_2608_25151
