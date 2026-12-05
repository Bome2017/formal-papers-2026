module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Xin Wang, "The Min-Rains
   Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation", arXiv:2608.12135,
   https://arxiv.org/abs/2608.12135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12135.MatrixTools

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator Norm, Trace Norm, Kronecker Multiplicativity, and Matrix Hölder

This module proves the matrix norm identities used in the formalization of
*The Min-Rains Relative Entropy Is Not Tight for Exact PPT Entanglement Distillation*
(`arXiv:2608.12135`): Loewner-order characterization of the Hermitian operator norm,
multiplicativity of both the trace norm and the `ℓ²` operator norm under Kronecker products and
bipartite tensor powers, the matrix Hölder inequality, and direct-sum decompositions on
block-diagonal matrices.

## Main results

* `Papers.arxiv_2608_12135.l2_opNorm_le_iff_of_isHermitian`: Hermitian operator norm bound
  `‖H‖ ≤ c ↔ -c • 1 ≤ H ∧ H ≤ c • 1`.
* `Papers.arxiv_2608_12135.traceNorm_kronecker` and
  `Papers.arxiv_2608_12135.traceNorm_bipartitePow`: multiplicativity of `Matrix.traceNorm`.
* `Papers.arxiv_2608_12135.l2_opNorm_kronecker` and
  `Papers.arxiv_2608_12135.l2_opNorm_bipartitePow`: multiplicativity of `‖·‖` (`L2Operator`).
* `Papers.arxiv_2608_12135.norm_trace_mul_le_l2_opNorm_mul_traceNorm` and
  `Papers.arxiv_2608_12135.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_traceNorm`: matrix
  Hölder inequality `‖(A * B).trace‖ ≤ ‖A‖ * B.traceNorm` and its adjoint form.
* `Papers.arxiv_2608_12135.fromBlocks_traceNorm_diagonal` and
  `Papers.arxiv_2608_12135.l2_opNorm_fromBlocks_diagonal`: block-diagonal direct-sum laws.
-/

public section

namespace Papers.arxiv_2608_12135

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {m n : Type*}

/-- A Hermitian matrix has `ℓ²` operator norm at most `c` iff `-c • 1 ≤ H ≤ c • 1`. -/
theorem l2_opNorm_le_iff_of_isHermitian [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    ‖H‖ ≤ c ↔ (-(c : ℂ) • (1 : Matrix n n ℂ) ≤ H ∧ H ≤ (c : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [hH.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hc]
  let U := hH.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hHspec : H = Unitary.conjStarAlgAut ℂ _ U D := hH.spectral_theorem
  have hconj_psd : ∀ M : Matrix n n ℂ,
      (Unitary.conjStarAlgAut ℂ _ U M).PosSemidef ↔ M.PosSemidef := fun M => by
    constructor
    · intro hpsd
      have h' := hpsd.mul_mul_conjTranspose_same (U : Matrix n n ℂ)ᴴ
      have heq : (U : Matrix n n ℂ)ᴴ * Unitary.conjStarAlgAut ℂ _ U M *
          ((U : Matrix n n ℂ)ᴴ)ᴴ = M := by
        rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]
        simp only [← Matrix.mul_assoc]
        rw [show (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 from Unitary.coe_star_mul_self U,
          Matrix.one_mul, Matrix.mul_assoc,
          show (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 from Unitary.coe_star_mul_self U,
          Matrix.mul_one]
      rwa [heq] at h'
    · intro hpsd
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose] using
        hpsd.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  have h1 : (-(c : ℂ) • (1 : Matrix n n ℂ) ≤ H) ↔ ∀ i : n, -c ≤ hH.eigenvalues i := by
    rw [Matrix.le_iff]
    have hrew : H - -(c : ℂ) • (1 : Matrix n n ℂ) =
        Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => ((hH.eigenvalues i + c : ℝ) : ℂ)) := by
      have h1U : Unitary.conjStarAlgAut ℂ _ U ((c : ℂ) • (1 : Matrix n n ℂ)) =
          (c : ℂ) • (1 : Matrix n n ℂ) := by rw [map_smul, map_one]
      have hneg : H - -(c : ℂ) • (1 : Matrix n n ℂ) = H + (c : ℂ) • (1 : Matrix n n ℂ) := by
        rw [neg_smul, sub_neg_eq_add]
      rw [hneg]
      conv_lhs => rw [hHspec, ← h1U]
      rw [← map_add]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [hrew, hconj_psd, posSemidef_diagonal_iff]
    refine forall_congr' fun i => ?_
    rw [Complex.zero_le_real]
    constructor <;> intro h <;> linarith
  have h2 : (H ≤ (c : ℂ) • (1 : Matrix n n ℂ)) ↔ ∀ i : n, hH.eigenvalues i ≤ c := by
    rw [Matrix.le_iff]
    have hrew : (c : ℂ) • (1 : Matrix n n ℂ) - H =
        Unitary.conjStarAlgAut ℂ _ U (diagonal fun i => ((c - hH.eigenvalues i : ℝ) : ℂ)) := by
      have h1U : Unitary.conjStarAlgAut ℂ _ U ((c : ℂ) • (1 : Matrix n n ℂ)) =
          (c : ℂ) • (1 : Matrix n n ℂ) := by rw [map_smul, map_one]
      conv_lhs => rw [hHspec, ← h1U]
      rw [← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [hrew, hconj_psd, posSemidef_diagonal_iff]
    refine forall_congr' fun i => ?_
    rw [Complex.zero_le_real]
    constructor <;> intro h <;> linarith
  rw [h1, h2]
  simp only [Real.norm_eq_abs, abs_le, forall_and]

/-- The trace norm of a diagonal matrix is the sum of the norms of its diagonal entries. -/
theorem traceNorm_diagonal [Fintype n] [DecidableEq n] (d : n → ℂ) :
    (diagonal d).traceNorm = ∑ i : n, ‖d i‖ := by
  unfold Matrix.traceNorm
  let Aabs : Matrix n n ℂ := diagonal fun i => (‖d i‖ : ℂ)
  have hAabs_psd : Aabs.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i; exact Complex.zero_le_real.mpr (norm_nonneg _)
  have hsqrt : CFC.sqrt ((diagonal d)ᴴ * diagonal d) = Aabs := by
    apply CFC.sqrt_unique _ hAabs_psd.nonneg
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', sq]
  rw [hsqrt, trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- The trace norm is multiplicative under Kronecker products. -/
theorem traceNorm_kronecker [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  have hA : (CFC.sqrt (Aᴴ * A)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB : (CFC.sqrt (Bᴴ * B)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) =
      CFC.sqrt (Aᴴ * A) ⊗ₖ CFC.sqrt (Bᴴ * B) := by
    apply CFC.sqrt_unique _ (hA.kronecker hB).nonneg
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg]
  rw [hsqrt, trace_kronecker, Complex.mul_re, posSemidef_trace_im_eq_zero hA,
    posSemidef_trace_im_eq_zero hB, mul_zero, sub_zero]

/-- The trace norm is multiplicative under `bipartiteKron`. -/
theorem traceNorm_bipartiteKron {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (A : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (B : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    (bipartiteKron A B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold bipartiteKron
  rw [traceNorm_reindex, traceNorm_kronecker]

/-- The trace norm of an `n`-fold bipartite tensor power is the `n`-th power of the trace norm. -/
theorem traceNorm_bipartitePow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) (k : ℕ) :
    (bipartitePow A k).traceNorm = A.traceNorm ^ k := by
  induction k with
  | zero =>
    have hdiag : bipartitePow A 0 = diagonal (fun _ => (1 : ℂ)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      have ha : a = a' := Subsingleton.elim a a'
      have hb : b = b' := Subsingleton.elim b b'
      subst ha; subst hb
      simp [bipartitePow_apply]
    rw [hdiag, traceNorm_diagonal, pow_zero]
    simp
  | succ k ih =>
    have h1 : (bipartitePow A 1).traceNorm = A.traceNorm := by
      rw [← traceNorm_reindex ((finOneArrowEquiv α).prodCongr (finOneArrowEquiv β)),
        bipartitePow_one_reindex]
    rw [← traceNorm_reindex ((finAddArrowEquiv α k 1).prodCongr (finAddArrowEquiv β k 1)),
      bipartitePow_add_reindex, traceNorm_bipartiteKron, ih, h1, pow_succ]

/-- The Kronecker product of two unitary matrices is unitary. -/
private theorem kronecker_mem_unitaryGroup [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup m ℂ) (hV : V ∈ unitaryGroup n ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (m × n) ℂ := by
  rw [mem_unitaryGroup_iff'] at hU hV ⊢
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hU, hV, one_kronecker_one]

/-- The `ℓ²` operator norm is multiplicative under Kronecker products. -/
theorem l2_opNorm_kronecker [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  have hsq : ‖A ⊗ₖ B‖ ^ 2 = (‖A‖ * ‖B‖) ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, mul_pow, sq, sq,
      ← l2_opNorm_conjTranspose_mul_self A, ← l2_opNorm_conjTranspose_mul_self B,
      conjTranspose_kronecker, ← mul_kronecker_mul]
    let H := Aᴴ * A
    let K := Bᴴ * B
    have hH : H.IsHermitian := isHermitian_conjTranspose_mul_self A
    have hK : K.IsHermitian := isHermitian_conjTranspose_mul_self B
    let U := hH.eigenvectorUnitary
    let V := hK.eigenvectorUnitary
    let W : unitary (Matrix (m × n) (m × n) ℂ) :=
      ⟨(U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ),
        kronecker_mem_unitaryGroup U.prop V.prop⟩
    have hspec : H ⊗ₖ K = Unitary.conjStarAlgAut ℂ _ W
        (diagonal fun p : m × n => ((hH.eigenvalues p.1 * hK.eigenvalues p.2 : ℝ) : ℂ)) := by
      have hH' := hH.spectral_theorem
      have hK' := hK.spectral_theorem
      conv_lhs => rw [hH', hK']
      simp only [Unitary.conjStarAlgAut_apply, W, star_eq_conjTranspose, conjTranspose_kronecker]
      rw [mul_kronecker_mul, mul_kronecker_mul]
      congr 2
      ext ⟨i, j⟩ ⟨i', j'⟩
      by_cases hi : i = i' <;> by_cases hj : j = j' <;>
        simp [hi, hj, kroneckerMap_apply]
    rw [hspec, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
      hH.l2_opNorm_eq_norm_eigenvalues, hK.l2_opNorm_eq_norm_eigenvalues]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        fun ⟨i, j⟩ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hK.eigenvalues j)
        (abs_nonneg _) (norm_nonneg _)
    · by_cases hm : Nonempty m
      · by_cases hn : Nonempty n
        · obtain ⟨i, hi⟩ := Finite.exists_max (fun i : m => ‖hH.eigenvalues i‖)
          obtain ⟨j, hj⟩ := Finite.exists_max (fun j : n => ‖hK.eigenvalues j‖)
          have hHn : ‖hH.eigenvalues‖ = ‖hH.eigenvalues i‖ :=
            le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)
              (norm_le_pi_norm hH.eigenvalues i)
          have hKn : ‖hK.eigenvalues‖ = ‖hK.eigenvalues j‖ :=
            le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj)
              (norm_le_pi_norm hK.eigenvalues j)
          rw [hHn, hKn, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
          simpa [Complex.norm_real, Real.norm_eq_abs] using
            norm_le_pi_norm
              (fun p : m × n => ((hH.eigenvalues p.1 * hK.eigenvalues p.2 : ℝ) : ℂ)) (i, j)
        · have : IsEmpty n := not_nonempty_iff.mp hn
          have hK0 : ‖hK.eigenvalues‖ = 0 := by rw [Pi.norm_def]; simp
          rw [hK0, mul_zero]; exact norm_nonneg _
      · have : IsEmpty m := not_nonempty_iff.mp hm
        have hH0 : ‖hH.eigenvalues‖ = 0 := by rw [Pi.norm_def]; simp
        rw [hH0, zero_mul]; exact norm_nonneg _
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- The `ℓ²` operator norm is multiplicative under `bipartiteKron`. -/
theorem l2_opNorm_bipartiteKron {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (A : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (B : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    ‖bipartiteKron A B‖ = ‖A‖ * ‖B‖ := by
  unfold bipartiteKron
  rw [l2_opNorm_reindex, l2_opNorm_kronecker]

/-- The `ℓ²` operator norm of an `n`-fold bipartite tensor power is the `n`-th power. -/
theorem l2_opNorm_bipartitePow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) (k : ℕ) :
    ‖bipartitePow A k‖ = ‖A‖ ^ k := by
  induction k with
  | zero =>
    have hdiag : bipartitePow A 0 = diagonal (fun _ => (1 : ℂ)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      have ha : a = a' := Subsingleton.elim a a'
      have hb : b = b' := Subsingleton.elim b b'
      subst ha; subst hb
      simp [bipartitePow_apply]
    rw [hdiag, Matrix.l2_opNorm_diagonal, pow_zero]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
    · have h := norm_le_pi_norm (fun _ : (Fin 0 → α) × (Fin 0 → β) => (1 : ℂ))
        ⟨Fin.elim0, Fin.elim0⟩
      simpa only [norm_one] using h
  | succ k ih =>
    have h1 : ‖bipartitePow A 1‖ = ‖A‖ := by
      rw [← l2_opNorm_reindex ((finOneArrowEquiv α).prodCongr (finOneArrowEquiv β)),
        bipartitePow_one_reindex]
    rw [← l2_opNorm_reindex ((finAddArrowEquiv α k 1).prodCongr (finAddArrowEquiv β k 1)),
      bipartitePow_add_reindex, l2_opNorm_bipartiteKron, ih, h1, pow_succ]

/-- **Matrix Hölder inequality**: `‖(A * B).trace‖ ≤ ‖A‖ * B.traceNorm`. -/
theorem norm_trace_mul_le_l2_opNorm_mul_traceNorm [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ ‖A‖ * B.traceNorm := by
  obtain ⟨U, hU, hUB⟩ := B.exists_unitary_polar
  let H := CFC.sqrt (Bᴴ * B)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  let V := hH.isHermitian.eigenvectorUnitary
  let D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hH.isHermitian.eigenvalues)
  let M : Matrix n n ℂ := (V : Matrix n n ℂ)ᴴ * (A * U) * (V : Matrix n n ℂ)
  have hM_norm : ‖M‖ = ‖A‖ := by
    let uU : unitary (Matrix n n ℂ) := ⟨U, hU⟩
    let uVstar : unitary (Matrix n n ℂ) := star V
    change ‖(uVstar : Matrix n n ℂ) * (A * (uU : Matrix n n ℂ)) * (V : Matrix n n ℂ)‖ = ‖A‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      CStarRing.norm_mul_coe_unitary]
  have htr : (A * B).trace = ∑ i : n, M i i * (hH.isHermitian.eigenvalues i : ℂ) := by
    have hHspec : H = (V : Matrix n n ℂ) * D * (V : Matrix n n ℂ)ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose, D] using
        hH.isHermitian.spectral_theorem
    have h1 : (A * B).trace = (M * D).trace := by
      calc (A * B).trace = (A * (U * H)).trace := by rw [← hUB]
        _ = ((A * U) * H).trace := by rw [Matrix.mul_assoc]
        _ = ((A * U) * ((V : Matrix n n ℂ) * D * (V : Matrix n n ℂ)ᴴ)).trace :=
            congrArg (fun X => ((A * U) * X).trace) hHspec
        _ = (((A * U) * ((V : Matrix n n ℂ) * D)) * (V : Matrix n n ℂ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((V : Matrix n n ℂ)ᴴ * ((A * U) * ((V : Matrix n n ℂ) * D))).trace :=
            trace_mul_comm _ _
        _ = (M * D).trace := by
            dsimp only [M]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [D, diag_apply, mul_diagonal]
  have hBnorm : B.traceNorm = ∑ i : n, hH.isHermitian.eigenvalues i := by
    unfold Matrix.traceNorm
    change H.trace.re = _
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Complex.ofReal_re (hH.isHermitian.eigenvalues i)
  rw [htr, hBnorm, Finset.mul_sum]
  calc ‖∑ i : n, M i i * (hH.isHermitian.eigenvalues i : ℂ)‖
      ≤ ∑ i : n, ‖M i i * (hH.isHermitian.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : n, ‖M i i‖ * hH.isHermitian.eigenvalues i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH.eigenvalues_nonneg i)]
    _ ≤ ∑ i : n, ‖A‖ * hH.isHermitian.eigenvalues i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (hM_norm ▸ M.norm_apply_le_l2_opNorm i i)
          (hH.eigenvalues_nonneg i)

/-- Adjoint form of the matrix Hölder inequality: `‖(Aᴴ * B).trace‖ ≤ ‖A‖ * B.traceNorm`. -/
theorem norm_trace_conjTranspose_mul_le_l2_opNorm_mul_traceNorm [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ ‖A‖ * B.traceNorm := by
  simpa only [l2_opNorm_conjTranspose] using norm_trace_mul_le_l2_opNorm_mul_traceNorm Aᴴ B

/-- The trace norm is additive on block-diagonal matrices. -/
theorem fromBlocks_traceNorm_diagonal [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (fromBlocks A 0 0 B).traceNorm = A.traceNorm + B.traceNorm := by
  let HA : Matrix m m ℂ := CFC.sqrt (Aᴴ * A)
  let HB : Matrix n n ℂ := CFC.sqrt (Bᴴ * B)
  have hHA : HA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHB : HB.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHAB : (fromBlocks HA 0 0 HB).PosSemidef := fromBlocks_posSemidef_diagonal HA HB hHA hHB
  have hprod : (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B =
      fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have hsq : fromBlocks HA 0 0 HB * fromBlocks HA 0 0 HB =
      fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, HA, HB,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg]
  have hsqrt : CFC.sqrt (fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B)) = fromBlocks HA 0 0 HB :=
    CFC.sqrt_unique hsq hHAB.nonneg
  unfold Matrix.traceNorm
  rw [hprod, hsqrt]
  change (fromBlocks HA 0 0 HB).trace.re = HA.trace.re + HB.trace.re
  rw [Matrix.trace, Fintype.sum_sum_type, Complex.add_re]
  rfl

/-- The `ℓ²` operator norm of a block-diagonal matrix is the maximum of the block norms. -/
theorem l2_opNorm_fromBlocks_diagonal [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ‖fromBlocks A 0 0 B‖ = max ‖A‖ ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun v => ?_
    let v₁ : EuclideanSpace ℂ m := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
    let v₂ : EuclideanSpace ℂ n := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
    have hv : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v₁, v₂, Function.comp]
    have hmap : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v₁‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v₂‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hL (i : m) : (fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inl i) = (A *ᵥ v₁.ofLp) i := by
        simp [fromBlocks_mulVec, v₁]
      have hR (j : n) : (fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inr j) = (B *ᵥ v₂.ofLp) j := by
        simp [fromBlocks_mulVec, v₂]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by
          change ‖(fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inl i)‖ ^ 2 = _; rw [hL i]; rfl)
        (Finset.sum_congr rfl fun j _ => by
          change ‖(fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inr j)‖ ^ 2 = _; rw [hR j]; rfl)
    have hA := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v₁
    have hB := (Matrix.toEuclideanCLM (𝕜 := ℂ) B).le_opNorm v₂
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v‖ ^ 2 ≤
        (max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖v‖) ^ 2 := by
      rw [hmap, mul_pow, hv, mul_add]
      have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v₁‖ ^ 2 ≤
          max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ^ 2 *
            ‖v₁‖ ^ 2 := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v₁‖ ^ 2
            ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v₁‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hA 2
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 * ‖v₁‖ ^ 2 := mul_pow _ _ 2
          _ ≤ max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ^ 2 *
                ‖v₁‖ ^ 2 := by
              gcongr; exact le_max_left _ _
      have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v₂‖ ^ 2 ≤
          max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ^ 2 *
            ‖v₂‖ ^ 2 := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v₂‖ ^ 2
            ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ * ‖v₂‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hB 2
          _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ^ 2 * ‖v₂‖ ^ 2 := mul_pow _ _ 2
          _ ≤ max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ^ 2 *
                ‖v₂‖ ^ 2 := by
              gcongr; exact le_max_right _ _
      linarith
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _))).mp hsq
  · refine max_le ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₁ => ?_
      let v : EuclideanSpace ℂ (m ⊕ n) := WithLp.toLp 2 (Sum.elim v₁.ofLp 0)
      have hv : ‖v‖ = ‖v₁‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v]
      have hmap : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v‖ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v₁‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        have h1 : ∑ i : m, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v).ofLp
            (Sum.inl i)‖ ^ 2 = ∑ i : m, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A v₁).ofLp i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change ‖(fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inl i)‖ ^ 2 = ‖(A *ᵥ v₁.ofLp) i‖ ^ 2
          simp [fromBlocks_mulVec, v]
        have h2 : ∑ j : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v).ofLp
            (Sum.inr j)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          change ‖(fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inr j)‖ ^ 2 = 0
          simp [fromBlocks_mulVec, v]
        rw [h1, h2, add_zero]
      simpa only [hv, hmap] using
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B)).le_opNorm v
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₂ => ?_
      let v : EuclideanSpace ℂ (m ⊕ n) := WithLp.toLp 2 (Sum.elim 0 v₂.ofLp)
      have hv : ‖v‖ = ‖v₂‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, v]
      have hmap : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v‖ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v₂‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        have h1 : ∑ i : m, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v).ofLp
            (Sum.inl i)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          change ‖(fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inl i)‖ ^ 2 = 0
          simp [fromBlocks_mulVec, v]
        have h2 : ∑ j : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B) v).ofLp
            (Sum.inr j)‖ ^ 2 = ∑ j : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v₂).ofLp j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change ‖(fromBlocks A 0 0 B *ᵥ v.ofLp) (Sum.inr j)‖ ^ 2 = ‖(B *ᵥ v₂.ofLp) j‖ ^ 2
          simp [fromBlocks_mulVec, v]
        rw [h1, h2, zero_add]
      simpa only [hv, hmap] using
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fromBlocks A 0 0 B)).le_opNorm v

end Papers.arxiv_2608_12135
