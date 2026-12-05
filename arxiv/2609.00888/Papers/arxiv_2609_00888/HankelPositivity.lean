module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00888.Moments
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix-Valued Moment Positivity, Mixed Nambu--Hankel Bounds, and Loewner Inequalities

This module formalizes Section 5 and Appendix B (block-Hankel unitary similarity) of
`arXiv:2609.00888v1`:

1. **Stieltjes support representation**: `supportPoint M i = M_i⁻²`, positive-semidefinite
   matrix residues `normalResidue M Y i = M_i⁻² (y_i y_i†)`, and the discrete Stieltjes
   moment decomposition `B_n = ∑_i x_iⁿ R_i`.
2. **Shifted block-Hankel positivity and unitary covariance**: `shiftedBlockHankel B r s`,
   block-Vandermonde vectors `blockVandermondeVec M Y r i`, the Gram factorization
   `H_r^{(s)} = ∑_i x_i^{s+1} w_i^{(r)} w_i^{(r)†}`, the quadratic form identity, positive
   semidefiniteness `H_r^{(s)} ⪰ 0`, and block-diagonal unitary similarity under `Y ↦ V_L† Y`.
3. **Mixed Nambu--Hankel positivity**: the dimensionally homogeneous Nambu moment matrix
   `nambuMoment A B μ n`, Nambu vectors `nambuVec M Y μ i`, the Gram factorization
   `C_n(μ) = ∑_i x_iⁿ z_i(μ) z_i(μ)†`, and positive semidefiniteness of the mixed block-Hankel
   matrix `mixedNambuHankel A B μ r q` for `q ≥ 1`.
4. **Generalized Schur-complement and Cauchy--Schwarz corollaries**: the `r = 0` positivity
   condition at `μ = 1`, Moore--Penrose range inclusions `Ran(A_q†) ⊆ Ran(B_{q-1}^*)` and
   `Ran(A_q) ⊆ Ran(B_q)`, generalized Schur-complement inequalities, and the mixed
   Cauchy--Schwarz inequality `|u† A_q v|² ≤ (u† B_q u)(v† B_{q-1}^* v)`.
5. **Loewner order and directional Rayleigh ratio bounds**: spectral support sandwiching
   `x_- B_n ⪯ B_{n+1} ⪯ x_+ B_n` and Rayleigh quotient containment
   `(u† B_{n+1} u) / (u† B_n u) ∈ [x_-, x_+]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open scoped Matrix ComplexOrder

/-! ### 1. Stieltjes Support Points and Matrix Residues -/

section StieltjesMeasure

variable {α ι : Type*}

/-- Inverse-squared sterile mass Stieltjes support point `x_i = M_i⁻²`. -/
def supportPoint (M : ι → ℝ) (i : ι) : ℝ :=
  (M i)⁻¹ ^ 2

/-- Definitional characterization of `supportPoint`. -/
theorem supportPoint_def (M : ι → ℝ) (i : ι) :
    supportPoint M i = (M i)⁻¹ ^ 2 :=
  rfl

/-- Every Stieltjes support point `x_i = M_i⁻²` is nonnegative. -/
theorem supportPoint_nonneg (M : ι → ℝ) (i : ι) :
    0 ≤ supportPoint M i :=
  sq_nonneg (M i)⁻¹

/-- A sterile state with nonzero mass `M_i ≠ 0` has strictly positive support point `x_i > 0`. -/
theorem supportPoint_pos {M : ι → ℝ} {i : ι} (hM : M i ≠ 0) :
    0 < supportPoint M i :=
  sq_pos_of_ne_zero (inv_ne_zero hM)

/-- Positive-semidefinite matrix residue `R_i = M_i⁻² (y_i y_i†)` in the Stieltjes measure. -/
def normalResidue (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) : Matrix α α ℂ :=
  (((1 / (M i) ^ 2) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (star (Y.col i))

/-- Definitional characterization of `normalResidue`. -/
theorem normalResidue_def (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) :
    normalResidue M Y i =
      (((1 / (M i) ^ 2) : ℝ) : ℂ) • Matrix.vecMulVec (Y.col i) (star (Y.col i)) :=
  rfl

/-- Entrywise formula for `normalResidue`. -/
@[simp, grind =]
theorem normalResidue_apply (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) (a b : α) :
    normalResidue M Y i a b =
      (((1 / (M i) ^ 2) : ℝ) : ℂ) * Y a i * star (Y b i) := by
  simp [normalResidue, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_assoc]

private lemma posSemidef_ofReal_smul {n : Type*} [Finite n] {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (((c : ℝ) : ℂ) • A).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hA.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx := hA.2 x
    positivity

/-- Each Stieltjes matrix residue `R_i` is positive semidefinite. -/
theorem normalResidue_posSemidef [Finite α]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (i : ι) :
    (normalResidue M Y i).PosSemidef := by
  rw [normalResidue_def]
  exact posSemidef_ofReal_smul (one_div_nonneg.mpr (sq_nonneg (M i)))
    (Matrix.posSemidef_vecMulVec_self_star (Y.col i))

/-- Stieltjes moment representation `B_n = ∑_i x_iⁿ R_i`. -/
theorem normalMoment_eq_sum_support [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    normalMoment M Y n =
      ∑ i, (((supportPoint M i) ^ n : ℝ) : ℂ) • normalResidue M Y i := by
  ext a b
  simp only [normalMoment_apply, Matrix.sum_apply, Matrix.smul_apply, normalResidue_apply,
    supportPoint_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← pow_mul, one_div, one_div, inv_pow, ← mul_inv, ← pow_add]

end StieltjesMeasure

/-! ### 2. Shifted Block-Hankel Positivity and Unitary Covariance -/

section ShiftedBlockHankel

variable {α ι : Type*}

/-- Shifted block-Hankel matrix `H_r^{(s)} = [B_{a+b+s}]_{a,b=0}^r` acting on `(r + 1)` copies
of active-flavor space. -/
def shiftedBlockHankel (B : ℕ → Matrix α α ℂ) (r s : ℕ) :
    Matrix (Fin (r + 1) × α) (Fin (r + 1) × α) ℂ :=
  Matrix.of fun p q ↦ B (p.1.val + q.1.val + s) p.2 q.2

/-- Definitional characterization of `shiftedBlockHankel`. -/
theorem shiftedBlockHankel_def (B : ℕ → Matrix α α ℂ) (r s : ℕ) :
    shiftedBlockHankel B r s = Matrix.of fun p q ↦ B (p.1.val + q.1.val + s) p.2 q.2 :=
  rfl

/-- Entrywise formula for `shiftedBlockHankel`. -/
@[simp, grind =]
theorem shiftedBlockHankel_apply (B : ℕ → Matrix α α ℂ) (r s : ℕ)
    (p q : Fin (r + 1) × α) :
    shiftedBlockHankel B r s p q = B (p.1.val + q.1.val + s) p.2 q.2 :=
  rfl

/-- Block-Vandermonde vector `w_i^{(r)} = (y_i, x_i y_i, …, x_i^r y_i)ᵀ` for sterile state `i`. -/
def blockVandermondeVec (M : ι → ℝ) (Y : Matrix α ι ℂ) (r : ℕ) (i : ι) :
    Fin (r + 1) × α → ℂ :=
  fun p ↦ (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * Y p.2 i

/-- Definitional characterization of `blockVandermondeVec`. -/
theorem blockVandermondeVec_def (M : ι → ℝ) (Y : Matrix α ι ℂ) (r : ℕ) (i : ι) :
    blockVandermondeVec M Y r i =
      fun p ↦ (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * Y p.2 i :=
  rfl

/-- Entrywise formula for `blockVandermondeVec`. -/
@[simp, grind =]
theorem blockVandermondeVec_apply (M : ι → ℝ) (Y : Matrix α ι ℂ) (r : ℕ) (i : ι)
    (p : Fin (r + 1) × α) :
    blockVandermondeVec M Y r i p =
      (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * Y p.2 i :=
  rfl

/-- Gram decomposition of the shifted block-Hankel matrix:
`H_r^{(s)} = ∑_i x_i^{s+1} w_i^{(r)} w_i^{(r)†}`. -/
theorem shiftedBlockHankel_normalMoment_eq_sum_vecMulVec [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) :
    shiftedBlockHankel (normalMoment M Y) r s =
      ∑ i, (((supportPoint M i) ^ (s + 1) : ℝ) : ℂ) •
        Matrix.vecMulVec (blockVandermondeVec M Y r i) (star (blockVandermondeVec M Y r i)) := by
  ext p q
  simp only [shiftedBlockHankel_apply, normalMoment_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, blockVandermondeVec_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal, supportPoint_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreal :
      ((((M i)⁻¹ ^ 2) ^ (s + 1) : ℝ) : ℂ) * ((((M i)⁻¹ ^ 2) ^ p.1.val : ℝ) : ℂ) *
        ((((M i)⁻¹ ^ 2) ^ q.1.val : ℝ) : ℂ) =
      (((1 / (M i) ^ (2 * (p.1.val + q.1.val + s) + 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, one_div, inv_pow]
    congr 1
    ring
  calc
    (((1 / (M i) ^ (2 * (p.1.val + q.1.val + s) + 2)) : ℝ) : ℂ) * Y p.2 i *
        (starRingEnd ℂ) (Y q.2 i) =
      (((((M i)⁻¹ ^ 2) ^ (s + 1) : ℝ) : ℂ) * ((((M i)⁻¹ ^ 2) ^ p.1.val : ℝ) : ℂ) *
        ((((M i)⁻¹ ^ 2) ^ q.1.val : ℝ) : ℂ)) * Y p.2 i * (starRingEnd ℂ) (Y q.2 i) := by
      rw [hreal]
    _ = ((((M i)⁻¹ ^ 2) ^ (s + 1) : ℝ) : ℂ) *
        (((((M i)⁻¹ ^ 2) ^ p.1.val : ℝ) : ℂ) * Y p.2 i *
          ((starRingEnd ℂ) (Y q.2 i) * ((((M i)⁻¹ ^ 2) ^ q.1.val : ℝ) : ℂ))) := by
      ring

/-- Quadratic form identity for the shifted block-Hankel matrix:
`z† H_r^{(s)} z = ∑_i M_i^{-(2s+2)} |∑_a x_i^a y_i† z_a|²`. -/
theorem star_dotProduct_shiftedBlockHankel_normalMoment_mulVec
    [Fintype α] [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ)
    (z : Fin (r + 1) × α → ℂ) :
    star z ⬝ᵥ (shiftedBlockHankel (normalMoment M Y) r s *ᵥ z) =
      ∑ i, (((1 / (M i) ^ (2 * s + 2)) : ℝ) : ℂ) *
        (Complex.normSq (∑ p : Fin (r + 1) × α,
          (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * star (Y p.2 i) * z p) : ℂ) := by
  rw [shiftedBlockHankel_normalMoment_eq_sum_vecMulVec, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hcoeff : (((supportPoint M i) ^ (s + 1) : ℝ) : ℂ) =
      (((1 / (M i) ^ (2 * s + 2)) : ℝ) : ℂ) := by
    congr 1
    rw [supportPoint_def, ← pow_mul, one_div, inv_pow]
    congr 2
  rw [hcoeff]
  congr 1
  set v := blockVandermondeVec M Y r i
  set w : ℂ := ∑ p : Fin (r + 1) × α,
    (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * star (Y p.2 i) * z p
  have hw_left : star z ⬝ᵥ v = star w := by
    simp only [w, v, dotProduct, Pi.star_apply, blockVandermondeVec_apply, Complex.star_def,
      map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hw_right : star v ⬝ᵥ z = w := by
    simp only [w, v, dotProduct, Pi.star_apply, blockVandermondeVec_apply, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hmv : Matrix.vecMulVec v (star v) *ᵥ z = (star v ⬝ᵥ z) • v := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hmv, dotProduct_smul, smul_eq_mul, hw_left, hw_right, Complex.star_def, Complex.mul_conj]

/-- **Normal-moment block-Hankel positivity**: `H_r^{(s)} ⪰ 0` for all `r, s ≥ 0`. -/
theorem shiftedBlockHankel_normalMoment_posSemidef
    [Finite α] [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) :
    (shiftedBlockHankel (normalMoment M Y) r s).PosSemidef := by
  rw [shiftedBlockHankel_normalMoment_eq_sum_vecMulVec]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  exact posSemidef_ofReal_smul (pow_nonneg (supportPoint_nonneg M i) (s + 1))
    (Matrix.posSemidef_vecMulVec_self_star (blockVandermondeVec M Y r i))

/-- Block-diagonal lift `diag(V, …, V)` of an active-flavor matrix `V` to `(r + 1)` blocks. -/
def blockDiagHankelMatrix (V : Matrix α α ℂ) (r : ℕ) :
    Matrix (Fin (r + 1) × α) (Fin (r + 1) × α) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then V p.2 q.2 else 0

/-- Definitional characterization of `blockDiagHankelMatrix`. -/
theorem blockDiagHankelMatrix_def (V : Matrix α α ℂ) (r : ℕ) :
    blockDiagHankelMatrix V r = Matrix.of fun p q ↦ if p.1 = q.1 then V p.2 q.2 else 0 :=
  rfl

/-- Entrywise formula for `blockDiagHankelMatrix`. -/
@[simp, grind =]
theorem blockDiagHankelMatrix_apply (V : Matrix α α ℂ) (r : ℕ) (p q : Fin (r + 1) × α) :
    blockDiagHankelMatrix V r p q = if p.1 = q.1 then V p.2 q.2 else 0 :=
  rfl

/-- If `V_L` is unitary on active flavor space, its block-diagonal lift `diag(V_L, …, V_L)` is
unitary on `(r + 1)` copies of active flavor space. -/
theorem blockDiagHankelMatrix_mem_unitaryGroup [Fintype α] [DecidableEq α]
    {V_L : Matrix α α ℂ} (hV : V_L ∈ Matrix.unitaryGroup α ℂ) (r : ℕ) :
    blockDiagHankelMatrix V_L r ∈ Matrix.unitaryGroup (Fin (r + 1) × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hV ⊢
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDiagHankelMatrix_apply,
    Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · rw [Finset.sum_eq_single q.1]
    · simp only [hpq, ↓reduceIte]
      have hentry := congrFun (congrFun hV p.2) q.2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
      by_cases hp2 : p.2 = q.2
      · have hp_eq : p = q := Prod.ext hpq hp2
        simp only [Matrix.one_apply, hp_eq, ↓reduceIte]
        simpa [hp2] using hentry
      · have hp_ne : p ≠ q := fun h ↦ hp2 (congrArg Prod.snd h)
        simp only [Matrix.one_apply, hp_ne, ↓reduceIte]
        simpa [hp2] using hentry
    · intro c _ hc
      simp [Ne.symm hc]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q.1))
  · have hp_ne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
    simp only [Matrix.one_apply, hp_ne, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hpc : p.1 = c
    · subst hpc
      simp [Ne.symm hpq]
    · simp [hpc]

/-- Active-flavor unitary covariance of the shifted block-Hankel matrix under `Y ↦ V_L† Y`:
`H_r^{(s)}[V_L† Y] = U† H_r^{(s)}[Y] U` where `U = diag(V_L, …, V_L)` is unitary. -/
theorem shiftedBlockHankel_conjTranspose_mul [Fintype α] [Fintype ι]
    (M : ι → ℝ) (V_L : Matrix α α ℂ) (Y : Matrix α ι ℂ) (r s : ℕ) :
    shiftedBlockHankel (normalMoment M (V_Lᴴ * Y)) r s =
      (blockDiagHankelMatrix V_L r)ᴴ * shiftedBlockHankel (normalMoment M Y) r s *
        blockDiagHankelMatrix V_L r := by
  ext p q
  simp only [shiftedBlockHankel_apply, normalMoment_conjTranspose_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, blockDiagHankelMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q.1]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single p.1]
    · simp only [↓reduceIte]
    · intro d _ hd
      simp [hd]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p.1))
  · intro c _ hc
    refine Finset.sum_eq_zero fun γ₁ _ ↦ ?_
    simp [hc]
  · intro hq
    exact False.elim (hq (Finset.mem_univ q.1))

end ShiftedBlockHankel

/-! ### 3. Mixed Nambu--Hankel Positivity -/

section MixedNambuHankel

variable {α ι : Type*}

/-- Dimensionally homogeneous `2 × 2` block Nambu moment matrix
`C_n(μ) = [[μ² B_n, μ A_n], [μ A_n†, B_{n-1}^*]]`. -/
def nambuMoment (A B : ℕ → Matrix α α ℂ) (μ : ℝ) (n : ℕ) :
    Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  Matrix.fromBlocks (((μ ^ 2 : ℝ) : ℂ) • B n) ((μ : ℂ) • A n)
    ((μ : ℂ) • (A n)ᴴ) ((B (n - 1)).map star)

/-- Definitional characterization of `nambuMoment`. -/
theorem nambuMoment_def (A B : ℕ → Matrix α α ℂ) (μ : ℝ) (n : ℕ) :
    nambuMoment A B μ n =
      Matrix.fromBlocks (((μ ^ 2 : ℝ) : ℂ) • B n) ((μ : ℂ) • A n)
        ((μ : ℂ) • (A n)ᴴ) ((B (n - 1)).map star) :=
  rfl

/-- Sterile Nambu vector `z_i(μ) = (μ y_i / M_i, y_i^*)ᵀ` for mass scale `μ`. -/
def nambuVec (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (i : ι) : α ⊕ α → ℂ :=
  Sum.elim (fun a ↦ ((μ / M i : ℝ) : ℂ) * Y a i) (fun a ↦ star (Y a i))

/-- Definitional characterization of `nambuVec`. -/
theorem nambuVec_def (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (i : ι) :
    nambuVec M Y μ i =
      Sum.elim (fun a ↦ ((μ / M i : ℝ) : ℂ) * Y a i) (fun a ↦ star (Y a i)) :=
  rfl

/-- Top component of `nambuVec`. -/
@[simp, grind =]
theorem nambuVec_inl (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (i : ι) (a : α) :
    nambuVec M Y μ i (Sum.inl a) = ((μ / M i : ℝ) : ℂ) * Y a i :=
  rfl

/-- Bottom component of `nambuVec`. -/
@[simp, grind =]
theorem nambuVec_inr (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (i : ι) (a : α) :
    nambuVec M Y μ i (Sum.inr a) = star (Y a i) :=
  rfl

/-- Gram factorization of the Nambu moment matrix for `n ≥ 1`:
`C_n(μ) = ∑_i x_iⁿ z_i(μ) z_i(μ)†`. -/
theorem nambuMoment_eq_sum_vecMulVec [Fintype ι] (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hM : ∀ i, M i ≠ 0) :
    nambuMoment (anomalousMoment M Y) (normalMoment M Y) μ n =
      ∑ i, (((supportPoint M i) ^ n : ℝ) : ℂ) •
        Matrix.vecMulVec (nambuVec M Y μ i) (star (nambuVec M Y μ i)) := by
  ext u v
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp only [nambuMoment_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
        normalMoment_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        nambuVec_inl, star_mul, Complex.star_def, Complex.conj_ofReal, supportPoint_def,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal :
          ((μ ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) =
          ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [← pow_mul, one_div, inv_pow, div_eq_mul_inv]
        have hexp : 2 * n + 2 = 2 * n + 1 + 1 := by omega
        rw [hexp, pow_add, pow_add, pow_one]
        ring
      calc
        ((μ ^ 2 : ℝ) : ℂ) *
            ((((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ) * Y a i * (starRingEnd ℂ) (Y b i)) =
          (((μ ^ 2 : ℝ) : ℂ) * (((1 / (M i) ^ (2 * n + 2)) : ℝ) : ℂ)) * Y a i *
            (starRingEnd ℂ) (Y b i) := by ring
        _ = (((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ)) *
            Y a i * (starRingEnd ℂ) (Y b i) := by rw [hreal]
        _ = ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) *
            (((μ / M i : ℝ) : ℂ) * Y a i *
              ((starRingEnd ℂ) (Y b i) * ((μ / M i : ℝ) : ℂ))) := by ring
    | inr b =>
      simp only [nambuMoment_def, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
        anomalousMoment_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        nambuVec_inl, nambuVec_inr, star_star, supportPoint_def, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal :
          (μ : ℂ) * (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) =
          ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [← pow_mul, one_div, inv_pow, div_eq_mul_inv, pow_add, pow_one]
        ring
      calc
        (μ : ℂ) * ((((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) * Y a i * Y b i) =
          ((μ : ℂ) * (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ)) * Y a i * Y b i := by ring
        _ = (((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ)) * Y a i * Y b i := by
          rw [hreal]
        _ = ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * (((μ / M i : ℝ) : ℂ) * Y a i * Y b i) := by ring
  | inr a =>
    cases v with
    | inl b =>
      simp only [nambuMoment_def, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply,
        Matrix.conjTranspose_apply, anomalousMoment_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, nambuVec_inr, nambuVec_inl, star_sum, star_mul,
        Complex.star_def, Complex.conj_ofReal, supportPoint_def, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal :
          (μ : ℂ) * (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ) =
          ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [← pow_mul, one_div, inv_pow, div_eq_mul_inv, pow_add, pow_one]
        ring
      calc
        (μ : ℂ) *
            ((starRingEnd ℂ) (Y a i) *
              ((starRingEnd ℂ) (Y b i) * (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ))) =
          ((μ : ℂ) * (((1 / (M i) ^ (2 * n + 1)) : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (Y a i) * (starRingEnd ℂ) (Y b i)) := by ring
        _ = (((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) * ((μ / M i : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (Y a i) * (starRingEnd ℂ) (Y b i)) := by rw [hreal]
        _ = ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) *
            ((starRingEnd ℂ) (Y a i) *
              ((starRingEnd ℂ) (Y b i) * ((μ / M i : ℝ) : ℂ))) := by ring
    | inr b =>
      simp only [nambuMoment_def, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
        normalMoment_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, nambuVec_inr, Complex.star_def, map_sum, map_mul, starRingEnd_self_apply,
        Complex.conj_ofReal, supportPoint_def, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have _ := hM i
      have hreal :
          (((1 / (M i) ^ (2 * (n - 1) + 2)) : ℝ) : ℂ) = ((((M i)⁻¹ ^ 2) ^ n : ℝ) : ℂ) := by
        congr 1
        rw [← pow_mul, one_div, inv_pow]
        congr 2
        omega
      rw [hreal, ← mul_assoc]

/-- Mixed Nambu--Hankel matrix `ℍ_{r,q}^{NG}(μ) = [C_{a+b+q}(μ)]_{a,b=0}^r`. -/
def mixedNambuHankel (A B : ℕ → Matrix α α ℂ) (μ : ℝ) (r q : ℕ) :
    Matrix (Fin (r + 1) × (α ⊕ α)) (Fin (r + 1) × (α ⊕ α)) ℂ :=
  Matrix.of fun p t ↦ nambuMoment A B μ (p.1.val + t.1.val + q) p.2 t.2

/-- Definitional characterization of `mixedNambuHankel`. -/
theorem mixedNambuHankel_def (A B : ℕ → Matrix α α ℂ) (μ : ℝ) (r q : ℕ) :
    mixedNambuHankel A B μ r q =
      Matrix.of fun p t ↦ nambuMoment A B μ (p.1.val + t.1.val + q) p.2 t.2 :=
  rfl

/-- Entrywise formula for `mixedNambuHankel`. -/
@[simp, grind =]
theorem mixedNambuHankel_apply (A B : ℕ → Matrix α α ℂ) (μ : ℝ) (r q : ℕ)
    (p t : Fin (r + 1) × (α ⊕ α)) :
    mixedNambuHankel A B μ r q p t = nambuMoment A B μ (p.1.val + t.1.val + q) p.2 t.2 :=
  rfl

private def mixedNambuVec (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (r : ℕ) (i : ι) :
    Fin (r + 1) × (α ⊕ α) → ℂ :=
  fun p ↦ (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * nambuVec M Y μ i p.2

/-- **Mixed Nambu--Hankel positivity**: `ℍ_{r,q}^{NG}(μ) ⪰ 0` for every `q ≥ 1` and `r ≥ 0`. -/
theorem mixedNambuHankel_posSemidef [Finite α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (r : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (hM : ∀ i, M i ≠ 0) :
    (mixedNambuHankel (anomalousMoment M Y) (normalMoment M Y) μ r q).PosSemidef := by
  have hgram :
      mixedNambuHankel (anomalousMoment M Y) (normalMoment M Y) μ r q =
        ∑ i, (((supportPoint M i) ^ q : ℝ) : ℂ) •
          Matrix.vecMulVec (mixedNambuVec M Y μ r i) (star (mixedNambuVec M Y μ r i)) := by
    ext p t
    have hidx : 1 ≤ p.1.val + t.1.val + q := by omega
    simp only [mixedNambuHankel_apply, nambuMoment_eq_sum_vecMulVec M Y μ hidx hM,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      mixedNambuVec, star_mul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow :
        (((supportPoint M i) ^ (p.1.val + t.1.val + q) : ℝ) : ℂ) =
        (((supportPoint M i) ^ q : ℝ) : ℂ) * (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) *
          (((supportPoint M i) ^ t.1.val : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [hgram]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  exact posSemidef_ofReal_smul (pow_nonneg (supportPoint_nonneg M i) q)
    (Matrix.posSemidef_vecMulVec_self_star (mixedNambuVec M Y μ r i))

end MixedNambuHankel

/-! ### 4. Generalized Schur-Complement and Mixed Cauchy--Schwarz Corollaries -/

section SchurAndCauchySchwarz

variable {α ι : Type*}

/-- At `r = 0` and `μ = 1`, the `2 × 2` block Nambu matrix
`[[B_q, A_q], [A_q†, B_{q-1}^*]]` is positive semidefinite for every `q ≥ 1`. -/
theorem nambuMoment_one_posSemidef [Finite α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {q : ℕ} (hq : 1 ≤ q) (hM : ∀ i, M i ≠ 0) :
    (Matrix.fromBlocks (normalMoment M Y q) (anomalousMoment M Y q)
      (anomalousMoment M Y q)ᴴ ((normalMoment M Y (q - 1)).map star)).PosSemidef := by
  have h1 :
      nambuMoment (anomalousMoment M Y) (normalMoment M Y) 1 q =
        Matrix.fromBlocks (normalMoment M Y q) (anomalousMoment M Y q)
          (anomalousMoment M Y q)ᴴ ((normalMoment M Y (q - 1)).map star) := by
    simp [nambuMoment_def]
  rw [← h1, nambuMoment_eq_sum_vecMulVec M Y 1 hq hM]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  exact posSemidef_ofReal_smul (pow_nonneg (supportPoint_nonneg M i) q)
    (Matrix.posSemidef_vecMulVec_self_star (nambuVec M Y 1 i))

/-- Left Moore--Penrose range condition for `q ≥ 1`:
`(1 - B_{q-1}^* (B_{q-1}^*)⁺) A_q† = 0` and `Ran(A_q†) ≤ Ran(B_{q-1}^*)`. -/
theorem nambu_range_condition_left [Fintype α] [DecidableEq α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {q : ℕ} (hq : 1 ≤ q) (hM : ∀ i, M i ≠ 0) :
    (1 - ((normalMoment M Y (q - 1)).map star) *
        ((normalMoment M Y (q - 1)).map star).hermitianPseudoInverse) *
      (anomalousMoment M Y q)ᴴ = 0 ∧
    LinearMap.range (anomalousMoment M Y q)ᴴ.toEuclideanLin ≤
      LinearMap.range ((normalMoment M Y (q - 1)).map star).toEuclideanLin := by
  have hpsd := nambuMoment_one_posSemidef M Y hq hM
  obtain ⟨hD, hkerR, _⟩ := Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂.mp hpsd
  set D : Matrix α α ℂ := (normalMoment M Y (q - 1)).map star
  have hkerL : (1 - D * D.hermitianPseudoInverse) * (anomalousMoment M Y q)ᴴ = 0 := by
    have hct := congrArg Matrix.conjTranspose hkerR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (Matrix.isHermitian_mul_hermitianPseudoInverse D).eq, Matrix.conjTranspose_zero] at hct
    exact hct
  exact ⟨hkerL,
    (Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hD.isHermitian).mpr hkerL⟩

/-- Left generalized Schur-complement inequality for `q ≥ 1`:
`B_q - A_q (B_{q-1}^*)⁺ A_q† ⪰ 0`. -/
theorem nambu_schur_ineq_left [Fintype α] [DecidableEq α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {q : ℕ} (hq : 1 ≤ q) (hM : ∀ i, M i ≠ 0) :
    (normalMoment M Y q - anomalousMoment M Y q *
      ((normalMoment M Y (q - 1)).map star).hermitianPseudoInverse *
      (anomalousMoment M Y q)ᴴ).PosSemidef :=
  (Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂.mp
    (nambuMoment_one_posSemidef M Y hq hM)).2.2

/-- Mixed Cauchy--Schwarz inequality correlating anomalous and normal moments for `q ≥ 1`:
`|u† A_q v|² ≤ (u† B_q u)(v† B_{q-1}^* v)`. -/
theorem nambu_cauchy_schwarz [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {q : ℕ} (hq : 1 ≤ q) (hM : ∀ i, M i ≠ 0)
    (u v : α → ℂ) :
    Complex.normSq (star u ⬝ᵥ (anomalousMoment M Y q *ᵥ v)) ≤
      (star u ⬝ᵥ (normalMoment M Y q *ᵥ u)).re *
        (star v ⬝ᵥ ((normalMoment M Y (q - 1)).map star *ᵥ v)).re := by
  let Bq : Matrix α α ℂ := normalMoment M Y q
  let Aq : Matrix α α ℂ := anomalousMoment M Y q
  let Dq : Matrix α α ℂ := (normalMoment M Y (q - 1)).map star
  have hpsd := nambuMoment_one_posSemidef M Y hq hM
  have hBq_eq : Bq = (Matrix.fromBlocks Bq Aq Aqᴴ Dq).submatrix Sum.inl Sum.inl := by
    ext i j
    rfl
  have hDq_eq : Dq = (Matrix.fromBlocks Bq Aq Aqᴴ Dq).submatrix Sum.inr Sum.inr := by
    ext i j
    rfl
  have hBq_psd : Bq.PosSemidef := hBq_eq ▸ hpsd.submatrix Sum.inl
  have hDq_psd : Dq.PosSemidef := hDq_eq ▸ hpsd.submatrix Sum.inr
  let a : ℝ := (star u ⬝ᵥ (Bq *ᵥ u)).re
  let d : ℝ := (star v ⬝ᵥ (Dq *ᵥ v)).re
  let z : ℂ := star u ⬝ᵥ (Aq *ᵥ v)
  have ha_nonneg : 0 ≤ a := (Complex.nonneg_iff.mp (hBq_psd.dotProduct_mulVec_nonneg u)).1
  have hd_nonneg : 0 ≤ d := (Complex.nonneg_iff.mp (hDq_psd.dotProduct_mulVec_nonneg v)).1
  have ha_eq : star u ⬝ᵥ (Bq *ᵥ u) = (a : ℂ) := by
    have him := (Complex.nonneg_iff.mp (hBq_psd.dotProduct_mulVec_nonneg u)).2
    exact Complex.ext rfl (by simp [a, him])
  have hd_eq : star v ⬝ᵥ (Dq *ᵥ v) = (d : ℂ) := by
    have him := (Complex.nonneg_iff.mp (hDq_psd.dotProduct_mulVec_nonneg v)).2
    exact Complex.ext rfl (by simp [d, him])
  have hcross : star v ⬝ᵥ (Aqᴴ *ᵥ u) = star z := by
    simp only [z, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul, star_star]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : ∀ r : ℝ, 0 ≤ a * Complex.normSq z * r ^ 2 - 2 * Complex.normSq z * r + d := by
    intro r
    let t : ℂ := -(((r : ℝ) : ℂ) * z)
    let w : α ⊕ α → ℂ := Sum.elim (t • u) v
    have hw_nonneg : 0 ≤ (star w ⬝ᵥ (Matrix.fromBlocks Bq Aq Aqᴴ Dq *ᵥ w)).re :=
      (Complex.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg w)).1
    have hform :
        star w ⬝ᵥ (Matrix.fromBlocks Bq Aq Aqᴴ Dq *ᵥ w) =
          (star t * t) * (a : ℂ) + star t * z + t * star z + (d : ℂ) := by
      have hmul :
          Matrix.fromBlocks Bq Aq Aqᴴ Dq *ᵥ w =
            Sum.elim (t • (Bq *ᵥ u) + Aq *ᵥ v) (t • (Aqᴴ *ᵥ u) + Dq *ᵥ v) := by
        ext x
        cases x with
        | inl i =>
          simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        | inr i =>
          simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]
      have hdot :
          star w ⬝ᵥ Sum.elim (t • (Bq *ᵥ u) + Aq *ᵥ v) (t • (Aqᴴ *ᵥ u) + Dq *ᵥ v) =
            (star t * t) * (star u ⬝ᵥ (Bq *ᵥ u)) + star t * (star u ⬝ᵥ (Aq *ᵥ v)) +
              t * (star v ⬝ᵥ (Aqᴴ *ᵥ u)) + (star v ⬝ᵥ (Dq *ᵥ v)) := by
        simp only [w, dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        rw [← add_assoc]
        congr 1
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [star_mul]
              ring
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [star_mul]
              ring
          · refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdot, ha_eq, hd_eq, hcross]
    have hre :
        (star w ⬝ᵥ (Matrix.fromBlocks Bq Aq Aqᴴ Dq *ᵥ w)).re =
          a * Complex.normSq z * r ^ 2 - 2 * Complex.normSq z * r + d := by
      rw [hform]
      have hst : star t * t = (((r ^ 2 * Complex.normSq z : ℝ)) : ℂ) := by
        dsimp only [t]
        rw [star_neg, neg_mul_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hzz : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
        calc
          (starRingEnd ℂ z * (r : ℂ)) * ((r : ℂ) * z) =
              ((r : ℂ) * (r : ℂ)) * (z * starRingEnd ℂ z) := by ring
          _ = (((r ^ 2 * Complex.normSq z : ℝ)) : ℂ) := by
              rw [hzz, sq, Complex.ofReal_mul, Complex.ofReal_mul]
      have htz : star t * z = (((-r * Complex.normSq z : ℝ)) : ℂ) := by
        dsimp only [t]
        rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hzz : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
        calc
          -(starRingEnd ℂ z * (r : ℂ)) * z = -((r : ℂ) * (z * starRingEnd ℂ z)) := by ring
          _ = (((-r * Complex.normSq z : ℝ)) : ℂ) := by
              rw [hzz, neg_mul, Complex.ofReal_neg, Complex.ofReal_mul]
      have htz' : t * star z = (((-r * Complex.normSq z : ℝ)) : ℂ) := by
        dsimp only [t]
        rw [Complex.star_def]
        have hzz : z * starRingEnd ℂ z = (Complex.normSq z : ℂ) := Complex.mul_conj z
        calc
          -((r : ℂ) * z) * starRingEnd ℂ z = -((r : ℂ) * (z * starRingEnd ℂ z)) := by ring
          _ = (((-r * Complex.normSq z : ℝ)) : ℂ) := by
              rw [hzz, neg_mul, Complex.ofReal_neg, Complex.ofReal_mul]
      rw [hst, htz, htz']
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      ring
    linarith
  change Complex.normSq z ≤ a * d
  by_cases hz : Complex.normSq z = 0
  · rw [hz]
    positivity
  · have hz_pos : 0 < Complex.normSq z :=
      lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hz)
    by_cases ha : a = 0
    · have h1 := hquad ((d + 1) / (2 * Complex.normSq z))
      rw [ha, zero_mul, zero_mul, zero_sub] at h1
      have hcancel : 2 * Complex.normSq z * ((d + 1) / (2 * Complex.normSq z)) = d + 1 :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha)
      have h1 := hquad (1 / a)
      have h1_mul := mul_nonneg ha_pos.le h1
      have hsimp :
          a * (a * Complex.normSq z * (1 / a) ^ 2 - 2 * Complex.normSq z * (1 / a) + d) =
            a * d - Complex.normSq z := by
        field_simp [ha]
        ring
      linarith

/-- Complementary Moore--Penrose range inclusion and Schur-complement inequality for `q ≥ 1`:
`(1 - B_q B_q⁺) A_q = 0`, `Ran(A_q) ≤ Ran(B_q)`, and `B_{q-1}^* - A_q† B_q⁺ A_q ⪰ 0`. -/
theorem nambu_range_and_schur_right [Fintype α] [DecidableEq α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) {q : ℕ} (hq : 1 ≤ q) (hM : ∀ i, M i ≠ 0) :
    (1 - normalMoment M Y q * (normalMoment M Y q).hermitianPseudoInverse) *
      anomalousMoment M Y q = 0 ∧
    LinearMap.range (anomalousMoment M Y q).toEuclideanLin ≤
      LinearMap.range (normalMoment M Y q).toEuclideanLin ∧
    ((normalMoment M Y (q - 1)).map star - (anomalousMoment M Y q)ᴴ *
      (normalMoment M Y q).hermitianPseudoInverse * anomalousMoment M Y q).PosSemidef := by
  have hpsd := nambuMoment_one_posSemidef M Y hq hM
  obtain ⟨hB, hker, hschur⟩ := Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁.mp hpsd
  exact ⟨hker,
    (Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hB.isHermitian).mpr hker,
    hschur⟩

end SchurAndCauchySchwarz

/-! ### 5. Loewner Order and Directional Rayleigh Ratio Bounds -/

section LoewnerAndRayleigh

variable {α ι : Type*}

/-- Loewner order sandwich `x_- B_n ⪯ B_{n+1} ⪯ x_+ B_n` when every coupled sterile state
satisfies `x_- ≤ x_i ≤ x_+`. -/
theorem normalMoment_loewner_bounds [Finite α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) {x_min x_max : ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → x_min ≤ supportPoint M i ∧ supportPoint M i ≤ x_max) :
    (normalMoment M Y (n + 1) - ((x_min : ℝ) : ℂ) • normalMoment M Y n).PosSemidef ∧
      (((x_max : ℝ) : ℂ) • normalMoment M Y n - normalMoment M Y (n + 1)).PosSemidef := by
  constructor
  · have hdiff :
        normalMoment M Y (n + 1) - ((x_min : ℝ) : ℂ) • normalMoment M Y n =
          ∑ i, ((((supportPoint M i - x_min) * (supportPoint M i) ^ n : ℝ)) : ℂ) •
            normalResidue M Y i := by
      rw [normalMoment_eq_sum_support M Y (n + 1), normalMoment_eq_sum_support M Y n,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← sub_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, pow_succ']
      congr 1
      ring
    rw [hdiff]
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    by_cases hy : Y.col i = 0
    · have hres : normalResidue M Y i = 0 := by
        simp [normalResidue_def, hy]
      rw [hres, smul_zero]
      exact Matrix.PosSemidef.zero
    · have hxi : x_min ≤ supportPoint M i := (hx i hy).1
      have hw : 0 ≤ (supportPoint M i - x_min) * (supportPoint M i) ^ n :=
        mul_nonneg (sub_nonneg.mpr hxi) (pow_nonneg (supportPoint_nonneg M i) n)
      exact posSemidef_ofReal_smul hw (normalResidue_posSemidef M Y i)
  · have hdiff :
        ((x_max : ℝ) : ℂ) • normalMoment M Y n - normalMoment M Y (n + 1) =
          ∑ i, ((((x_max - supportPoint M i) * (supportPoint M i) ^ n : ℝ)) : ℂ) •
            normalResidue M Y i := by
      rw [normalMoment_eq_sum_support M Y (n + 1), normalMoment_eq_sum_support M Y n,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← sub_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, pow_succ']
      congr 1
      ring
    rw [hdiff]
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    by_cases hy : Y.col i = 0
    · have hres : normalResidue M Y i = 0 := by
        simp [normalResidue_def, hy]
      rw [hres, smul_zero]
      exact Matrix.PosSemidef.zero
    · have hxi : supportPoint M i ≤ x_max := (hx i hy).2
      have hw : 0 ≤ (x_max - supportPoint M i) * (supportPoint M i) ^ n :=
        mul_nonneg (sub_nonneg.mpr hxi) (pow_nonneg (supportPoint_nonneg M i) n)
      exact posSemidef_ofReal_smul hw (normalResidue_posSemidef M Y i)

/-- Directional Rayleigh ratio bound: when `u† B_n u > 0` and `x_- ≤ x_i ≤ x_+` for all
coupled sterile states, `(u† B_{n+1} u) / (u† B_n u) ∈ [x_-, x_+]`. -/
theorem normalMoment_rayleigh_ratio_mem_Icc [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) {x_min x_max : ℝ}
    (hx : ∀ i, Y.col i ≠ 0 → x_min ≤ supportPoint M i ∧ supportPoint M i ≤ x_max)
    {u : α → ℂ} (hu : 0 < (star u ⬝ᵥ (normalMoment M Y n *ᵥ u)).re) :
    (star u ⬝ᵥ (normalMoment M Y (n + 1) *ᵥ u)).re /
      (star u ⬝ᵥ (normalMoment M Y n *ᵥ u)).re ∈ Set.Icc x_min x_max := by
  obtain ⟨hlo, hhi⟩ := normalMoment_loewner_bounds M Y n hx
  have hlo_re :
      0 ≤ (star u ⬝ᵥ ((normalMoment M Y (n + 1) -
        ((x_min : ℝ) : ℂ) • normalMoment M Y n) *ᵥ u)).re :=
    (Complex.nonneg_iff.mp (hlo.dotProduct_mulVec_nonneg u)).1
  have hhi_re :
      0 ≤ (star u ⬝ᵥ ((((x_max : ℝ) : ℂ) • normalMoment M Y n -
        normalMoment M Y (n + 1)) *ᵥ u)).re :=
    (Complex.nonneg_iff.mp (hhi.dotProduct_mulVec_nonneg u)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hlo_re hhi_re
  exact ⟨(le_div_iff₀ hu).mpr (by linarith), (div_le_iff₀ hu).mpr (by linarith)⟩

end LoewnerAndRayleigh

end Papers.arxiv_2609_00888
