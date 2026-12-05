module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
public import Papers.arxiv_2610_06835.MatrixAnalysis
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowersStormer
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root fidelity, Alberti's theorem, Fuchs–van de Graaf, and Helstrom

This module establishes the quantum state distinguishability and fidelity tools from Section 2 of
arXiv:2610.06835 ("Distributional Quantum Query Complexity"):

* Additional properties of root fidelity (`Cslib.Quantum.rootFidelity`): symmetry, homogeneity,
  transpose invariance, direct-sum additivity, joint concavity, continuity on PSD matrices, and
  triangle inequality for the purified distance (`purifiedDistance`).
* Alberti's theorem (`alberti_sqrt`, `alberti_additive`, corresponding to `thm:alberti`).
* Fuchs–van de Graaf inequalities with priors (`fuchs_van_de_graaf_priors`, corresponding to
  `lem:Fuchs-van-de-Graaf-priors`).
* Helstrom's theorem with priors (`helstrom_with_priors`, corresponding to `thm:helstrom`).
-/

public section

namespace Papers.arxiv_2610_06835

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker


/-! ### Additional properties of root fidelity and purified distance -/

section FidelityProps

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace norm is invariant under conjugate transpose. -/
theorem traceNorm_conjTranspose (A : Matrix ι ι ℂ) : Aᴴ.traceNorm = A.traceNorm := by
  obtain ⟨U, hU, htr, _⟩ := A.traceNorm_eq_max_re_trace
  obtain ⟨V, hV, htr', _⟩ := Aᴴ.traceNorm_eq_max_re_trace
  apply le_antisymm
  · rw [← htr']
    have hV' : Vᴴ ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hV
    have heq : (Vᴴ * Aᴴ).trace.re = ((Vᴴ)ᴴ * A).trace.re := by
      have h := congrArg Complex.re (Matrix.trace_conjTranspose (Vᴴ * Aᴴ))
      rw [Complex.star_def, Complex.conj_re, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.trace_mul_comm] at h
      simpa [conjTranspose_conjTranspose] using h.symm
    rw [heq]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm A Vᴴ hV'
  · rw [← htr]
    have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hU
    have heq : (Uᴴ * A).trace.re = ((Uᴴ)ᴴ * Aᴴ).trace.re := by
      have h := congrArg Complex.re (Matrix.trace_conjTranspose (Uᴴ * A))
      rw [Complex.star_def, Complex.conj_re, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.trace_mul_comm] at h
      simpa [conjTranspose_conjTranspose] using h.symm
    rw [heq]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm Aᴴ Uᴴ hU'

/-- Trace norm is invariant under matrix transpose. -/
theorem traceNorm_transpose (A : Matrix ι ι ℂ) : Aᵀ.traceNorm = A.traceNorm := by
  obtain ⟨U, hU, htr, _⟩ := A.traceNorm_eq_max_re_trace
  obtain ⟨V, hV, htr', _⟩ := Aᵀ.traceNorm_eq_max_re_trace
  apply le_antisymm
  · rw [← htr']
    have hVt : Vᵀ ∈ unitaryGroup ι ℂ := transpose_mem_unitaryGroup_iff.mpr hV
    have heq : (Vᴴ * Aᵀ).trace = ((Vᵀ)ᴴ * A).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
      rfl
    rw [heq]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm A Vᵀ hVt
  · rw [← htr]
    have hUt : Uᵀ ∈ unitaryGroup ι ℂ := transpose_mem_unitaryGroup_iff.mpr hU
    have heq : (Uᴴ * A).trace = ((Uᵀ)ᴴ * Aᵀ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]
      rfl
    rw [heq]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm Aᵀ Uᵀ hUt

/-- Symmetry of root fidelity: `F(A, B) = F(B, A)`. -/
theorem rootFidelity_symm (A B : Matrix ι ι ℂ) :
    rootFidelity A B = rootFidelity B A := by
  unfold rootFidelity
  have h1 : (CFC.sqrt A * CFC.sqrt B)ᴴ = CFC.sqrt B * CFC.sqrt A := by
    rw [conjTranspose_mul,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq]
  rw [← traceNorm_conjTranspose, h1]

/-- Positive homogeneity of root fidelity: `F(a A, b B) = √(a b) F(A, B)`. -/
theorem rootFidelity_smul {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rootFidelity ((a : ℂ) • A) ((b : ℂ) • B) = Real.sqrt (a * b) * rootFidelity A B := by
  unfold rootFidelity
  have hsqrtA : CFC.sqrt ((a : ℂ) • A) = (Real.sqrt a : ℂ) • CFC.sqrt A := by
    have hnn : (0 : Matrix ι ι ℂ) ≤ (Real.sqrt a : ℂ) • CFC.sqrt A :=
      Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).smul
          (Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg a, rfl⟩))
    apply CFC.sqrt_unique _ hnn
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt ha, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hsqrtB : CFC.sqrt ((b : ℂ) • B) = (Real.sqrt b : ℂ) • CFC.sqrt B := by
    have hnn : (0 : Matrix ι ι ℂ) ≤ (Real.sqrt b : ℂ) • CFC.sqrt B :=
      Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).smul
          (Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg b, rfl⟩))
    apply CFC.sqrt_unique _ hnn
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hb, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  rw [hsqrtA, hsqrtB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.sqrt_mul ha, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Transpose invariance of root fidelity on PSD matrices: `F(Aᵀ, Bᵀ) = F(A, B)`. -/
theorem rootFidelity_transpose {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity Aᵀ Bᵀ = rootFidelity A B := by
  have hsqrtT : ∀ {M : Matrix ι ι ℂ}, M.PosSemidef → CFC.sqrt Mᵀ = (CFC.sqrt M)ᵀ := by
    intro M hM
    have hR : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    have hRT : (CFC.sqrt M)ᵀ.PosSemidef := hR.transpose
    apply CFC.sqrt_unique _ hRT.nonneg
    rw [← Matrix.transpose_mul, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  unfold rootFidelity
  rw [hsqrtT hA, hsqrtT hB, ← Matrix.transpose_mul, traceNorm_transpose]
  have h1 : (CFC.sqrt B * CFC.sqrt A)ᴴ = CFC.sqrt A * CFC.sqrt B := by
    rw [conjTranspose_mul,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq]
  rw [← traceNorm_conjTranspose, h1]

omit [DecidableEq ι] in
private theorem trace_fromBlocks_zero [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]

/-- Trace norm of a block-diagonal matrix is the sum of the trace norms of the blocks. -/
theorem traceNorm_fromBlocks_zero [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A 0 0 B).traceNorm = A.traceNorm + B.traceNorm := by
  unfold Matrix.traceNorm
  have hmul : (Matrix.fromBlocks A 0 0 B)ᴴ * Matrix.fromBlocks A 0 0 B =
      Matrix.fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hsqrt : CFC.sqrt (Matrix.fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B)) =
      Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Bᴴ * B)) := by
    have h1 : (CFC.sqrt (Aᴴ * A)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have h2 : (CFC.sqrt (Bᴴ * B)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hblk : (Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Bᴴ * B))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h1.isHermitian.eq,
        h2.isHermitian.eq], fun z => ?_⟩
      have hz1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 (z ∘ Sum.inl)
      have hz2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 (z ∘ Sum.inr)
      have hsum : star z ⬝ᵥ
          (Matrix.fromBlocks (CFC.sqrt (Aᴴ * A)) 0 0 (CFC.sqrt (Bᴴ * B)) *ᵥ z) =
          star (z ∘ Sum.inl) ⬝ᵥ (CFC.sqrt (Aᴴ * A) *ᵥ (z ∘ Sum.inl)) +
          star (z ∘ Sum.inr) ⬝ᵥ (CFC.sqrt (Bᴴ * B) *ᵥ (z ∘ Sum.inr)) := by
        simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hsum]
      exact add_nonneg hz1 hz2
    apply CFC.sqrt_unique _ hblk.nonneg
    simp [Matrix.fromBlocks_multiply,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg]
  rw [hmul, hsqrt, trace_fromBlocks_zero, Complex.add_re]

/-- Direct-sum additivity of root fidelity on PSD matrices:
`F(A₁ ⊕ A₂, B₁ ⊕ B₂) = F(A₁, B₁) + F(A₂, B₂)`. -/
theorem rootFidelity_fromBlocks_zero [Fintype κ] [DecidableEq κ]
    {A₁ B₁ : Matrix ι ι ℂ} {A₂ B₂ : Matrix κ κ ℂ}
    (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef)
    (hA₂ : A₂.PosSemidef) (hB₂ : B₂.PosSemidef) :
    rootFidelity (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂) =
      rootFidelity A₁ B₁ + rootFidelity A₂ B₂ := by
  have hsqrtBlk : ∀ {X : Matrix ι ι ℂ} {Y : Matrix κ κ ℂ}, X.PosSemidef → Y.PosSemidef →
      CFC.sqrt (Matrix.fromBlocks X 0 0 Y) = Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y) := by
    intro X Y hX hY
    have h1 : (CFC.sqrt X).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)
    have h2 : (CFC.sqrt Y).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)
    have hblk : (Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h1.isHermitian.eq,
        h2.isHermitian.eq], fun z => ?_⟩
      have hz1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 (z ∘ Sum.inl)
      have hz2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 (z ∘ Sum.inr)
      have hsum : star z ⬝ᵥ (Matrix.fromBlocks (CFC.sqrt X) 0 0 (CFC.sqrt Y) *ᵥ z) =
          star (z ∘ Sum.inl) ⬝ᵥ (CFC.sqrt X *ᵥ (z ∘ Sum.inl)) +
          star (z ∘ Sum.inr) ⬝ᵥ (CFC.sqrt Y *ᵥ (z ∘ Sum.inr)) := by
        simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hsum]
      exact add_nonneg hz1 hz2
    apply CFC.sqrt_unique _ hblk.nonneg
    simp [Matrix.fromBlocks_multiply, CFC.sqrt_mul_sqrt_self _ hX.nonneg,
      CFC.sqrt_mul_sqrt_self _ hY.nonneg]
  unfold rootFidelity
  rw [hsqrtBlk hA₁ hA₂, hsqrtBlk hB₁ hB₂]
  have hmul : Matrix.fromBlocks (CFC.sqrt A₁) 0 0 (CFC.sqrt A₂) *
      Matrix.fromBlocks (CFC.sqrt B₁) 0 0 (CFC.sqrt B₂) =
      Matrix.fromBlocks (CFC.sqrt A₁ * CFC.sqrt B₁) 0 0 (CFC.sqrt A₂ * CFC.sqrt B₂) := by
    simp [Matrix.fromBlocks_multiply]
  rw [hmul, traceNorm_fromBlocks_zero]

/-- Joint concavity of root fidelity on PSD matrices:
`t F(A₁, B₁) + (1 - t) F(A₂, B₂) ≤ F(t A₁ + (1 - t) A₂, t B₁ + (1 - t) B₂)`. -/
theorem rootFidelity_joint_concave {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * rootFidelity A₁ B₁ + (1 - t) * rootFidelity A₂ B₂ ≤
      rootFidelity ((t : ℂ) • A₁ + ((1 - t : ℝ) : ℂ) • A₂)
        ((t : ℂ) • B₁ + ((1 - t : ℝ) : ℂ) • B₂) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht0_c : (0 : ℂ) ≤ (t : ℂ) := Complex.nonneg_iff.mpr ⟨ht0, rfl⟩
  have h1t_c : (0 : ℂ) ≤ ((1 - t : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨h1t, rfl⟩
  let A := Matrix.fromBlocks ((t : ℂ) • A₁) 0 0 (((1 - t : ℝ) : ℂ) • A₂)
  let B := Matrix.fromBlocks ((t : ℂ) • B₁) 0 0 (((1 - t : ℝ) : ℂ) • B₂)
  have hA_psd : A.PosSemidef := by
    have h1 := hA₁.smul ht0_c
    have h2 := hA₂.smul h1t_c
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [A, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      hA₁.isHermitian.eq, hA₂.isHermitian.eq], fun z => ?_⟩
    have hz1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 (z ∘ Sum.inl)
    have hz2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 (z ∘ Sum.inr)
    have hsum : star z ⬝ᵥ (A *ᵥ z) =
        star (z ∘ Sum.inl) ⬝ᵥ (((t : ℂ) • A₁) *ᵥ (z ∘ Sum.inl)) +
        star (z ∘ Sum.inr) ⬝ᵥ ((((1 - t : ℝ) : ℂ) • A₂) *ᵥ (z ∘ Sum.inr)) := by
      simp [A, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hsum]; exact add_nonneg hz1 hz2
  have hB_psd : B.PosSemidef := by
    have h1 := hB₁.smul ht0_c
    have h2 := hB₂.smul h1t_c
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [B, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      hB₁.isHermitian.eq, hB₂.isHermitian.eq], fun z => ?_⟩
    have hz1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 (z ∘ Sum.inl)
    have hz2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 (z ∘ Sum.inr)
    have hsum : star z ⬝ᵥ (B *ᵥ z) =
        star (z ∘ Sum.inl) ⬝ᵥ (((t : ℂ) • B₁) *ᵥ (z ∘ Sum.inl)) +
        star (z ∘ Sum.inr) ⬝ᵥ ((((1 - t : ℝ) : ℂ) • B₂) *ᵥ (z ∘ Sum.inr)) := by
      simp [B, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hsum]; exact add_nonneg hz1 hz2
  let K : Bool → Matrix ι (ι ⊕ ι) ℂ := fun b =>
    Matrix.of fun i p => match b, p with
      | false, Sum.inl j => if i = j then 1 else 0
      | true, Sum.inr j => if i = j then 1 else 0
      | _, _ => 0
  have hK_cptp : ∑ b ∈ (Finset.univ : Finset Bool), (K b)ᴴ * K b = 1 := by
    ext (i | i) (j | j)
    · simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.mul_apply, conjTranspose_apply, K,
        Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K]
    · simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, K]
    · simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.mul_apply, conjTranspose_apply, K,
        Matrix.of_apply, Matrix.one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  have hK_apply : ∀ X₁ X₂ : Matrix ι ι ℂ,
      ∑ b ∈ (Finset.univ : Finset Bool), K b * Matrix.fromBlocks X₁ 0 0 X₂ * (K b)ᴴ = X₁ + X₂ := by
    intro X₁ X₂
    ext i j
    simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.mul_apply, conjTranspose_apply, K,
      Matrix.of_apply, Matrix.add_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    have h1 : (∑ x : ι, (∑ y : ι, (if i = y then (1 : ℂ) else 0) * X₁ y x) *
        star (if j = x then (1 : ℂ) else 0)) = X₁ i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [Ne.symm hyi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro x _ hxj; simp [Ne.symm hxj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have h2 : (∑ x : ι, (∑ y : ι, (if i = y then (1 : ℂ) else 0) * X₂ y x) *
        star (if j = x then (1 : ℂ) else 0)) = X₂ i j := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [Ne.symm hyi]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro x _ hxj; simp [Ne.symm hxj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, h2, add_comm]
  have hmono := rootFidelity_le_of_kraus Finset.univ K hK_cptp hA_psd hB_psd
  rw [hK_apply, hK_apply] at hmono
  have hLHS : rootFidelity A B = t * rootFidelity A₁ B₁ + (1 - t) * rootFidelity A₂ B₂ := by
    dsimp only [A, B]
    rw [rootFidelity_fromBlocks_zero (hA₁.smul ht0_c) (hB₁.smul ht0_c)
      (hA₂.smul h1t_c) (hB₂.smul h1t_c),
      rootFidelity_smul hA₁ hB₁ ht0 ht0, rootFidelity_smul hA₂ hB₂ h1t h1t,
      Real.sqrt_mul_self ht0, Real.sqrt_mul_self h1t]
  exact hLHS ▸ hmono

/-- Trace norm is bounded by `|ι|` times the operator norm. -/
theorem traceNorm_le_card_mul_opNorm (A : Matrix ι ι ℂ) :
    A.traceNorm ≤ (Fintype.card ι : ℝ) * opNorm A := by
  obtain ⟨U, hU, htr, _⟩ := A.traceNorm_eq_max_re_trace
  rw [← htr]
  have h1 : (Uᴴ * A).trace.re ≤ ∑ _i : ι, opNorm (Uᴴ * A) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (Complex.re_le_norm _).trans (opNorm_entry_le (Uᴴ * A) i i)
  have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  rw [opNorm_unitary_mul_left hU', Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  exact h1

/-- Continuity of `opNorm` on `Matrix ι ι ℂ`. -/
theorem continuous_opNorm : Continuous (opNorm : Matrix ι ι ℂ → ℝ) := by
  let L : Matrix ι ι ℂ →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    { toFun := Matrix.toEuclideanCLM (𝕜 := ℂ)
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

/-- Continuity of `Matrix.traceNorm` on `Matrix ι ι ℂ`. -/
theorem continuous_traceNorm : Continuous (Matrix.traceNorm : Matrix ι ι ℂ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcont_sub : Continuous (fun B : Matrix ι ι ℂ => opNorm (B - A)) :=
    continuous_opNorm.comp (continuous_id.sub continuous_const)
  have hopen : IsOpen {B : Matrix ι ι ℂ | opNorm (B - A) < ε / ((Fintype.card ι : ℝ) + 1)} :=
    isOpen_lt hcont_sub continuous_const
  have hmem : A ∈ {B : Matrix ι ι ℂ | opNorm (B - A) < ε / ((Fintype.card ι : ℝ) + 1)} := by
    simp only [Set.mem_ofPred_eq, sub_self, opNorm_zero]
    positivity
  filter_upwards [hopen.mem_nhds hmem] with B hop
  have htri1 : B.traceNorm - A.traceNorm ≤ (B - A).traceNorm := by
    have := Matrix.traceNorm_add_le (B - A) A
    rw [sub_add_cancel] at this; linarith
  have htri2 : A.traceNorm - B.traceNorm ≤ (B - A).traceNorm := by
    have := Matrix.traceNorm_add_le (A - B) B
    rw [sub_add_cancel, ← neg_sub B A, Matrix.traceNorm_neg] at this; linarith
  have htn : (B - A).traceNorm < ε := by
    calc (B - A).traceNorm ≤ (Fintype.card ι : ℝ) * opNorm (B - A) :=
          traceNorm_le_card_mul_opNorm (B - A)
      _ ≤ ((Fintype.card ι : ℝ) + 1) * opNorm (B - A) :=
          mul_le_mul_of_nonneg_right (by linarith) (opNorm_nonneg _)
      _ < ((Fintype.card ι : ℝ) + 1) * (ε / ((Fintype.card ι : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hop (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end FidelityProps

/-- Powers–Størmer bound gives continuity of `CFC.sqrt` on the cone of PSD matrices. -/
theorem continuousOn_cfc_sqrt_posSemidef {ι : Type*} [Fintype ι] :
    let _ := Classical.decEq ι
    ContinuousOn (fun A : Matrix ι ι ℂ => CFC.sqrt A) {A | A.PosSemidef} := by
  classical
  dsimp only
  intro A hA
  refine continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => ?_
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hcont_sub : Continuous (fun B : Matrix ι ι ℂ => (B - A).traceNorm) :=
    continuous_traceNorm.comp (continuous_id.sub continuous_const)
  have hopen : IsOpen {B : Matrix ι ι ℂ | (B - A).traceNorm < ε ^ 2} :=
    isOpen_lt hcont_sub continuous_const
  have hmem : A ∈ {B : Matrix ι ι ℂ | (B - A).traceNorm < ε ^ 2} := by
    simp [sq_pos_of_pos hε]
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with B htn hB
  have hP : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hQ : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hps := trace_sub_mul_self_le_traceNorm_mul_self_sub (CFC.sqrt B) (CFC.sqrt A) hP hQ
  rw [CFC.sqrt_mul_sqrt_self B hB.nonneg, CFC.sqrt_mul_sqrt_self A hA.nonneg] at hps
  let D := CFC.sqrt B - CFC.sqrt A
  have hD_herm : Dᴴ = D := by
    rw [conjTranspose_sub, hP.isHermitian.eq, hQ.isHermitian.eq]
  have hD_frob : ∑ i' : ι, ∑ j' : ι, ‖D i' j'‖ ^ 2 = (D * D).trace.re := by
    have h : (D * D).trace = (Dᴴ * D).trace := by rw [hD_herm]
    rw [h]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖D i j‖ ^ 2 ≤ (D * D).trace.re := by
    rw [← hD_frob]
    calc ‖D i j‖ ^ 2 ≤ ∑ j' : ι, ‖D i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖D i j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : ι, ∑ j' : ι, ‖D i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j' : ι, ‖D i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)
  have hsq : ‖D i j‖ ^ 2 < ε ^ 2 := hle.trans_lt (hps.trans_lt htn)
  have hlt : ‖D i j‖ < ε := (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
  simpa [dist_eq_norm, D] using hlt

section FidelityPropsCont

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint continuity of root fidelity on `PosSemidef × PosSemidef`. -/
theorem continuousOn_rootFidelity :
    ContinuousOn (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => rootFidelity p.1 p.2)
      ({A | A.PosSemidef} ×ˢ {B | B.PosSemidef}) := by
  have h1 : ContinuousOn (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => CFC.sqrt p.1)
      ({A | A.PosSemidef} ×ˢ {B | B.PosSemidef}) :=
    (continuousOn_cfc_sqrt_posSemidef (ι := ι)).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have h2 : ContinuousOn (fun p : Matrix ι ι ℂ × Matrix ι ι ℂ => CFC.sqrt p.2)
      ({A | A.PosSemidef} ×ˢ {B | B.PosSemidef}) :=
    (continuousOn_cfc_sqrt_posSemidef (ι := ι)).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  exact continuous_traceNorm.comp_continuousOn (h1.mul h2)

/-- Purified distance `P(ρ, σ) := √(1 - F(ρ, σ)²)`. -/
@[expose] noncomputable def purifiedDistance (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - rootFidelity ρ σ ^ 2)

lemma purifiedDistance_def (ρ σ : Matrix ι ι ℂ) :
    purifiedDistance ρ σ = Real.sqrt (1 - rootFidelity ρ σ ^ 2) := rfl

omit [DecidableEq ι] in
/-- Helper: `pureState u * pureState u = pureState u` for a unit vector `u`. -/
private theorem pureState_mul_self {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    pureState u * pureState u = pureState u := by
  ext x y
  simp only [Matrix.mul_apply, pureState_apply]
  have hnorm : ∑ k : ι, star (u.ofLp k) * u.ofLp k = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow] at hsq
    rw [← Complex.ofReal_one, hsq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  calc ∑ k : ι, u.ofLp x * star (u.ofLp k) * (u.ofLp k * star (u.ofLp y))
      = u.ofLp x * star (u.ofLp y) * ∑ k : ι, star (u.ofLp k) * u.ofLp k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = u.ofLp x * star (u.ofLp y) := by rw [hnorm, mul_one]

omit [DecidableEq ι] in
/-- Helper: `pureState u * pureState v * pureState u = ‖⟨u, v⟩‖² • pureState u`. -/
private theorem pureState_mul_pureState_mul (u v : EuclideanSpace ℂ ι) :
    pureState u * pureState v * pureState u = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) • pureState u := by
  have hinner1 : ∑ k : ι, star (u.ofLp k) * v.ofLp k = inner ℂ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => mul_comm (star (u.ofLp k)) (v.ofLp k)
  have hinner2 : ∑ k : ι, star (v.ofLp k) * u.ofLp k = star (inner ℂ u v) := by
    have hvu : star (inner ℂ u v) = inner ℂ v u := by
      rw [Complex.star_def, inner_conj_symm]
    rw [hvu, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun k _ => mul_comm (star (v.ofLp k)) (u.ofLp k)
  ext x y
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : ∀ l : ι, (∑ k : ι, u.ofLp x * star (u.ofLp k) * (v.ofLp k * star (v.ofLp l))) =
      u.ofLp x * star (v.ofLp l) * inner ℂ u v := fun l => by
    rw [← hinner1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  calc ∑ l : ι, u.ofLp x * star (v.ofLp l) * inner ℂ u v * (u.ofLp l * star (u.ofLp y))
      = (inner ℂ u v * ∑ l : ι, star (v.ofLp l) * u.ofLp l) * (u.ofLp x * star (u.ofLp y)) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
    _ = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) * (u.ofLp x * star (u.ofLp y)) := by
        rw [hinner2, mul_comm (inner ℂ u v), Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow]

/-- For unit vectors `u, v`, trace distance between `|u⟩⟨u|` and `|v⟩⟨v|` equals
`√(1 - |⟨u, v⟩|²)`. -/
theorem traceDistance_pureState_eq (u v : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    traceDistance (pureState u) (pureState v) = Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) := by
  have hpu := isDensityMatrix_pureState hu
  have hpv := isDensityMatrix_pureState hv
  have hpu2 := pureState_mul_self hu
  have hpv2 := pureState_mul_self hv
  have hF : rootFidelity (pureState u) (pureState v) = ‖inner ℂ u v‖ := by
    have hsu : CFC.sqrt (pureState u) = pureState u := by
      apply CFC.sqrt_unique _ hpu.posSemidef.nonneg; exact hpu2
    have hsv : CFC.sqrt (pureState v) = pureState v := by
      apply CFC.sqrt_unique _ hpv.posSemidef.nonneg; exact hpv2
    unfold rootFidelity
    rw [hsu, hsv]
    have hsqM : (pureState u * pureState v)ᴴ * (pureState u * pureState v) =
        ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) • pureState v := by
      rw [conjTranspose_mul, hpu.posSemidef.isHermitian.eq, hpv.posSemidef.isHermitian.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (pureState u), hpu2, ← Matrix.mul_assoc,
        pureState_mul_pureState_mul v u]
      have hsym : ‖inner ℂ v u‖ = ‖inner ℂ u v‖ := by
        rw [← inner_conj_symm, RCLike.norm_conj]
      rw [hsym]
    unfold Matrix.traceNorm
    rw [hsqM]
    have hsqrt_c : CFC.sqrt (((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) • pureState v) =
        (‖inner ℂ u v‖ : ℂ) • pureState v := by
      have hnn : (0 : Matrix ι ι ℂ) ≤ (‖inner ℂ u v‖ : ℂ) • pureState v :=
        Matrix.nonneg_iff_posSemidef.mpr
          (hpv.posSemidef.smul (Complex.nonneg_iff.mpr ⟨norm_nonneg _, rfl⟩))
      apply CFC.sqrt_unique _ hnn
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq, hpv2]
    rw [hsqrt_c, Matrix.trace_smul, hpv.trace_eq_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  apply le_antisymm
  · rw [← hF]
    exact traceDistance_le_sqrt_one_sub_rootFidelity_sq hpu hpv
  · let Δ := pureState u - pureState v
    let s : ℝ := 1 - ‖inner ℂ u v‖ ^ 2
    have hs0 : 0 ≤ s := by
      have hcs : ‖inner ℂ u v‖ ≤ 1 := by
        calc ‖inner ℂ u v‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
          _ = 1 := by rw [hu, hv, mul_one]
      nlinarith [norm_nonneg (inner ℂ u v)]
    have hΔ_herm : Δ.IsHermitian := hpu.posSemidef.isHermitian.sub hpv.posSemidef.isHermitian
    have hsym_uv : ‖inner ℂ v u‖ = ‖inner ℂ u v‖ := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    have hΔ3 : Δ * Δ * Δ = (s : ℂ) • Δ := by
      have hpqp := pureState_mul_pureState_mul u v
      have hqpq : pureState v * pureState u * pureState v =
          ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) • pureState v := by
        rw [pureState_mul_pureState_mul v u, hsym_uv]
      have hΔ2 : Δ * Δ = pureState u - pureState u * pureState v -
          pureState v * pureState u + pureState v := by
        dsimp only [Δ]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpu2, hpv2]; abel
      rw [hΔ2]
      dsimp only [Δ]
      calc (pureState u - pureState u * pureState v - pureState v * pureState u + pureState v) *
              (pureState u - pureState v)
          = (pureState u * pureState u - pureState u * pureState v) -
            (pureState u * pureState v * pureState u - pureState u * (pureState v * pureState v)) -
            (pureState v * (pureState u * pureState u) - pureState v * pureState u * pureState v) +
            (pureState v * pureState u - pureState v * pureState v) := by
              simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = (pureState u - pureState u * pureState v) -
            (((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) • pureState u - pureState u * pureState v) -
            (pureState v * pureState u - ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) • pureState v) +
            (pureState v * pureState u - pureState v) := by
              rw [hpu2, hpv2, hpqp, hqpq]
        _ = (s : ℂ) • (pureState u - pureState v) := by
              dsimp only [s]
              rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
              abel
    have htr_sq : (Δ * Δ).trace.re = 2 * s := by
      have htr_uv : (pureState u * pureState v).trace = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
        have h := congrArg Matrix.trace (pureState_mul_pureState_mul u v)
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hpu2, Matrix.trace_smul,
          hpu.trace_eq_one, smul_eq_mul, mul_one] at h
        exact h
      have hΔ2 : Δ * Δ = pureState u - pureState u * pureState v -
          pureState v * pureState u + pureState v := by
        dsimp only [Δ]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpu2, hpv2]; abel
      rw [hΔ2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm (pureState v) (pureState u), hpu.trace_eq_one, hpv.trace_eq_one,
        htr_uv]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, s]
      ring
    by_cases hs : s = 0
    · change Real.sqrt s ≤ traceDistance (pureState u) (pureState v)
      rw [hs, Real.sqrt_zero]; exact div_nonneg (Matrix.traceNorm_nonneg _) (by norm_num)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hop_le : opNorm Δ ≤ Real.sqrt s := by
        rw [opNorm_conj_eigenvalues hΔ_herm, ← NNReal.coe_mk (Real.sqrt s) (Real.sqrt_nonneg s),
          NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ => ?_
        change ‖(hΔ_herm.eigenvalues i : ℂ)‖ ≤ Real.sqrt s
        rw [Complex.norm_real, Real.norm_eq_abs]
        let w : EuclideanSpace ℂ ι := hΔ_herm.eigenvectorBasis i
        have hw_ne : w.ofLp ≠ 0 := by
          intro h0
          have hn : ‖w‖ = 1 := hΔ_herm.eigenvectorBasis.orthonormal.1 i
          have hw0 : w = 0 := by ext k; exact congrFun h0 k
          rw [hw0, norm_zero] at hn; norm_num at hn
        have hΔw : Δ *ᵥ w.ofLp = (hΔ_herm.eigenvalues i : ℂ) • w.ofLp :=
          hΔ_herm.mulVec_eigenvectorBasis i
        have hcube : ((hΔ_herm.eigenvalues i : ℂ) ^ 3 - (s : ℂ) * (hΔ_herm.eigenvalues i : ℂ)) •
            w.ofLp = 0 := by
          have h1 : (Δ * Δ * Δ) *ᵥ w.ofLp = ((hΔ_herm.eigenvalues i : ℂ) ^ 3) • w.ofLp := by
            simp only [← Matrix.mulVec_mulVec, hΔw, Matrix.mulVec_smul, smul_smul]
            congr 1; ring
          have h2 : ((s : ℂ) • Δ) *ᵥ w.ofLp =
              ((s : ℂ) * (hΔ_herm.eigenvalues i : ℂ)) • w.ofLp := by
            rw [Matrix.smul_mulVec, hΔw, smul_smul]
          rw [sub_smul, ← h1, ← h2, hΔ3, sub_self]
        have hzero : (hΔ_herm.eigenvalues i : ℂ) ^ 3 - (s : ℂ) * (hΔ_herm.eigenvalues i : ℂ) = 0 :=
          (smul_eq_zero.mp hcube).resolve_right hw_ne
        have hzero_r : hΔ_herm.eigenvalues i ^ 3 - s * hΔ_herm.eigenvalues i = 0 := by
          have := congrArg Complex.re hzero
          norm_cast at hzero
        have hsq_le : hΔ_herm.eigenvalues i ^ 2 ≤ s := by
          have hfac : hΔ_herm.eigenvalues i * (hΔ_herm.eigenvalues i ^ 2 - s) = 0 := by
            linarith
          rcases mul_eq_zero.mp hfac with he0 | hsq
          · rw [he0, zero_pow (by norm_num)]; exact hs0
          · linarith
        exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg s)).mp
          (by rw [sq_abs, Real.sq_sqrt hs0]; exact hsq_le)
      have hbound : 2 * s ≤ Real.sqrt s * Δ.traceNorm := by
        have hhs : hsInnerRe Δ Δ = 2 * s := by
          rw [hsInnerRe_def, hsInner_def, hΔ_herm.eq, htr_sq]
        rw [← hhs]
        calc hsInnerRe Δ Δ ≤ ‖hsInner Δ Δ‖ := Complex.re_le_norm _
          _ ≤ opNorm Δ * Δ.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm Δ Δ
          _ ≤ Real.sqrt s * Δ.traceNorm :=
            mul_le_mul_of_nonneg_right hop_le (Matrix.traceNorm_nonneg _)
      have htr_ge : 2 * Real.sqrt s ≤ Δ.traceNorm := by
        have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
        nlinarith [Real.mul_self_sqrt hs0]
      unfold traceDistance
      linarith

/-- Triangle inequality for the purified distance on density matrices:
`P(ρ, τ) ≤ P(ρ, σ) + P(σ, τ)`. -/
theorem purifiedDistance_triangle {ρ σ τ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hτ : IsDensityMatrix τ) :
    purifiedDistance ρ τ ≤ purifiedDistance ρ σ + purifiedDistance σ τ := by
  let p_ρ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ⟨i, k⟩ => CFC.sqrt ρ i k
  let p_σ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ⟨i, k⟩ => CFC.sqrt σ i k
  let p_τ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ⟨i, k⟩ => CFC.sqrt τ i k
  have hpt : ∀ (M : Matrix ι ι ℂ) (hM : M.PosSemidef),
      partialTraceRight (pureState (WithLp.toLp 2 fun ⟨i, k⟩ => CFC.sqrt M i k)) = M := by
    intro M hM
    rw [partialTraceRight_pureState_eq_coefficients]
    change CFC.sqrt M * (CFC.sqrt M)ᴴ = M
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hnorm_of_pt : ∀ (v : EuclideanSpace ℂ (ι × ι)) (M : Matrix ι ι ℂ),
      IsDensityMatrix M → partialTraceRight (pureState v) = M → ‖v‖ = 1 := by
    intro v M hM hptv
    have ht : (pureState v).trace = 1 := by
      rw [← trace_partialTraceRight, hptv, hM.trace_eq_one]
    rw [trace_pureState] at ht
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by rw [one_pow]; exact_mod_cast ht
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hpρ_pt : partialTraceRight (pureState p_ρ) = ρ := hpt ρ hρ.posSemidef
  have hpσ_pt : partialTraceRight (pureState p_σ) = σ := hpt σ hσ.posSemidef
  have hpτ_pt : partialTraceRight (pureState p_τ) = τ := hpt τ hτ.posSemidef
  have hpσ_n : ‖p_σ‖ = 1 := hnorm_of_pt p_σ σ hσ hpσ_pt
  obtain ⟨U, hU, hUV⟩ := exists_localUnitary_inner_eq_rootFidelity p_ρ p_σ
  obtain ⟨W, hW, hWV⟩ := exists_localUnitary_inner_eq_rootFidelity p_τ p_σ
  let u : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ p_ρ.ofLp)
  let w : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ W) *ᵥ p_τ.ofLp)
  have hpt_u : partialTraceRight (pureState u) = ρ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    have hcoeff : coefficients u = coefficients p_ρ * Uᵀ :=
      coefficients_one_kronecker U p_ρ
    have hUU : Uᵀ * Uᵀᴴ = 1 :=
      (mem_unitaryGroup_iff).mp (transpose_mem_unitaryGroup_iff.mpr hU)
    rw [hcoeff, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul,
      ← partialTraceRight_pureState_eq_coefficients, hpρ_pt]
  have hpt_w : partialTraceRight (pureState w) = τ := by
    rw [partialTraceRight_pureState_eq_coefficients]
    have hcoeff : coefficients w = coefficients p_τ * Wᵀ :=
      coefficients_one_kronecker W p_τ
    have hWW : Wᵀ * Wᵀᴴ = 1 :=
      (mem_unitaryGroup_iff).mp (transpose_mem_unitaryGroup_iff.mpr hW)
    rw [hcoeff, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWW, Matrix.one_mul,
      ← partialTraceRight_pureState_eq_coefficients, hpτ_pt]
  have hu_n : ‖u‖ = 1 := hnorm_of_pt u ρ hρ hpt_u
  have hw_n : ‖w‖ = 1 := hnorm_of_pt w τ hτ hpt_w
  have hF_uσ : ‖inner ℂ u p_σ‖ = rootFidelity ρ σ := by
    rw [hpρ_pt, hpσ_pt] at hUV
    rw [show inner ℂ u p_σ = (rootFidelity ρ σ : ℂ) from hUV, Complex.norm_real,
      Real.norm_of_nonneg (rootFidelity_nonneg ρ σ)]
  have hF_wσ : ‖inner ℂ p_σ w‖ = rootFidelity σ τ := by
    rw [hpτ_pt, hpσ_pt] at hWV
    rw [← inner_conj_symm, RCLike.norm_conj, show inner ℂ w p_σ = (rootFidelity τ σ : ℂ) from hWV,
      Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg τ σ), rootFidelity_symm τ σ]
  have hF_uw : ‖inner ℂ u w‖ ≤ rootFidelity ρ τ := by
    -- Use `inner_localUnitary_re_le_rootFidelity` with a phase unitary `e^{iθ} • 1`.
    by_cases h0 : inner ℂ u w = 0
    · rw [h0, norm_zero]; exact rootFidelity_nonneg ρ τ
    · let z : ℂ := inner ℂ u w / (‖inner ℂ u w‖ : ℂ)
      have hnorm_ne : (‖inner ℂ u w‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h0
      have hz_norm : star z * z = 1 := by
        dsimp only [z]
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
          Complex.conj_mul', ← sq]
        exact div_self (pow_ne_zero 2 hnorm_ne)
      let Z : Matrix ι ι ℂ := z • (1 : Matrix ι ι ℂ)
      have hZ : Z ∈ unitaryGroup ι ℂ := by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, mul_comm z, hz_norm,
          one_smul]
      have hub := inner_localUnitary_re_le_rootFidelity u w Z hZ
      rw [hpt_u, hpt_w] at hub
      have hval : (inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ Z) *ᵥ u.ofLp)) w).re =
          ‖inner ℂ u w‖ := by
        have hvec : (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ Z) *ᵥ u.ofLp) :
            EuclideanSpace ℂ (ι × ι)) = z • u := by
          ext ⟨i, k⟩
          simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, Z, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, PiLp.smul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro hk; exact (hk (Finset.mem_univ k)).elim
          · intro i' _ hi'; simp [Ne.symm hi']
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hvec, inner_smul_left]
        dsimp only [z]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
          ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnorm_ne,
          Complex.ofReal_re]
      exact hval ▸ hub
  have htri_td : traceDistance (pureState u) (pureState w) ≤
      traceDistance (pureState u) (pureState p_σ) +
      traceDistance (pureState p_σ) (pureState w) := by
    unfold traceDistance
    have hsub : pureState u - pureState w =
        (pureState u - pureState p_σ) + (pureState p_σ - pureState w) := by abel
    rw [hsub]
    have := Matrix.traceNorm_add_le (pureState u - pureState p_σ) (pureState p_σ - pureState w)
    linarith
  rw [traceDistance_pureState_eq u w hu_n hw_n,
    traceDistance_pureState_eq u p_σ hu_n hpσ_n,
    traceDistance_pureState_eq p_σ w hpσ_n hw_n, hF_uσ, hF_wσ] at htri_td
  have hmono : Real.sqrt (1 - rootFidelity ρ τ ^ 2) ≤ Real.sqrt (1 - ‖inner ℂ u w‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    have hsq : ‖inner ℂ u w‖ ^ 2 ≤ rootFidelity ρ τ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (rootFidelity_nonneg ρ τ) |>.mpr hF_uw
    linarith
  exact hmono.trans htri_td

end FidelityPropsCont

/-! ### Alberti's theorem (`thm:alberti`) -/

section Alberti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper bound half of Alberti's theorem: for PSD `A, B` and `Γ ≻ 0`,
`F(A, B) ≤ √(⟨Γ, A⟩ ⟨Γ⁻¹, B⟩)` and `F(A, B) ≤ (1/2) (⟨Γ, A⟩ + ⟨Γ⁻¹, B⟩)`. -/
theorem rootFidelity_le_alberti {A B Γ : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hΓ : Γ.PosDef) :
    rootFidelity A B ≤ Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) ∧
    rootFidelity A B ≤ (1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B) := by
  obtain ⟨U, hU, htr, _⟩ := (CFC.sqrt A * CFC.sqrt B).traceNorm_eq_max_re_trace
  have hF_eq : rootFidelity A B = (Uᴴ * (CFC.sqrt A * CFC.sqrt B)).trace.re := htr.symm
  let G : Matrix ι ι ℂ := CFC.sqrt Γ
  have hG_psd : G.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Γ)
  have hG2 : G * G = Γ := CFC.sqrt_mul_sqrt_self Γ hΓ.posSemidef.nonneg
  have hG_unit : IsUnit G := by
    have hΓu : IsUnit Γ := hΓ.posSemidef.posDef_iff_isUnit.mp hΓ
    rw [Matrix.isUnit_iff_isUnit_det] at hΓu ⊢
    rw [← hG2, Matrix.det_mul] at hΓu
    exact isUnit_of_mul_isUnit_left hΓu
  have hG_pd : G.PosDef := hG_psd.posDef_iff_isUnit.mpr hG_unit
  have hGinv_herm : G⁻¹.IsHermitian := (posDef_inv hG_pd).isHermitian
  have hGinv2 : G⁻¹ * G⁻¹ = Γ⁻¹ := by
    have hmul : (G * G) * (G⁻¹ * G⁻¹) = 1 := by
      have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_unit
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc G G⁻¹, Matrix.mul_nonsing_inv G hGdet,
        Matrix.one_mul, Matrix.mul_nonsing_inv G hGdet]
    rw [hG2] at hmul
    exact (Matrix.inv_eq_right_inv hmul).symm
  let X : Matrix ι ι ℂ := G * CFC.sqrt A * U
  let Y : Matrix ι ι ℂ := G⁻¹ * CFC.sqrt B
  have hX_tr : (Xᴴ * X).trace.re = hsInnerRe Γ A := by
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    have hSA : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    have h1 : (Xᴴ * X).trace = (Γ * A).trace := by
      calc (Xᴴ * X).trace
          = (Uᴴ * (CFC.sqrt A * (G * G) * CFC.sqrt A) * U).trace := by
            dsimp only [X]
            simp only [conjTranspose_mul, hG_psd.isHermitian.eq, hSA, Matrix.mul_assoc]
        _ = (U * (Uᴴ * (CFC.sqrt A * Γ * CFC.sqrt A))).trace := by
            rw [hG2]; exact Matrix.trace_mul_comm _ U
        _ = (CFC.sqrt A * Γ * CFC.sqrt A).trace := by
            rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
        _ = (CFC.sqrt A * (CFC.sqrt A * Γ)).trace := by
            rw [Matrix.trace_mul_comm]
        _ = (Γ * A).trace := by
            rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg, Matrix.trace_mul_comm]
    rw [h1, hsInnerRe_def, hsInner_def, hΓ.isHermitian.eq]
  have hY_tr : (Yᴴ * Y).trace.re = hsInnerRe Γ⁻¹ B := by
    have hSB : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
    have h1 : (Yᴴ * Y).trace = (Γ⁻¹ * B).trace := by
      calc (Yᴴ * Y).trace
          = (CFC.sqrt B * (G⁻¹ * G⁻¹) * CFC.sqrt B).trace := by
            dsimp only [Y]; simp only [conjTranspose_mul, hGinv_herm.eq, hSB, Matrix.mul_assoc]
        _ = (CFC.sqrt B * (CFC.sqrt B * Γ⁻¹)).trace := by
            rw [hGinv2, Matrix.trace_mul_comm]
        _ = (Γ⁻¹ * B).trace := by
            rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self B hB.nonneg, Matrix.trace_mul_comm]
    rw [h1, hsInnerRe_def, hsInner_def, (posDef_inv hΓ).isHermitian.eq]
  have hXY_tr : (Xᴴ * Y).trace.re = rootFidelity A B := by
    have hSA : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_unit
    have h1 : Xᴴ * Y = Uᴴ * (CFC.sqrt A * CFC.sqrt B) := by
      dsimp only [X, Y]
      rw [conjTranspose_mul, conjTranspose_mul, hG_psd.isHermitian.eq, hSA, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc G G⁻¹, Matrix.mul_nonsing_inv G hGdet,
        Matrix.one_mul, ← Matrix.mul_assoc]
    rw [h1, ← hF_eq]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * hsInnerRe Γ A - 2 * t * rootFidelity A B + hsInnerRe Γ⁻¹ B := by
    intro t
    have hnn : 0 ≤ (((t : ℂ) • X - Y)ᴴ * ((t : ℂ) • X - Y)).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    have hsym : (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re := by
      have h := congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ * Y))
      simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h
    have hexp : ((t : ℂ) • X - Y)ᴴ * ((t : ℂ) • X - Y) =
        ((t ^ 2 : ℝ) : ℂ) • (Xᴴ * X) - (t : ℂ) • (Xᴴ * Y) - (t : ℂ) • (Yᴴ * X) + Yᴴ * Y := by
      rw [conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.sub_re, Complex.sub_re,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.mul_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_mul, sub_zero, hX_tr, hY_tr, hsym, hXY_tr] at hnn
    linarith
  have hadd : rootFidelity A B ≤ (1 / 2 : ℝ) * (hsInnerRe Γ A + hsInnerRe Γ⁻¹ B) := by
    have := hquad 1; linarith
  have hsqrt : rootFidelity A B ≤ Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) := by
    have ha : 0 ≤ hsInnerRe Γ A := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
    have hb : 0 ≤ hsInnerRe Γ⁻¹ B := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
    have hsq : rootFidelity A B ^ 2 ≤ hsInnerRe Γ A * hsInnerRe Γ⁻¹ B := by
      by_cases ha0 : hsInnerRe Γ A = 0
      · rw [ha0, zero_mul]
        have hf0 : rootFidelity A B = 0 := by
          apply le_antisymm _ (rootFidelity_nonneg A B)
          by_contra hpos
          push Not at hpos
          have := hquad ((hsInnerRe Γ⁻¹ B + 1) / (2 * rootFidelity A B))
          rw [ha0, mul_zero, zero_sub] at this
          have hmul : 2 * ((hsInnerRe Γ⁻¹ B + 1) / (2 * rootFidelity A B)) * rootFidelity A B =
              hsInnerRe Γ⁻¹ B + 1 := by
            field_simp [hpos.ne']
          linarith
        rw [hf0]; norm_num
      · have ha_pos : 0 < hsInnerRe Γ A := lt_of_le_of_ne ha (Ne.symm ha0)
        have hq := hquad (rootFidelity A B / hsInnerRe Γ A)
        have h1 : (rootFidelity A B / hsInnerRe Γ A) ^ 2 * hsInnerRe Γ A -
            2 * (rootFidelity A B / hsInnerRe Γ A) * rootFidelity A B =
            -(rootFidelity A B ^ 2 / hsInnerRe Γ A) := by
          field_simp [ha_pos.ne']; ring
        rw [h1] at hq
        have h2 : rootFidelity A B ^ 2 / hsInnerRe Γ A ≤ hsInnerRe Γ⁻¹ B := by linarith
        rw [mul_comm]
        exact (div_le_iff₀ ha_pos).mp h2
    exact (sq_le_sq₀ (rootFidelity_nonneg A B) (Real.sqrt_nonneg _)).mp
      (by rw [Real.sq_sqrt (mul_nonneg ha hb)]; exact hsq)
  exact ⟨hsqrt, hadd⟩

/-- Tightness of Alberti's theorem: for PSD `A, B` and every `ε > 0`, there exists `Γ ≻ 0`
with both `⟨Γ, A⟩ < F(A, B) + ε` and `⟨Γ⁻¹, B⟩ < F(A, B) + ε`. -/
theorem exists_posDef_alberti_lt {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
      hsInnerRe Γ A < rootFidelity A B + ε ∧
      hsInnerRe Γ⁻¹ B < rootFidelity A B + ε := by
  let f : ℝ → Matrix ι ι ℂ × Matrix ι ι ℂ := fun t =>
    (A + (t : ℂ) • (1 : Matrix ι ι ℂ), B + (t : ℂ) • (1 : Matrix ι ι ℂ))
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => (t : ℂ) • (1 : Matrix ι ι ℂ)) :=
      (Complex.continuous_ofReal.smul continuous_const)
    exact (continuous_const.add h1).prodMk (continuous_const.add h1)
  have hf0 : f 0 = (A, B) := by simp [f]
  have hf_maps : Set.MapsTo f (Set.Ioi 0)
      ({X : Matrix ι ι ℂ | X.PosSemidef} ×ˢ {Y : Matrix ι ι ℂ | Y.PosSemidef}) := by
    intro t ht
    have ht_c : (0 : ℂ) ≤ (t : ℂ) := Complex.nonneg_iff.mpr ⟨le_of_lt ht, rfl⟩
    exact ⟨hA.add (Matrix.PosSemidef.one.smul ht_c), hB.add (Matrix.PosSemidef.one.smul ht_c)⟩
  have hf_tendsto : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin (A, B)
        ({X : Matrix ι ι ℂ | X.PosSemidef} ×ˢ {Y : Matrix ι ι ℂ | Y.PosSemidef})) := by
    have h1 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (A, B)) := by
      rw [← hf0]
      exact hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f h1
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hf_maps ht)
  have hcomp : Filter.Tendsto (fun t : ℝ => rootFidelity (f t).1 (f t).2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rootFidelity A B)) :=
    (continuousOn_rootFidelity (A, B) ⟨hA, hB⟩).tendsto.comp hf_tendsto
  have hev := (Metric.tendsto_nhds.mp hcomp) ε hε
  obtain ⟨δ, hδ_pos, hball⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball (Set.Ioi (0 : ℝ))).eventually_iff.mp hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_c : (0 : ℂ) < (t : ℂ) := Complex.lt_def.mpr ⟨ht_pos, rfl⟩
  let A_t : Matrix ι ι ℂ := A + (t : ℂ) • (1 : Matrix ι ι ℂ)
  let B_t : Matrix ι ι ℂ := B + (t : ℂ) • (1 : Matrix ι ι ℂ)
  have hA_t : A_t.PosDef := by
    dsimp only [A_t]; rw [add_comm]; exact (Matrix.PosDef.one.smul ht_c).add_posSemidef hA
  have hB_t : B_t.PosDef := by
    dsimp only [B_t]; rw [add_comm]; exact (Matrix.PosDef.one.smul ht_c).add_posSemidef hB
  have hF_close : rootFidelity A_t B_t < rootFidelity A B + ε := by
    have ht_dist : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      dsimp only [t]; linarith
    have h := hball ⟨ht_dist, ht_pos⟩
    rw [Real.dist_eq, abs_lt] at h
    exact (by linarith : rootFidelity (f t).1 (f t).2 < rootFidelity A B + ε)
  let R : Matrix ι ι ℂ := CFC.sqrt A_t
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A_t)
  have hR2 : R * R = A_t := CFC.sqrt_mul_sqrt_self A_t hA_t.posSemidef.nonneg
  have hR_unit : IsUnit R := by
    have hAu : IsUnit A_t := hA_t.posSemidef.posDef_iff_isUnit.mp hA_t
    rw [Matrix.isUnit_iff_isUnit_det] at hAu ⊢
    rw [← hR2, Matrix.det_mul] at hAu
    exact isUnit_of_mul_isUnit_left hAu
  have hR_pd : R.PosDef := hR_psd.posDef_iff_isUnit.mpr hR_unit
  have hRinv_pd : R⁻¹.PosDef := posDef_inv hR_pd
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRBR_pd : (R * B_t * R).PosDef := by
    have h1 : (Rᴴ * B_t * R).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hB_t.isHermitian.eq, Matrix.mul_assoc], fun x hx => ?_⟩
      have hRx : R *ᵥ x ≠ 0 := by
        intro h0
        have := congrArg (R⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact hx this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB_t).2 hRx
      simpa [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
        Matrix.mulVec_mulVec, Matrix.mul_assoc] using hpos
    rwa [hR_psd.isHermitian.eq] at h1
  let M : Matrix ι ι ℂ := CFC.sqrt (R * B_t * R)
  have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hM2 : M * M = R * B_t * R := CFC.sqrt_mul_sqrt_self _ hRBR_pd.posSemidef.nonneg
  have hM_unit : IsUnit M := by
    have hMu : IsUnit (R * B_t * R) := hRBR_pd.posSemidef.posDef_iff_isUnit.mp hRBR_pd
    rw [Matrix.isUnit_iff_isUnit_det] at hMu ⊢
    rw [← hM2, Matrix.det_mul] at hMu
    exact isUnit_of_mul_isUnit_left hMu
  have hM_pd : M.PosDef := hM_psd.posDef_iff_isUnit.mpr hM_unit
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hM_tr : M.trace.re = rootFidelity A_t B_t := by
    rw [rootFidelity_symm A_t B_t]
    unfold rootFidelity Matrix.traceNorm
    have h1 : (CFC.sqrt B_t * R)ᴴ * (CFC.sqrt B_t * R) = R * B_t * R := by
      have hSB : (CFC.sqrt B_t)ᴴ = CFC.sqrt B_t :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B_t)).isHermitian.eq
      rw [conjTranspose_mul, hR_psd.isHermitian.eq, hSB, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CFC.sqrt B_t), CFC.sqrt_mul_sqrt_self B_t hB_t.posSemidef.nonneg,
        ← Matrix.mul_assoc]
    rw [h1]
  let Γ : Matrix ι ι ℂ := R⁻¹ * M * R⁻¹
  have hΓ_pd : Γ.PosDef := by
    have h1 : ((R⁻¹)ᴴ * M * R⁻¹).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hM_pd.isHermitian.eq, Matrix.mul_assoc], fun x hx => ?_⟩
      have hRx : R⁻¹ *ᵥ x ≠ 0 := by
        intro h0
        have := congrArg (R *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hRdet, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
        exact hx this
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pd).2 hRx
      simpa [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
        Matrix.mulVec_mulVec, Matrix.mul_assoc] using hpos
    rwa [hRinv_pd.isHermitian.eq] at h1
  have hΓ_inv : Γ⁻¹ = R * M⁻¹ * R := by
    have hmul : Γ * (R * M⁻¹ * R) = 1 := by
      dsimp only [Γ]
      calc R⁻¹ * M * R⁻¹ * (R * M⁻¹ * R)
          = R⁻¹ * (M * ((R⁻¹ * R) * M⁻¹)) * R := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ * (M * M⁻¹) * R := by rw [Matrix.nonsing_inv_mul R hRdet, Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one,
            Matrix.nonsing_inv_mul R hRdet]
    exact Matrix.inv_eq_right_inv hmul
  have hA_le : A ≤ A_t := by
    rw [Matrix.le_iff]
    have hsub : A_t - A = (t : ℂ) • (1 : Matrix ι ι ℂ) := by dsimp only [A_t]; abel
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨ht_pos.le, rfl⟩)
  have hB_le : B ≤ B_t := by
    rw [Matrix.le_iff]
    have hsub : B_t - B = (t : ℂ) • (1 : Matrix ι ι ℂ) := by dsimp only [B_t]; abel
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨ht_pos.le, rfl⟩)
  have hΓA : hsInnerRe Γ A_t = rootFidelity A_t B_t := by
    rw [hsInnerRe_def, hsInner_def, hΓ_pd.isHermitian.eq, ← hM_tr]
    dsimp only [Γ]
    rw [← hR2, Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R R, Matrix.nonsing_inv_mul R hRdet,
      Matrix.one_mul, Matrix.trace_mul_comm (R⁻¹ * M) R, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hRdet, Matrix.one_mul]
  have hΓinvB : hsInnerRe Γ⁻¹ B_t = rootFidelity A_t B_t := by
    rw [hsInnerRe_def, hsInner_def, (posDef_inv hΓ_pd).isHermitian.eq, hΓ_inv, ← hM_tr]
    calc (R * M⁻¹ * R * B_t).trace.re
        = (M⁻¹ * (R * B_t * R)).trace.re := by
          rw [Matrix.mul_assoc R, Matrix.mul_assoc R, Matrix.trace_mul_comm R]
          simp only [Matrix.mul_assoc]
      _ = (M⁻¹ * (M * M)).trace.re := by rw [hM2]
      _ = M.trace.re := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mul]
  refine ⟨Γ, hΓ_pd, ?_, ?_⟩
  · exact (hsInnerRe_mono_right hΓ_pd.posSemidef hA_le).trans_lt (hΓA.symm ▸ hF_close)
  · exact (hsInnerRe_mono_right (posDef_inv hΓ_pd).posSemidef hB_le).trans_lt
      (hΓinvB.symm ▸ hF_close)

/-- Theorem 2.1 (`thm:alberti`, geometric mean form):
`F(A, B) = inf_{Γ ≻ 0} √(⟨Γ, A⟩ ⟨Γ⁻¹, B⟩)`. -/
theorem alberti_sqrt {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B =
      sInf {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
        v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)} := by
  let S : Set ℝ := {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
    v = Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B)}
  have hne : S.Nonempty := ⟨_, 1, Matrix.PosDef.one, rfl⟩
  have hlb : ∀ v ∈ S, rootFidelity A B ≤ v := by
    rintro v ⟨Γ, hΓ, rfl⟩
    exact (rootFidelity_le_alberti hA hB hΓ).1
  apply le_antisymm
  · exact le_csInf hne hlb
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨Γ, hΓ, h1, h2⟩ := exists_posDef_alberti_lt hA hB hε
    have hmem : Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) ∈ S := ⟨Γ, hΓ, rfl⟩
    have hle : Real.sqrt (hsInnerRe Γ A * hsInnerRe Γ⁻¹ B) ≤ rootFidelity A B + ε := by
      have ha : 0 ≤ hsInnerRe Γ A := hsInnerRe_nonneg_of_posSemidef hΓ.posSemidef hA
      have hb : 0 ≤ hsInnerRe Γ⁻¹ B := hsInnerRe_nonneg_of_posSemidef (posDef_inv hΓ).posSemidef hB
      have hpos : 0 ≤ rootFidelity A B + ε := by linarith [rootFidelity_nonneg A B]
      have hmul : hsInnerRe Γ A * hsInnerRe Γ⁻¹ B ≤ (rootFidelity A B + ε) ^ 2 := by
        rw [sq]; exact mul_le_mul h1.le h2.le hb hpos
      exact (sq_le_sq₀ (Real.sqrt_nonneg _) hpos).mp
        (by rw [Real.sq_sqrt (mul_nonneg ha hb)]; exact hmul)
    exact (csInf_le ⟨rootFidelity A B, hlb⟩ hmem).trans hle

/-- Theorem 2.1 (`thm:alberti`, additive form):
`F(A, B) = (1/2) inf_{Γ ≻ 0} (⟨Γ, A⟩ + ⟨Γ⁻¹, B⟩)`. -/
theorem alberti_additive {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    rootFidelity A B =
      (1 / 2 : ℝ) * sInf {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
        v = hsInnerRe Γ A + hsInnerRe Γ⁻¹ B} := by
  let S : Set ℝ := {v : ℝ | ∃ Γ : Matrix ι ι ℂ, Γ.PosDef ∧
    v = hsInnerRe Γ A + hsInnerRe Γ⁻¹ B}
  have hne : S.Nonempty := ⟨_, 1, Matrix.PosDef.one, rfl⟩
  have hlb : ∀ v ∈ S, 2 * rootFidelity A B ≤ v := by
    rintro v ⟨Γ, hΓ, rfl⟩
    have := (rootFidelity_le_alberti hA hB hΓ).2
    linarith
  have heq : 2 * rootFidelity A B = sInf S := by
    apply le_antisymm
    · exact le_csInf hne hlb
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨Γ, hΓ, h1, h2⟩ := exists_posDef_alberti_lt hA hB (by linarith : 0 < ε / 2)
      have hmem : hsInnerRe Γ A + hsInnerRe Γ⁻¹ B ∈ S := ⟨Γ, hΓ, rfl⟩
      exact (csInf_le ⟨2 * rootFidelity A B, hlb⟩ hmem).trans (by linarith)
  linarith

end Alberti

/-! ### Fuchs–van de Graaf with priors (`lem:Fuchs-van-de-Graaf-priors`) and Helstrom -/

section FuchsHelstrom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lemma 2.2 (`lem:Fuchs-van-de-Graaf-priors`):
`1 - 2 √(p₀ p₁) F(σ₀, σ₁) ≤ ‖p₀ σ₀ - p₁ σ₁‖_tr ≤ √(1 - 4 p₀ p₁ F(σ₀, σ₁)²)`. -/
theorem fuchs_van_de_graaf_priors {σ₀ σ₁ : Matrix ι ι ℂ}
    (hσ₀ : IsDensityMatrix σ₀) (hσ₁ : IsDensityMatrix σ₁)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp : p₀ + p₁ = 1) :
    1 - 2 * Real.sqrt (p₀ * p₁) * rootFidelity σ₀ σ₁ ≤
      ((p₀ : ℂ) • σ₀ - (p₁ : ℂ) • σ₁).traceNorm ∧
    ((p₀ : ℂ) • σ₀ - (p₁ : ℂ) • σ₁).traceNorm ≤
      Real.sqrt (1 - 4 * p₀ * p₁ * rootFidelity σ₀ σ₁ ^ 2) := by
  have hp₀_c : (0 : ℂ) ≤ (p₀ : ℂ) := Complex.nonneg_iff.mpr ⟨hp₀, rfl⟩
  have hp₁_c : (0 : ℂ) ≤ (p₁ : ℂ) := Complex.nonneg_iff.mpr ⟨hp₁, rfl⟩
  let ρ₀ := Matrix.fromBlocks ((p₀ : ℂ) • σ₀) 0 0 ((p₁ : ℂ) • σ₁)
  let ρ₁ := Matrix.fromBlocks ((p₁ : ℂ) • σ₁) 0 0 ((p₀ : ℂ) • σ₀)
  have hblk_dm : ∀ (A B : Matrix ι ι ℂ), A.PosSemidef → B.PosSemidef →
      A.trace + B.trace = 1 → IsDensityMatrix (Matrix.fromBlocks A 0 0 B) := by
    intro A B hA hB htr
    refine ⟨?_, by rw [trace_fromBlocks_zero, htr]⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq,
      hB.isHermitian.eq], fun z => ?_⟩
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (z ∘ Sum.inl)
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (z ∘ Sum.inr)
    have hsum : star z ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ z) =
        star (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) +
        star (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hsum]; exact add_nonneg h1 h2
  have hρ₀ : IsDensityMatrix ρ₀ := hblk_dm _ _ (hσ₀.posSemidef.smul hp₀_c)
    (hσ₁.posSemidef.smul hp₁_c) (by
      rw [Matrix.trace_smul, Matrix.trace_smul, hσ₀.trace_eq_one, hσ₁.trace_eq_one, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hp, Complex.ofReal_one])
  have hρ₁ : IsDensityMatrix ρ₁ := hblk_dm _ _ (hσ₁.posSemidef.smul hp₁_c)
    (hσ₀.posSemidef.smul hp₀_c) (by
      rw [Matrix.trace_smul, Matrix.trace_smul, hσ₁.trace_eq_one, hσ₀.trace_eq_one, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, add_comm, hp, Complex.ofReal_one])
  have hF : rootFidelity ρ₀ ρ₁ = 2 * Real.sqrt (p₀ * p₁) * rootFidelity σ₀ σ₁ := by
    dsimp only [ρ₀, ρ₁]
    rw [rootFidelity_fromBlocks_zero (hσ₀.posSemidef.smul hp₀_c) (hσ₁.posSemidef.smul hp₁_c)
      (hσ₁.posSemidef.smul hp₁_c) (hσ₀.posSemidef.smul hp₀_c),
      rootFidelity_smul hσ₀.posSemidef hσ₁.posSemidef hp₀ hp₁,
      rootFidelity_smul hσ₁.posSemidef hσ₀.posSemidef hp₁ hp₀,
      rootFidelity_symm σ₁ σ₀, mul_comm p₁ p₀]
    ring
  have hTD : traceDistance ρ₀ ρ₁ = ((p₀ : ℂ) • σ₀ - (p₁ : ℂ) • σ₁).traceNorm := by
    unfold traceDistance
    have hsub : ρ₀ - ρ₁ = Matrix.fromBlocks ((p₀ : ℂ) • σ₀ - (p₁ : ℂ) • σ₁) 0 0
        ((p₁ : ℂ) • σ₁ - (p₀ : ℂ) • σ₀) := by
      dsimp only [ρ₀, ρ₁]
      ext (i | i) (j | j) <;> simp
    rw [hsub, traceNorm_fromBlocks_zero, ← neg_sub ((p₀ : ℂ) • σ₀) ((p₁ : ℂ) • σ₁),
      Matrix.traceNorm_neg]
    ring
  have hlow := one_sub_rootFidelity_le_traceDistance hρ₀ hρ₁
  have hhigh := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ₀ hρ₁
  rw [hF, hTD] at hlow hhigh
  refine ⟨hlow, ?_⟩
  have hsq : (2 * Real.sqrt (p₀ * p₁) * rootFidelity σ₀ σ₁) ^ 2 =
      4 * p₀ * p₁ * rootFidelity σ₀ σ₁ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp₀ hp₁)]; ring
  rwa [hsq] at hhigh

/-- Theorem 2.4 (`thm:helstrom`): Helstrom's theorem with priors.
For any binary POVM `(P₀, P₁)` (`P₀, P₁ ⪰ 0`, `P₀ + P₁ = 1`), the average error probability is at
least `(1/2) (1 - ‖p₀ ρ₀ - p₁ ρ₁‖_tr)`, and there exists a binary projective measurement attaining
it. -/
theorem helstrom_with_priors {ρ₀ ρ₁ : Matrix ι ι ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁)
    {p₀ p₁ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp : p₀ + p₁ = 1) :
    (∀ P₀ P₁ : Matrix ι ι ℂ, P₀.PosSemidef → P₁.PosSemidef → P₀ + P₁ = 1 →
      (1 / 2 : ℝ) * (1 - ((p₀ : ℂ) • ρ₀ - (p₁ : ℂ) • ρ₁).traceNorm) ≤
        p₀ * (P₁ * ρ₀).trace.re + p₁ * (P₀ * ρ₁).trace.re) ∧
    (∃ P₀ P₁ : Matrix ι ι ℂ, P₀.PosSemidef ∧ P₁.PosSemidef ∧
      P₀ * P₀ = P₀ ∧ P₁ * P₁ = P₁ ∧ P₀ * P₁ = 0 ∧ P₀ + P₁ = 1 ∧
      p₀ * (P₁ * ρ₀).trace.re + p₁ * (P₀ * ρ₁).trace.re =
        (1 / 2 : ℝ) * (1 - ((p₀ : ℂ) • ρ₀ - (p₁ : ℂ) • ρ₁).traceNorm)) := by
  let Δ : Matrix ι ι ℂ := (p₀ : ℂ) • ρ₀ - (p₁ : ℂ) • ρ₁
  have hp₀_c : (0 : ℂ) ≤ (p₀ : ℂ) := Complex.nonneg_iff.mpr ⟨hp₀, rfl⟩
  have hp₁_c : (0 : ℂ) ≤ (p₁ : ℂ) := Complex.nonneg_iff.mpr ⟨hp₁, rfl⟩
  have hΔ_herm : Δ.IsHermitian :=
    (hρ₀.posSemidef.smul hp₀_c).isHermitian.sub (hρ₁.posSemidef.smul hp₁_c).isHermitian
  have hident : ∀ P₀ P₁ : Matrix ι ι ℂ, P₀ + P₁ = 1 →
      ((P₀ - P₁) * Δ).trace.re = 1 - 2 * (p₀ * (P₁ * ρ₀).trace.re + p₁ * (P₀ * ρ₁).trace.re) := by
    intro P₀ P₁ hsum
    have hP₀ : P₀ = 1 - P₁ := eq_sub_of_add_eq hsum
    have hP₁ : P₁ = 1 - P₀ := eq_sub_of_add_eq (add_comm P₀ P₁ ▸ hsum)
    have h1 : ((P₀ - P₁) * ρ₀).trace.re = 1 - 2 * (P₁ * ρ₀).trace.re := by
      have : P₀ - P₁ = 1 - (2 : ℂ) • P₁ := by rw [hP₀, two_smul]; abel
      rw [this, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub,
        Matrix.trace_smul, hρ₀.trace_eq_one, Complex.sub_re, Complex.one_re, smul_eq_mul,
        Complex.mul_re]
      norm_num
    have h2 : ((P₀ - P₁) * ρ₁).trace.re = 2 * (P₀ * ρ₁).trace.re - 1 := by
      have : P₀ - P₁ = (2 : ℂ) • P₀ - 1 := by rw [hP₁, two_smul]; abel
      rw [this, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub,
        Matrix.trace_smul, hρ₁.trace_eq_one, Complex.sub_re, Complex.one_re, smul_eq_mul,
        Complex.mul_re]
      norm_num
    have h3 : ((P₀ - P₁) * Δ).trace.re =
        p₀ * ((P₀ - P₁) * ρ₀).trace.re - p₁ * ((P₀ - P₁) * ρ₁).trace.re := by
      dsimp only [Δ]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Complex.sub_re, smul_eq_mul, smul_eq_mul, Complex.mul_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h3, h1, h2]
    linarith
  constructor
  · intro P₀ P₁ hP₀ hP₁ hsum
    have hdiff_herm : (P₀ - P₁).IsHermitian := hP₀.isHermitian.sub hP₁.isHermitian
    have hop : opNorm (P₀ - P₁) ≤ 1 := by
      rw [opNorm_le_iff_loewner hdiff_herm zero_le_one]
      constructor
      · rw [Matrix.le_iff, sub_neg_eq_add, Complex.ofReal_one, one_smul]
        have : P₀ - P₁ + 1 = (2 : ℂ) • P₀ := by rw [← hsum, two_smul]; abel
        rw [this]; exact hP₀.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
      · rw [Matrix.le_iff, Complex.ofReal_one, one_smul]
        have : 1 - (P₀ - P₁) = (2 : ℂ) • P₁ := by rw [← hsum, two_smul]; abel
        rw [this]; exact hP₁.smul (Complex.nonneg_iff.mpr ⟨by norm_num, rfl⟩)
    have hbound : ((P₀ - P₁) * Δ).trace.re ≤ Δ.traceNorm := by
      have hhs : hsInnerRe (P₀ - P₁) Δ = ((P₀ - P₁) * Δ).trace.re := by
        rw [hsInnerRe_def, hsInner_def, hdiff_herm.eq]
      rw [← hhs]
      calc hsInnerRe (P₀ - P₁) Δ ≤ ‖hsInner (P₀ - P₁) Δ‖ := Complex.re_le_norm _
        _ ≤ opNorm (P₀ - P₁) * Δ.traceNorm := norm_hsInner_le_opNorm_mul_traceNorm _ _
        _ ≤ 1 * Δ.traceNorm := mul_le_mul_of_nonneg_right hop (Matrix.traceNorm_nonneg _)
        _ = Δ.traceNorm := one_mul _
    rw [hident P₀ P₁ hsum] at hbound
    linarith
  · let M := helstromPOVM (ρ := (p₀ : ℂ) • ρ₀) (σ := (p₁ : ℂ) • ρ₁) hΔ_herm
    let P₀ := M.effect false
    let P₁ := M.effect true
    let O := helstromObservable (ρ := (p₀ : ℂ) • ρ₀) (σ := (p₁ : ℂ) • ρ₁) hΔ_herm
    have hO2 : O * O = 1 := helstromObservable_mul_self hΔ_herm
    have hP₀_def : P₀ = (2⁻¹ : ℂ) • (1 + O) := by simp [P₀, M, O]
    have hP₁_def : P₁ = (2⁻¹ : ℂ) • (1 - O) := by simp [P₁, M, O]
    have hsum : P₀ + P₁ = 1 := by
      have h := M.sum_effect
      rw [Fintype.sum_bool, add_comm] at h
      exact h
    have hdiff : P₀ - P₁ = O := by
      rw [hP₀_def, hP₁_def, ← smul_sub]
      have : (1 + O) - (1 - O) = (2 : ℂ) • O := by rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    have hP₀_sq : P₀ * P₀ = P₀ := by
      rw [hP₀_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hO2]
      have : (1 + O) + (O + 1) = (2 : ℂ) • (1 + O) := by rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    have hP₁_sq : P₁ * P₁ = P₁ := by
      rw [hP₁_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hO2]
      have : (1 - O) - (O - 1) = (2 : ℂ) • (1 - O) := by rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    have hP₀P₁ : P₀ * P₁ = 0 := by
      rw [hP₀_def, hP₁_def, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hO2]
      have : (1 + O) - (O + 1) = (0 : Matrix ι ι ℂ) := by abel
      rw [this, smul_zero, smul_zero]
    have heq := re_trace_helstromObservable_mul_sub (ρ := (p₀ : ℂ) • ρ₀) (σ := (p₁ : ℂ) • ρ₁)
      hΔ_herm
    have hid := hident P₀ P₁ hsum
    rw [hdiff] at hid
    refine ⟨P₀, P₁, M.posSemidef false, M.posSemidef true, hP₀_sq, hP₁_sq, hP₀P₁, hsum, ?_⟩
    change (O * Δ).trace.re = Δ.traceNorm at heq
    linarith

end FuchsHelstrom

end Papers.arxiv_2610_06835
