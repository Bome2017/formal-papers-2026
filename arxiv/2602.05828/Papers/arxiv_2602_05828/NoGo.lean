module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Ziao Tang, Guocheng Zhen,
   Yinan Li, Ge Bai, Xin Wang, "Simulation of Adjoints and Petz Recovery Maps for Unknown
   Quantum Channels", arXiv:2602.05828v1, https://arxiv.org/abs/2602.05828v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05828.Channels
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases

/-!
# Probabilistic Transposition and No-Go Theorems (`arXiv:2602.05828`, §3.1)

This module formalizes Section 3.1 of Zhu–Tang–Zhen–Li–Bai–Wang (`arXiv:2602.05828`):
probabilistic channel transposition via postselected teleportation (`main.tex:263-273`),
the Yang–Dong `n`-to-1 state transposition no-go theorem proved directly under standard Lean
axioms, **Theorem 1** (`thm:channel_conj_CPnogo`, `main.tex:277-281`) ruling out any `n`-slot
completely positive supermap for complex conjugation (both exact and probabilistic) whenever
`d_B ≥ 2`, the Case-1 sharpness counterexample at `d_B = 1`, and the resulting no-go theorem for
the channel adjoint (`main.tex:283`).

## Main definitions

* `Papers.«arxiv-2602.05828».normalizedMaxEntangled`: normalized maximally entangled state
  `Φ / d`.
* `Papers.«arxiv-2602.05828».teleportTransposeOutput`: unnormalized output state of the
  postselected teleportation protocol for `N^T`.
* `Papers.«arxiv-2602.05828».tensorPower`: `n`-fold matrix tensor power `ρ^{⊗ n}`.
* `Papers.«arxiv-2602.05828».linkProductN`, `Papers.«arxiv-2602.05828».applySupermapN`,
  `Papers.«arxiv-2602.05828».IsCPSupermapN`: `n`-slot completely positive supermaps.
* `Papers.«arxiv-2602.05828».statePrepChannel`: constant state-preparation channel `R^ρ`.

## Main results

* `Papers.«arxiv-2602.05828».teleportTransposeOutput_eq`: exact output
  `(1 / (d_A d_B)) N^T(ρ)` (`main.tex:268-270`).
* `Papers.«arxiv-2602.05828».teleportTranspose_unital_successProb`: success probability
  `1 / (d_A d_B)` (`1 / d^2` when `d_A = d_B = d`) for unital channels (`main.tex:272`).
* `Papers.«arxiv-2602.05828».noGo_stateTransposition_probabilistic`: no `n`-to-1 CP map
  implements `ρ^{⊗ n} ↦ p(ρ) ρ^T` for `d ≥ 2`.
* `Papers.«arxiv-2602.05828».noGo_complexConjugation`: **Theorem 1** (`thm:channel_conj_CPnogo`,
  `main.tex:277-279`) for `d_A ≥ 1, d_B ≥ 2` and any `n : ℕ` (and probabilistic strengthening
  `noGo_complexConjugation_probabilistic`).
* `Papers.«arxiv-2602.05828».complexConjugation_realizable_card_eq_one`: counterexample showing
  `d_B ≥ 2` is necessary in Theorem 1.
* `Papers.«arxiv-2602.05828».noGo_channelAdjoint`,
  `Papers.«arxiv-2602.05828».noGo_channelAdjoint_probabilistic`: no-go for universal channel
  adjoint (`main.tex:283`).
-/

public section

namespace Papers.arxiv_2602_05828

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private lemma sum_two_support {β : Type*} [Fintype β]
    {b₀ b₁ : β} (hne : b₀ ≠ b₁) {f : β → ℂ} (h0 : ∀ b, b ≠ b₀ → b ≠ b₁ → f b = 0) :
    ∑ b : β, f b = f b₀ + f b₁ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
  have hb₁ : b₁ ∈ Finset.univ.erase b₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hb₁]
  have hrest : ∑ b ∈ (Finset.univ.erase b₀).erase b₁, f b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp only [Finset.mem_erase] at hb
    exact h0 b hb.2.1 hb.1
  rw [hrest, add_zero]

section ProbabilisticTransposition

variable {α β : Type*}

/-- Normalized maximally entangled state `Φ_{A'A} / d_A`. -/
noncomputable def normalizedMaxEntangled (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix (α × α) (α × α) ℂ :=
  ((Fintype.card α : ℂ)⁻¹) • maxEntangledOp α

theorem isDensityMatrix_normalizedMaxEntangled [Fintype α] [DecidableEq α] [Nonempty α] :
    Cslib.Quantum.IsDensityMatrix (normalizedMaxEntangled α) := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hnonneg : (0 : ℂ) ≤ (Fintype.card α : ℂ)⁻¹ := by
      have hr : (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := by positivity
      have hcast : (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) = (Fintype.card α : ℂ)⁻¹ := by
        push_cast; rfl
      rw [← hcast, Complex.nonneg_iff]
      exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
    exact maxEntangledOp_posSemidef.smul hnonneg
  · simp only [normalizedMaxEntangled, Matrix.trace_smul, trace_maxEntangledOp, smul_eq_mul]
    exact inv_mul_cancel₀ hd

/-- Unnormalized output state on system `A'` after postselecting the Bell measurement outcome
`Φ_{BB'} / d_B` in the channel teleportation protocol (`main.tex:263-270`). -/
noncomputable def teleportTransposeOutput [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (ρ : Matrix β β ℂ) : Matrix α α ℂ :=
  let choiState : Matrix (α × β) (α × β) ℂ := ((Fintype.card α : ℂ)⁻¹) • choiMatrix Φ
  let joint : Matrix (α × (β × β)) (α × (β × β)) ℂ :=
    Matrix.reindex (Equiv.prodAssoc α β β) (Equiv.prodAssoc α β β) (choiState ⊗ₖ ρ)
  let proj : Matrix (α × (β × β)) (α × (β × β)) ℂ :=
    (1 : Matrix α α ℂ) ⊗ₖ normalizedMaxEntangled β
  (proj * joint).partialTraceRight

/-- Postselected teleportation implements the channel transpose with prefactor `1 / (d_A d_B)`
(`main.tex:268-270`). -/
theorem teleportTransposeOutput_eq [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (ρ : Matrix β β ℂ) :
    teleportTransposeOutput Φ ρ =
      (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) • channelTranspose Φ ρ := by
  ext a₁ a₂
  simp only [teleportTransposeOutput, normalizedMaxEntangled, Matrix.partialTraceRight_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.smul_apply, maxEntangledOp_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, smul_eq_mul, channelTranspose_apply]
  have hL : ∀ b₁ b₂ : β,
      (∑ x : α, ∑ y : β, ∑ z : β,
        (if a₁ = x then (1 : ℂ) else 0) *
          ((Fintype.card β : ℂ)⁻¹ * if b₁ = b₂ ∧ y = z then 1 else 0) *
          ((Fintype.card α : ℂ)⁻¹ * choiMatrix Φ (x, y) (a₂, b₁) * ρ z b₂)) =
      if b₁ = b₂ then
        ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ *
          ∑ y : β, choiMatrix Φ (a₁, y) (a₂, b₁) * ρ y b₁
      else 0 := fun b₁ b₂ ↦ by
    by_cases hbb : b₁ = b₂
    · subst hbb
      simp only [↓reduceIte, true_and]
      rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, mul_one]
          rw [mul_inv]
          ring
        · intro z _ hz; simp [hz.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
        simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hbb, ↓reduceIte, false_and, mul_zero, zero_mul, Finset.sum_const_zero]
  simp_rw [hL]
  have hdiag : (∑ b₁ : β, ∑ b₂ : β,
      if b₁ = b₂ then
        ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ *
          ∑ y : β, choiMatrix Φ (a₁, y) (a₂, b₁) * ρ y b₁
      else 0) =
      ∑ b₁ : β, ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ *
        ∑ y : β, choiMatrix Φ (a₁, y) (a₂, b₁) * ρ y b₁ := by
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b₂ _ hb₂; simp [hb₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag, ← Finset.mul_sum, Finset.sum_comm]

/-- Success probability formula `p_suc = Tr[N_{AB} (I_A ⊗ ρ^T)] / (d_A d_B)` (`main.tex:272`). -/
theorem teleportTranspose_successProb [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (ρ : Matrix β β ℂ) :
    (teleportTransposeOutput Φ ρ).trace =
      (((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹) *
        (choiMatrix Φ * ((1 : Matrix α α ℂ) ⊗ₖ ρᵀ)).trace := by
  rw [teleportTransposeOutput_eq, Matrix.trace_smul, smul_eq_mul,
    channelTranspose_eq_partialTraceRight, Matrix.trace_partialTraceRight]

/-- For a unital channel and any quantum state `ρ`, the teleportation transpose succeeds with
probability `1 / (d_A d_B)` (`1 / d^2` when `d_A = d_B = d`) (`main.tex:272`). -/
theorem teleportTranspose_unital_successProb [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hU : IsUnital Φ)
    {ρ : Matrix β β ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (teleportTransposeOutput Φ ρ).trace =
      ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ := by
  rw [teleportTransposeOutput_eq, Matrix.trace_smul, smul_eq_mul, trace_channelTranspose,
    (isUnital_iff Φ).mp hU, Matrix.transpose_one, Matrix.one_mul, hρ.trace_eq_one, mul_one]

/-- The unnormalized teleportation output is positive semidefinite for any CP map and PSD input. -/
theorem teleportTransposeOutput_posSemidef [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hCP : IsCompletelyPositive Φ)
    {ρ : Matrix β β ℂ} (hρ : ρ.PosSemidef) :
    (teleportTransposeOutput Φ ρ).PosSemidef := by
  rw [teleportTransposeOutput_eq]
  have hnonneg : (0 : ℂ) ≤ ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ := by
    have hr : (0 : ℝ) ≤ ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ := by positivity
    have hcast : ((((Fintype.card α : ℝ) * (Fintype.card β : ℝ))⁻¹ : ℝ) : ℂ) =
        ((Fintype.card α : ℂ) * (Fintype.card β : ℂ))⁻¹ := by push_cast; rfl
    rw [← hcast, Complex.nonneg_iff]
    exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
  exact ((isCompletelyPositive_channelTranspose hCP).map_posSemidef hρ).smul hnonneg

end ProbabilisticTransposition

section StateTranspositionNoGo

variable {β : Type*}

/-- `n`-fold Kronecker tensor power `ρ^{⊗ n}` on `Fin n → β`. -/
def tensorPower (n : ℕ) (ρ : Matrix β β ℂ) : Matrix (Fin n → β) (Fin n → β) ℂ :=
  Matrix.of fun I J ↦ ∏ k : Fin n, ρ (I k) (J k)

theorem tensorPower_apply (n : ℕ) (ρ : Matrix β β ℂ) (I J : Fin n → β) :
    tensorPower n ρ I J = ∏ k : Fin n, ρ (I k) (J k) := by rfl

private theorem poly_eq_zero_of_eval_nat {f : Polynomial ℂ}
    (hf : ∀ k : ℕ, f.eval (k : ℂ) = 0) : f = 0 := by
  by_contra hne
  have hsub : (Finset.range (f.natDegree + 1)).image (fun k : ℕ ↦ (k : ℂ)) ⊆
      f.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hf k
  have hcard1 : ((Finset.range (f.natDegree + 1)).image (fun k : ℕ ↦ (k : ℂ))).card =
      f.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : f.roots.toFinset.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
  have hle := Finset.card_le_card hsub
  omega

private theorem poly_eq_zero_of_eval_nat_mul_I {f : Polynomial ℂ}
    (hf : ∀ k : ℕ, f.eval (((k + 1 : ℕ) : ℂ) * Complex.I) = 0) : f = 0 := by
  by_contra hne
  let g : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ) * Complex.I
  have hginj : Function.Injective g := by
    intro a b hab
    have h1 : ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero hab
    exact Nat.succ.inj (Nat.cast_injective h1)
  have hsub : (Finset.range (f.natDegree + 1)).image g ⊆ f.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hf k
  have hcard1 : ((Finset.range (f.natDegree + 1)).image g).card = f.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_range]
  have hcard2 : f.roots.toFinset.card ≤ f.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
  have hle := Finset.card_le_card hsub
  omega

/-- **Yang–Dong `n`-to-1 state transposition no-go theorem** (`main.tex:281`): for any `d ≥ 2` and
any `n : ℕ`, there is no completely positive linear map `Λ` mapping `ρ^{⊗ n}` to a positive
scalar multiple `p(ρ) • ρ^T` for all density matrices `ρ`. -/
theorem noGo_stateTransposition_probabilistic [Fintype β]
    (hcard : 2 ≤ Fintype.card β) (n : ℕ)
    (Λ : Matrix (Fin n → β) (Fin n → β) ℂ →ₗ[ℂ] Matrix β β ℂ)
    (hCP : IsCompletelyPositive Λ)
    (p : Matrix β β ℂ → ℝ) (hp : ∀ ρ, Cslib.Quantum.IsDensityMatrix ρ → 0 < p ρ)
    (hΛ : ∀ ρ, Cslib.Quantum.IsDensityMatrix ρ →
      Λ (tensorPower n ρ) = (p ρ : ℂ) • ρᵀ) : False := by
  classical
  have hlt : 1 < Fintype.card β := by omega
  obtain ⟨b₀, b₁, hne⟩ := Fintype.one_lt_card_iff.mp hlt
  -- Step 1: Take the positive semidefinite Choi matrix `J = Rᴴ * R` of `Λ`.
  let J : Matrix ((Fin n → β) × β) ((Fin n → β) × β) ℂ := choiMatrix Λ
  have hJ : J.PosSemidef := (isCompletelyPositive_iff_choiMatrix_posSemidef Λ).mp hCP
  let R : Matrix ((Fin n → β) × β) ((Fin n → β) × β) ℂ := CFC.sqrt J
  have hR_pos : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR_sq : Rᴴ * R = J := by
    rw [hR_pos.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ hJ.nonneg]
  -- Step 2: Construct the 1-parameter family of 2-level pure states `ρ(z)` and orthogonal `v(z)`.
  let ψ : ℂ → β → ℂ := fun z b ↦ if b = b₀ then 1 else if b = b₁ then z else 0
  let v : ℂ → β → ℂ := fun z b ↦ if b = b₀ then -z else if b = b₁ then 1 else 0
  let s : ℂ → ℝ := fun z ↦ 1 + Complex.normSq z
  have hs_pos : ∀ z : ℂ, 0 < s z := fun z ↦ by
    have := Complex.normSq_nonneg z
    linarith
  have hs_ne : ∀ z : ℂ, (s z : ℂ) ≠ 0 := fun z ↦ by
    exact_mod_cast (hs_pos z).ne'
  let ρ : ℂ → Matrix β β ℂ := fun z ↦
    ((s z : ℂ)⁻¹) • Matrix.vecMulVec (ψ z) (star (ψ z))
  have hρ_dm : ∀ z : ℂ, Cslib.Quantum.IsDensityMatrix (ρ z) := fun z ↦ by
    refine ⟨?_, ?_⟩
    · have hnonneg : (0 : ℂ) ≤ (s z : ℂ)⁻¹ := by
        have hr : (0 : ℝ) ≤ (s z)⁻¹ := inv_nonneg.mpr (hs_pos z).le
        have hcast : (((s z)⁻¹ : ℝ) : ℂ) = (s z : ℂ)⁻¹ := by push_cast; rfl
        rw [← hcast, Complex.nonneg_iff]
        exact ⟨by rw [Complex.ofReal_re]; exact hr, by rw [Complex.ofReal_im]⟩
      exact (Matrix.posSemidef_vecMulVec_self_star (ψ z)).smul hnonneg
    · simp only [ρ, Matrix.trace_smul, smul_eq_mul]
      have htr : (Matrix.vecMulVec (ψ z) (star (ψ z))).trace = (s z : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
        rw [sum_two_support hne (fun b h0 h1 ↦ by simp [ψ, h0, h1])]
        simp only [ψ, ↓reduceIte, hne.symm, star_one, mul_one, s]
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_add, Complex.ofReal_one]
      rw [htr, inv_mul_cancel₀ (hs_ne z)]
  -- Step 3: For every `z : ℂ`, `v(z)` is annihilated by `ρ(z)^T`, hence `R *ᵥ w(z) = 0`.
  let w : ℂ → (Fin n → β) × β → ℂ := fun z p ↦ (∏ k : Fin n, star (ψ z (p.1 k))) * v z p.2
  have hRw_zero : ∀ (z : ℂ) (r : (Fin n → β) × β), (R *ᵥ w z) r = 0 := by
    intro z
    have horth : star (v z) ⬝ᵥ (ρ z)ᵀ *ᵥ (v z) = 0 := by
      simp only [dotProduct, Matrix.mulVec, ρ, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      have hfactor : (∑ a : β, star (v z a) *
          ∑ b : β, (s z : ℂ)⁻¹ * (ψ z b * star (ψ z a)) * v z b) =
          (s z : ℂ)⁻¹ * (∑ a : β, star (v z a) * star (ψ z a)) *
            (∑ b : β, ψ z b * v z b) := by
        conv_rhs =>
          arg 1
          rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hfactor]
      have hzero : (∑ b : β, ψ z b * v z b) = 0 := by
        rw [sum_two_support hne (fun b h0 h1 ↦ by simp [ψ, v, h0, h1])]
        simp [ψ, v, hne.symm]
      rw [hzero, mul_zero]
    have hΛ0 : star (v z) ⬝ᵥ Λ (tensorPower n (ρ z)) *ᵥ (v z) = 0 := by
      rw [hΛ (ρ z) (hρ_dm z), Matrix.smul_mulVec, dotProduct_smul, horth, smul_zero]
    have hquad : star (v z) ⬝ᵥ Λ (tensorPower n (ρ z)) *ᵥ (v z) =
        (((s z : ℂ) ^ n)⁻¹) * (star (w z) ⬝ᵥ J *ᵥ (w z)) := by
      conv_lhs => rw [← ofChoiMatrix_choiMatrix Λ]
      change star (v z) ⬝ᵥ ofChoiMatrix J (tensorPower n (ρ z)) *ᵥ (v z) = _
      simp only [dotProduct, Matrix.mulVec, ofChoiMatrix_apply, tensorPower_apply, ρ,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.sum_prod_type, w, star_mul', star_prod, star_star]
      rw [Finset.mul_sum]
      trans ∑ a : β, ∑ I : Fin n → β, ∑ b : β, ∑ I' : Fin n → β,
          ((s z : ℂ) ^ n)⁻¹ *
            ((∏ k : Fin n, ψ z (I k)) * star (v z a) *
              (J (I, a) (I', b) * ((∏ k : Fin n, star (ψ z (I' k))) * v z b)))
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I' _ ↦ ?_
        rw [inv_pow]
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun I' _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    rw [hquad] at hΛ0
    have hinv_ne : ((s z : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (hs_ne z))
    have hJw0 : star (w z) ⬝ᵥ J *ᵥ (w z) = 0 := (mul_eq_zero.mp hΛ0).resolve_left hinv_ne
    have hnorm0 : ∑ r : (Fin n → β) × β, Complex.normSq ((R *ᵥ w z) r) = 0 := by
      have hRquad : star (w z) ⬝ᵥ J *ᵥ (w z) =
          ∑ r : (Fin n → β) × β, (Complex.normSq ((R *ᵥ w z) r) : ℂ) := by
        rw [← hR_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
        simp only [dotProduct, Pi.star_apply, star_star]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hsumC : (∑ r : (Fin n → β) × β, (Complex.normSq ((R *ᵥ w z) r) : ℂ)) = 0 :=
        hRquad.symm.trans hJw0
      have hre := congrArg Complex.re hsumC
      simpa using hre
    intro r
    have hle : Complex.normSq ((R *ᵥ w z) r) ≤ 0 := by
      rw [← hnorm0]
      exact Finset.single_le_sum (fun x _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ r)
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  -- Step 4: Expand `(R *ᵥ w (star u)) r = 0` as `P(u) = star u * Q(u)` to get `R r (I₀, b₀) = 0`.
  let I₀ : Fin n → β := fun _ ↦ b₀
  have hR_col0 : ∀ r : (Fin n → β) × β, R r (I₀, b₀) = 0 := by
    intro r
    let S : Finset (Fin n → β) := Finset.univ.filter fun I ↦ ∀ k, I k = b₀ ∨ I k = b₁
    let wt : (Fin n → β) → ℕ := fun I ↦ (Finset.univ.filter fun k ↦ I k = b₁).card
    let a : ℕ → ℂ := fun m ↦ ∑ I ∈ S.filter (fun I ↦ wt I = m), R r (I, b₀)
    let b : ℕ → ℂ := fun m ↦ ∑ I ∈ S.filter (fun I ↦ wt I = m), R r (I, b₁)
    let Q : Polynomial ℂ := ∑ m ∈ Finset.range (n + 1), Polynomial.C (a m) * Polynomial.X ^ m
    let P : Polynomial ℂ := ∑ m ∈ Finset.range (n + 1), Polynomial.C (b m) * Polynomial.X ^ m
    have hprod_eval : ∀ (u : ℂ) (I : Fin n → β),
        (∏ k : Fin n, star (ψ (star u) (I k))) = if I ∈ S then u ^ wt I else 0 := by
      intro u I
      by_cases hI : I ∈ S
      · simp only [hI, ↓reduceIte]
        have hmem : ∀ k : Fin n, I k = b₀ ∨ I k = b₁ := (Finset.mem_filter.mp hI).2
        have hterm : ∀ k : Fin n, star (ψ (star u) (I k)) = if I k = b₁ then u else 1 := fun k ↦ by
          rcases hmem k with hk0 | hk1
          · simp [ψ, hk0, hne]
          · simp [ψ, hk1, hne.symm]
        simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl
      · simp only [hI, ↓reduceIte]
        have hex : ∃ k : Fin n, I k ≠ b₀ ∧ I k ≠ b₁ := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_or] at hI
          exact hI
        rcases hex with ⟨k₀, hk₀0, hk₀1⟩
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        simp [ψ, hk₀0, hk₀1]
    have hPQ : ∀ u : ℂ, P.eval u = star u * Q.eval u := by
      intro u
      have h0 := hRw_zero (star u) r
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w] at h0
      have hsplit : ∀ I : Fin n → β,
          (∑ x : β, R r (I, x) * ((∏ k : Fin n, star (ψ (star u) (I k))) * v (star u) x)) =
          (∏ k : Fin n, star (ψ (star u) (I k))) *
            (-star u * R r (I, b₀) + R r (I, b₁)) := fun I ↦ by
        rw [sum_two_support hne (fun x h0' h1' ↦ by simp [v, h0', h1'])]
        simp only [v, ↓reduceIte, hne.symm]
        ring
      simp_rw [hsplit, hprod_eval] at h0
      have hsumS : (∑ I : Fin n → β, (if I ∈ S then u ^ wt I else 0) *
            (-star u * R r (I, b₀) + R r (I, b₁))) =
          ∑ I ∈ S, u ^ wt I * (-star u * R r (I, b₀) + R r (I, b₁)) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun I hI ↦ by simp [hI]
        · intro I _ hI; simp [hI]
      rw [hsumS] at h0
      have hfiber : ∀ f : (Fin n → β) → ℂ,
          ∑ I ∈ S, u ^ wt I * f I =
            ∑ m ∈ Finset.range (n + 1),
              (∑ I ∈ S.filter (fun I ↦ wt I = m), f I) * u ^ m := fun f ↦ by
        have hmaps : ∀ I ∈ S, wt I ∈ Finset.range (n + 1) := fun I _ ↦ by
          rw [Finset.mem_range]
          have hle : wt I ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          rw [Fintype.card_fin] at hle
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have hm : wt I = m := (Finset.mem_filter.mp hI).2
        rw [hm, mul_comm]
      have hQeval : Q.eval u = ∑ I ∈ S, u ^ wt I * R r (I, b₀) := by
        rw [hfiber]
        change Polynomial.evalRingHom u Q = _
        simp only [Q, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rfl
      have hPeval : P.eval u = ∑ I ∈ S, u ^ wt I * R r (I, b₁) := by
        rw [hfiber]
        change Polynomial.evalRingHom u P = _
        simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rfl
      have hlin : (∑ I ∈ S, u ^ wt I * (-star u * R r (I, b₀) + R r (I, b₁))) =
          -star u * Q.eval u + P.eval u := by
        rw [hQeval, hPeval, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ ↦ by ring
      rw [hlin] at h0
      linear_combination h0
    have hPXQ : P = Polynomial.X * Q := by
      have hdiff : P - Polynomial.X * Q = 0 := poly_eq_zero_of_eval_nat fun k ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, hPQ]
        simp
      exact sub_eq_zero.mp hdiff
    have hQzero : Q = 0 := poly_eq_zero_of_eval_nat_mul_I fun k ↦ by
      let u : ℂ := ((k + 1 : ℕ) : ℂ) * Complex.I
      have h1 : P.eval u = star u * Q.eval u := hPQ u
      rw [hPXQ, Polynomial.eval_mul, Polynomial.eval_X] at h1
      have h2 : (u - star u) * Q.eval u = 0 := by linear_combination h1
      have hu_ne : u - star u ≠ 0 := by
        simp only [u, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_natCast]
        have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
        have heq : ((k + 1 : ℕ) : ℂ) * Complex.I - ((k + 1 : ℕ) : ℂ) * -Complex.I =
            2 * ((k + 1 : ℕ) : ℂ) * Complex.I := by ring
        rw [heq]
        exact mul_ne_zero (mul_ne_zero h2ne hk) Complex.I_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left hu_ne
    have ha0 : a 0 = 0 := by
      have h0 : Polynomial.evalRingHom (0 : ℂ) Q = 0 := by
        simp [hQzero]
      simp only [Q, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at h0
      rw [Finset.sum_eq_single 0] at h0
      · simpa using h0
      · intro m _ hm
        simp [hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    have hfilt0 : S.filter (fun I ↦ wt I = 0) = {I₀} := by
      ext I
      simp only [S, wt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
      constructor
      · rintro ⟨hmem, hempty⟩
        funext k
        rcases hmem k with hk0 | hk1
        · exact hk0
        · exfalso
          have : k ∈ Finset.univ.filter fun j ↦ I j = b₁ := by simp [hk1]
          rw [hempty] at this
          exact Finset.notMem_empty k this
      · rintro rfl
        refine ⟨fun k ↦ Or.inl rfl, ?_⟩
        ext k
        simp [I₀, hne]
    simp only [a, hfilt0, Finset.sum_singleton] at ha0
    exact ha0
  -- Step 5: Contradiction at `ρ(0) = |b₀⟩⟨b₀|`.
  have hJ00 : J (I₀, b₀) (I₀, b₀) = 0 := by
    rw [← hR_sq, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [Matrix.conjTranspose_apply, hR_col0 r]
  have hρ0_single : ρ 0 = Matrix.single b₀ b₀ (1 : ℂ) := by
    ext i j
    simp only [ρ, s, Complex.normSq_zero, add_zero, Complex.ofReal_one, inv_one, one_smul,
      Matrix.vecMulVec_apply, Pi.star_apply, ψ, Matrix.single, Matrix.of_apply]
    by_cases h1 : i = b₀ <;> by_cases h2 : j = b₀
    · subst h1; subst h2; simp
    · subst h1; simp [Ne.symm h2, h2]
    · subst h2; simp [Ne.symm h1, h1]
    · simp [Ne.symm h1, h1, h2]
  have hpow0 : tensorPower n (ρ 0) = Matrix.single I₀ I₀ (1 : ℂ) := by
    ext I J'
    rw [tensorPower_apply, hρ0_single]
    by_cases h1 : I = I₀
    · subst h1
      by_cases h2 : J' = I₀
      · subst h2
        simp [I₀]
      · have hex : ∃ k : Fin n, J' k ≠ b₀ := by
          by_contra hall
          push Not at hall
          exact h2 (funext hall)
        rcases hex with ⟨k, hk⟩
        have hprod0 : (∏ j : Fin n, Matrix.single b₀ b₀ (1 : ℂ) (I₀ j) (J' j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [I₀, Matrix.single, hk.symm])
        rw [hprod0]
        simp [Matrix.single, Ne.symm h2]
    · have hex : ∃ k : Fin n, I k ≠ b₀ := by
        by_contra hall
        push Not at hall
        exact h1 (funext hall)
      rcases hex with ⟨k, hk⟩
      have hprod0 : (∏ j : Fin n, Matrix.single b₀ b₀ (1 : ℂ) (I j) (J' j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.single, hk.symm])
      rw [hprod0]
      simp [Matrix.single, Ne.symm h1]
  have hval := congrFun (congrFun (hΛ (ρ 0) (hρ_dm 0)) b₀) b₀
  rw [hpow0, ← choiMatrix_apply Λ I₀ I₀ b₀ b₀] at hval
  change J (I₀, b₀) (I₀, b₀) = _ at hval
  have hdiag : (ρ 0)ᵀ b₀ b₀ = 1 := by
    rw [hρ0_single]
    simp [Matrix.single]
  rw [hJ00, Matrix.smul_apply, hdiag, smul_eq_mul, mul_one] at hval
  have hp0 : (p (ρ 0) : ℂ) ≠ 0 := by
    exact_mod_cast (hp (ρ 0) (hρ_dm 0)).ne'
  exact hp0 hval.symm

end StateTranspositionNoGo

section NSlotSupermaps

variable {α β P F : Type*}

/-- Choi-level link product of an `n`-slot supermap `C` on `P × (Fin n → α × β) × F` applied to
`n` channel Choi operators `N k` on `α × β`. -/
def linkProductN (n : ℕ) [Fintype α] [Fintype β]
    (C : Matrix (P × (Fin n → α × β) × F) (P × (Fin n → α × β) × F) ℂ)
    (N : Fin n → Matrix (α × β) (α × β) ℂ) : Matrix (P × F) (P × F) ℂ :=
  Matrix.of fun q₁ q₂ ↦
    ∑ u₁ : Fin n → α × β, ∑ u₂ : Fin n → α × β,
      C (q₁.1, u₁, q₁.2) (q₂.1, u₂, q₂.2) * ∏ k : Fin n, N k (u₁ k) (u₂ k)

theorem linkProductN_apply (n : ℕ) [Fintype α] [Fintype β]
    (C : Matrix (P × (Fin n → α × β) × F) (P × (Fin n → α × β) × F) ℂ)
    (N : Fin n → Matrix (α × β) (α × β) ℂ) (p₁ p₂ : P) (f₁ f₂ : F) :
    linkProductN n C N (p₁, f₁) (p₂, f₂) =
      ∑ u₁ : Fin n → α × β, ∑ u₂ : Fin n → α × β,
        C (p₁, u₁, f₁) (p₂, u₂, f₂) * ∏ k : Fin n, N k (u₁ k) (u₂ k) := by rfl

/-- Action of an `n`-slot supermap with Choi operator `C` on `n` input channels `Φs`. -/
def applySupermapN (n : ℕ) [Fintype α] [DecidableEq α] [Fintype β] [Fintype P]
    (C : Matrix (P × (Fin n → α × β) × F) (P × (Fin n → α × β) × F) ℂ)
    (Φs : Fin n → (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)) :
    Matrix P P ℂ →ₗ[ℂ] Matrix F F ℂ :=
  ofChoiMatrix (linkProductN n C fun k ↦ choiMatrix (Φs k))

@[simp]
theorem choiMatrix_applySupermapN (n : ℕ) [Fintype α] [DecidableEq α] [Fintype β]
    [Fintype P] [DecidableEq P]
    (C : Matrix (P × (Fin n → α × β) × F) (P × (Fin n → α × β) × F) ℂ)
    (Φs : Fin n → (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)) :
    choiMatrix (applySupermapN n C Φs) = linkProductN n C fun k ↦ choiMatrix (Φs k) :=
  choiMatrix_ofChoiMatrix _

/-- An `n`-slot supermap is completely positive iff its Choi operator is positive semidefinite
(`main.tex:253-254`). -/
def IsCPSupermapN (n : ℕ)
    (C : Matrix (P × (Fin n → α × β) × F) (P × (Fin n → α × β) × F) ℂ) : Prop :=
  C.PosSemidef

theorem isCPSupermapN_iff (n : ℕ)
    (C : Matrix (P × (Fin n → α × β) × F) (P × (Fin n → α × β) × F) ℂ) :
    IsCPSupermapN n C ↔ C.PosSemidef := by rfl

/-- Constant state-preparation channel `R^ρ(X) = Tr(X) ρ` (`main.tex:281`). -/
def statePrepChannel [Fintype α] (ρ : Matrix β β ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun X := X.trace • ρ
  map_add' X Y := by simp [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul, smul_smul]

theorem statePrepChannel_apply [Fintype α] (ρ : Matrix β β ℂ) (X : Matrix α α ℂ) :
    statePrepChannel (α := α) ρ X = X.trace • ρ := by rfl

theorem choiMatrix_statePrepChannel [Fintype α] [DecidableEq α] (ρ : Matrix β β ℂ) :
    choiMatrix (statePrepChannel (α := α) ρ) = (1 : Matrix α α ℂ) ⊗ₖ ρ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [choiMatrix_apply, statePrepChannel_apply]
  have htr : (Matrix.single a₁ a₂ (1 : ℂ)).trace = if a₁ = a₂ then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single]
    by_cases h : a₁ = a₂
    · subst h
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : a₁ = x
      · subst hx; simp [Ne.symm h]
      · simp [hx]
  simp [htr, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem isCPTP_statePrepChannel [Fintype α] [Fintype β]
    {ρ : Matrix β β ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    IsCPTP (statePrepChannel (α := α) ρ) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [isCompletelyPositive_iff_choiMatrix_posSemidef, choiMatrix_statePrepChannel]
    exact Matrix.PosSemidef.one.kronecker hρ.posSemidef
  · rw [isTracePreserving_iff]
    intro X
    simp [statePrepChannel_apply, Matrix.trace_smul, hρ.trace_eq_one]

theorem channelConj_statePrepChannel [Fintype α] {ρ : Matrix β β ℂ} (hH : ρ.IsHermitian) :
    channelConj (statePrepChannel (α := α) ρ) = statePrepChannel (α := α) ρᵀ := by
  ext X b₁ b₂
  simp only [channelConj_apply, statePrepChannel_apply, matrixConj_smul, matrixConj_trace,
    star_star, matrixConj_eq_transpose_of_isHermitian hH]

/-- **Probabilistic strengthening of Theorem 1** (`thm:channel_conj_CPnogo`, `main.tex:277-281`):
for any `d_A ≥ 1`, `d_B ≥ 2`, and `n : ℕ`, no `n`-slot CP supermap universally implements a
positive multiple `p(N) • N^*` of the complex conjugate on all CPTP channels. -/
theorem noGo_complexConjugation_probabilistic [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] (hcardB : 2 ≤ Fintype.card β) (n : ℕ)
    (C : Matrix (α × (Fin n → α × β) × β) (α × (Fin n → α × β) × β) ℂ)
    (hC : IsCPSupermapN n C)
    (p : (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) → ℝ)
    (hp : ∀ Φ, IsCPTP Φ → 0 < p Φ)
    (hconj : ∀ Φ, IsCPTP Φ →
      applySupermapN n C (fun _ ↦ Φ) = (p Φ : ℂ) • channelConj Φ) : False := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  -- Induce an `n`-to-1 CP state map `Λ` via `R^ρ` on each slot evaluated at `|a₀⟩⟨a₀|`.
  let J_Λ : Matrix ((Fin n → β) × β) ((Fin n → β) × β) ℂ :=
    ∑ w : Fin n → α,
      Matrix.submatrix C (fun p : (Fin n → β) × β ↦ (a₀, fun k ↦ (w k, p.1 k), p.2))
        (fun p : (Fin n → β) × β ↦ (a₀, fun k ↦ (w k, p.1 k), p.2))
  have hJ_pos : J_Λ.PosSemidef :=
    posSemidef_sum fun w _ ↦ ((isCPSupermapN_iff n C).mp hC).submatrix _
  let Λ : Matrix (Fin n → β) (Fin n → β) ℂ →ₗ[ℂ] Matrix β β ℂ := ofChoiMatrix J_Λ
  have hΛ_cp : IsCompletelyPositive Λ := by
    rw [isCompletelyPositive_iff_choiMatrix_posSemidef]
    simpa [Λ] using hJ_pos
  have hΛ_action : ∀ ρ : Matrix β β ℂ, Cslib.Quantum.IsDensityMatrix ρ →
      Λ (tensorPower n ρ) = (p (statePrepChannel (α := α) ρ) : ℂ) • ρᵀ := by
    intro ρ hρ
    have hR_cptp : IsCPTP (statePrepChannel (α := α) ρ) := isCPTP_statePrepChannel hρ
    have hspec := hconj (statePrepChannel (α := α) ρ) hR_cptp
    have hval := congrArg (fun M : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ ↦
      M (Matrix.single a₀ a₀ (1 : ℂ))) hspec
    have hrhs : ((p (statePrepChannel (α := α) ρ) : ℂ) •
        channelConj (statePrepChannel (α := α) ρ)) (Matrix.single a₀ a₀ (1 : ℂ)) =
        (p (statePrepChannel (α := α) ρ) : ℂ) • ρᵀ := by
      rw [LinearMap.smul_apply, channelConj_statePrepChannel hρ.posSemidef.isHermitian,
        statePrepChannel_apply]
      have htr : (Matrix.single a₀ a₀ (1 : ℂ)).trace = 1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.single]
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr, one_smul]
    rw [hrhs] at hval
    rw [← hval]
    ext b₁ b₂
    have hlhs : applySupermapN n C (fun _ ↦ statePrepChannel (α := α) ρ)
        (Matrix.single a₀ a₀ (1 : ℂ)) b₁ b₂ =
        choiMatrix (applySupermapN n C (fun _ ↦ statePrepChannel (α := α) ρ))
          (a₀, b₁) (a₀, b₂) := (choiMatrix_apply _ a₀ a₀ b₁ b₂).symm
    rw [hlhs, choiMatrix_applySupermapN, linkProductN_apply]
    simp_rw [choiMatrix_statePrepChannel, Matrix.kroneckerMap_apply, Matrix.one_apply]
    let e : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
      { toFun := fun u ↦ (fun k ↦ (u k).1, fun k ↦ (u k).2)
        invFun := fun q k ↦ (q.1 k, q.2 k)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hreindex :
        (∑ u₁ : Fin n → α × β, ∑ u₂ : Fin n → α × β,
          C (a₀, u₁, b₁) (a₀, u₂, b₂) *
            ∏ k : Fin n, (if (u₁ k).1 = (u₂ k).1 then (1 : ℂ) else 0) *
              ρ (u₁ k).2 (u₂ k).2) =
        ∑ w₁ : Fin n → α, ∑ v₁ : Fin n → β, ∑ w₂ : Fin n → α, ∑ v₂ : Fin n → β,
          C (a₀, fun k ↦ (w₁ k, v₁ k), b₁) (a₀, fun k ↦ (w₂ k, v₂ k), b₂) *
            (∏ k : Fin n, if w₁ k = w₂ k then (1 : ℂ) else 0) *
            (∏ k : Fin n, ρ (v₁ k) (v₂ k)) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₂ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
      simp only [e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib, mul_assoc]
    rw [hreindex]
    have hdiag : ∀ (w₁ : Fin n → α) (v₁ : Fin n → β) (v₂ : Fin n → β),
        (∑ w₂ : Fin n → α,
          C (a₀, fun k ↦ (w₁ k, v₁ k), b₁) (a₀, fun k ↦ (w₂ k, v₂ k), b₂) *
            (∏ k : Fin n, if w₁ k = w₂ k then (1 : ℂ) else 0) *
            (∏ k : Fin n, ρ (v₁ k) (v₂ k))) =
        C (a₀, fun k ↦ (w₁ k, v₁ k), b₁) (a₀, fun k ↦ (w₁ k, v₂ k), b₂) *
          (∏ k : Fin n, ρ (v₁ k) (v₂ k)) := fun w₁ v₁ v₂ ↦ by
      rw [Finset.sum_eq_single w₁]
      · simp
      · intro w₂ _ hw
        have hex : ∃ k : Fin n, w₁ k ≠ w₂ k := by
          by_contra hall
          push Not at hall
          exact hw (funext hall).symm
        rcases hex with ⟨k, hk⟩
        have hp0 : (∏ j : Fin n, if w₁ j = w₂ j then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        simp [hp0]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_rhs =>
      arg 2; ext w₁
      arg 2; ext v₁
      rw [Finset.sum_comm]
      arg 2; ext v₂
      rw [hdiag w₁ v₁ v₂]
    simp only [Λ, ofChoiMatrix_apply, tensorPower_apply, J_Λ, Matrix.sum_apply,
      Matrix.submatrix_apply, Finset.sum_mul]
    trans ∑ w₁ : Fin n → α, ∑ v₁ : Fin n → β, ∑ v₂ : Fin n → β,
        C (a₀, fun k ↦ (w₁ k, v₁ k), b₁) (a₀, fun k ↦ (w₁ k, v₂ k), b₂) *
          ∏ k : Fin n, ρ (v₁ k) (v₂ k)
    · rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext v₂
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
      rw [Finset.sum_comm]
    · rfl
  exact noGo_stateTransposition_probabilistic hcardB n Λ hΛ_cp
    (fun ρ ↦ p (statePrepChannel (α := α) ρ))
    (fun ρ hρ ↦ hp _ (isCPTP_statePrepChannel hρ))
    hΛ_action

/-- **Theorem 1 (No-go for complex conjugation)** (`thm:channel_conj_CPnogo`, `main.tex:277-279`):
for any finite integer `n` (in particular `n ≥ 1`), nonempty input system `A`, and output
dimension `d_B ≥ 2`, there exists no `n`-slot completely positive supermap `C` such that
`C(N^{⊗ n}) = N^*` for all `N ∈ CPTP(A, B)`. -/
theorem noGo_complexConjugation [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] (hcardB : 2 ≤ Fintype.card β) (n : ℕ)
    (C : Matrix (α × (Fin n → α × β) × β) (α × (Fin n → α × β) × β) ℂ)
    (hC : IsCPSupermapN n C)
    (hconj : ∀ Φ, IsCPTP Φ → applySupermapN n C (fun _ ↦ Φ) = channelConj Φ) : False :=
  noGo_complexConjugation_probabilistic hcardB n C hC (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun Φ hΦ ↦ by simpa using hconj Φ hΦ)

/-- **Case-1 sharpness counterexample for Theorem 1** (`main.tex:277-281`): when `d_B = 1`
(`β = Fin 1`), every CPTP channel `A → B` satisfies `N^* = N`, and an explicit `n`-slot CP
supermap universally implements `N^*`. -/
theorem complexConjugation_realizable_card_eq_one [Fintype α] [DecidableEq α] (n : ℕ) :
    ∃ C : Matrix (α × (Fin n → α × Fin 1) × Fin 1) (α × (Fin n → α × Fin 1) × Fin 1) ℂ,
      IsCPSupermapN n C ∧
      ∀ Φ : Matrix α α ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ,
        IsCPTP Φ → applySupermapN n C (fun _ ↦ Φ) = channelConj Φ := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    let u₀ : Fin n → α × Fin 1 := fun _ ↦ (a₀, 0)
    let C : Matrix (α × (Fin n → α × Fin 1) × Fin 1) (α × (Fin n → α × Fin 1) × Fin 1) ℂ :=
      Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2.1 = u₀ ∧ q.2.1 = u₀ then 1 else 0
    refine ⟨C, ?_, ?_⟩
    · rw [isCPSupermapN_iff]
      have hC_eq : C = ∑ a : α,
          Matrix.vecMulVec (fun p : α × (Fin n → α × Fin 1) × Fin 1 ↦
            if p.1 = a ∧ p.2.1 = u₀ then (1 : ℂ) else 0)
            (star fun p : α × (Fin n → α × Fin 1) × Fin 1 ↦
            if p.1 = a ∧ p.2.1 = u₀ then (1 : ℂ) else 0) := by
        ext ⟨a₁, u₁, b₁⟩ ⟨a₂, u₂, b₂⟩
        simp only [C, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        by_cases h : a₁ = a₂ ∧ u₁ = u₀ ∧ u₂ = u₀
        · rcases h with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [h, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases ha : a₁ = a ∧ u₁ = u₀
          · rcases ha with ⟨rfl, rfl⟩
            have hnot : ¬(a₂ = a₁ ∧ u₂ = u₀) := by
              rintro ⟨rfl, rfl⟩; exact h ⟨rfl, rfl, rfl⟩
            simp [hnot]
          · simp [ha]
      rw [hC_eq]
      exact posSemidef_sum fun a _ ↦ Matrix.posSemidef_vecMulVec_self_star _
    · intro Φ hΦ
      have hΦ_choi : choiMatrix Φ = 1 := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases b₁; fin_cases b₂
        have hpt := congrFun (congrFun hΦ.partialTraceRight_choiMatrix a₁) a₂
        simpa [Matrix.partialTraceRight_apply, Matrix.one_apply] using hpt
      apply choiMatrix_injective
      rw [choiMatrix_applySupermapN, choiMatrix_channelConj, hΦ_choi, matrixConj_one]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases b₁; fin_cases b₂
      rw [linkProductN_apply]
      rw [Finset.sum_eq_single u₀]
      · rw [Finset.sum_eq_single u₀]
        · simp [C, Matrix.one_apply]
        · intro u₂ _ hu₂; simp [C, hu₂]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro u₁ _ hu₁
        refine Finset.sum_eq_zero fun u₂ _ ↦ ?_
        simp [C, hu₁]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine ⟨0, Matrix.PosSemidef.zero, fun Φ _ ↦ ?_⟩
    have : IsEmpty α := not_nonempty_iff.mp hα
    apply choiMatrix_injective
    ext ⟨a₁, _⟩
    exact isEmptyElim a₁

/-- **Probabilistic no-go for the channel adjoint** (`main.tex:283`): for `d_A ≥ 1`, `d_B ≥ 2`,
and any `n : ℕ`, no `n`-slot completely positive supermap universally realizes a positive
multiple `p(N) • N^\dagger` of the channel adjoint. -/
theorem noGo_channelAdjoint_probabilistic [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] (hcardB : 2 ≤ Fintype.card β) (n : ℕ)
    (C : Matrix (β × (Fin n → α × β) × α) (β × (Fin n → α × β) × α) ℂ)
    (hC : IsCPSupermapN n C)
    (p : (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) → ℝ)
    (hp : ∀ Φ, IsCPTP Φ → 0 < p Φ)
    (hadj : ∀ Φ, IsCPTP Φ →
      applySupermapN n C (fun _ ↦ Φ) = (p Φ : ℂ) • channelAdjoint Φ) : False := by
  classical
  -- Compose `C` with the channel-transpose operation on the output `(β, α) ↦ (α, β)`.
  let C' : Matrix (α × (Fin n → α × β) × β) (α × (Fin n → α × β) × β) ℂ :=
    Matrix.submatrix C (fun q : α × (Fin n → α × β) × β ↦ (q.2.2, q.2.1, q.1))
      (fun q : α × (Fin n → α × β) × β ↦ (q.2.2, q.2.1, q.1))
  have hC' : IsCPSupermapN n C' := ((isCPSupermapN_iff n C).mp hC).submatrix _
  refine noGo_complexConjugation_probabilistic hcardB n C' hC' p hp fun Φ hΦ ↦ ?_
  apply choiMatrix_injective
  rw [choiMatrix_applySupermapN, choiMatrix_smul, ← channelTranspose_channelAdjoint Φ,
    choiMatrix_channelTranspose]
  have hspec := congrArg choiMatrix (hadj Φ hΦ)
  rw [choiMatrix_applySupermapN, choiMatrix_smul] at hspec
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hpt := congrFun (congrFun hspec (b₁, a₁)) (b₂, a₂)
  simpa [linkProductN_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    C'] using hpt

/-- **No-go for the channel adjoint** (`main.tex:283`): for any `n : ℕ`, `d_A ≥ 1`, and `d_B ≥ 2`,
no `n`-slot completely positive supermap universally realizes `N^\dagger` on `CPTP(A, B)`. -/
theorem noGo_channelAdjoint [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] (hcardB : 2 ≤ Fintype.card β) (n : ℕ)
    (C : Matrix (β × (Fin n → α × β) × α) (β × (Fin n → α × β) × α) ℂ)
    (hC : IsCPSupermapN n C)
    (hadj : ∀ Φ, IsCPTP Φ → applySupermapN n C (fun _ ↦ Φ) = channelAdjoint Φ) : False :=
  noGo_channelAdjoint_probabilistic hcardB n C hC (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun Φ hΦ ↦ by simpa using hadj Φ hΦ)

/-- Concrete non-degenerate joint-hypothesis witness for Theorem 1 (`Fin 2`, `Fin 2`, `n = 2`). -/
theorem noGo_complexConjugation_nonvacuity :
    Nonempty (Fin 2) ∧ 2 ≤ Fintype.card (Fin 2) ∧
      ∃ C : Matrix (Fin 2 × (Fin 2 → Fin 2 × Fin 2) × Fin 2)
        (Fin 2 × (Fin 2 → Fin 2 × Fin 2) × Fin 2) ℂ, IsCPSupermapN 2 C := by
  refine ⟨inferInstance, by simp, 1, ?_⟩
  rw [isCPSupermapN_iff]
  exact Matrix.PosSemidef.one

end NSlotSupermaps

end Papers.arxiv_2602_05828
