module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Papers.arxiv_2608_15870.SchurWeyl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `S_n` Commutants, Covariance, and Multiplicity-Weighted Entropy (Lemmas E1 & E2)

This module completes Lemma E1 (`lem:schurweyl`) and proves Lemma E2 (`lem:covariance`) of
Appendix E of arXiv:2608.15870:

- Reference-coupled block-diagonal matrices `schurRefBlockDiag` and multiplicity-weighted von
  Neumann entropy formulas `vonNeumannEntropy_schurBlockDiag` / `_schurRefBlockDiag`.
- **Lemma E1, part 2 (`schurWeyl_intertwines_permMatrix`)**: under `schurWeylUnitary n`, every
  coordinate permutation `P_π` (`π ∈ S_n`) acts as `⨁_f I_{d + 1} ⊗ ρ_f(π)`.
- Discrete Fourier inversion `sum_rootOfUnity_sub` and `S_n`-commutant span
  `mem_span_kroneckerPower_of_forall_commute_permMatrix`.
- **Lemma E2 (`lem:covariance`)**: block-diagonalization, positive semidefiniteness, trace
  normalization, and multiplicity-weighted entropy for any `(I_κ ⊗ P_π)`-invariant operator `Ω`
  and its partial trace `Tr_κ Ω`.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped Kronecker ComplexOrder

/-- Reference-coupled Schur–Weyl index type `Σ s, (κ × Fin (d_s + 1)) × Fin m_s`. -/
abbrev SchurIdxRef (κ : Type*) (n : ℕ) :=
  Σ s : Sector n, (κ × Fin (2 * s.1 - n + 1)) × Fin (spechtDim n s.1)

/-- Reference-coupled block-diagonal operator `⨁_s B_s ⊗ I_{m_s}` on `SchurIdxRef κ n`. -/
def schurRefBlockDiag (κ : Type*) (n : ℕ)
    (B : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ) :
    Matrix (SchurIdxRef κ n) (SchurIdxRef κ n) ℂ :=
  Matrix.of fun p q ↦
    if h : p.1 = q.1 then
      if p.2.2 = h ▸ q.2.2 then B p.1 p.2.1 (h ▸ q.2.1) else 0
    else 0

/-- Same-sector entry evaluation of `schurRefBlockDiag`. -/
lemma schurRefBlockDiag_apply_same {κ : Type*} {n : ℕ}
    (B : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ)
    (s : Sector n) (i j : κ × Fin (2 * s.1 - n + 1)) (α β : Fin (spechtDim n s.1)) :
    schurRefBlockDiag κ n B ⟨s, i, α⟩ ⟨s, j, β⟩ = if α = β then B s i j else 0 := by
  simp [schurRefBlockDiag]

/-- Cross-sector entries of `schurRefBlockDiag` vanish. -/
lemma schurRefBlockDiag_apply_ne {κ : Type*} {n : ℕ}
    (B : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ)
    {p q : SchurIdxRef κ n} (h : p.1 ≠ q.1) :
    schurRefBlockDiag κ n B p q = 0 := by
  simp [schurRefBlockDiag, h]

/-- `schurRefBlockDiag` preserves the identity. -/
lemma schurRefBlockDiag_one {κ : Type*} [DecidableEq κ] (n : ℕ) :
    schurRefBlockDiag κ n (fun _ ↦ 1) = 1 := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    rw [schurRefBlockDiag_apply_same]
    by_cases hα : α₁ = α₂ <;> by_cases hi : i₁ = i₂ <;> simp [hα, hi, Matrix.one_apply]
  · rw [schurRefBlockDiag_apply_ne _ hs, Matrix.one_apply_ne]
    intro h
    exact hs (congrArg Sigma.fst h)

/-- `schurRefBlockDiag` is multiplicative. -/
lemma schurRefBlockDiag_mul {κ : Type*} [Fintype κ] {n : ℕ}
    (A B : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ) :
    schurRefBlockDiag κ n (fun s ↦ A s * B s) =
      schurRefBlockDiag κ n A * schurRefBlockDiag κ n B := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [schurRefBlockDiag_apply_same, Finset.sum_eq_single s₁]
    · rw [Fintype.sum_prod_type]
      by_cases hα : α₁ = α₂
      · subst hα
        rw [ite_eq_left rfl, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single α₁]
        · simp [schurRefBlockDiag_apply_same]
        · intro β _ hβ; simp [schurRefBlockDiag_apply_same, hβ.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hα]
        symm
        refine Finset.sum_eq_zero fun (k : κ × Fin (2 * s₁.1 - n + 1)) _ ↦
          Finset.sum_eq_zero fun (β : Fin (spechtDim n s₁.1)) _ ↦ ?_
        by_cases h1 : α₁ = β
        · subst h1; simp [schurRefBlockDiag_apply_same, hα]
        · simp [schurRefBlockDiag_apply_same, h1]
    · intro s' _ hs'
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [schurRefBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s', p⟩) _ (Ne.symm hs'),
          zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [schurRefBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs]
    symm
    refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h1 : s₁ = s'
    · subst h1
      rw [schurRefBlockDiag_apply_ne (p := ⟨s₁, p⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs, mul_zero]
    · rw [schurRefBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s', p⟩) _ h1, zero_mul]

/-- `schurRefBlockDiag` commutes with conjugate transpose. -/
lemma schurRefBlockDiag_conjTranspose {κ : Type*} {n : ℕ}
    (A : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ) :
    (schurRefBlockDiag κ n A)ᴴ = schurRefBlockDiag κ n (fun s ↦ (A s)ᴴ) := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [conjTranspose_apply, schurRefBlockDiag_apply_same]
    by_cases hα : α₁ = α₂
    · subst hα; simp
    · simp [hα, Ne.symm hα]
  · rw [conjTranspose_apply, schurRefBlockDiag_apply_ne _ (Ne.symm hs),
      schurRefBlockDiag_apply_ne _ hs, star_zero]

/-- Trace of `schurBlockDiag n B` equals `∑_s m_s Tr(B_s)`. -/
lemma trace_schurBlockDiag {n : ℕ}
    (B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ) :
    (schurBlockDiag n B).trace = ∑ s : Sector n, (spechtDim n s.1 : ℂ) * (B s).trace := by
  rw [Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin (2 * s.1 - n + 1)) :
      (∑ α : Fin (spechtDim n s.1), (schurBlockDiag n B).diag ⟨s, i, α⟩) =
        (spechtDim n s.1 : ℂ) * (B s).diag i := by
    simp [Matrix.diag, schurBlockDiag_apply_same]
  simp_rw [hinner, ← Finset.mul_sum, Matrix.trace]

/-- Trace of `schurRefBlockDiag κ n B` equals `∑_s m_s Tr(B_s)`. -/
lemma trace_schurRefBlockDiag {κ : Type*} [Fintype κ] {n : ℕ}
    (B : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ) :
    (schurRefBlockDiag κ n B).trace = ∑ s : Sector n, (spechtDim n s.1 : ℂ) * (B s).trace := by
  rw [Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner (i : κ × Fin (2 * s.1 - n + 1)) :
      (∑ α : Fin (spechtDim n s.1), (schurRefBlockDiag κ n B).diag ⟨s, i, α⟩) =
        (spechtDim n s.1 : ℂ) * (B s).diag i := by
    simp [Matrix.diag, schurRefBlockDiag_apply_same]
  simp_rw [hinner, ← Finset.mul_sum, Matrix.trace]

/-- Multiplicity-weighted von Neumann entropy for a Hermitian block-diagonal matrix
`⨁_s B_s ⊗ I_{m_s}` on `SchurIdx n`. -/
theorem vonNeumannEntropy_schurBlockDiag {n : ℕ}
    (B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ)
    (hB : ∀ s : Sector n, (B s).IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy (schurBlockDiag n B) =
      ∑ s : Sector n, (spechtDim n s.1 : ℝ) * Cslib.Quantum.vonNeumannEntropy (B s) := by
  let U : Matrix (SchurIdx n) (SchurIdx n) ℂ :=
    schurBlockDiag n fun s ↦ ((hB s).eigenvectorUnitary : Matrix _ _ ℂ)
  let d : SchurIdx n → ℝ := fun p ↦ (hB p.1).eigenvalues p.2.1
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [schurBlockDiag_conjTranspose, ← schurBlockDiag_mul]
    have h1 : (fun s : Sector n ↦
        ((hB s).eigenvectorUnitary :
            Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ)ᴴ *
          ((hB s).eigenvectorUnitary :
            Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ)) = fun _ ↦ 1 := by
      funext s
      exact mem_unitaryGroup_iff'.mp (hB s).eigenvectorUnitary.2
    rw [h1, schurBlockDiag_one]
  have hspec : schurBlockDiag n B = U * diagonal (fun p ↦ (d p : ℂ)) * Uᴴ := by
    have hdiag_eq : diagonal (fun p : SchurIdx n ↦ (d p : ℂ)) =
        schurBlockDiag n (fun s ↦ diagonal (fun i ↦ ((hB s).eigenvalues i : ℂ))) := by
      ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
      by_cases hs : s₁ = s₂
      · subst hs
        rw [schurBlockDiag_apply_same]
        by_cases hα : α₁ = α₂ <;> by_cases hi : i₁ = i₂ <;> simp [hα, hi, d]
      · rw [schurBlockDiag_apply_ne _ hs, diagonal_apply_ne]
        intro h; exact hs (congrArg Sigma.fst h)
    rw [hdiag_eq]
    dsimp only [U]
    rw [schurBlockDiag_conjTranspose, ← schurBlockDiag_mul, ← schurBlockDiag_mul]
    congr 1
    funext s
    have hs := (hB s).spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hs
  have hd_herm : (diagonal (fun p : SchurIdx n ↦ (d p : ℂ))).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext p; simp
  rw [hspec, Cslib.Quantum.vonNeumannEntropy_conj_isometry hU hd_herm,
    Cslib.Quantum.vonNeumannEntropy_diagonal, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner (i : Fin (2 * s.1 - n + 1)) :
      (∑ _α : Fin (spechtDim n s.1), Real.negMulLog (d ⟨s, i, _α⟩)) =
        (spechtDim n s.1 : ℝ) * Real.negMulLog ((hB s).eigenvalues i) := by
    change ∑ _α : Fin (spechtDim n s.1), Real.negMulLog ((hB s).eigenvalues i) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum, mul_div_assoc,
    Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues (hB s)]

/-- Multiplicity-weighted von Neumann entropy for a Hermitian reference-coupled block-diagonal
matrix `⨁_s B_s ⊗ I_{m_s}` on `SchurIdxRef κ n`. -/
theorem vonNeumannEntropy_schurRefBlockDiag {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (B : ∀ s : Sector n,
      Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ)
    (hB : ∀ s : Sector n, (B s).IsHermitian) :
    Cslib.Quantum.vonNeumannEntropy (schurRefBlockDiag κ n B) =
      ∑ s : Sector n, (spechtDim n s.1 : ℝ) * Cslib.Quantum.vonNeumannEntropy (B s) := by
  let U : Matrix (SchurIdxRef κ n) (SchurIdxRef κ n) ℂ :=
    schurRefBlockDiag κ n fun s ↦ ((hB s).eigenvectorUnitary : Matrix _ _ ℂ)
  let d : SchurIdxRef κ n → ℝ := fun p ↦ (hB p.1).eigenvalues p.2.1
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [schurRefBlockDiag_conjTranspose, ← schurRefBlockDiag_mul]
    have h1 : (fun s : Sector n ↦
        ((hB s).eigenvectorUnitary :
            Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ)ᴴ *
          ((hB s).eigenvectorUnitary :
            Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ)) = fun _ ↦ 1 := by
      funext s
      exact mem_unitaryGroup_iff'.mp (hB s).eigenvectorUnitary.2
    rw [h1, schurRefBlockDiag_one]
  have hspec : schurRefBlockDiag κ n B = U * diagonal (fun p ↦ (d p : ℂ)) * Uᴴ := by
    have hdiag_eq : diagonal (fun p : SchurIdxRef κ n ↦ (d p : ℂ)) =
        schurRefBlockDiag κ n (fun s ↦ diagonal (fun i ↦ ((hB s).eigenvalues i : ℂ))) := by
      ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
      by_cases hs : s₁ = s₂
      · subst hs
        rw [schurRefBlockDiag_apply_same]
        by_cases hα : α₁ = α₂ <;> by_cases hi : i₁ = i₂ <;> simp [hα, hi, d]
      · rw [schurRefBlockDiag_apply_ne _ hs, diagonal_apply_ne]
        intro h; exact hs (congrArg Sigma.fst h)
    rw [hdiag_eq]
    dsimp only [U]
    rw [schurRefBlockDiag_conjTranspose, ← schurRefBlockDiag_mul, ← schurRefBlockDiag_mul]
    congr 1
    funext s
    have hs := (hB s).spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hs
  have hd_herm : (diagonal (fun p : SchurIdxRef κ n ↦ (d p : ℂ))).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext p; simp
  rw [hspec, Cslib.Quantum.vonNeumannEntropy_conj_isometry hU hd_herm,
    Cslib.Quantum.vonNeumannEntropy_diagonal, Fintype.sum_sigma, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner (i : κ × Fin (2 * s.1 - n + 1)) :
      (∑ _α : Fin (spechtDim n s.1), Real.negMulLog (d ⟨s, i, _α⟩)) =
        (spechtDim n s.1 : ℝ) * Real.negMulLog ((hB s).eigenvalues i) := by
    change ∑ _α : Fin (spechtDim n s.1), Real.negMulLog ((hB s).eigenvalues i) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum, mul_div_assoc,
    Cslib.Quantum.vonNeumannEntropy_eq_sum_eigenvalues (hB s)]

/-! ### `S_n`-action block structure and Schur–Weyl commutants (Lemmas E1 & E2) -/

private lemma symPowerMatrix_diag_two (d : ℕ) (i j : Fin (d + 1)) :
    symPowerMatrix d (diagonal (![(1 : ℂ), 2])) i j =
      if i = j then (2 : ℂ) ^ i.1 else 0 := by
  have h := symPowerMatrix_apply_eq d (diagonal (![(1 : ℂ), 2])) i j
  dsimp only at h
  rw [h, symPowerPoly_diagonal (Nat.sub_le d j.1) (Nat.sub_le d i.1)]
  by_cases hij : i = j
  · subst hij
    have hsub : d - (d - i.1) = i.1 := Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)
    have hratio : (((Nat.factorial (d - i.1) * Nat.factorial (d - (d - i.1)) : ℕ) : ℝ) /
        ((Nat.factorial (d - i.1) * Nat.factorial (d - (d - i.1)) : ℕ) : ℝ)) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne')
    rw [ite_eq_left rfl, ite_eq_left rfl, hratio, hsub]
    simp
  · have hne : d - j.1 ≠ d - i.1 := by
      intro heq
      apply hij
      have := Nat.lt_succ_iff.mp i.2; have := Nat.lt_succ_iff.mp j.2
      exact Fin.ext (by omega)
    rw [ite_eq_right hij, ite_eq_right hne, mul_zero]

private lemma symPowerMatrix_upper_row0_ne_zero (d : ℕ) (k : Fin (d + 1)) :
    symPowerMatrix d (Matrix.of ![![(1 : ℂ), 1], ![0, 1]]) 0 k ≠ 0 := by
  have h := symPowerMatrix_apply_eq d (Matrix.of ![![(1 : ℂ), 1], ![0, 1]]) 0 k
  dsimp only [Fin.val_zero, Nat.sub_zero] at h
  rw [h, symPowerPoly_right_eq (Nat.sub_le d k.1)]
  have hpow : (Matrix.of ![![(1 : ℂ), 1], ![0, 1]]) 0 0 ^ (d - k.1) = 1 := by simp
  have hpow' : (Matrix.of ![![(1 : ℂ), 1], ![0, 1]]) 0 1 ^ (d - (d - k.1)) = 1 := by simp
  rw [hpow, hpow', mul_one, mul_one]
  refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le d k.1)).ne')
  have hpos : (0 : ℝ) <
      ((Nat.factorial (d - k.1) * Nat.factorial (d - (d - k.1)) : ℕ) : ℝ) /
        ((Nat.factorial d * Nat.factorial (d - d) : ℕ) : ℝ) :=
    div_pos
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
  exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'

/-- Any matrix on `SchurIdx n` commuting with the Schur–Weyl image of every `T^{⊗ n}` is block-
diagonal across sectors and acts as `I_{d_s + 1} ⊗ M_s` within each sector `s`. -/
theorem eq_id_kronecker_of_commute_schurBlockDiag {n : ℕ}
    (A : Matrix (SchurIdx n) (SchurIdx n) ℂ)
    (hA : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
      Commute A (schurBlockDiag n fun s ↦ T.det ^ (n - s.1) • symPowerMatrix (2 * s.1 - n) T)) :
    (∀ p q : SchurIdx n, p.1 ≠ q.1 → A p q = 0) ∧
      ∀ (s : Sector n) (i j : Fin (2 * s.1 - n + 1)) (α β : Fin (spechtDim n s.1)),
        A ⟨s, i, α⟩ ⟨s, j, β⟩ =
          if i = j then A ⟨s, 0, α⟩ ⟨s, 0, β⟩ else 0 := by
  -- 1. Commuting with `diag(1, 2)` enforces weight preservation `n - s₁ + i = n - s₂ + j`.
  have hwt (s₁ s₂ : Sector n) (i : Fin (2 * s₁.1 - n + 1)) (j : Fin (2 * s₂.1 - n + 1))
      (α : Fin (spechtDim n s₁.1)) (β : Fin (spechtDim n s₂.1))
      (hne : n - s₁.1 + i.1 ≠ n - s₂.1 + j.1) :
      A ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ = 0 := by
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 2]
    have hdet : D.det = 2 := by simp [D]
    have hc := congr_fun (congr_fun (hA D).eq ⟨s₁, i, α⟩) ⟨s₂, j, β⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma] at hc
    have hlhs :
        (∑ s : Sector n, ∑ x : Fin (2 * s.1 - n + 1) × Fin (spechtDim n s.1),
            A ⟨s₁, i, α⟩ ⟨s, x⟩ *
              schurBlockDiag n (fun t ↦ D.det ^ (n - t.1) • symPowerMatrix (2 * t.1 - n) D)
                ⟨s, x⟩ ⟨s₂, j, β⟩) =
          A ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ * (2 : ℂ) ^ (n - s₂.1 + j.1) := by
      rw [Finset.sum_eq_single s₂]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single β]
          · rw [schurBlockDiag_apply_same, ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul,
              hdet, symPowerMatrix_diag_two, ite_eq_left rfl, pow_add]
          · intro γ _ hγ; simp [schurBlockDiag_apply_same, hγ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          exact Finset.sum_eq_zero fun γ _ ↦ by
            rw [schurBlockDiag_apply_same]
            split_ifs
            · rw [Matrix.smul_apply, smul_eq_mul, symPowerMatrix_diag_two, ite_eq_right hk,
                mul_zero, mul_zero]
            · rw [mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [schurBlockDiag_apply_ne _ hs, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs :
        (∑ s : Sector n, ∑ x : Fin (2 * s.1 - n + 1) × Fin (spechtDim n s.1),
            schurBlockDiag n (fun t ↦ D.det ^ (n - t.1) • symPowerMatrix (2 * t.1 - n) D)
                ⟨s₁, i, α⟩ ⟨s, x⟩ * A ⟨s, x⟩ ⟨s₂, j, β⟩) =
          (2 : ℂ) ^ (n - s₁.1 + i.1) * A ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ := by
      rw [Finset.sum_eq_single s₁]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single α]
          · rw [schurBlockDiag_apply_same, ite_eq_left rfl, Matrix.smul_apply, smul_eq_mul,
              hdet, symPowerMatrix_diag_two, ite_eq_left rfl, pow_add]
          · intro γ _ hγ; simp [schurBlockDiag_apply_same, hγ.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          exact Finset.sum_eq_zero fun γ _ ↦ by
            rw [schurBlockDiag_apply_same]
            split_ifs
            · rw [Matrix.smul_apply, smul_eq_mul, symPowerMatrix_diag_two, ite_eq_right hk.symm,
                mul_zero, zero_mul]
            · rw [zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [schurBlockDiag_apply_ne _ (Ne.symm hs), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs] at hc
    have hpow_ne : (2 : ℂ) ^ (n - s₂.1 + j.1) ≠ (2 : ℂ) ^ (n - s₁.1 + i.1) := by
      intro heq
      have hnat : (2 : ℕ) ^ (n - s₂.1 + j.1) = (2 : ℕ) ^ (n - s₁.1 + i.1) := by
        exact_mod_cast heq
      exact hne (Nat.pow_right_injective (by norm_num) hnat).symm
    have hzero : A ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ *
        ((2 : ℂ) ^ (n - s₂.1 + j.1) - (2 : ℂ) ^ (n - s₁.1 + i.1)) = 0 := by
      linear_combination hc
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hpow_ne)
  -- Helper: entry of `A * schurBlockDiag n B = schurBlockDiag n B * A` in a `(s₁, s₂)` block.
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![0, 1]]
  let L : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ
  have hdetU : U.det = 1 := by simp [U, Matrix.det_fin_two]
  have hdetL : L.det = 1 := by simp [L, U, Matrix.det_fin_two]
  have hcomm_block (T : Matrix (Fin 2) (Fin 2) ℂ) (hdet : T.det = 1)
      (s₁ s₂ : Sector n) (i : Fin (2 * s₁.1 - n + 1)) (j : Fin (2 * s₂.1 - n + 1))
      (α : Fin (spechtDim n s₁.1)) (β : Fin (spechtDim n s₂.1)) :
      (∑ k : Fin (2 * s₂.1 - n + 1),
          A ⟨s₁, i, α⟩ ⟨s₂, k, β⟩ * symPowerMatrix (2 * s₂.1 - n) T k j) =
        ∑ k : Fin (2 * s₁.1 - n + 1),
          symPowerMatrix (2 * s₁.1 - n) T i k * A ⟨s₁, k, α⟩ ⟨s₂, j, β⟩ := by
    have hc := congr_fun (congr_fun (hA T).eq ⟨s₁, i, α⟩) ⟨s₂, j, β⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma] at hc
    rw [Finset.sum_eq_single s₂, Finset.sum_eq_single s₁] at hc
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hc
      have hl :
          (∑ k : Fin (2 * s₂.1 - n + 1), ∑ γ : Fin (spechtDim n s₂.1),
              A ⟨s₁, i, α⟩ ⟨s₂, k, γ⟩ *
                schurBlockDiag n (fun t ↦ T.det ^ (n - t.1) • symPowerMatrix (2 * t.1 - n) T)
                  ⟨s₂, k, γ⟩ ⟨s₂, j, β⟩) =
            ∑ k : Fin (2 * s₂.1 - n + 1),
              A ⟨s₁, i, α⟩ ⟨s₂, k, β⟩ * symPowerMatrix (2 * s₂.1 - n) T k j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single β]
        · simp [schurBlockDiag_apply_same, hdet]
        · intro γ _ hγ; simp [schurBlockDiag_apply_same, hγ]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hr :
          (∑ k : Fin (2 * s₁.1 - n + 1), ∑ γ : Fin (spechtDim n s₁.1),
              schurBlockDiag n (fun t ↦ T.det ^ (n - t.1) • symPowerMatrix (2 * t.1 - n) T)
                  ⟨s₁, i, α⟩ ⟨s₁, k, γ⟩ * A ⟨s₁, k, γ⟩ ⟨s₂, j, β⟩) =
            ∑ k : Fin (2 * s₁.1 - n + 1),
              symPowerMatrix (2 * s₁.1 - n) T i k * A ⟨s₁, k, α⟩ ⟨s₂, j, β⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single α]
        · simp [schurBlockDiag_apply_same, hdet]
        · intro γ _ hγ; simp [schurBlockDiag_apply_same, hγ.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl, hr] at hc
      exact hc
    · intro s _ hs
      exact Finset.sum_eq_zero fun x _ ↦ by rw [schurBlockDiag_apply_ne _ (Ne.symm hs), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      exact Finset.sum_eq_zero fun x _ ↦ by rw [schurBlockDiag_apply_ne _ hs, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_⟩
  · rintro ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ hne
    by_cases hweq : n - s₁.1 + i.1 = n - s₂.1 + j.1
    · have hval : s₁.1 ≠ s₂.1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · -- `s₁ < s₂`: evaluate `L`-commutation at `(i, 0)`.
        have hc := hcomm_block L hdetL s₁ s₂ i 0 α β
        have hr0 :
            (∑ k : Fin (2 * s₁.1 - n + 1),
                symPowerMatrix (2 * s₁.1 - n) L i k * A ⟨s₁, k, α⟩ ⟨s₂, 0, β⟩) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne' : n - s₁.1 + k.1 ≠ n - s₂.1 + (0 : Fin (2 * s₂.1 - n + 1)).1 := by
            simp only [Fin.val_zero]
            have := sector_le s₁; have := sector_le s₂; omega
          rw [hwt s₁ s₂ k 0 α β hne', mul_zero]
        have hl :
            (∑ k : Fin (2 * s₂.1 - n + 1),
                A ⟨s₁, i, α⟩ ⟨s₂, k, β⟩ * symPowerMatrix (2 * s₂.1 - n) L k 0) =
              A ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ * symPowerMatrix (2 * s₂.1 - n) L j 0 := by
          rw [Finset.sum_eq_single j]
          · intro k _ hk
            have hne' : n - s₁.1 + i.1 ≠ n - s₂.1 + k.1 := by
              intro h; apply hk; exact Fin.ext (by omega)
            rw [hwt s₁ s₂ i k α β hne', zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hl, hr0] at hc
        have hL_ne : symPowerMatrix (2 * s₂.1 - n) L j 0 ≠ 0 := by
          have hct : symPowerMatrix (2 * s₂.1 - n) L j 0 =
              star (symPowerMatrix (2 * s₂.1 - n) U 0 j) := by
            have h := congr_fun (congr_fun (symPowerMatrix_conjTranspose (2 * s₂.1 - n) U) j) 0
            simpa [L, conjTranspose_apply] using h.symm
          rw [hct, star_ne_zero]
          exact symPowerMatrix_upper_row0_ne_zero (2 * s₂.1 - n) j
        exact (mul_eq_zero.mp hc).resolve_right hL_ne
      · -- `s₁ > s₂`: evaluate `U`-commutation at `(0, j)`.
        have hc := hcomm_block U hdetU s₁ s₂ 0 j α β
        have hl0 :
            (∑ k : Fin (2 * s₂.1 - n + 1),
                A ⟨s₁, 0, α⟩ ⟨s₂, k, β⟩ * symPowerMatrix (2 * s₂.1 - n) U k j) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne' : n - s₁.1 + (0 : Fin (2 * s₁.1 - n + 1)).1 ≠ n - s₂.1 + k.1 := by
            simp only [Fin.val_zero]
            have := sector_le s₁; have := sector_le s₂; omega
          rw [hwt s₁ s₂ 0 k α β hne', zero_mul]
        have hr :
            (∑ k : Fin (2 * s₁.1 - n + 1),
                symPowerMatrix (2 * s₁.1 - n) U 0 k * A ⟨s₁, k, α⟩ ⟨s₂, j, β⟩) =
              symPowerMatrix (2 * s₁.1 - n) U 0 i * A ⟨s₁, i, α⟩ ⟨s₂, j, β⟩ := by
          rw [Finset.sum_eq_single i]
          · intro k _ hk
            have hne' : n - s₁.1 + k.1 ≠ n - s₂.1 + j.1 := by
              intro h; apply hk; exact Fin.ext (by omega)
            rw [hwt s₁ s₂ k j α β hne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hl0, hr] at hc
        exact (mul_eq_zero.mp hc.symm).resolve_left
          (symPowerMatrix_upper_row0_ne_zero (2 * s₁.1 - n) i)
    · exact hwt s₁ s₂ i j α β hweq
  · intro s i j α β
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hc := hcomm_block U hdetU s s 0 i α β
      have hl :
          (∑ k : Fin (2 * s.1 - n + 1),
              A ⟨s, 0, α⟩ ⟨s, k, β⟩ * symPowerMatrix (2 * s.1 - n) U k i) =
            A ⟨s, 0, α⟩ ⟨s, 0, β⟩ * symPowerMatrix (2 * s.1 - n) U 0 i := by
        rw [Finset.sum_eq_single 0]
        · intro k _ hk
          have hne' : n - s.1 + (0 : Fin (2 * s.1 - n + 1)).1 ≠ n - s.1 + k.1 := by
            intro h; apply hk; exact Fin.ext (by omega)
          rw [hwt s s 0 k α β hne', zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hr :
          (∑ k : Fin (2 * s.1 - n + 1),
              symPowerMatrix (2 * s.1 - n) U 0 k * A ⟨s, k, α⟩ ⟨s, i, β⟩) =
            symPowerMatrix (2 * s.1 - n) U 0 i * A ⟨s, i, α⟩ ⟨s, i, β⟩ := by
        rw [Finset.sum_eq_single i]
        · intro k _ hk
          have hne' : n - s.1 + k.1 ≠ n - s.1 + i.1 := by
            intro h; apply hk; exact Fin.ext (by omega)
          rw [hwt s s k i α β hne', mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl, hr, mul_comm (A ⟨s, 0, α⟩ ⟨s, 0, β⟩)] at hc
      exact (mul_left_cancel₀ (symPowerMatrix_upper_row0_ne_zero (2 * s.1 - n) i) hc).symm
    · rw [ite_eq_right hij]
      have hne : n - s.1 + i.1 ≠ n - s.1 + j.1 := fun h ↦ hij (Fin.ext (by omega))
      exact hwt s s i j α β hne

/-- **Lemma E1, part 2 (`lem:schurweyl`, `S_n` action)**:
Under `schurWeylUnitary n`, every coordinate permutation `P_π` (`π ∈ S_n`) block-diagonalizes as
`⨁_f I_{2f - n + 1} ⊗ ρ_f(π)` on the Specht multiplicity spaces `Fin (spechtDim n f)`. -/
theorem schurWeyl_intertwines_permMatrix (n : ℕ) (π : Equiv.Perm (Fin n)) :
    let M := schurWeylUnitary n * permMatrix π * (schurWeylUnitary n)ᴴ
    (∀ p q : SchurIdx n, p.1 ≠ q.1 → M p q = 0) ∧
      ∀ (s : Sector n) (i j : Fin (2 * s.1 - n + 1)) (α β : Fin (spechtDim n s.1)),
        M ⟨s, i, α⟩ ⟨s, j, β⟩ = if i = j then M ⟨s, 0, α⟩ ⟨s, 0, β⟩ else 0 := by
  intro M
  refine eq_id_kronecker_of_commute_schurBlockDiag M fun T ↦ ?_
  rw [← schurWeyl_intertwines_kroneckerPower n T]
  have hU := schurWeylUnitary_unitary n
  change M * (schurWeylUnitary n * T.kroneckerPower (Fin n) * (schurWeylUnitary n)ᴴ) =
    (schurWeylUnitary n * T.kroneckerPower (Fin n) * (schurWeylUnitary n)ᴴ) * M
  dsimp only [M]
  calc
    schurWeylUnitary n * permMatrix π * (schurWeylUnitary n)ᴴ *
        (schurWeylUnitary n * T.kroneckerPower (Fin n) * (schurWeylUnitary n)ᴴ)
        = schurWeylUnitary n * permMatrix π *
            (((schurWeylUnitary n)ᴴ * schurWeylUnitary n) * T.kroneckerPower (Fin n)) *
            (schurWeylUnitary n)ᴴ := by simp only [Matrix.mul_assoc]
    _ = schurWeylUnitary n * (permMatrix π * T.kroneckerPower (Fin n)) *
          (schurWeylUnitary n)ᴴ := by rw [hU.2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = schurWeylUnitary n * (T.kroneckerPower (Fin n) * permMatrix π) *
          (schurWeylUnitary n)ᴴ := by rw [(commute_kroneckerPower_permMatrix T π).eq]
    _ = schurWeylUnitary n * T.kroneckerPower (Fin n) *
          (((schurWeylUnitary n)ᴴ * schurWeylUnitary n) * permMatrix π) *
          (schurWeylUnitary n)ᴴ := by rw [hU.2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = schurWeylUnitary n * T.kroneckerPower (Fin n) * (schurWeylUnitary n)ᴴ *
          (schurWeylUnitary n * permMatrix π * (schurWeylUnitary n)ᴴ) := by
          simp only [Matrix.mul_assoc]

/-- Discrete Fourier orthogonality for `(n + 1)`-th roots of unity:
for `c, k ≤ n`, `∑ r : Fin (n + 1), exp(2πi r (c - k) / (n + 1)) = if c = k then n + 1 else 0`. -/
lemma sum_rootOfUnity_sub (n : ℕ) {c k : ℕ} (hc : c ≤ n) (hk : k ≤ n) :
    (∑ r : Fin (n + 1),
        Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((c : ℂ) - (k : ℂ)) /
          ((n + 1 : ℕ) : ℂ))) =
      if c = k then ((n + 1 : ℕ) : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) - (k : ℂ)) / ((n + 1 : ℕ) : ℂ))
  have hterm (r : Fin (n + 1)) :
      Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((c : ℂ) - (k : ℂ)) /
          ((n + 1 : ℕ) : ℂ)) = z ^ r.1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hck : c = k
  · subst hck
    rw [ite_eq_left rfl]
    have hz1 : z = 1 := by simp [z]
    simp [hz1]
  · rw [ite_eq_right hck]
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hzp : z ^ (n + 1) = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : ((n + 1 : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I * ((c : ℂ) - (k : ℂ)) / ((n + 1 : ℕ) : ℂ)) =
          (((c : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hn_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hdiv : ((c : ℂ) - (k : ℂ)) / ((n + 1 : ℕ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          2 * Real.pi * Complex.I * (((c : ℂ) - (k : ℂ)) / ((n + 1 : ℕ) : ℂ))
              = 2 * Real.pi * Complex.I * ((c : ℂ) - (k : ℂ)) / ((n + 1 : ℕ) : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = 2 * Real.pi * Complex.I * (m : ℂ) := by ring
      have hmul : (c : ℂ) - (k : ℂ) = (m : ℂ) * ((n + 1 : ℕ) : ℂ) := (div_eq_iff hn_ne).mp hdiv
      have hint : (c : ℤ) - (k : ℤ) = m * ((n + 1 : ℕ) : ℤ) := by
        exact_mod_cast hmul
      have hm0 : m = 0 := by
        have hlo : -((n + 1 : ℕ) : ℤ) < (c : ℤ) - (k : ℤ) := by omega
        have hhi : (c : ℤ) - (k : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
        rw [hint] at hlo hhi
        nlinarith
      rw [hm0, zero_mul] at hint
      exact hck (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ z ^ r) (n + 1), geom_sum_eq hz_ne, hzp, sub_self,
      zero_div]

private def pairCount {n : ℕ} (x y : Fin n → Fin 2) (p : Fin 2 × Fin 2) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ x t = p.1 ∧ y t = p.2).card

private lemma pairCount_le {n : ℕ} (x y : Fin n → Fin 2) (p : Fin 2 × Fin 2) :
    pairCount x y p ≤ n := by
  simpa [pairCount] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun t ↦ x t = p.1 ∧ y t = p.2)

private lemma exists_perm_of_pairCount_eq {n : ℕ} {x y x' y' : Fin n → Fin 2}
    (h : ∀ p : Fin 2 × Fin 2, pairCount x' y' p = pairCount x y p) :
    ∃ σ : Equiv.Perm (Fin n), x' = x ∘ σ ∧ y' = y ∘ σ := by
  let f : Fin n → Fin 2 × Fin 2 := fun t ↦ (x' t, y' t)
  let g : Fin n → Fin 2 × Fin 2 := fun t ↦ (x t, y t)
  have hcard (p : Fin 2 × Fin 2) :
      Fintype.card { t : Fin n // f t = p } = Fintype.card { t : Fin n // g t = p } := by
    simpa [Fintype.card_subtype, pairCount, f, g, Prod.ext_iff] using h p
  let ep : ∀ p : Fin 2 × Fin 2, { t : Fin n // f t = p } ≃ { t : Fin n // g t = p } :=
    fun p ↦ Fintype.equivOfCardEq (hcard p)
  let σ : Equiv.Perm (Fin n) :=
    ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight ep)).trans
      (Equiv.sigmaFiberEquiv g)
  refine ⟨σ, ?_, ?_⟩
  · funext t
    have hfg : g (σ t) = f t := (ep (f t) ⟨t, rfl⟩).2
    exact (Prod.mk.inj hfg).1.symm
  · funext t
    have hfg : g (σ t) = f t := (ep (f t) ⟨t, rfl⟩).2
    exact (Prod.mk.inj hfg).2.symm

/-- Every operator on `(ℂ²)^{⊗ n}` commuting with all coordinate permutations `P_σ` lies in the
complex linear span of the diagonal tensor powers `{ T^{⊗ n} | T ∈ M₂(ℂ) }`. -/
theorem mem_span_kroneckerPower_of_forall_commute_permMatrix {n : ℕ}
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hA : ∀ σ : Equiv.Perm (Fin n), Commute A (permMatrix σ)) :
    A ∈ Submodule.span ℂ
      (Set.range fun T : Matrix (Fin 2) (Fin 2) ℂ ↦ T.kroneckerPower (Fin n)) := by
  let S := Submodule.span ℂ
    (Set.range fun T : Matrix (Fin 2) (Fin 2) ℂ ↦ T.kroneckerPower (Fin n))
  let orbitMat (k : Fin 2 × Fin 2 → Fin (n + 1)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    Matrix.of fun x y ↦ if ∀ p : Fin 2 × Fin 2, pairCount x y p = (k p).1 then 1 else 0
  have horbit_mem (k : Fin 2 × Fin 2 → Fin (n + 1)) : orbitMat k ∈ S := by
    let Tmat (r : Fin 2 × Fin 2 → Fin (n + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun a b ↦
        Complex.exp (2 * Real.pi * Complex.I * ((r (a, b)).1 : ℂ) / ((n + 1 : ℕ) : ℂ))
    let coeff (r : Fin 2 × Fin 2 → Fin (n + 1)) : ℂ :=
      ∏ p : Fin 2 × Fin 2,
        Complex.exp (-(2 * Real.pi * Complex.I * ((r p).1 : ℂ) * ((k p).1 : ℂ) /
          ((n + 1 : ℕ) : ℂ)))
    have hfourier :
        orbitMat k =
          ((((n + 1 : ℕ) : ℂ) ^ 4)⁻¹) •
            ∑ r : Fin 2 × Fin 2 → Fin (n + 1), coeff r • (Tmat r).kroneckerPower (Fin n) := by
      ext x y
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hkp (r : Fin 2 × Fin 2 → Fin (n + 1)) :
          (Tmat r).kroneckerPower (Fin n) x y =
            ∏ p : Fin 2 × Fin 2,
              Complex.exp (2 * Real.pi * Complex.I * ((r p).1 : ℂ) * (pairCount x y p : ℂ) /
                ((n + 1 : ℕ) : ℂ)) := by
        rw [Matrix.kroneckerPower_apply]
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun t : Fin n ↦ (x t, y t))
          (t := (Finset.univ : Finset (Fin 2 × Fin 2))) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hfilt : (Finset.univ.filter fun t : Fin n ↦ (x t, y t) = p) =
            Finset.univ.filter fun t : Fin n ↦ x t = p.1 ∧ y t = p.2 := by
          ext t; simp [Prod.ext_iff]
        have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin n ↦ (x t, y t) = p),
            Tmat r (x t) (y t) =
              Complex.exp (2 * Real.pi * Complex.I * ((r p).1 : ℂ) / ((n + 1 : ℕ) : ℂ)) := by
          intro t ht
          have htp := (Finset.mem_filter.mp ht).2
          have h1 : x t = p.1 := (Prod.mk.inj htp).1
          have h2 : y t = p.2 := (Prod.mk.inj htp).2
          simp [Tmat, h1, h2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfilt, ← Complex.exp_nat_mul]
        change Complex.exp _ = Complex.exp _
        congr 1
        unfold pairCount
        ring
      have hterm (r : Fin 2 × Fin 2 → Fin (n + 1)) :
          coeff r * (Tmat r).kroneckerPower (Fin n) x y =
            ∏ p : Fin 2 × Fin 2,
              Complex.exp (2 * Real.pi * Complex.I * ((r p).1 : ℂ) *
                ((pairCount x y p : ℂ) - ((k p).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) := by
        rw [hkp r]
        dsimp only [coeff]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← Complex.exp_add]
        congr 1
        ring
      simp_rw [hterm]
      have hprod_sum :
          (∑ r : Fin 2 × Fin 2 → Fin (n + 1), ∏ p : Fin 2 × Fin 2,
              Complex.exp (2 * Real.pi * Complex.I * ((r p).1 : ℂ) *
                ((pairCount x y p : ℂ) - ((k p).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) =
            ∏ p : Fin 2 × Fin 2, ∑ m : Fin (n + 1),
              Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
                ((pairCount x y p : ℂ) - ((k p).1 : ℂ)) / ((n + 1 : ℕ) : ℂ)) :=
        (Fintype.prod_sum fun (p : Fin 2 × Fin 2) (m : Fin (n + 1)) ↦
          Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
            ((pairCount x y p : ℂ) - ((k p).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))).symm
      rw [hprod_sum]
      have hprod_eval :
          (∏ p : Fin 2 × Fin 2, ∑ m : Fin (n + 1),
              Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
                ((pairCount x y p : ℂ) - ((k p).1 : ℂ)) / ((n + 1 : ℕ) : ℂ))) =
            ∏ p : Fin 2 × Fin 2, if pairCount x y p = (k p).1 then ((n + 1 : ℕ) : ℂ) else 0 := by
        refine Finset.prod_congr rfl fun p _ ↦
          sum_rootOfUnity_sub n (pairCount_le x y p) (Nat.lt_succ_iff.mp (k p).2)
      rw [hprod_eval]
      have hn4_ne : ((n + 1 : ℕ) : ℂ) ^ 4 ≠ 0 :=
        pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      by_cases hall : ∀ p : Fin 2 × Fin 2, pairCount x y p = (k p).1
      · simp only [orbitMat, of_apply, hall, ↓reduceIte, Finset.prod_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin]
        exact (inv_mul_cancel₀ hn4_ne).symm
      · simp only [orbitMat, of_apply, hall, ↓reduceIte]
        push Not at hall
        obtain ⟨p₀, hp₀⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ p₀) (ite_eq_right hp₀), mul_zero]
    rw [hfourier]
    refine S.smul_mem _ (S.sum_mem fun r _ ↦ S.smul_mem _ ?_)
    exact Submodule.subset_span ⟨Tmat r, rfl⟩
  -- Express `A` as a linear combination of `orbitMat k`.
  have hA_inv {x y x' y' : Fin n → Fin 2}
      (h : ∀ p : Fin 2 × Fin 2, pairCount x' y' p = pairCount x y p) :
      A x' y' = A x y := by
    obtain ⟨σ, rfl, rfl⟩ := exists_perm_of_pairCount_eq h
    have hc := congr_fun (congr_fun (hA σ).eq x) (y ∘ σ)
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y,
      Finset.sum_eq_single (x ∘ σ)] at hc
    · have hl : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
      have hr : y = (y ∘ σ) ∘ σ.symm := by funext i; simp
      rw [permMatrix_apply, permMatrix_apply, ite_eq_left hr, ite_eq_left hl, mul_one,
        one_mul] at hc
      exact hc.symm
    · intro z _ hz
      have hne : x ≠ z ∘ σ.symm := by
        intro h1; apply hz; funext i
        have hi := congr_fun h1 (σ i); simpa [Function.comp_apply] using hi.symm
      rw [permMatrix_apply, ite_eq_right hne, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ _) h1
    · intro z _ hz
      have hne : z ≠ (y ∘ σ) ∘ σ.symm := by
        intro h1; apply hz; funext i
        have hi := congr_fun h1 i; simpa [Function.comp_apply] using hi
      rw [permMatrix_apply, ite_eq_right hne, mul_zero]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  let cA (k : Fin 2 × Fin 2 → Fin (n + 1)) : ℂ :=
    if h : ∃ q : (Fin n → Fin 2) × (Fin n → Fin 2),
        ∀ p : Fin 2 × Fin 2, pairCount q.1 q.2 p = (k p).1 then
      A h.choose.1 h.choose.2
    else 0
  have hdecomp : A = ∑ k : Fin 2 × Fin 2 → Fin (n + 1), cA k • orbitMat k := by
    ext x y
    rw [Matrix.sum_apply]
    let k₀ : Fin 2 × Fin 2 → Fin (n + 1) :=
      fun p ↦ ⟨pairCount x y p, Nat.lt_succ_of_le (pairCount_le x y p)⟩
    rw [Finset.sum_eq_single k₀]
    · have horb : orbitMat k₀ x y = 1 := by simp [orbitMat, k₀]
      rw [Matrix.smul_apply, smul_eq_mul, horb, mul_one]
      have hex : ∃ q : (Fin n → Fin 2) × (Fin n → Fin 2),
          ∀ p : Fin 2 × Fin 2, pairCount q.1 q.2 p = (k₀ p).1 := ⟨(x, y), fun _ ↦ rfl⟩
      dsimp only [cA]
      rw [dite_eq_left hex]
      exact (hA_inv hex.choose_spec).symm
    · intro k _ hk
      have hne : ¬(∀ p : Fin 2 × Fin 2, pairCount x y p = (k p).1) := by
        intro hall
        apply hk
        funext p
        exact Fin.ext (hall p).symm
      simp only [Matrix.smul_apply, smul_eq_mul, orbitMat, of_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  exact S.sum_mem fun k _ ↦ S.smul_mem _ (horbit_mem k)

/-- Extract the `(2f - n + 1) × (2f - n + 1)` sector block of an `S_n`-invariant matrix `A` from
its `α = β = 0` multiplicity slice in the Schur–Weyl basis. -/
noncomputable def sectorExtract (n : ℕ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (s : Sector n) :
    Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ :=
  let α₀ : Fin (spechtDim n s.1) := ⟨0, spechtDim_pos (sector_two_mul_ge s) (sector_le s)⟩
  Matrix.of fun i j ↦ (schurWeylUnitary n * A * (schurWeylUnitary n)ᴴ) ⟨s, i, α₀⟩ ⟨s, j, α₀⟩

/-- `sectorExtract` is additive in `A`. -/
lemma sectorExtract_add (n : ℕ) (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (s : Sector n) :
    sectorExtract n (A + B) s = sectorExtract n A s + sectorExtract n B s := by
  ext i j
  simp [sectorExtract, Matrix.mul_add, Matrix.add_mul]

/-- `sectorExtract` is `ℂ`-homogeneous in `A`. -/
lemma sectorExtract_smul (n : ℕ) (c : ℂ) (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (s : Sector n) :
    sectorExtract n (c • A) s = c • sectorExtract n A s := by
  ext i j
  simp [sectorExtract, Matrix.mul_smul, Matrix.smul_mul]

/-- `sectorExtract` commutes with finite sums. -/
lemma sectorExtract_sum {α : Type*} (t : Finset α) (n : ℕ)
    (A : α → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (s : Sector n) :
    sectorExtract n (∑ a ∈ t, A a) s = ∑ a ∈ t, sectorExtract n (A a) s := by
  classical
  induction t using Finset.induction_on with
  | empty => ext i j; simp [sectorExtract]
  | insert a t ha ih => simp [Finset.sum_insert ha, sectorExtract_add, ih]

/-- On `T^{⊗ n}`, `sectorExtract` recovers `det(T)^{n - f} • Sym^{2f - n}(T)`. -/
lemma sectorExtract_kroneckerPower (n : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) (s : Sector n) :
    sectorExtract n (T.kroneckerPower (Fin n)) s =
      T.det ^ (n - s.1) • symPowerMatrix (2 * s.1 - n) T := by
  ext i j
  simp only [sectorExtract, of_apply, schurWeyl_intertwines_kroneckerPower,
    schurBlockDiag_apply_same, ↓reduceIte]

/-- Every `S_n`-invariant matrix `A` on `(ℂ²)^{⊗ n}` is block-diagonalized by `schurWeylUnitary n`
into `schurBlockDiag n (sectorExtract n A)`. -/
theorem schurWeyl_blockDiag_of_commute_permMatrix {n : ℕ}
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hA : ∀ σ : Equiv.Perm (Fin n), Commute A (permMatrix σ)) :
    schurWeylUnitary n * A * (schurWeylUnitary n)ᴴ = schurBlockDiag n (sectorExtract n A) := by
  have hmem := mem_span_kroneckerPower_of_forall_commute_permMatrix A hA
  let S : Submodule ℂ (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :=
    { carrier := { M | schurWeylUnitary n * M * (schurWeylUnitary n)ᴴ =
          schurBlockDiag n (sectorExtract n M) }
      add_mem' := fun {X Y} hX hY ↦ by
        change schurWeylUnitary n * (X + Y) * (schurWeylUnitary n)ᴴ =
          schurBlockDiag n (sectorExtract n (X + Y))
        rw [Matrix.mul_add, Matrix.add_mul, hX, hY, ← schurBlockDiag_add]
        congr 1
        funext s
        exact (sectorExtract_add n X Y s).symm
      zero_mem' := by
        change schurWeylUnitary n * 0 * (schurWeylUnitary n)ᴴ =
          schurBlockDiag n (sectorExtract n 0)
        ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
        by_cases hs : s₁ = s₂
        · subst hs; simp [schurBlockDiag_apply_same, sectorExtract]
        · rw [schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs]
          simp
      smul_mem' := fun c {X} hX ↦ by
        change schurWeylUnitary n * (c • X) * (schurWeylUnitary n)ᴴ =
          schurBlockDiag n (sectorExtract n (c • X))
        rw [Matrix.mul_smul, Matrix.smul_mul, hX, ← schurBlockDiag_smul]
        congr 1
        funext s
        exact (sectorExtract_smul n c X s).symm }
  have hle : Submodule.span ℂ
      (Set.range fun T : Matrix (Fin 2) (Fin 2) ℂ ↦ T.kroneckerPower (Fin n)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    change schurWeylUnitary n * T.kroneckerPower (Fin n) * (schurWeylUnitary n)ᴴ =
      schurBlockDiag n (sectorExtract n (T.kroneckerPower (Fin n)))
    rw [schurWeyl_intertwines_kroneckerPower]
    congr 1
    funext s
    exact (sectorExtract_kroneckerPower n T s).symm
  exact hle hmem

/-- Extract the reference-coupled sector block `B_s` on `κ × Fin (d_s + 1)`
of an `(I_κ ⊗ P_π)`-invariant operator `Ω`. -/
noncomputable def sectorBlockOfOp {κ : Type*} (n : ℕ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) (s : Sector n) :
    Matrix (κ × Fin (2 * s.1 - n + 1)) (κ × Fin (2 * s.1 - n + 1)) ℂ :=
  Matrix.of fun p q ↦
    sectorExtract n (Ω.submatrix (fun u ↦ (p.1, u)) (fun v ↦ (q.1, v))) s p.2 q.2

/-- Entry evaluation of `sectorBlockOfOp`. -/
lemma sectorBlockOfOp_apply {κ : Type*} (n : ℕ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) (s : Sector n)
    (p q : κ × Fin (2 * s.1 - n + 1)) :
    sectorBlockOfOp n Ω s p q =
      sectorExtract n (Ω.submatrix (fun u ↦ (p.1, u)) (fun v ↦ (q.1, v))) s p.2 q.2 := by
  rw [sectorBlockOfOp, of_apply]

/-- The reference-coupled Schur–Weyl unitary
`W_n : Matrix (SchurIdxRef κ n) (κ × (Fin n → Fin 2)) ℂ`. -/
noncomputable def schurWeylRefUnitary (κ : Type*) [DecidableEq κ] (n : ℕ) :
    Matrix (SchurIdxRef κ n) (κ × (Fin n → Fin 2)) ℂ :=
  Matrix.of fun p q ↦
    if p.2.1.1 = q.1 then schurWeylUnitary n ⟨p.1, p.2.1.2, p.2.2⟩ q.2 else 0

/-- Unitarity of `schurWeylRefUnitary κ n`. -/
lemma schurWeylRefUnitary_unitary (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) :
    schurWeylRefUnitary κ n * (schurWeylRefUnitary κ n)ᴴ = 1 ∧
      (schurWeylRefUnitary κ n)ᴴ * schurWeylRefUnitary κ n = 1 := by
  have hU := schurWeylUnitary_unitary n
  refine ⟨?_, ?_⟩
  · ext ⟨s₁, ⟨r₁, i₁⟩, α₁⟩ ⟨s₂, ⟨r₂, i₂⟩, α₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
    · by_cases hr : r₁ = r₂
      · subst hr
        have h := congr_fun (congr_fun hU.1 ⟨s₁, i₁, α₁⟩) ⟨s₂, i₂, α₂⟩
        rw [Matrix.mul_apply] at h
        have hsum :
            (∑ x : Fin n → Fin 2, schurWeylRefUnitary κ n ⟨s₁, ⟨r₁, i₁⟩, α₁⟩ (r₁, x) *
                (schurWeylRefUnitary κ n)ᴴ (r₁, x) ⟨s₂, ⟨r₁, i₂⟩, α₂⟩) =
              (1 : Matrix (SchurIdx n) (SchurIdx n) ℂ) ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩ := by
          simpa [schurWeylRefUnitary, conjTranspose_apply] using h
        rw [hsum]
        by_cases h1 : (⟨s₁, i₁, α₁⟩ : SchurIdx n) = ⟨s₂, i₂, α₂⟩
        · cases h1; simp
        · have h2 : (⟨s₁, ⟨r₁, i₁⟩, α₁⟩ : SchurIdxRef κ n) ≠ ⟨s₂, ⟨r₁, i₂⟩, α₂⟩ := by
            intro heq; apply h1; cases heq; rfl
          rw [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]
      · have h2 : (⟨s₁, ⟨r₁, i₁⟩, α₁⟩ : SchurIdxRef κ n) ≠ ⟨s₂, ⟨r₂, i₂⟩, α₂⟩ := by
          intro heq; apply hr; cases heq; rfl
        rw [Matrix.one_apply_ne h2]
        exact Finset.sum_eq_zero fun x _ ↦ by
          simp [schurWeylRefUnitary, conjTranspose_apply, Ne.symm hr]
    · intro r _ hr
      exact Finset.sum_eq_zero fun x _ ↦ by simp [schurWeylRefUnitary, Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    by_cases hr : r₁ = r₂
    · subst hr
      have h := congr_fun (congr_fun hU.2 x₁) x₂
      rw [Matrix.mul_apply, Fintype.sum_sigma] at h
      have hsum :
          (∑ s : Sector n, ∑ q : (κ × Fin (2 * s.1 - n + 1)) × Fin (spechtDim n s.1),
              (schurWeylRefUnitary κ n)ᴴ (r₁, x₁) ⟨s, q⟩ *
                schurWeylRefUnitary κ n ⟨s, q⟩ (r₁, x₂)) =
            (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) x₁ x₂ := by
        rw [← h]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_eq_single r₁]
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          simp [schurWeylRefUnitary, conjTranspose_apply]
        · intro r _ hr
          exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun α _ ↦ by
            simp [schurWeylRefUnitary, conjTranspose_apply, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      by_cases hx : x₁ = x₂ <;> simp [hx, Matrix.one_apply]
    · rw [Matrix.one_apply_ne (by simp [hr])]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases h1 : r = r₁
      · subst h1; simp [schurWeylRefUnitary, conjTranspose_apply, hr]
      · simp [schurWeylRefUnitary, conjTranspose_apply, h1]

/-- **Lemma E2 (`lem:covariance`)**: Let `Ω` be an operator on `κ × (Fin n → Fin 2)` commuting with
`I_κ ⊗ P_π` for every `π ∈ S_n`. Then:
1. `W_n Ω W_nᴴ = ⨁_s B_s ⊗ I_{m_s}` with `B_s = sectorBlockOfOp n Ω s`;
2. `U_n (Tr_κ Ω) U_nᴴ = ⨁_s (Tr_κ B_s) ⊗ I_{m_s}`;
3. If `Ω` is positive semidefinite, every `B_s` and `Tr_κ B_s` is positive semidefinite,
   `Tr(Ω) = ∑_s m_s Tr(B_s)`, `S(Ω) = ∑_s m_s S(B_s)`, and
   `S(Tr_κ Ω) = ∑_s m_s S(Tr_κ B_s)`. -/
theorem schurWeyl_covariance {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ)
    (hΩ_comm : ∀ π : Equiv.Perm (Fin n), Commute Ω ((1 : Matrix κ κ ℂ) ⊗ₖ permMatrix π)) :
    schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ =
        schurRefBlockDiag κ n (sectorBlockOfOp n Ω) ∧
      schurWeylUnitary n * Cslib.Quantum.partialTraceLeft Ω * (schurWeylUnitary n)ᴴ =
        schurBlockDiag n (fun s ↦ Cslib.Quantum.partialTraceLeft (sectorBlockOfOp n Ω s)) ∧
      Ω.trace = ∑ s : Sector n, (spechtDim n s.1 : ℂ) * (sectorBlockOfOp n Ω s).trace := by
  have hsub_comm (r c : κ) (π : Equiv.Perm (Fin n)) :
      Commute (Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v))) (permMatrix π) := by
    change Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v)) * permMatrix π =
      permMatrix π * Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v))
    ext x y
    have h := congr_fun (congr_fun (hΩ_comm π).eq (r, x)) (c, y)
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single c, Finset.sum_eq_single r] at h
    · simpa [Matrix.mul_apply, kroneckerMap_apply] using h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun z _ ↦ by
        simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr')]
    · intro hr; exact absurd (Finset.mem_univ _) hr
    · intro c' _ hc'
      exact Finset.sum_eq_zero fun z _ ↦ by
        simp [kroneckerMap_apply, Matrix.one_apply_ne hc']
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have h1 :
      schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ =
        schurRefBlockDiag κ n (sectorBlockOfOp n Ω) := by
    ext ⟨s₁, ⟨r₁, i₁⟩, α₁⟩ ⟨s₂, ⟨r₂, i₂⟩, α₂⟩
    have hlhs :
        (schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ)
            ⟨s₁, ⟨r₁, i₁⟩, α₁⟩ ⟨s₂, ⟨r₂, i₂⟩, α₂⟩ =
          (schurWeylUnitary n * Ω.submatrix (fun u ↦ (r₁, u)) (fun v ↦ (r₂, v)) *
            (schurWeylUnitary n)ᴴ) ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
      · rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
        · rw [Matrix.mul_apply]
          simp [schurWeylRefUnitary, conjTranspose_apply]
        · intro r' _ hr'
          exact Finset.sum_eq_zero fun x _ ↦ by simp [schurWeylRefUnitary, Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun y _ ↦ by
          simp [schurWeylRefUnitary, conjTranspose_apply, Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, schurWeyl_blockDiag_of_commute_permMatrix _ (hsub_comm r₁ r₂)]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [schurBlockDiag_apply_same, schurRefBlockDiag_apply_same]
      by_cases hα : α₁ = α₂ <;> simp [hα, sectorBlockOfOp]
    · rw [schurBlockDiag_apply_ne _ hs, schurRefBlockDiag_apply_ne _ hs]
  have h2 :
      schurWeylUnitary n * Cslib.Quantum.partialTraceLeft Ω * (schurWeylUnitary n)ᴴ =
        schurBlockDiag n (fun s ↦ Cslib.Quantum.partialTraceLeft (sectorBlockOfOp n Ω s)) := by
    rw [Cslib.Quantum.partialTraceLeft_eq_sum_submatrix, Matrix.mul_sum, Matrix.sum_mul]
    have hterm (r : κ) :
        schurWeylUnitary n * Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (r, v)) *
            (schurWeylUnitary n)ᴴ =
          schurBlockDiag n (sectorExtract n (Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (r, v)))) :=
      schurWeyl_blockDiag_of_commute_permMatrix _ (hsub_comm r r)
    simp_rw [hterm]
    ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
    rw [Matrix.sum_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      simp_rw [schurBlockDiag_apply_same]
      by_cases hα : α₁ = α₂
      · simp [hα, Cslib.Quantum.partialTraceLeft_apply, sectorBlockOfOp]
      · simp [hα]
    · rw [schurBlockDiag_apply_ne _ hs]
      exact Finset.sum_eq_zero fun r _ ↦ schurBlockDiag_apply_ne _ hs
  have h3 : Ω.trace = ∑ s : Sector n, (spechtDim n s.1 : ℂ) * (sectorBlockOfOp n Ω s).trace := by
    have hW := schurWeylRefUnitary_unitary κ n
    calc
      Ω.trace = (Ω * ((schurWeylRefUnitary κ n)ᴴ * schurWeylRefUnitary κ n)).trace := by
            rw [hW.2, Matrix.mul_one]
      _ = (schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ).trace := by
            rw [← Matrix.mul_assoc, trace_mul_cycle]
      _ = (schurRefBlockDiag κ n (sectorBlockOfOp n Ω)).trace := by rw [h1]
      _ = ∑ s : Sector n, (spechtDim n s.1 : ℂ) * (sectorBlockOfOp n Ω s).trace :=
            trace_schurRefBlockDiag _
  exact ⟨h1, h2, h3⟩

/-- Positive semidefiniteness of `Ω` transfers to every sector block `sectorBlockOfOp n Ω s`
and its partial trace. -/
lemma posSemidef_sectorBlockOfOp {κ : Type*} [Finite κ] {n : ℕ}
    {Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ}
    (hΩ_psd : Ω.PosSemidef) (s : Sector n) :
    (sectorBlockOfOp n Ω s).PosSemidef := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hconj : (schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ).PosSemidef :=
    hΩ_psd.mul_mul_conjTranspose_same _
  let α₀ : Fin (spechtDim n s.1) := ⟨0, spechtDim_pos (sector_two_mul_ge s) (sector_le s)⟩
  have hsub :
      sectorBlockOfOp n Ω s =
        (schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ).submatrix
          (fun p : κ × Fin (2 * s.1 - n + 1) ↦ ⟨s, p, α₀⟩)
          (fun q : κ × Fin (2 * s.1 - n + 1) ↦ ⟨s, q, α₀⟩) := by
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    dsimp only [sectorBlockOfOp, sectorExtract]
    rw [of_apply, submatrix_apply, of_apply]
    symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
      · rw [Matrix.mul_apply]
        simp [schurWeylRefUnitary, conjTranspose_apply, α₀]
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun x _ ↦ by simp [schurWeylRefUnitary, Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun y _ ↦ by
        simp [schurWeylRefUnitary, conjTranspose_apply, Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub]
  exact hconj.submatrix _

/-- **Lemma E2 (entropy identities, `lem:covariance`)**: For any positive semidefinite
`(I_κ ⊗ P_π)`-invariant operator `Ω`,
`S(Ω) = ∑_s m_s S(B_s)` and `S(Tr_κ Ω) = ∑_s m_s S(Tr_κ B_s)`. -/
theorem vonNeumannEntropy_schurWeyl_covariance {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ}
    (hΩ_psd : Ω.PosSemidef)
    (hΩ_comm : ∀ π : Equiv.Perm (Fin n), Commute Ω ((1 : Matrix κ κ ℂ) ⊗ₖ permMatrix π)) :
    Cslib.Quantum.vonNeumannEntropy Ω =
        ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
          Cslib.Quantum.vonNeumannEntropy (sectorBlockOfOp n Ω s) ∧
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft Ω) =
        ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
          Cslib.Quantum.vonNeumannEntropy
            (Cslib.Quantum.partialTraceLeft (sectorBlockOfOp n Ω s)) := by
  have hcov := schurWeyl_covariance Ω hΩ_comm
  have hW := schurWeylRefUnitary_unitary κ n
  have hU := schurWeylUnitary_unitary n
  have hB_herm : ∀ s : Sector n, (sectorBlockOfOp n Ω s).IsHermitian :=
    fun s ↦ (posSemidef_sectorBlockOfOp hΩ_psd s).isHermitian
  have hpt_herm : ∀ s : Sector n,
      (Cslib.Quantum.partialTraceLeft (sectorBlockOfOp n Ω s)).IsHermitian :=
    fun s ↦
      (Cslib.Quantum.posSemidef_partialTraceLeft
        (posSemidef_sectorBlockOfOp hΩ_psd s)).isHermitian
  refine ⟨?_, ?_⟩
  · calc
      Cslib.Quantum.vonNeumannEntropy Ω
          = Cslib.Quantum.vonNeumannEntropy
              (schurWeylRefUnitary κ n * Ω * (schurWeylRefUnitary κ n)ᴴ) :=
            (Cslib.Quantum.vonNeumannEntropy_conj_isometry hW.2 hΩ_psd.isHermitian).symm
      _ = Cslib.Quantum.vonNeumannEntropy (schurRefBlockDiag κ n (sectorBlockOfOp n Ω)) := by
            rw [hcov.1]
      _ = ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
            Cslib.Quantum.vonNeumannEntropy (sectorBlockOfOp n Ω s) :=
            vonNeumannEntropy_schurRefBlockDiag _ hB_herm
  · calc
      Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft Ω)
          = Cslib.Quantum.vonNeumannEntropy
              (schurWeylUnitary n * Cslib.Quantum.partialTraceLeft Ω * (schurWeylUnitary n)ᴴ) :=
            (Cslib.Quantum.vonNeumannEntropy_conj_isometry hU.2
              (Cslib.Quantum.posSemidef_partialTraceLeft hΩ_psd).isHermitian).symm
      _ = Cslib.Quantum.vonNeumannEntropy
            (schurBlockDiag n fun s ↦ Cslib.Quantum.partialTraceLeft (sectorBlockOfOp n Ω s)) := by
            rw [hcov.2.1]
      _ = ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
            Cslib.Quantum.vonNeumannEntropy
              (Cslib.Quantum.partialTraceLeft (sectorBlockOfOp n Ω s)) :=
            vonNeumannEntropy_schurBlockDiag _ hpt_herm

end Papers.arxiv_2608_15870
