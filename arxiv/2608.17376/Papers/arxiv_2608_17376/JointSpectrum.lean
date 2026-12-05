module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "Exact
   certification of a positive-order Rényi additivity violation for an explicit channel pair",
   arXiv:2608.17376, https://arxiv.org/abs/2608.17376. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17376.FloorCapCert

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Explicit Entangled Input and Exact Rank-8 Joint Output Spectrum (`arXiv:2608.17376`, Section 5)

This module constructs the explicit entangled unit vector `Ψ ∈ ℂ⁴ ⊗ ℂ⁴` proportional to
`∑_{j=1}^4 √((w_R)_j (w_{S̄})_j) |j⟩ ⊗ |j⟩` (`main.tex:363-369`), computes the exact rational
joint output matrix `σ = (𝒩_R ⊗ 𝒩_{S̄})(Ψ Ψ*)`, exhibits its exact orthogonal eigenbasis with
spectrum `{0, 5/46, 5/46, 18/161, 18/161, 51/322, 51/322, 39/322, 39/322}` (`main.tex:375-384`),
and proves the upper bound `S_p^{min}(𝒩_R ⊗ 𝒩_{S̄}) ≤ ln B(p) / (1 - p)` (`eq:B`,
`eq:Smin-upper`, `main.tex:386-395`) together with the reduction of Theorem 1 to `A(p)² > B(p)`
(`eq:master`, `main.tex:397-402`).
-/

public section

namespace Papers.arxiv_2608_17376

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section JointInputAndOutput

/-- Normalization sum `∑_{j=0}^3 (w_R)_j (w_{S̄})_j = 161/18`. -/
theorem sum_wR_mul_wSbar : ∑ j : Fin 4, wR j * wSbar j = 161 / 18 := by
  rw [Fin.sum_univ_four]
  simp only [wR_eq, wSbar_eq]
  norm_num

/-- The explicit entangled unit vector `Ψ ∈ ℂ⁴ ⊗ ℂ⁴` proportional to
`∑_j √((w_R)_j (w_{S̄})_j) |j⟩ ⊗ |j⟩` (`main.tex:365-369`). -/
noncomputable def psiVec : EuclideanSpace ℂ (Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun p : Fin 4 × Fin 4 ↦
    if p.1 = p.2 then ((Real.sqrt (wR p.1 * wSbar p.1) / Real.sqrt (161 / 18) : ℝ) : ℂ) else 0

/-- `Ψ` is a unit vector (`‖Ψ‖ = 1`). -/
theorem norm_psiVec : ‖psiVec‖ = 1 := by
  have hsq : ‖psiVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hdiag :
        ∑ a : Fin 4, ∑ a' : Fin 4, ‖psiVec.ofLp (a, a')‖ ^ 2 =
          ∑ a : Fin 4, wR a * wSbar a / (161 / 18) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · have hpos : 0 ≤ wR a * wSbar a := mul_nonneg (wR_pos a).le (wSbar_pos a).le
        have h161 : (0 : ℝ) ≤ 161 / 18 := by norm_num
        simp only [psiVec, ↓reduceIte]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos,
          Real.sq_sqrt h161]
      · intro a' _ ha'
        have hne : a ≠ a' := Ne.symm ha'
        change ‖if a = a' then
          ((Real.sqrt (wR a * wSbar a) / Real.sqrt (161 / 18) : ℝ) : ℂ) else 0‖ ^ 2 = 0
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    rw [hdiag, ← Finset.sum_div, sum_wR_mul_wSbar]
    norm_num
  nlinarith [norm_nonneg psiVec]

/-- The pure input state `Ψ Ψ*` is a valid density matrix on `ℂ⁴ ⊗ ℂ⁴`. -/
theorem isDensityMatrix_pureState_psiVec : IsDensityMatrix (pureState psiVec) :=
  isDensityMatrix_pureState norm_psiVec

/-- The joint output state `σ = (𝒩_R ⊗ 𝒩_{S̄})(Ψ Ψ*)` (`main.tex:374`). -/
noncomputable def jointOutput : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  jointChannel (pureState psiVec)

/-- `jointOutput` is a density matrix on `ℂ³ ⊗ ℂ³`. -/
theorem isDensityMatrix_jointOutput : IsDensityMatrix jointOutput :=
  jointChannel_isDensityMatrix isDensityMatrix_pureState_psiVec

/-- Bijection between `Fin 3 × Fin 3` and `Fin 9` given by `(b₁, b₂) ↦ 3 b₁ + b₂`. -/
def fin9Equiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun ⟨k, hk⟩ ↦ by ext; dsimp; omega

/-- Exact integer matrix `322 * σ` indexed by `Fin 9`. -/
def sigma322Z (i j : Fin 9) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 34 | 0, 4 => -17 | 0, 8 => -17
  | 4, 0 => -17 | 4, 4 => 34 | 4, 8 => -17
  | 8, 0 => -17 | 8, 4 => -17 | 8, 8 => 34
  | 1, 1 => 37 | 1, 5 => -2
  | 5, 1 => -2 | 5, 5 => 37
  | 3, 3 => 37 | 3, 7 => -2
  | 7, 3 => -2 | 7, 7 => 37
  | 2, 2 => 36
  | 6, 6 => 36
  | _, _ => 0

private theorem sigma322_decide :
    ∀ (b₁ b₂ b₁' b₂' : Fin 3),
      (∑ a : Fin 4, ∑ a' : Fin 4, projR6Z (a, b₁) (a', b₁') * projSbar6Z (a, b₂) (a', b₂')) =
        (sigma322Z (fin9Equiv (b₁, b₂)) (fin9Equiv (b₁', b₂')) : ZOmega) := by
  decide

/-- Exact rational matrix formula `jointOutput = (322 : ℂ)⁻¹ • sigma322Z` (`main.tex:374`). -/
theorem jointOutput_apply (b₁ b₂ b₁' b₂' : Fin 3) :
    jointOutput (b₁, b₂) (b₁', b₂') =
      (322 : ℂ)⁻¹ * ((sigma322Z (fin9Equiv (b₁, b₂)) (fin9Equiv (b₁', b₂')) : ℤ) : ℂ) := by
  rw [jointOutput]
  change choiChannel (tensorChoi choiR choiSbar) (pureState psiVec) (b₁, b₂) (b₁', b₂') = _
  rw [choiChannel_apply]
  simp only [Fintype.sum_prod_type, tensorChoi_apply, pureState_apply]
  have hcollapse :
      ∑ a₁ : Fin 4, ∑ a₂ : Fin 4, ∑ a₁' : Fin 4, ∑ a₂' : Fin 4,
          choiR (a₁, b₁) (a₁', b₁') * choiSbar (a₂, b₂) (a₂', b₂') *
            (psiVec.ofLp (a₁, a₂) * star (psiVec.ofLp (a₁', a₂'))) =
        ∑ a : Fin 4, ∑ a' : Fin 4,
          choiR (a, b₁) (a', b₁') * choiSbar (a, b₂) (a', b₂') *
            (psiVec.ofLp (a, a) * star (psiVec.ofLp (a', a'))) := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · refine sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_eq_single a']
      · intro a₂' _ ha₂'
        have hne : a' ≠ a₂' := Ne.symm ha₂'
        have hz : psiVec.ofLp (a', a₂') = 0 := by
          change (if a' = a₂' then _ else 0) = 0; simp [hne]
        simp [hz]
      · intro hm; exact (hm (Finset.mem_univ a')).elim
    · intro a₂ _ ha₂
      have hne : a ≠ a₂ := Ne.symm ha₂
      have hz : psiVec.ofLp (a, a₂) = 0 := by
        change (if a = a₂ then _ else 0) = 0; simp [hne]
      simp [hz]
    · intro hm; exact (hm (Finset.mem_univ a)).elim
  rw [hcollapse]
  have hterm : ∀ a a' : Fin 4,
      choiR (a, b₁) (a', b₁') * choiSbar (a, b₂) (a', b₂') *
        (psiVec.ofLp (a, a) * star (psiVec.ofLp (a', a'))) =
      (18 / 161 : ℂ) * (projR (a, b₁) (a', b₁') * projSbar (a, b₂) (a', b₂')) := by
    intro a a'
    rw [choiR_apply, choiSbar_apply]
    have hpsi : ∀ k : Fin 4,
        psiVec.ofLp (k, k) =
          ((Real.sqrt (wR k) * Real.sqrt (wSbar k) / Real.sqrt (161 / 18) : ℝ) : ℂ) := by
      intro k
      change (if k = k then
        ((Real.sqrt (wR k * wSbar k) / Real.sqrt (161 / 18) : ℝ) : ℂ) else 0) = _
      simp only [↓reduceIte, Real.sqrt_mul (wR_pos k).le]
    rw [hpsi a, hpsi a', Complex.star_def, Complex.conj_ofReal]
    have hRa : ((Real.sqrt (wR a) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wR_pos a)).ne'
    have hRa' : ((Real.sqrt (wR a') : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wR_pos a')).ne'
    have hSa : ((Real.sqrt (wSbar a) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wSbar_pos a)).ne'
    have hSa' : ((Real.sqrt (wSbar a') : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (wSbar_pos a')).ne'
    have h161 : ((Real.sqrt (161 / 18) : ℝ) : ℂ) * ((Real.sqrt (161 / 18) : ℝ) : ℂ) =
        (161 / 18 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have h161ne : ((Real.sqrt (161 / 18) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast
    calc
      ((Real.sqrt (wR a) : ℂ)⁻¹ * projR (a, b₁) (a', b₁') * (Real.sqrt (wR a') : ℂ)⁻¹) *
          ((Real.sqrt (wSbar a) : ℂ)⁻¹ * projSbar (a, b₂) (a', b₂') *
            (Real.sqrt (wSbar a') : ℂ)⁻¹) *
          (((Real.sqrt (wR a) : ℂ) * (Real.sqrt (wSbar a) : ℂ) / (Real.sqrt (161 / 18) : ℂ)) *
            ((Real.sqrt (wR a') : ℂ) * (Real.sqrt (wSbar a') : ℂ) / (Real.sqrt (161 / 18) : ℂ)))
        = (projR (a, b₁) (a', b₁') * projSbar (a, b₂) (a', b₂')) /
            (((Real.sqrt (161 / 18) : ℂ)) * ((Real.sqrt (161 / 18) : ℂ))) := by
            field_simp [hRa, hRa', hSa, hSa', h161ne]
      _ = (projR (a, b₁) (a', b₁') * projSbar (a, b₂) (a', b₂')) / (161 / 18 : ℂ) := by rw [h161]
      _ = (18 / 161 : ℂ) * (projR (a, b₁) (a', b₁') * projSbar (a, b₂) (a', b₂')) := by ring
  simp_rw [hterm, ← Finset.mul_sum, projR_eq_inv_six_smul_projR6Z,
    projSbar_eq_inv_six_smul_projSbar6Z, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  have hpull :
      ∑ a : Fin 4, ∑ a' : Fin 4,
          ((6 : ℂ)⁻¹ * ZOmega.toComplexHom (projR6Z (a, b₁) (a', b₁'))) *
            ((6 : ℂ)⁻¹ * ZOmega.toComplexHom (projSbar6Z (a, b₂) (a', b₂'))) =
        (36 : ℂ)⁻¹ * ZOmega.toComplexHom
          (∑ a : Fin 4, ∑ a' : Fin 4,
            projR6Z (a, b₁) (a', b₁') * projSbar6Z (a, b₂) (a', b₂')) := by
    rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun a' _ ↦ ?_
    rw [map_mul]
    ring
  rw [hpull, sigma322_decide b₁ b₂ b₁' b₂', map_intCast]
  ring

end JointInputAndOutput

section JointEigenvaluesAndB

/-- Unnormalized integer eigenvector matrix `U_int : M_9(ℤ)` for `322 * σ`. -/
def jointUInt (i j : Fin 9) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 1 | 4, 0 => 1 | 8, 0 => 1
  | 0, 1 => 1 | 4, 1 => -1
  | 0, 2 => 1 | 4, 2 => 1 | 8, 2 => -2
  | 1, 3 => 1 | 5, 3 => 1
  | 1, 4 => 1 | 5, 4 => -1
  | 3, 5 => 1 | 7, 5 => 1
  | 3, 6 => 1 | 7, 6 => -1
  | 2, 7 => 1
  | 6, 8 => 1
  | _, _ => 0

/-- Squared column norms of `jointUInt`: `[3, 2, 6, 2, 2, 2, 2, 1, 1]`. -/
def jointUNormSq : Fin 9 → ℕ := ![3, 2, 6, 2, 2, 2, 2, 1, 1]

/-- Integer eigenvalues of `322 * σ`: `[0, 51, 51, 35, 39, 35, 39, 36, 36]`. -/
def jointEig322 : Fin 9 → ℤ := ![0, 51, 51, 35, 39, 35, 39, 36, 36]

/-- Exact eigenvalues of `σ`:
`[0, 51/322, 51/322, 5/46, 39/322, 5/46, 39/322, 18/161, 18/161]` (`main.tex:376-382`). -/
noncomputable def jointEigs (k : Fin 9) : ℝ :=
  (jointEig322 k : ℝ) / 322

private theorem jointUInt_orth_decide :
    ∀ j j' : Fin 9,
      (∑ i : Fin 9, jointUInt i j * jointUInt i j') =
        if j = j' then (jointUNormSq j : ℤ) else 0 := by
  decide

private theorem sigma322_mul_jointUInt_decide :
    ∀ i j : Fin 9,
      (∑ k : Fin 9, sigma322Z i k * jointUInt k j) = jointUInt i j * jointEig322 j := by
  decide

/-- Explicit `9 × 9` unitary eigenbasis `U` of `jointOutput` (indexed by `Fin 9`). -/
noncomputable def jointUnitary9 : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun i j ↦ ((jointUInt i j : ℝ) / Real.sqrt (jointUNormSq j) : ℂ)

private theorem jointUNormSq_pos (j : Fin 9) : (0 : ℝ) < (jointUNormSq j : ℝ) := by
  fin_cases j <;> norm_num [jointUNormSq]

/-- `jointUnitary9ᴴ * jointUnitary9 = 1`. -/
theorem jointUnitary9_conjTranspose_mul_self :
    jointUnitary9ᴴ * jointUnitary9 = 1 := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ i : Fin 9, jointUnitary9ᴴ j i * jointUnitary9 i j' =
        ((Real.sqrt (jointUNormSq j) : ℂ)⁻¹ * (Real.sqrt (jointUNormSq j') : ℂ)⁻¹) *
          ((∑ i : Fin 9, jointUInt i j * jointUInt i j' : ℤ) : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [jointUnitary9, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Complex.star_def]
    have hconj : starRingEnd ℂ (((jointUInt i j : ℝ) / Real.sqrt (jointUNormSq j) : ℝ) : ℂ) =
        (((jointUInt i j : ℝ) / Real.sqrt (jointUNormSq j) : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [show ((jointUInt i j : ℝ) / Real.sqrt (jointUNormSq j) : ℂ) =
        (((jointUInt i j : ℝ) / Real.sqrt (jointUNormSq j) : ℝ) : ℂ) by push_cast; rfl,
      hconj]
    push_cast
    ring
  rw [hsum, jointUInt_orth_decide j j']
  split_ifs with h
  · subst h
    have hpos : (0 : ℝ) < (jointUNormSq j : ℝ) := jointUNormSq_pos j
    have hsq : ((Real.sqrt (jointUNormSq j) : ℝ) : ℂ) *
        ((Real.sqrt (jointUNormSq j) : ℝ) : ℂ) = (jointUNormSq j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
    have hne : ((Real.sqrt (jointUNormSq j) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    push_cast
    calc
      (Real.sqrt (jointUNormSq j) : ℂ)⁻¹ * (Real.sqrt (jointUNormSq j) : ℂ)⁻¹ *
          (jointUNormSq j : ℂ)
        = (jointUNormSq j : ℂ) /
            ((Real.sqrt (jointUNormSq j) : ℂ) * (Real.sqrt (jointUNormSq j) : ℂ)) := by
            field_simp [hne]
      _ = (jointUNormSq j : ℂ) / (jointUNormSq j : ℂ) := by rw [hsq]
      _ = 1 := div_self (Nat.cast_ne_zero.mpr (by fin_cases j <;> decide))
  · simp

/-- `jointUnitary9 * jointUnitary9ᴴ = 1`. -/
theorem jointUnitary9_mul_conjTranspose_self :
    jointUnitary9 * jointUnitary9ᴴ = 1 :=
  mul_eq_one_comm.mp jointUnitary9_conjTranspose_mul_self

/-- `jointOutput` reindexed to `Fin 9`. -/
noncomputable def jointOutput9 : Matrix (Fin 9) (Fin 9) ℂ :=
  jointOutput.reindex fin9Equiv fin9Equiv

/-- `jointOutput9` is diagonalized by `jointUnitary9` with eigenvalues `jointEigs`. -/
theorem jointOutput9_mul_unitary :
    jointOutput9 * jointUnitary9 =
      jointUnitary9 * Matrix.diagonal (fun k : Fin 9 ↦ (jointEigs k : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL :
      ∑ k : Fin 9, jointOutput9 i k * jointUnitary9 k j =
        (322 : ℂ)⁻¹ * (Real.sqrt (jointUNormSq j) : ℂ)⁻¹ *
          ((∑ k : Fin 9, sigma322Z i k * jointUInt k j : ℤ) : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hent : jointOutput9 i k = (322 : ℂ)⁻¹ * ((sigma322Z i k : ℤ) : ℂ) := by
      have hre : jointOutput9 i k = jointOutput (fin9Equiv.symm i) (fin9Equiv.symm k) := rfl
      rw [hre]
      rcases hi : fin9Equiv.symm i with ⟨b₁, b₂⟩
      rcases hk : fin9Equiv.symm k with ⟨b₁', b₂'⟩
      rw [jointOutput_apply]
      have hi' : fin9Equiv (b₁, b₂) = i := by rw [← hi, Equiv.apply_symm_apply]
      have hk' : fin9Equiv (b₁', b₂') = k := by rw [← hk, Equiv.apply_symm_apply]
      rw [hi', hk']
    rw [hent]
    simp only [jointUnitary9, Matrix.of_apply]
    push_cast
    ring
  have hR :
      ∑ k : Fin 9, jointUnitary9 i k *
          Matrix.diagonal (fun m : Fin 9 ↦ (jointEigs m : ℂ)) k j =
        jointUnitary9 i j * (jointEigs j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  rw [hL, hR, sigma322_mul_jointUInt_decide i j]
  simp only [jointUnitary9, Matrix.of_apply, jointEigs]
  push_cast
  ring

/-- The exact joint-output function
`B(p) = 2 (5/46)^p + 2 (18/161)^p + 2 (51/322)^p + 2 (39/322)^p` (`eq:B`, `main.tex:386-389`). -/
noncomputable def B (p : ℝ) : ℝ :=
  2 * (5 / 46 : ℝ) ^ p + 2 * (18 / 161 : ℝ) ^ p +
    2 * (51 / 322 : ℝ) ^ p + 2 * (39 / 322 : ℝ) ^ p

/-- Explicit formula for `B p`. -/
theorem B_eq (p : ℝ) :
    B p = 2 * (5 / 46 : ℝ) ^ p + 2 * (18 / 161 : ℝ) ^ p +
      2 * (51 / 322 : ℝ) ^ p + 2 * (39 / 322 : ℝ) ^ p := by rfl

/-- `B(p)` is strictly positive for every `p : ℝ`. -/
theorem B_pos (p : ℝ) : 0 < B p := by
  unfold B
  positivity

/-- Exact spectrum equality for `jointOutput`: for any function `f : ℝ → ℝ`,
`Tr(cfc f jointOutput) = ∑ k : Fin 9, f (jointEigs k)`. -/
theorem trace_cfc_jointOutput (f : ℝ → ℝ) :
    (cfc f jointOutput).trace = ∑ k : Fin 9, (f (jointEigs k) : ℂ) := by
  set D : Matrix (Fin 9) (Fin 9) ℂ := Matrix.diagonal fun k : Fin 9 ↦ (jointEigs k : ℂ)
  have hDH : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hσH : jointOutput.IsHermitian := isDensityMatrix_jointOutput.posSemidef.isHermitian
  have hσ9H : jointOutput9.IsHermitian := by
    ext i j
    change star (jointOutput (fin9Equiv.symm j) (fin9Equiv.symm i)) =
      jointOutput (fin9Equiv.symm i) (fin9Equiv.symm j)
    exact congrFun (congrFun hσH.eq (fin9Equiv.symm i)) (fin9Equiv.symm j)
  have hcfc_reindex : (cfc f jointOutput).trace = (cfc f jointOutput9).trace := by
    rw [jointOutput9, Matrix.cfc_reindex]
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp fin9Equiv.symm fun x ↦ cfc f jointOutput x x).symm
  have hcomm : cfc f jointOutput9 * jointUnitary9 = jointUnitary9 * cfc f D :=
    hσ9H.cfc_mul_eq_mul_cfc hDH jointOutput9_mul_unitary f
  have hconj : cfc f jointOutput9 = jointUnitary9 * cfc f D * jointUnitary9ᴴ := by
    calc
      cfc f jointOutput9
        = cfc f jointOutput9 * (jointUnitary9 * jointUnitary9ᴴ) := by
            rw [jointUnitary9_mul_conjTranspose_self, Matrix.mul_one]
      _ = (cfc f jointOutput9 * jointUnitary9) * jointUnitary9ᴴ := by rw [Matrix.mul_assoc]
      _ = jointUnitary9 * cfc f D * jointUnitary9ᴴ := by rw [hcomm]
  have htr_D : (cfc f D).trace = ∑ k : Fin 9, (f (jointEigs k) : ℂ) := by
    have hdiag_cfc : cfc f D = Matrix.diagonal fun k : Fin 9 ↦ (f (jointEigs k) : ℂ) := by
      have h1 : ∀ k : Fin 9,
          D.toEuclideanLin (EuclideanSpace.single k (1 : ℂ)) =
            (jointEigs k : ℂ) • EuclideanSpace.single k (1 : ℂ) := by
        intro k
        ext i
        change (D *ᵥ (EuclideanSpace.single k (1 : ℂ)).ofLp) i = _
        rw [Matrix.mulVec_diagonal]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      ext i j
      have h2 := hDH.toEuclideanLin_cfc_apply_of_apply_eq_smul f (h1 j)
      have h3 := congrArg (fun v : EuclideanSpace ℂ (Fin 9) ↦ v.ofLp i) h2
      change ((cfc f D) *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i =
        ((f (jointEigs j) : ℂ) • EuclideanSpace.single j (1 : ℂ)).ofLp i at h3
      have hmul : ((cfc f D) *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i = cfc f D i j := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hmul] at h3
      rw [h3, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag_cfc, Matrix.trace_diagonal]
  rw [hcfc_reindex, hconj, Matrix.trace_mul_cycle, jointUnitary9_conjTranspose_mul_self,
    Matrix.one_mul, htr_D]

/-- Exact characteristic polynomial / spectrum multiset of `jointOutput` (`main.tex:376-382`):
`{0, 5/46, 5/46, 18/161, 18/161, 51/322, 51/322, 39/322, 39/322}`. -/
theorem charpoly_jointOutput :
    jointOutput.charpoly =
      ∏ k : Fin 9, (Polynomial.X - Polynomial.C (jointEigs k : ℂ)) := by
  set D : Matrix (Fin 9) (Fin 9) ℂ := Matrix.diagonal fun k : Fin 9 ↦ (jointEigs k : ℂ)
  have h1 : jointOutput.charpoly = jointOutput9.charpoly :=
    (Matrix.charpoly_reindex fin9Equiv jointOutput).symm
  have h2 : jointOutput9 = jointUnitary9 * D * jointUnitary9ᴴ := by
    calc
      jointOutput9 = jointOutput9 * (jointUnitary9 * jointUnitary9ᴴ) := by
        rw [jointUnitary9_mul_conjTranspose_self, Matrix.mul_one]
      _ = (jointOutput9 * jointUnitary9) * jointUnitary9ᴴ := by rw [Matrix.mul_assoc]
      _ = jointUnitary9 * D * jointUnitary9ᴴ := by rw [jointOutput9_mul_unitary]
  rw [h1, h2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    jointUnitary9_conjTranspose_mul_self, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- For every `p > 0`, `Re Tr(σ^p) = B(p)` (`main.tex:392`). -/
theorem trace_rpow_jointOutput_eq_B {p : ℝ} (hp₀ : 0 < p) :
    ((jointOutput ^ p).trace).re = B p := by
  have h1 : (jointOutput ^ p).trace = ∑ k : Fin 9, (((jointEigs k) ^ p : ℝ) : ℂ) := by
    rw [CFC.rpow_eq_cfc_real isDensityMatrix_jointOutput.posSemidef.nonneg,
      trace_cfc_jointOutput]
  have hre := congrArg Complex.re h1
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  rw [hre]
  have hsum : ∑ k : Fin 9, (jointEigs k) ^ p =
      (0 : ℝ) ^ p + (51 / 322 : ℝ) ^ p + (51 / 322 : ℝ) ^ p +
        (5 / 46 : ℝ) ^ p + (39 / 322 : ℝ) ^ p + (5 / 46 : ℝ) ^ p +
        (39 / 322 : ℝ) ^ p + (18 / 161 : ℝ) ^ p + (18 / 161 : ℝ) ^ p := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    have h0 : jointEigs 0 = 0 := by norm_num [jointEigs, jointEig322]
    have h1 : jointEigs (Fin.succ 0) = 51 / 322 := by norm_num [jointEigs, jointEig322]
    have h2 : jointEigs (Fin.succ 1) = 51 / 322 := by norm_num [jointEigs, jointEig322]
    have h3 : jointEigs (Fin.succ 2) = 5 / 46 := by norm_num [jointEigs, jointEig322]
    have h4 : jointEigs (Fin.succ 3) = 39 / 322 := by norm_num [jointEigs, jointEig322]
    have h5 : jointEigs (Fin.succ 4) = 5 / 46 := by norm_num [jointEigs, jointEig322]
    have h6 : jointEigs (Fin.succ 5) = 39 / 322 := by norm_num [jointEigs, jointEig322]
    have h7 : jointEigs (Fin.succ 6) = 18 / 161 := by norm_num [jointEigs, jointEig322]
    have h8 : jointEigs (Fin.succ 7) = 18 / 161 := by norm_num [jointEigs, jointEig322]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  rw [hsum, Real.zero_rpow hp₀.ne']
  unfold B
  ring

/-- Explicit upper bound `S_p^{min}(𝒩_R ⊗ 𝒩_{S̄}) ≤ ln B(p) / (1 - p)` for `0 < p < 1`
(`eq:Smin-upper`, `main.tex:394`). -/
theorem minOutputRenyiEntropy_joint_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    minOutputRenyiEntropy p jointChannel ≤ Real.log (B p) / (1 - p) := by
  have hS : renyiEntropy p jointOutput = Real.log (B p) / (1 - p) :=
    renyiEntropy_eq_of_trace_rpow_eq (trace_rpow_jointOutput_eq_B hp₀)
  rw [← hS]
  exact minOutputRenyiEntropy_le_of_witness
    (fun σ hσ ↦ renyiEntropy_nonneg (jointChannel_isDensityMatrix hσ) hp₀ hp₁)
    isDensityMatrix_pureState_psiVec

/-- Master reduction (`eq:master`, `main.tex:397-402`): for any `0 < p < 1`, if `B(p) < A(p)²`,
then the explicit channel pair `(𝒩_R, 𝒩_{S̄})` strictly violates minimum-output Rényi entropy
additivity at order `p`. -/
theorem additivity_violation_of_A_sq_gt_B {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (h : B p < (A p) ^ 2) :
    minOutputRenyiEntropy p jointChannel <
      minOutputRenyiEntropy p channelR + minOutputRenyiEntropy p channelSbar := by
  have hR := minOutputRenyiEntropy_channelR_ge hp₀ hp₁
  have hS := minOutputRenyiEntropy_channelSbar_ge hp₀ hp₁
  have hJ := minOutputRenyiEntropy_joint_le hp₀ hp₁
  have hlog : Real.log (B p) < Real.log ((A p) ^ 2) := Real.log_lt_log (B_pos p) h
  rw [Real.log_pow] at hlog
  have h1p : 0 < 1 - p := by linarith
  have hdiv : Real.log (B p) / (1 - p) < 2 * Real.log (A p) / (1 - p) := by
    apply div_lt_div_of_pos_right _ h1p
    simpa using hlog
  have hsplit : 2 * Real.log (A p) / (1 - p) =
      Real.log (A p) / (1 - p) + Real.log (A p) / (1 - p) := by ring
  linarith

end JointEigenvaluesAndB

end Papers.arxiv_2608_17376
