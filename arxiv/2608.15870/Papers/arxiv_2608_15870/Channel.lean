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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import PaperLib.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depolarizing Channel and Semigroup Structure

This module formalizes Section 2 of arXiv:2608.15870 ("A certified lower bound on the
quantum-capacity threshold of the depolarizing channel"):

- The single-qubit depolarizing channel `𝒟_p` in the per-Pauli convention
  `𝒟_p(ρ) = (1 - 3p) ρ + p (X ρ X + Y ρ Y + Z ρ Z)`.
- Proposition 1 (`prop:affine`): affine representation `𝒟_p(T) = (1 - 4p) T + 2p Tr(T) I`.
- Proposition 2 (`prop:composition`): semigroup composition `𝒟_q ∘ 𝒟_p = 𝒟_{p + q - 4pq}`
  and factorization on `[0, 1/4]`.
- The `n`-fold tensor power `𝒟_p^{⊗ n}`, its stabilized extension `id_κ ⊗ 𝒟_p^{⊗ n}`, Kraus
  representations for `p ∈ [0, 1/3]`, tensor-product action, semigroup composition, positivity,
  and trace preservation.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

private lemma posSemidef_finset_sum {α ι : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PosSemidef.zero (n := ι) (R := ℂ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma one_kronecker_sum {α κ ι : Type*} [DecidableEq κ] (s : Finset α)
    (f : α → Matrix ι ι ℂ) :
    (1 : Matrix κ κ ℂ) ⊗ₖ (∑ a ∈ s, f a) = ∑ a ∈ s, (1 : Matrix κ κ ℂ) ⊗ₖ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, kronecker_add, ih, Finset.sum_insert ha]

/-! ### Single-qubit Pauli operators and the depolarizing channel -/

/-- The four single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => Matrix.pauliXFin ℂ
  | 2 => Matrix.pauliYFin
  | 3 => Matrix.pauliZFin ℂ

/-- The per-Pauli depolarizing weights: `1 - 3p` on `I` and `p` on each of `X, Y, Z`. -/
def pauliWeight (p : ℝ) : Fin 4 → ℝ
  | 0 => 1 - 3 * p
  | 1 => p
  | 2 => p
  | 3 => p

/-- The single-qubit depolarizing channel in the per-Pauli convention:
`𝒟_p(ρ) = (1 - 3p) ρ + p (X ρ X + Y ρ Y + Z ρ Z)`. -/
def depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - 3 * p : ℝ) : ℂ) • ρ +
    (p : ℂ) • (Matrix.pauliXFin ℂ * ρ * Matrix.pauliXFin ℂ +
      Matrix.pauliYFin * ρ * Matrix.pauliYFin +
      Matrix.pauliZFin ℂ * ρ * Matrix.pauliZFin ℂ)

/-- Every single-qubit Pauli matrix is Hermitian. -/
lemma pauliMatrix_isHermitian (a : Fin 4) : (pauliMatrix a).IsHermitian := by
  fin_cases a
  · exact isHermitian_one
  · exact Matrix.isHermitian_pauliXFin ℂ
  · exact Matrix.isHermitian_pauliYFin
  · exact Matrix.isHermitian_pauliZFin ℂ

/-- Every single-qubit Pauli matrix squares to the identity. -/
lemma pauliMatrix_mul_self (a : Fin 4) : pauliMatrix a * pauliMatrix a = 1 := by
  fin_cases a
  · simp [pauliMatrix]
  · exact Matrix.pauliXFin_mul_pauliXFin ℂ
  · exact Matrix.pauliYFin_mul_pauliYFin
  · exact Matrix.pauliZFin_mul_pauliZFin ℂ

/-- Every single-qubit Pauli matrix is unitary: `σ_aᴴ σ_a = I`. -/
lemma pauliMatrix_conjTranspose_mul_self (a : Fin 4) : (pauliMatrix a)ᴴ * pauliMatrix a = 1 := by
  rw [(pauliMatrix_isHermitian a).eq, pauliMatrix_mul_self]

/-- The per-Pauli weights are nonnegative for `p ∈ [0, 1/3]`. -/
lemma pauliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) (a : Fin 4) :
    0 ≤ pauliWeight p a := by
  fin_cases a <;> dsimp [pauliWeight] <;> linarith

/-- The four per-Pauli weights sum to `1`. -/
lemma sum_pauliWeight (p : ℝ) : ∑ a : Fin 4, pauliWeight p a = 1 := by
  rw [Fin.sum_univ_four]
  simp only [pauliWeight]
  ring

/-- The identity Pauli weight is `1 - 3p`. -/
lemma pauliWeight_zero (p : ℝ) : pauliWeight p 0 = 1 - 3 * p := by rfl

/-- Each non-identity Pauli weight is `p`. -/
lemma pauliWeight_of_ne_zero (p : ℝ) {a : Fin 4} (ha : a ≠ 0) : pauliWeight p a = p := by
  fin_cases a
  · exact absurd rfl ha
  · rfl
  · rfl
  · rfl

/-- Hilbert–Schmidt orthogonality of single-qubit Pauli matrices:
`Tr(σ_a σ_b) = 2 δ_{a, b}`. -/
lemma trace_pauliMatrix_mul (a b : Fin 4) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliMatrix, Matrix.pauliXFin_apply, Matrix.pauliYFin_apply, Matrix.pauliZFin_apply,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Expression of `𝒟_p(ρ)` as the weighted sum over `Fin 4` of Pauli conjugations. -/
lemma depolarizingChannel_eq_sum (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ρ =
      ∑ a : Fin 4, ((pauliWeight p a : ℝ) : ℂ) • (pauliMatrix a * ρ * (pauliMatrix a)ᴴ) := by
  rw [Fin.sum_univ_four]
  simp only [depolarizingChannel, pauliWeight, pauliMatrix, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, (Matrix.isHermitian_pauliXFin ℂ).eq, Matrix.isHermitian_pauliYFin.eq,
    (Matrix.isHermitian_pauliZFin ℂ).eq, smul_add, add_assoc]

/-- **Proposition 1 (`prop:affine`)**: For every `2 × 2` complex matrix `T`,
`𝒟_p(T) = (1 - 4p) T + 2p Tr(T) I`. -/
theorem depolarizingChannel_eq_affine (p : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p T =
      ((1 - 4 * p : ℝ) : ℂ) • T +
        ((2 * p : ℝ) : ℂ) • (T.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolarizingChannel, Matrix.pauliXFin_apply, Matrix.pauliYFin_apply,
      Matrix.pauliZFin_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- Additivity of `𝒟_p`. -/
lemma depolarizingChannel_add (p : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p (A + B) = depolarizingChannel p A + depolarizingChannel p B := by
  simp only [depolarizingChannel_eq_affine, trace_add, smul_add, add_smul]
  abel

/-- Complex linearity (scalar multiplication) of `𝒟_p`. -/
lemma depolarizingChannel_smul (p : ℝ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p (c • A) = c • depolarizingChannel p A := by
  ext i j
  rw [depolarizingChannel_eq_affine, depolarizingChannel_eq_affine, trace_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Trace preservation of `𝒟_p`. -/
lemma trace_depolarizingChannel (p : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolarizingChannel p T).trace = T.trace := by
  rw [depolarizingChannel_eq_affine, trace_add, trace_smul, trace_smul, trace_smul, trace_one,
    Fintype.card_fin]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- **Proposition 2, part 1 (`prop:composition`)**: The depolarizing family is a semigroup under
composition: `𝒟_q ∘ 𝒟_p = 𝒟_{p + q - 4pq}`. -/
theorem depolarizingChannel_comp (p q : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel q (depolarizingChannel p T) =
      depolarizingChannel (p + q - 4 * p * q) T := by
  ext i j
  rw [depolarizingChannel_eq_affine q, trace_depolarizingChannel, depolarizingChannel_eq_affine p,
    depolarizingChannel_eq_affine (p + q - 4 * p * q)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Proposition 2, part 2 (explicit formula, `prop:composition`)**: For `p₁ < 1/4` and
`p₁ ≤ p₂ ≤ 1/4`, `q = (p₂ - p₁) / (1 - 4 p₁)` lies in `[0, 1/4]` and satisfies
`𝒟_{p₂} = 𝒟_q ∘ 𝒟_{p₁}`. -/
theorem depolarizingChannel_factor_explicit {p₁ p₂ : ℝ} (h12 : p₁ ≤ p₂)
    (hp₁' : p₁ < 1 / 4) (hp₂ : p₂ ≤ 1 / 4) :
    let q := (p₂ - p₁) / (1 - 4 * p₁)
    q ∈ Set.Icc (0 : ℝ) (1 / 4) ∧
      ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
        depolarizingChannel p₂ T = depolarizingChannel q (depolarizingChannel p₁ T) := by
  intro q
  have hden : 0 < 1 - 4 * p₁ := by linarith
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hden.le
  have hq1 : q ≤ 1 / 4 := (div_le_iff₀ hden).2 (by linarith)
  refine ⟨⟨hq0, hq1⟩, fun T ↦ ?_⟩
  rw [depolarizingChannel_comp]
  congr 1
  have hparam : p₁ + q - 4 * p₁ * q = p₂ := by
    dsimp only [q]
    have hmul : (p₁ + (p₂ - p₁) / (1 - 4 * p₁) - 4 * p₁ * ((p₂ - p₁) / (1 - 4 * p₁))) *
        (1 - 4 * p₁) = p₂ * (1 - 4 * p₁) := by
      have hne : 1 - 4 * p₁ ≠ 0 := hden.ne'
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hne, mul_assoc, div_mul_cancel₀ _ hne]
      ring
    exact mul_right_cancel₀ hden.ne' hmul
  exact hparam.symm

/-- **Proposition 2, part 2 (full `p₁ ≤ p₂ ≤ 1/4` range, `prop:composition`)**: For all
`p₁ ≤ p₂ ≤ 1/4`, there exists `q ∈ [0, 1/4]` with `𝒟_{p₂} = 𝒟_q ∘ 𝒟_{p₁}`. -/
theorem depolarizingChannel_factor_of_le {p₁ p₂ : ℝ} (h12 : p₁ ≤ p₂)
    (hp₂ : p₂ ≤ 1 / 4) :
    ∃ q ∈ Set.Icc (0 : ℝ) (1 / 4),
      ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
        depolarizingChannel p₂ T = depolarizingChannel q (depolarizingChannel p₁ T) := by
  by_cases hlt : p₁ < 1 / 4
  · exact ⟨(p₂ - p₁) / (1 - 4 * p₁), depolarizingChannel_factor_explicit h12 hlt hp₂⟩
  · have heq1 : p₁ = 1 / 4 := le_antisymm (h12.trans hp₂) (not_lt.mp hlt)
    have heq2 : p₂ = 1 / 4 := le_antisymm hp₂ (heq1 ▸ h12)
    refine ⟨0, ⟨le_rfl, by norm_num⟩, fun T ↦ ?_⟩
    rw [depolarizingChannel_comp, heq1, heq2]
    congr 1
    norm_num

/-! ### `n`-fold tensor power of the depolarizing channel -/

/-- The `n`-qubit Pauli tensor product `⨂_{t} σ_{a(t)}` on `Fin n → Fin 2`. -/
def pauliTensor {n : ℕ} (a : Fin n → Fin 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ∏ t : Fin n, pauliMatrix (a t) (x t) (y t)

/-- Entrywise evaluation of `pauliTensor`. -/
lemma pauliTensor_apply {n : ℕ} (a : Fin n → Fin 4) (x y : Fin n → Fin 2) :
    pauliTensor a x y = ∏ t : Fin n, pauliMatrix (a t) (x t) (y t) := by
  rw [pauliTensor, of_apply]

/-- Every `n`-qubit Pauli tensor product is Hermitian. -/
lemma pauliTensor_isHermitian {n : ℕ} (a : Fin n → Fin 4) : (pauliTensor a).IsHermitian := by
  ext x y
  rw [conjTranspose_apply, pauliTensor_apply, pauliTensor_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have h := congr_fun (congr_fun (pauliMatrix_isHermitian (a t)).eq (x t)) (y t)
  simpa [conjTranspose_apply, Complex.star_def] using h

/-- Every `n`-qubit Pauli tensor product squares to the identity. -/
lemma pauliTensor_mul_self {n : ℕ} (a : Fin n → Fin 4) : pauliTensor a * pauliTensor a = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  have hprod :
      ∑ z : Fin n → Fin 2,
          (∏ t : Fin n, pauliMatrix (a t) (x t) (z t)) *
          (∏ t : Fin n, pauliMatrix (a t) (z t) (y t)) =
        ∏ t : Fin n, ∑ b : Fin 2, pauliMatrix (a t) (x t) b * pauliMatrix (a t) b (y t) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun t b ↦ pauliMatrix (a t) (x t) b * pauliMatrix (a t) b (y t)).symm
  calc
    ∑ z : Fin n → Fin 2, pauliTensor a x z * pauliTensor a z y
        = ∏ t : Fin n, (pauliMatrix (a t) * pauliMatrix (a t)) (x t) (y t) := by
          simpa only [pauliTensor_apply, Matrix.mul_apply] using hprod
    _ = ∏ t : Fin n, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x t) (y t) := by
          simp_rw [pauliMatrix_mul_self]
    _ = (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) x y := by
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [one_apply_ne hxy]
            obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
              by_contra h
              push Not at h
              exact hxy (funext h)
            exact Finset.prod_eq_zero (Finset.mem_univ t) (one_apply_ne ht)

/-- Every `n`-qubit Pauli tensor product is unitary: `(⨂ σ_{a(t)})ᴴ (⨂ σ_{a(t)}) = I`. -/
lemma pauliTensor_conjTranspose_mul_self {n : ℕ} (a : Fin n → Fin 4) :
    (pauliTensor a)ᴴ * pauliTensor a = 1 := by
  rw [(pauliTensor_isHermitian a).eq, pauliTensor_mul_self]

/-- The `n`-fold tensor power `𝒟_p^{⊗ n}` of the qubit depolarizing channel. -/
def depolarizingPower (n : ℕ) (p : ℝ) (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ a : Fin n → Fin 4,
    ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) • (pauliTensor a * ρ * (pauliTensor a)ᴴ)

/-- The stabilized channel `id_κ ⊗ 𝒟_p^{⊗ n}` acting on `κ × (Fin n → Fin 2)`. -/
def idTensorDepolarizingPower (κ : Type*) [Fintype κ] [DecidableEq κ] (n : ℕ) (p : ℝ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) :
    Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ :=
  ∑ a : Fin n → Fin 4,
    ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) •
      (((1 : Matrix κ κ ℂ) ⊗ₖ pauliTensor a) * Ω * ((1 : Matrix κ κ ℂ) ⊗ₖ pauliTensor a)ᴴ)

/-- Kraus operator `K_a(p)` for `𝒟_p^{⊗ n}` when `p ∈ [0, 1/3]`. -/
noncomputable def depolarizingPowerKraus (n : ℕ) (p : ℝ) (a : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((Real.sqrt (∏ t : Fin n, pauliWeight p (a t)) : ℝ) : ℂ) • pauliTensor a

/-- Completeness relation `∑_a K_a(p)ᴴ K_a(p) = I` for the Kraus operators of `𝒟_p^{⊗ n}`. -/
lemma depolarizingPowerKraus_sum_eq_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    ∑ a : Fin n → Fin 4, (depolarizingPowerKraus n p a)ᴴ * depolarizingPowerKraus n p a = 1 := by
  have hterm (a : Fin n → Fin 4) :
      (depolarizingPowerKraus n p a)ᴴ * depolarizingPowerKraus n p a =
        ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) •
          (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
    have hw : 0 ≤ ∏ t : Fin n, pauliWeight p (a t) :=
      Finset.prod_nonneg fun t _ ↦ pauliWeight_nonneg hp0 hp1 (a t)
    dsimp only [depolarizingPowerKraus]
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
      mul_smul_comm, smul_smul, pauliTensor_conjTranspose_mul_self]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hw
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum : ∑ a : Fin n → Fin 4, ∏ t : Fin n, pauliWeight p (a t) = 1 := by
    rw [← Fintype.prod_sum]
    simp [sum_pauliWeight]
  rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- Kraus form of `𝒟_p^{⊗ n}` for `p ∈ [0, 1/3]`. -/
lemma depolarizingPower_eq_kraus {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    depolarizingPower n p ρ =
      ∑ a : Fin n → Fin 4,
        depolarizingPowerKraus n p a * ρ * (depolarizingPowerKraus n p a)ᴴ := by
  dsimp only [depolarizingPower]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : 0 ≤ ∏ t : Fin n, pauliWeight p (a t) :=
    Finset.prod_nonneg fun t _ ↦ pauliWeight_nonneg hp0 hp1 (a t)
  dsimp only [depolarizingPowerKraus]
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  exact_mod_cast (Real.mul_self_sqrt hw).symm

/-- Kraus form of `id_κ ⊗ 𝒟_p^{⊗ n}` for `p ∈ [0, 1/3]`. -/
lemma idTensorDepolarizingPower_eq_kraus {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) :
    idTensorDepolarizingPower κ n p Ω =
      ∑ a : Fin n → Fin 4,
        ((1 : Matrix κ κ ℂ) ⊗ₖ depolarizingPowerKraus n p a) * Ω *
          ((1 : Matrix κ κ ℂ) ⊗ₖ depolarizingPowerKraus n p a)ᴴ := by
  dsimp only [idTensorDepolarizingPower]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hw : 0 ≤ ∏ t : Fin n, pauliWeight p (a t) :=
    Finset.prod_nonneg fun t _ ↦ pauliWeight_nonneg hp0 hp1 (a t)
  have hk_smul :
      (1 : Matrix κ κ ℂ) ⊗ₖ depolarizingPowerKraus n p a =
        ((Real.sqrt (∏ t : Fin n, pauliWeight p (a t)) : ℝ) : ℂ) •
          ((1 : Matrix κ κ ℂ) ⊗ₖ pauliTensor a) := by
    ext ⟨r, x⟩ ⟨c, y⟩
    simp only [depolarizingPowerKraus, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hk_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  exact_mod_cast (Real.mul_self_sqrt hw).symm

/-- Completeness relation for the stabilized Kraus operators `I_κ ⊗ K_a(p)`. -/
lemma idTensorDepolarizingPowerKraus_sum_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3) :
    ∑ a : Fin n → Fin 4,
        ((1 : Matrix κ κ ℂ) ⊗ₖ depolarizingPowerKraus n p a)ᴴ *
          ((1 : Matrix κ κ ℂ) ⊗ₖ depolarizingPowerKraus n p a) = 1 := by
  simp_rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← one_kronecker_sum, depolarizingPowerKraus_sum_eq_one hp0 hp1, one_kronecker_one]

/-- Additivity of `𝒟_p^{⊗ n}`. -/
lemma depolarizingPower_add (n : ℕ) (p : ℝ)
    (A B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    depolarizingPower n p (A + B) = depolarizingPower n p A + depolarizingPower n p B := by
  simp only [depolarizingPower, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `𝒟_p^{⊗ n}`. -/
lemma depolarizingPower_smul (n : ℕ) (p : ℝ) (c : ℂ)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    depolarizingPower n p (c • A) = c • depolarizingPower n p A := by
  simp only [depolarizingPower, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _

/-- Finite-sum linearity of `𝒟_p^{⊗ n}`. -/
lemma depolarizingPower_sum {α : Type*} (s : Finset α) (n : ℕ) (p : ℝ)
    (A : α → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    depolarizingPower n p (∑ i ∈ s, A i) = ∑ i ∈ s, depolarizingPower n p (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [depolarizingPower]
  | insert x s hx ih => simp [Finset.sum_insert hx, depolarizingPower_add, ih]

/-- Product-matrix action of `𝒟_p^{⊗ n}`: on a tensor product `⨂_t A_t`, `𝒟_p^{⊗ n}` acts
factorwise as `⨂_t 𝒟_p(A_t)`. -/
theorem depolarizingPower_tensorProd (n : ℕ) (p : ℝ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingPower n p (Matrix.of fun x y ↦ ∏ t : Fin n, A t (x t) (y t)) =
      Matrix.of fun x y ↦ ∏ t : Fin n, depolarizingChannel p (A t) (x t) (y t) := by
  ext x y
  simp only [depolarizingPower, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply]
  have hmul (a : Fin n → Fin 4) :
      (pauliTensor a * Matrix.of (fun u v : Fin n → Fin 2 ↦ ∏ t, A t (u t) (v t)) *
          (pauliTensor a)ᴴ) x y =
        ∏ t : Fin n, (pauliMatrix (a t) * A t * (pauliMatrix (a t))ᴴ) (x t) (y t) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, conjTranspose_apply, pauliTensor_apply, of_apply,
      Complex.star_def, map_prod]
    have hinner (z : Fin n → Fin 2) :
        (∑ w : Fin n → Fin 2, (∏ t, pauliMatrix (a t) (x t) (w t)) * ∏ t, A t (w t) (z t)) *
            ∏ t, (starRingEnd ℂ) (pauliMatrix (a t) (y t) (z t)) =
          ∏ t : Fin n,
            (∑ w : Fin 2, pauliMatrix (a t) (x t) w * A t w (z t)) *
              (starRingEnd ℂ) (pauliMatrix (a t) (y t) (z t)) := by
      have h1 :
          (∑ w : Fin n → Fin 2, (∏ t, pauliMatrix (a t) (x t) (w t)) * ∏ t, A t (w t) (z t)) =
            ∏ t : Fin n, ∑ w : Fin 2, pauliMatrix (a t) (x t) w * A t w (z t) := by
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun t w ↦ pauliMatrix (a t) (x t) w * A t w (z t)).symm
      rw [h1, ← Finset.prod_mul_distrib]
    simp_rw [hinner]
    have hps2 :
        (∑ z : Fin n → Fin 2, ∏ t : Fin n,
            (∑ w : Fin 2, pauliMatrix (a t) (x t) w * A t w (z t)) *
              (starRingEnd ℂ) (pauliMatrix (a t) (y t) (z t))) =
          ∏ t : Fin n, ∑ b : Fin 2,
            (∑ w : Fin 2, pauliMatrix (a t) (x t) w * A t w b) *
              (starRingEnd ℂ) (pauliMatrix (a t) (y t) b) :=
      (Fintype.prod_sum fun t b ↦
        (∑ w : Fin 2, pauliMatrix (a t) (x t) w * A t w b) *
          (starRingEnd ℂ) (pauliMatrix (a t) (y t) b)).symm
    exact hps2
  simp_rw [hmul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have hps :
      (∑ a : Fin n → Fin 4,
          ∏ t : Fin n, ((pauliWeight p (a t) : ℝ) : ℂ) *
            (pauliMatrix (a t) * A t * (pauliMatrix (a t))ᴴ) (x t) (y t)) =
        ∏ t : Fin n, ∑ b : Fin 4, ((pauliWeight p b : ℝ) : ℂ) *
          (pauliMatrix b * A t * (pauliMatrix b)ᴴ) (x t) (y t) :=
    (Fintype.prod_sum fun t b ↦ ((pauliWeight p b : ℝ) : ℂ) *
      (pauliMatrix b * A t * (pauliMatrix b)ᴴ) (x t) (y t)).symm
  rw [hps]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [depolarizingChannel_eq_sum]
  simp [Matrix.sum_apply]

/-- Semigroup composition for the `n`-fold tensor power
`𝒟_q^{⊗ n} ∘ 𝒟_p^{⊗ n} = 𝒟_{p + q - 4pq}^{⊗ n}`. -/
theorem depolarizingPower_comp (n : ℕ) (p q : ℝ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    depolarizingPower n q (depolarizingPower n p ρ) =
      depolarizingPower n (p + q - 4 * p * q) ρ := by
  have hbasis (u v : Fin n → Fin 2) :
      Matrix.single u v (1 : ℂ) =
        Matrix.of fun x y ↦ ∏ t : Fin n, Matrix.single (u t) (v t) (1 : ℂ) (x t) (y t) := by
    ext x y
    simp only [of_apply, Matrix.single_apply]
    by_cases h : u = x ∧ v = y
    · rcases h with ⟨rfl, rfl⟩
      simp
    · rw [ite_eq_right h]
      have hex : ∃ t, ¬(u t = x t ∧ v t = y t) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun t ↦ (hall t).1, funext fun t ↦ (hall t).2⟩
      obtain ⟨t, ht⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm
  have hsingle (u v : Fin n → Fin 2) :
      depolarizingPower n q (depolarizingPower n p (Matrix.single u v 1)) =
        depolarizingPower n (p + q - 4 * p * q) (Matrix.single u v 1) := by
    rw [hbasis u v, depolarizingPower_tensorProd, depolarizingPower_tensorProd,
      depolarizingPower_tensorProd]
    ext x y
    simp only [of_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [depolarizingChannel_comp]
  have hdecomp : ρ = ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2, ρ u v • Matrix.single u v 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro u _ hu
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
    · intro h; exact absurd (Finset.mem_univ x) h
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [depolarizingPower_sum, depolarizingPower_smul, hsingle]

/-- Blockwise action of `id_κ ⊗ 𝒟_p^{⊗ n}`. -/
lemma idTensorDepolarizingPower_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) (p : ℝ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ)
    (r c : κ) (x y : Fin n → Fin 2) :
    idTensorDepolarizingPower κ n p Ω (r, x) (c, y) =
      depolarizingPower n p (Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v))) x y := by
  simp only [idTensorDepolarizingPower, depolarizingPower, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hrow (c' : κ) (z : Fin n → Fin 2) :
      ((1 : Matrix κ κ ℂ) ⊗ₖ pauliTensor a * Ω) (r, x) (c', z) =
        ∑ w : Fin n → Fin 2, pauliTensor a x w * Ω (r, w) (c', z) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [kroneckerMap_apply]
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun w _ ↦ by
        simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr')]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [Finset.sum_eq_single c]
  · simp_rw [hrow c]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_eq,
      one_mul, conjTranspose_apply]
    rfl
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun z _ ↦ by
      rw [conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply_ne hc'.symm, zero_mul,
        star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- Semigroup composition for the stabilized channel `id_κ ⊗ 𝒟_p^{⊗ n}`. -/
lemma idTensorDepolarizingPower_comp {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ) (p q : ℝ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) :
    idTensorDepolarizingPower κ n q (idTensorDepolarizingPower κ n p Ω) =
      idTensorDepolarizingPower κ n (p + q - 4 * p * q) Ω := by
  ext ⟨r, x⟩ ⟨c, y⟩
  rw [idTensorDepolarizingPower_apply, idTensorDepolarizingPower_apply]
  have hsub :
      (idTensorDepolarizingPower κ n p Ω).submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v)) =
        depolarizingPower n p (Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v))) := by
    ext u v
    exact idTensorDepolarizingPower_apply n p Ω r c u v
  rw [hsub, depolarizingPower_comp]

/-- Partial trace over the reference commutes with `id_κ ⊗ 𝒟_p^{⊗ n}`. -/
lemma partialTraceLeft_idTensorDepolarizingPower {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (p : ℝ) (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) :
    Cslib.Quantum.partialTraceLeft (idTensorDepolarizingPower κ n p Ω) =
      depolarizingPower n p (Cslib.Quantum.partialTraceLeft Ω) := by
  ext x y
  rw [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.partialTraceLeft_eq_sum_submatrix,
    depolarizingPower_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ idTensorDepolarizingPower_apply n p Ω r r x y

/-- Complete positivity of `𝒟_p^{⊗ n}` for `p ∈ [0, 1/3]`. -/
lemma posSemidef_depolarizingPower {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (depolarizingPower n p ρ).PosSemidef := by
  rw [depolarizingPower_eq_kraus hp0 hp1]
  exact posSemidef_finset_sum _ _ fun a _ ↦
    hρ.mul_mul_conjTranspose_same (depolarizingPowerKraus n p a)

/-- Positivity preservation of `id_κ ⊗ 𝒟_p^{⊗ n}` for `p ∈ [0, 1/3]`. -/
lemma posSemidef_idTensorDepolarizingPower {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ} (hΩ : Ω.PosSemidef) :
    (idTensorDepolarizingPower κ n p Ω).PosSemidef := by
  rw [idTensorDepolarizingPower_eq_kraus hp0 hp1]
  exact posSemidef_finset_sum _ _ fun a _ ↦
    hΩ.mul_mul_conjTranspose_same ((1 : Matrix κ κ ℂ) ⊗ₖ depolarizingPowerKraus n p a)

/-- Trace preservation of `𝒟_p^{⊗ n}`. -/
lemma trace_depolarizingPower {n : ℕ} (p : ℝ)
    (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    (depolarizingPower n p ρ).trace = ρ.trace := by
  simp only [depolarizingPower, trace_sum, trace_smul, smul_eq_mul]
  have htr (a : Fin n → Fin 4) : (pauliTensor a * ρ * (pauliTensor a)ᴴ).trace = ρ.trace := by
    rw [trace_mul_cycle, pauliTensor_conjTranspose_mul_self, Matrix.one_mul]
  simp_rw [htr, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hsum : ∑ a : Fin n → Fin 4, ∏ t : Fin n, pauliWeight p (a t) = 1 := by
    rw [← Fintype.prod_sum]
    simp [sum_pauliWeight]
  rw [hsum, Complex.ofReal_one, one_mul]

/-- Trace preservation of `id_κ ⊗ 𝒟_p^{⊗ n}`. -/
lemma trace_idTensorDepolarizingPower {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (p : ℝ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) :
    (idTensorDepolarizingPower κ n p Ω).trace = Ω.trace := by
  rw [← Cslib.Quantum.trace_partialTraceLeft, partialTraceLeft_idTensorDepolarizingPower,
    trace_depolarizingPower, Cslib.Quantum.trace_partialTraceLeft]

/-- `𝒟_p^{⊗ n}` maps density matrices to density matrices for `p ∈ [0, 1/3]`. -/
lemma isDensityMatrix_depolarizingPower {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (depolarizingPower n p ρ) :=
  ⟨posSemidef_depolarizingPower hp0 hp1 hρ.posSemidef,
    (trace_depolarizingPower p ρ).trans hρ.trace_eq_one⟩

/-- `id_κ ⊗ 𝒟_p^{⊗ n}` maps density matrices to density matrices for `p ∈ [0, 1/3]`. -/
lemma isDensityMatrix_idTensorDepolarizingPower {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ}
    (hΩ : Cslib.Quantum.IsDensityMatrix Ω) :
    Cslib.Quantum.IsDensityMatrix (idTensorDepolarizingPower κ n p Ω) :=
  ⟨posSemidef_idTensorDepolarizingPower hp0 hp1 hΩ.posSemidef,
    (trace_idTensorDepolarizingPower p Ω).trans hΩ.trace_eq_one⟩

/-- Unitality of `𝒟_p^{⊗ n}`: `𝒟_p^{⊗ n}(I) = I`. -/
lemma depolarizingPower_one (n : ℕ) (p : ℝ) :
    depolarizingPower n p (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) = 1 := by
  simp only [depolarizingPower, Matrix.mul_one]
  have hterm (a : Fin n → Fin 4) : pauliTensor a * (pauliTensor a)ᴴ = 1 := by
    rw [(pauliTensor_isHermitian a).eq, pauliTensor_mul_self]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum : ∑ a : Fin n → Fin 4, ∏ t : Fin n, pauliWeight p (a t) = 1 := by
    rw [← Fintype.prod_sum]
    simp [sum_pauliWeight]
  rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- Single-qubit specialization of `depolarizingPower` indexed by `Fin 4`. -/
lemma depolarizingPower_one_eq_sum_fin4 (p : ℝ)
    (ρ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) :
    depolarizingPower 1 p ρ =
      ∑ a : Fin 4, ((pauliWeight p a : ℝ) : ℂ) •
        (pauliTensor (fun _ ↦ a) * ρ * (pauliTensor (fun _ ↦ a))ᴴ) := by
  dsimp only [depolarizingPower]
  let f4 : (Fin 1 → Fin 4) ≃ Fin 4 := Equiv.funUnique (Fin 1) (Fin 4)
  rw [← Equiv.sum_comp f4.symm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hf : f4.symm a = fun _ : Fin 1 ↦ a := rfl
  simp [hf]

private lemma continuous_pauliWeight (a : Fin 4) : Continuous (fun p : ℝ ↦ pauliWeight p a) := by
  fin_cases a <;> dsimp [pauliWeight] <;> fun_prop

private lemma continuous_sum_pauliWeight_smul {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [Module ℂ E] [ContinuousSMul ℂ E] (n : ℕ) (f : (Fin n → Fin 4) → E) :
    Continuous (fun p : ℝ ↦ ∑ a : Fin n → Fin 4,
      ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) • f a) := by
  have hterm (a : Fin n → Fin 4) :
      Continuous (fun p : ℝ ↦ ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) • f a) := by
    have hrec : ∀ s : Finset (Fin n),
        Continuous (fun p : ℝ ↦ ∏ t ∈ s, pauliWeight p (a t)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert t s ht ih =>
        have hmul : Continuous (fun p : ℝ ↦ pauliWeight p (a t) * ∏ i ∈ s, pauliWeight p (a i)) :=
          (continuous_pauliWeight (a t)).mul ih
        simpa [Finset.prod_insert ht] using hmul
    exact (Complex.continuous_ofReal.comp (hrec Finset.univ)).smul continuous_const
  have hsum : ∀ s : Finset (Fin n → Fin 4),
      Continuous (fun p : ℝ ↦ ∑ a ∈ s,
        ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) • f a) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hadd : Continuous (fun p : ℝ ↦
          ((∏ t : Fin n, pauliWeight p (a t) : ℝ) : ℂ) • f a +
          ∑ x ∈ s, ((∏ t : Fin n, pauliWeight p (x t) : ℝ) : ℂ) • f x) :=
        (hterm a).add ih
      simpa [Finset.sum_insert ha] using hadd
  exact hsum Finset.univ

/-- Continuity of `p ↦ 𝒟_p^{⊗ n}(ρ)` for fixed `ρ`. -/
lemma continuous_depolarizingPower (n : ℕ) (ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    Continuous (fun p : ℝ ↦ depolarizingPower n p ρ) :=
  continuous_sum_pauliWeight_smul n fun a ↦ pauliTensor a * ρ * (pauliTensor a)ᴴ

/-- Continuity of `p ↦ (id_κ ⊗ 𝒟_p^{⊗ n})(Ω)` for fixed `Ω`. -/
lemma continuous_idTensorDepolarizingPower {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (Ω : Matrix (κ × (Fin n → Fin 2)) (κ × (Fin n → Fin 2)) ℂ) :
    Continuous (fun p : ℝ ↦ idTensorDepolarizingPower κ n p Ω) :=
  continuous_sum_pauliWeight_smul n fun a ↦
    ((1 : Matrix κ κ ℂ) ⊗ₖ pauliTensor a) * Ω * ((1 : Matrix κ κ ℂ) ⊗ₖ pauliTensor a)ᴴ

end Papers.arxiv_2608_15870
