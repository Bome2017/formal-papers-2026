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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dicke Basis and Symmetric-Power Matrices

This module builds the symmetric-subspace foundations for Appendix E of arXiv:2608.15870:

- Hamming weight and coordinate-permutation matrices `permMatrix σ` on `(ℂ²)^{⊗ n}`.
- The normalized Dicke basis `|D^n_k⟩` and its isometric embedding `dickeIso n`.
- The symmetric-power representation matrix `symPowerMatrix d T = (dickeIso d)ᴴ T^{⊗ d} dickeIso d`
  and its exact entry formula `symPowerMatrix_apply_eq` (Lemma E4, first part).
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix

/-! ### Hamming weight and permutation matrices -/

/-- The Hamming weight (number of `1` entries) of a bitstring `x : Fin n → Fin 2`. -/
def hammingWeight {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ x t = 1).card

/-- The Hamming weight of an `n`-bit string is at most `n`. -/
lemma hammingWeight_le {n : ℕ} (x : Fin n → Fin 2) : hammingWeight x ≤ n := by
  simpa [hammingWeight] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun t ↦ x t = 1)

/-- Recursive decomposition of Hamming weight by separating the last bit. -/
lemma hammingWeight_snoc {d : ℕ} (x : Fin (d + 1) → Fin 2) :
    hammingWeight x = hammingWeight (Fin.init x) + if x (Fin.last d) = 1 then 1 else 0 := by
  have hboole {m : ℕ} (y : Fin m → Fin 2) :
      hammingWeight y = ∑ t : Fin m, if y t = 1 then 1 else 0 := by
    simp [hammingWeight]
  rw [hboole x, hboole (Fin.init x), Fin.sum_univ_castSucc]
  rfl

/-- Permuting coordinates preserves Hamming weight. -/
lemma hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun t _ ↦ σ t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht ⊢
    exact ht
  · intro a _ b _ h
    exact σ.injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨σ.symm t, by simp [ht], by simp⟩

/-- Two bitstrings of the same Hamming weight differ by a coordinate permutation. -/
lemma exists_perm_of_hammingWeight_eq {n : ℕ} {x y : Fin n → Fin 2}
    (h : hammingWeight x = hammingWeight y) :
    ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ := by
  let S₁ : Finset (Fin n) := Finset.univ.filter fun t ↦ x t = 1
  let T₁ : Finset (Fin n) := Finset.univ.filter fun t ↦ y t = 1
  let S₀ : Finset (Fin n) := Finset.univ.filter fun t ↦ x t ≠ 1
  let T₀ : Finset (Fin n) := Finset.univ.filter fun t ↦ y t ≠ 1
  have h1 : Fintype.card { t : Fin n // x t = 1 } = Fintype.card { t : Fin n // y t = 1 } := by
    simpa [Fintype.card_subtype, hammingWeight] using h
  have h0 : Fintype.card { t : Fin n // x t ≠ 1 } = Fintype.card { t : Fin n // y t ≠ 1 } := by
    have hx := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun t ↦ x t = 1)
    have hy := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun t ↦ y t = 1)
    have hEq : (Finset.univ.filter fun t : Fin n ↦ x t = 1).card =
        (Finset.univ.filter fun t : Fin n ↦ y t = 1).card := h
    simp only [Fintype.card_subtype, ne_eq]
    omega
  let e₁ : { t : Fin n // x t = 1 } ≃ { t : Fin n // y t = 1 } := Fintype.equivOfCardEq h1
  let e₀ : { t : Fin n // x t ≠ 1 } ≃ { t : Fin n // y t ≠ 1 } := Fintype.equivOfCardEq h0
  let eSumX : Fin n ≃ { t : Fin n // x t = 1 } ⊕ { t : Fin n // x t ≠ 1 } :=
    (Equiv.sumCompl (fun t : Fin n ↦ x t = 1)).symm
  let eSumY : Fin n ≃ { t : Fin n // y t = 1 } ⊕ { t : Fin n // y t ≠ 1 } :=
    (Equiv.sumCompl (fun t : Fin n ↦ y t = 1)).symm
  let σ : Equiv.Perm (Fin n) := (eSumX.trans (Equiv.sumCongr e₁ e₀)).trans eSumY.symm
  refine ⟨σ, funext fun t ↦ ?_⟩
  by_cases ht : x t = 1
  · have hσ : σ t = (e₁ ⟨t, ht⟩).1 := by
      simp [σ, eSumX, eSumY, ht]
    rw [Function.comp_apply, hσ, ht, (e₁ ⟨t, ht⟩).2]
  · have hx0 : x t = 0 := by
      have hfin := (x t).2
      omega
    have hσ : σ t = (e₀ ⟨t, ht⟩).1 := by
      simp [σ, eSumX, eSumY, ht]
    have hy0 : y (σ t) = 0 := by
      have hne : y (σ t) ≠ 1 := hσ ▸ (e₀ ⟨t, ht⟩).2
      have hfin := (y (σ t)).2
      omega
    rw [Function.comp_apply, hx0, hy0]

/-- The number of `n`-bit strings of Hamming weight `k` equals `C(n, k)`. -/
lemma card_hammingWeight (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Fin 2 ↦ hammingWeight x = k).card = Nat.choose n k := by
  have hbij :
      (Finset.univ.filter fun x : Fin n → Fin 2 ↦ hammingWeight x = k).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun t : Fin n ↦ x t = 1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x₁ _ x₂ _ heq
      funext t
      have hiff : x₁ t = 1 ↔ x₂ t = 1 := by
        have hmem := Finset.ext_iff.mp heq t
        simpa using hmem
      have h1 := (x₁ t).2
      have h2 := (x₂ t).2
      by_cases hx1 : x₁ t = 1
      · rw [hx1, hiff.mp hx1]
      · have hx2 : x₂ t ≠ 1 := mt hiff.mpr hx1
        have h01 : x₁ t = 0 := by omega
        have h02 : x₂ t = 0 := by omega
        rw [h01, h02]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun t ↦ if t ∈ s then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWeight
        have hf :
            (Finset.univ.filter fun t : Fin n ↦ (if t ∈ s then (1 : Fin 2) else 0) = 1) = s := by
          ext t
          simp
        rw [hf, hs.2]
      · ext t
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The coordinate-permutation matrix `P_σ` on `(ℂ²)^{⊗ n}` matching `TauCeti.permTensorAction`:
`P_σ |y⟩ = |y ∘ σ⁻¹⟩`. -/
def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ if x = y ∘ σ.symm then 1 else 0

/-- Entry evaluation of `permMatrix`. -/
lemma permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → Fin 2) :
    permMatrix σ x y = if x = y ∘ σ.symm then 1 else 0 := by
  rw [permMatrix, of_apply]

/-- `permMatrix 1 = 1`. -/
lemma permMatrix_one (n : ℕ) : permMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  have h1 : y ∘ (1 : Equiv.Perm (Fin n)).symm = y := by
    funext i; rfl
  simp [permMatrix_apply, Matrix.one_apply, h1]

/-- Multiplicativity `P_σ P_τ = P_{σ τ}`. -/
lemma permMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permMatrix σ * permMatrix τ = permMatrix (σ * τ) := by
  ext x z
  rw [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · have hleft : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
    have hright : (x ∘ σ = z ∘ τ.symm) ↔ (x = z ∘ (σ * τ).symm) := by
      have hsymm (a : Fin n) : (σ * τ).symm a = τ.symm (σ.symm a) := rfl
      constructor
      · intro h
        funext i
        have hi := congr_fun h (σ.symm i)
        simpa [Function.comp_apply, hsymm] using hi
      · intro h
        funext i
        have hi := congr_fun h (σ i)
        simpa [Function.comp_apply, hsymm] using hi
    rw [permMatrix_apply, permMatrix_apply, ite_eq_left hleft, one_mul]
    by_cases hr : x ∘ σ = z ∘ τ.symm
    · rw [ite_eq_left hr, ite_eq_left (hright.mp hr)]
    · rw [ite_eq_right hr, ite_eq_right (mt hright.mpr hr)]
  · intro y _ hy
    have hne : x ≠ y ∘ σ.symm := by
      intro h
      apply hy
      funext i
      have hi := congr_fun h (σ i)
      simpa [Function.comp_apply] using hi.symm
    rw [permMatrix_apply, ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugate transpose of `permMatrix σ` is `permMatrix σ⁻¹`. -/
lemma permMatrix_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᴴ = permMatrix σ⁻¹ := by
  ext x y
  simp only [conjTranspose_apply, permMatrix_apply]
  have hiff : (y = x ∘ σ.symm) ↔ (x = y ∘ (σ⁻¹).symm) := by
    constructor
    · intro h
      funext i
      have hi := congr_fun h (σ i)
      simpa [Function.comp_apply, Equiv.Perm.inv_def] using hi.symm
    · intro h
      funext i
      have hi := congr_fun h (σ.symm i)
      simpa [Function.comp_apply, Equiv.Perm.inv_def] using hi.symm
  by_cases h : y = x ∘ σ.symm
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), star_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), star_zero]

/-- Every `permMatrix σ` is unitary: `P_σᴴ P_σ = I`. -/
lemma permMatrix_conjTranspose_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᴴ * permMatrix σ = 1 := by
  rw [permMatrix_conjTranspose, permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Every tensor power `T^{⊗ n}` commutes with every coordinate permutation `P_σ`. -/
lemma commute_kroneckerPower_permMatrix {n : ℕ} (T : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Equiv.Perm (Fin n)) :
    Commute (T.kroneckerPower (Fin n)) (permMatrix σ) := by
  change T.kroneckerPower (Fin n) * permMatrix σ = permMatrix σ * T.kroneckerPower (Fin n)
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (y ∘ σ.symm), Finset.sum_eq_single (x ∘ σ)]
  · simp only [permMatrix_apply, ↓reduceIte, mul_one, Matrix.kroneckerPower_apply]
    have hcomp : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
    rw [ite_eq_left hcomp, one_mul]
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ ↦ by simp [Function.comp_apply]
  · intro z _ hz
    have hne : x ≠ z ∘ σ.symm := by
      intro h
      apply hz
      funext i
      have hi := congr_fun h (σ i)
      simpa [Function.comp_apply] using hi.symm
    simp [permMatrix_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    simp [permMatrix_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Dicke basis and symmetric-power representation -/

/-- The normalized Dicke basis vector `|D^n_k⟩` on `Fin n → Fin 2`. -/
noncomputable def dickeVec (n : ℕ) (k : Fin (n + 1)) : (Fin n → Fin 2) → ℂ :=
  fun x ↦ if hammingWeight x = k.1 then ((Real.sqrt (Nat.choose n k.1 : ℝ) : ℝ) : ℂ)⁻¹ else 0

/-- The isometric embedding `dickeIso n : ℂ^{n+1} → (ℂ²)^{⊗ n}` whose columns are `|D^n_k⟩`. -/
noncomputable def dickeIso (n : ℕ) : Matrix (Fin n → Fin 2) (Fin (n + 1)) ℂ :=
  Matrix.of fun x k ↦ dickeVec n k x

/-- Entry evaluation of `dickeIso`. -/
lemma dickeIso_apply (n : ℕ) (x : Fin n → Fin 2) (k : Fin (n + 1)) :
    dickeIso n x k = dickeVec n k x := by
  rw [dickeIso, of_apply]

/-- Explicit coordinate formula for the normalized Dicke vector `|D^n_k⟩`. -/
lemma dickeVec_apply (n : ℕ) (k : Fin (n + 1)) (x : Fin n → Fin 2) :
    dickeVec n k x =
      if hammingWeight x = k.1 then ((Real.sqrt (Nat.choose n k.1 : ℝ) : ℝ) : ℂ)⁻¹ else 0 := by
  rfl

/-- Dicke vectors are permutation-invariant. -/
lemma dickeVec_comp_perm (n : ℕ) (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (x : Fin n → Fin 2) :
    dickeVec n k (x ∘ σ) = dickeVec n k x := by
  simp [dickeVec, hammingWeight_comp_perm]

/-- `P_σ` fixes every column of `dickeIso n`. -/
lemma permMatrix_mul_dickeIso (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permMatrix σ * dickeIso n = dickeIso n := by
  ext x k
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ)]
  · have hleft : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
    rw [permMatrix_apply, ite_eq_left hleft, one_mul, dickeIso_apply, dickeIso_apply,
      dickeVec_comp_perm]
  · intro y _ hy
    have hne : x ≠ y ∘ σ.symm := by
      intro h
      apply hy
      funext i
      have hi := congr_fun h (σ i)
      simpa [Function.comp_apply] using hi.symm
    simp [permMatrix_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Orthonormality of the Dicke basis: `(dickeIso n)ᴴ * dickeIso n = I_{n+1}`. -/
lemma dickeIso_conjTranspose_mul_self (n : ℕ) : (dickeIso n)ᴴ * dickeIso n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hterm (x : Fin n → Fin 2) :
        (dickeIso n)ᴴ i x * dickeIso n x i =
          if hammingWeight x = i.1 then ((Nat.choose n i.1 : ℝ) : ℂ)⁻¹ else 0 := by
      simp only [conjTranspose_apply, dickeIso_apply, dickeVec]
      by_cases hx : hammingWeight x = i.1
      · rw [ite_eq_left hx, ite_eq_left hx, Complex.star_def, map_inv₀, Complex.conj_ofReal,
          ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      · simp [hx]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, card_hammingWeight]
    have hpos : ((Nat.choose n i.1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp i.2)).ne'
    simpa [Complex.ofReal_natCast] using mul_inv_cancel₀ hpos
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp only [conjTranspose_apply, dickeIso_apply, dickeVec]
    by_cases hx : hammingWeight x = i.1
    · have hx' : hammingWeight x ≠ j.1 := fun h ↦ hij (Fin.ext (hx.symm.trans h))
      rw [ite_eq_left hx, ite_eq_right hx', mul_zero]
    · simp [hx]

/-- Entry evaluation of the symmetric-subspace orthogonal projector `P_{sym, n}`. -/
lemma dickeIso_mul_conjTranspose_apply (n : ℕ) (x y : Fin n → Fin 2) :
    (dickeIso n * (dickeIso n)ᴴ) x y =
      if hammingWeight x = hammingWeight y then
        ((Nat.choose n (hammingWeight x) : ℝ) : ℂ)⁻¹
      else 0 := by
  rw [Matrix.mul_apply]
  let k₀ : Fin (n + 1) := ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩
  rw [Finset.sum_eq_single k₀]
  · simp only [conjTranspose_apply, dickeIso_apply, dickeVec, k₀, ↓reduceIte]
    by_cases hxy : hammingWeight x = hammingWeight y
    · rw [ite_eq_left hxy.symm, ite_eq_left hxy, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, star_zero, mul_zero]
  · intro k _ hk
    have hne : hammingWeight x ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
    simp [dickeIso_apply, dickeVec, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any permutation-invariant vector is fixed by the Dicke projector
`dickeIso n * (dickeIso n)ᴴ`. -/
lemma dickeProj_mulVec_of_perm_invariant {n : ℕ} (v : (Fin n → Fin 2) → ℂ)
    (hv : ∀ σ : Equiv.Perm (Fin n), ∀ x, v (x ∘ σ) = v x) :
    (dickeIso n * (dickeIso n)ᴴ) *ᵥ v = v := by
  ext x
  simp only [mulVec, dotProduct, dickeIso_mul_conjTranspose_apply]
  have hterm (y : Fin n → Fin 2) :
      (if hammingWeight x = hammingWeight y then
          ((Nat.choose n (hammingWeight x) : ℝ) : ℂ)⁻¹ else 0) * v y =
        if hammingWeight y = hammingWeight x then
          ((Nat.choose n (hammingWeight x) : ℝ) : ℂ)⁻¹ * v x else 0 := by
    by_cases hxy : hammingWeight y = hammingWeight x
    · obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq hxy
      rw [ite_eq_left hxy.symm, ite_eq_left hxy, hσ, hv σ x]
    · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, zero_mul]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_hammingWeight]
  have hpos : ((Nat.choose n (hammingWeight x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hammingWeight_le x)).ne'
  rw [← mul_assoc]
  have hcancel : (Nat.choose n (hammingWeight x) : ℂ) *
      ((Nat.choose n (hammingWeight x) : ℝ) : ℂ)⁻¹ = 1 := by
    simpa [Complex.ofReal_natCast] using mul_inv_cancel₀ hpos
  rw [hcancel, one_mul]

/-- The symmetric-power matrix `Sym^d(T)` in the normalized Dicke basis `Fin (d + 1)`. -/
noncomputable def symPowerMatrix (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (dickeIso d)ᴴ * T.kroneckerPower (Fin d) * dickeIso d

/-- `T^{⊗ d}` preserves the symmetric subspace and intertwines `dickeIso d` with
`symPowerMatrix d T`. -/
theorem kroneckerPower_mul_dickeIso (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    T.kroneckerPower (Fin d) * dickeIso d = dickeIso d * symPowerMatrix d T := by
  have hcol (j : Fin (d + 1)) :
      (dickeIso d * (dickeIso d)ᴴ) *ᵥ (fun x ↦ (T.kroneckerPower (Fin d) * dickeIso d) x j) =
        fun x ↦ (T.kroneckerPower (Fin d) * dickeIso d) x j := by
    refine dickeProj_mulVec_of_perm_invariant _ fun σ x ↦ ?_
    have hcomm := congr_fun (congr_fun
      (by
        calc
          permMatrix σ * (T.kroneckerPower (Fin d) * dickeIso d)
              = (permMatrix σ * T.kroneckerPower (Fin d)) * dickeIso d := by rw [Matrix.mul_assoc]
          _ = (T.kroneckerPower (Fin d) * permMatrix σ) * dickeIso d := by
                rw [(commute_kroneckerPower_permMatrix T σ).eq]
          _ = T.kroneckerPower (Fin d) * (permMatrix σ * dickeIso d) := by rw [Matrix.mul_assoc]
          _ = T.kroneckerPower (Fin d) * dickeIso d := by rw [permMatrix_mul_dickeIso]) x) j
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ)] at hcomm
    · have hleft : x = (x ∘ σ) ∘ σ.symm := by funext i; simp
      rw [permMatrix_apply, ite_eq_left hleft, one_mul] at hcomm
      exact hcomm
    · intro y _ hy
      have hne : x ≠ y ∘ σ.symm := by
        intro h
        apply hy
        funext i
        have hi := congr_fun h (σ i)
        simpa [Function.comp_apply] using hi.symm
      simp [permMatrix_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext x j
  have hproj :
      ((dickeIso d * (dickeIso d)ᴴ) * (T.kroneckerPower (Fin d) * dickeIso d)) x j =
        (T.kroneckerPower (Fin d) * dickeIso d) x j := by
    have h := congr_fun (hcol j) x
    simpa [mulVec, dotProduct, Matrix.mul_apply] using h
  simpa [symPowerMatrix, Matrix.mul_assoc] using hproj.symm

/-- `Sym^d(I) = I`. -/
lemma symPowerMatrix_one (d : ℕ) : symPowerMatrix d 1 = 1 := by
  rw [symPowerMatrix, Matrix.kroneckerPower_one, Matrix.mul_one, dickeIso_conjTranspose_mul_self]

/-- Multiplicativity `Sym^d(T₁ T₂) = Sym^d(T₁) Sym^d(T₂)`. -/
lemma symPowerMatrix_mul (d : ℕ) (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    symPowerMatrix d (T₁ * T₂) = symPowerMatrix d T₁ * symPowerMatrix d T₂ := by
  calc
    symPowerMatrix d (T₁ * T₂)
        = (dickeIso d)ᴴ * (T₁.kroneckerPower (Fin d) * T₂.kroneckerPower (Fin d)) * dickeIso d := by
          rw [symPowerMatrix, Matrix.kroneckerPower_mul]
    _ = (dickeIso d)ᴴ * T₁.kroneckerPower (Fin d) * (T₂.kroneckerPower (Fin d) * dickeIso d) := by
          simp only [Matrix.mul_assoc]
    _ = (dickeIso d)ᴴ * T₁.kroneckerPower (Fin d) * (dickeIso d * symPowerMatrix d T₂) := by
          rw [kroneckerPower_mul_dickeIso]
    _ = symPowerMatrix d T₁ * symPowerMatrix d T₂ := by
          simp only [symPowerMatrix, Matrix.mul_assoc]

/-- Conjugate transpose commutes with `Sym^d`: `(Sym^d(T))ᴴ = Sym^d(Tᴴ)`. -/
lemma symPowerMatrix_conjTranspose (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (symPowerMatrix d T)ᴴ = symPowerMatrix d Tᴴ := by
  have hct : (T.kroneckerPower (Fin d))ᴴ = Tᴴ.kroneckerPower (Fin d) := by
    ext x y
    simp only [conjTranspose_apply, Matrix.kroneckerPower_apply, Complex.star_def, map_prod]
  simp only [symPowerMatrix, conjTranspose_mul, conjTranspose_conjTranspose, hct, Matrix.mul_assoc]

/-- Scalar homogeneity `Sym^d(c • T) = c ^ d • Sym^d(T)`. -/
lemma symPowerMatrix_smul (d : ℕ) (c : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    symPowerMatrix d (c • T) = c ^ d • symPowerMatrix d T := by
  have hkp : (c • T).kroneckerPower (Fin d) = c ^ d • T.kroneckerPower (Fin d) := by
    ext x y
    simp [Matrix.kroneckerPower_apply, Finset.prod_mul_distrib]
  simp [symPowerMatrix, hkp, Matrix.mul_smul, Matrix.smul_mul]

/-- The symmetric projector `dickeIso d * (dickeIso d)ᴴ` commutes with `T^{⊗ d}`. -/
lemma commute_dickeProj_kroneckerPower (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (dickeIso d * (dickeIso d)ᴴ) (T.kroneckerPower (Fin d)) := by
  change (dickeIso d * (dickeIso d)ᴴ) * T.kroneckerPower (Fin d) =
    T.kroneckerPower (Fin d) * (dickeIso d * (dickeIso d)ᴴ)
  have hrhs :
      T.kroneckerPower (Fin d) * (dickeIso d * (dickeIso d)ᴴ) =
        dickeIso d * symPowerMatrix d T * (dickeIso d)ᴴ := by
    rw [← Matrix.mul_assoc, kroneckerPower_mul_dickeIso]
  have hlhs :
      (dickeIso d * (dickeIso d)ᴴ) * T.kroneckerPower (Fin d) =
        dickeIso d * symPowerMatrix d T * (dickeIso d)ᴴ := by
    have hct : (Tᴴ.kroneckerPower (Fin d))ᴴ = T.kroneckerPower (Fin d) := by
      ext x y
      simp only [conjTranspose_apply, Matrix.kroneckerPower_apply, Complex.star_def, map_prod,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h := congrArg conjTranspose
      (by
        calc
          Tᴴ.kroneckerPower (Fin d) * (dickeIso d * (dickeIso d)ᴴ)
              = (Tᴴ.kroneckerPower (Fin d) * dickeIso d) * (dickeIso d)ᴴ := by
                rw [Matrix.mul_assoc]
          _ = dickeIso d * symPowerMatrix d Tᴴ * (dickeIso d)ᴴ := by
                rw [kroneckerPower_mul_dickeIso])
    simpa [conjTranspose_mul, hct, symPowerMatrix_conjTranspose, Matrix.mul_assoc] using h
  rw [hlhs, hrhs]

/-! ### Exact entry formula for `Sym^d(T)` (Lemma E4, first part) -/

/-- The polynomial factor `P_{u,v}(T)` in Lemma E4 (`lem:kernel`) of Appendix E. -/
def symPowerPoly (d u v : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ s ∈ Finset.Icc (u + v - d) (min u v),
    ((Nat.choose v s * Nat.choose (d - v) (u - s) : ℕ) : ℂ) *
      T 0 0 ^ s * T 0 1 ^ (v - s) * T 1 0 ^ (u - s) * T 1 1 ^ (d + s - u - v)

/-- Degree-zero evaluation of `symPowerPoly`: `P_{0,0}(T) = 1`. -/
lemma symPowerPoly_zero (T : Matrix (Fin 2) (Fin 2) ℂ) : symPowerPoly 0 0 0 T = 1 := by
  simp [symPowerPoly]

/-- Scalar multiplication distributes into the sum defining `symPowerPoly`. -/
lemma mul_symPowerPoly (c : ℂ) (d u v : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    c * symPowerPoly d u v T =
      ∑ s ∈ Finset.Icc (u + v - d) (min u v),
        c * (((Nat.choose v s * Nat.choose (d - v) (u - s) : ℕ) : ℂ) *
          T 0 0 ^ s * T 0 1 ^ (v - s) * T 1 0 ^ (u - s) * T 1 1 ^ (d + s - u - v)) := by
  unfold symPowerPoly
  rw [Finset.mul_sum]

/-- Evaluation of `symPowerPoly` on a `2 × 2` diagonal matrix `diag(a, b)` for `u, v ≤ d`. -/
lemma symPowerPoly_diagonal {d u v : ℕ} (hu : u ≤ d) (hv : v ≤ d) (a b : ℂ) :
    symPowerPoly d u v (diagonal ![a, b]) = if u = v then a ^ u * b ^ (d - u) else 0 := by
  unfold symPowerPoly
  by_cases huv : u = v
  · subst huv
    have hlo : u + u - d ≤ u := by omega
    rw [ite_eq_left rfl, min_self, Finset.sum_eq_single u]
    · have hsub1 : u - u = 0 := Nat.sub_self u
      have hsub2 : d + u - u - u = d - u := by omega
      rw [hsub1, hsub2]
      simp
    · intro s hs hne
      have hsle : s ≤ u := (Finset.mem_Icc.mp hs).2
      have hpos : 0 < u - s := by omega
      have h01 : (diagonal ![a, b]) 0 1 = 0 := by simp
      rw [h01, zero_pow hpos.ne']
      ring
    · intro hm; exact absurd (Finset.mem_Icc.mpr ⟨hlo, le_rfl⟩) hm
  · rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hle : s ≤ u ∧ s ≤ v := le_min_iff.mp (Finset.mem_Icc.mp hs).2
    by_cases h1 : s = v
    · have hpos : 0 < u - s := by omega
      have h10 : (diagonal ![a, b]) 1 0 = 0 := by simp
      rw [h10, zero_pow hpos.ne']
      ring
    · have hpos : 0 < v - s := by omega
      have h01 : (diagonal ![a, b]) 0 1 = 0 := by simp
      rw [h01, zero_pow hpos.ne']
      ring

/-- Boundary evaluation of `symPowerPoly` at `v = d` for `u ≤ d`:
`P_{u, d}(T) = C(d, u) * T_{00}^u * T_{01}^{d - u}`. -/
lemma symPowerPoly_right_eq {d u : ℕ} (hu : u ≤ d) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    symPowerPoly d u d T = (Nat.choose d u : ℂ) * T 0 0 ^ u * T 0 1 ^ (d - u) := by
  unfold symPowerPoly
  have hlo : u + d - d = u := by omega
  have hhi : min u d = u := min_eq_left hu
  rw [hlo, hhi, Finset.Icc_self, Finset.sum_singleton]
  have hsub : d + u - u - d = 0 := by omega
  rw [Nat.sub_self, hsub]
  simp

/-- **Lemma E4, part 1 (`lem:kernel`)**: Exact matrix element of `Sym^d(T)` in the normalized
Dicke basis, with `u = d - j` and `v = d - i`:
`[Sym^d(T)]_{i,j} = √((u! (d - u)!) / (v! (d - v)!)) * P_{u,v}(T)`. -/
theorem symPowerMatrix_apply_eq (d : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (d + 1)) :
    let u := d - j.1
    let v := d - i.1
    symPowerMatrix d T i j =
      ((Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
        ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ)) : ℝ) : ℂ) *
      symPowerPoly d u v T := by
  intro u v
  have hi_le : i.1 ≤ d := Nat.lt_succ_iff.mp i.2
  have hj_le : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
  have hu_le : u ≤ d := Nat.sub_le d j.1
  have hv_le : v ≤ d := Nat.sub_le d i.1
  have hdu : d - u = j.1 := Nat.sub_sub_self hj_le
  have hdv : d - v = i.1 := Nat.sub_sub_self hi_le
  have hcard_lt : (Finset.univ.filter fun t : Fin d ↦ t.1 < v).card = v := by
    conv_rhs => rw [← Fintype.card_fin v, ← Finset.card_univ]
    refine Finset.card_bij (fun (t : Fin d) ht ↦ (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin v))
      ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := v)) h)
    · intro k _
      refine ⟨⟨k.1, lt_of_lt_of_le k.2 hv_le⟩, ?_, Fin.ext rfl⟩
      simp [k.2]
  -- Fixed reference bitstring `x₀` of weight `i` (zeros on `< v`, ones on `≥ v`).
  let x₀ : Fin d → Fin 2 := fun t ↦ if t.1 < v then 0 else 1
  have hx₀_wt : hammingWeight x₀ = i.1 := by
    have hfilt : (Finset.univ.filter fun t : Fin d ↦ x₀ t = 1) =
        Finset.univ.filter fun t : Fin d ↦ v ≤ t.1 := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀]
      by_cases h : t.1 < v
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun t : Fin d ↦ t.1 < v)
    simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hadd
    unfold hammingWeight
    rw [hfilt]
    omega
  -- Every `x` of weight `i` gives the same inner sum over `y` of weight `j`.
  have hinner_eq (x : Fin d → Fin 2) (hx : hammingWeight x = i.1) :
      (∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
          T.kroneckerPower (Fin d) x y) =
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
          T.kroneckerPower (Fin d) x₀ y := by
    obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq (hx.trans hx₀_wt.symm)
    refine Finset.sum_bij (fun y _ ↦ y ∘ σ.symm) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hammingWeight_comp_perm, hy]
    · intro y₁ _ y₂ _ h
      funext t
      have ht := congr_fun h (σ t)
      simpa [Function.comp_apply] using ht
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y ∘ σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_comp_perm, hy]
      · funext t; simp [Function.comp_apply]
    · intro y _
      simp only [Matrix.kroneckerPower_apply, hσ, Function.comp_apply]
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun t _ ↦ by simp
  -- Step 1: evaluate `(symPowerMatrix d T) i j` in terms of `x₀`.
  have hstep1 :
      symPowerMatrix d T i j =
        ((Real.sqrt ((Nat.choose d i.1 : ℝ) / (Nat.choose d j.1 : ℝ)) : ℝ) : ℂ) *
          ∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
            T.kroneckerPower (Fin d) x₀ y := by
    simp only [symPowerMatrix, Matrix.mul_apply]
    have hrew :
        (∑ y : Fin d → Fin 2,
            (∑ x : Fin d → Fin 2, (dickeIso d)ᴴ i x * T.kroneckerPower (Fin d) x y) *
              dickeIso d y j) =
          ∑ x : Fin d → Fin 2, ∑ y : Fin d → Fin 2,
            (dickeIso d)ᴴ i x * T.kroneckerPower (Fin d) x y * dickeIso d y j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hrew]
    have hterm (x y : Fin d → Fin 2) :
        (dickeIso d)ᴴ i x * T.kroneckerPower (Fin d) x y * dickeIso d y j =
          if hammingWeight x = i.1 then
            if hammingWeight y = j.1 then
              (((Real.sqrt (Nat.choose d i.1 : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Nat.choose d j.1 : ℝ) : ℝ) : ℂ)⁻¹) *
                T.kroneckerPower (Fin d) x y
            else 0
          else 0 := by
      simp only [conjTranspose_apply, dickeIso_apply, dickeVec]
      by_cases hx : hammingWeight x = i.1 <;> by_cases hy : hammingWeight y = j.1
      · simp only [hx, hy, ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
        ring
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    have hsplit_x (x : Fin d → Fin 2) :
        (∑ y : Fin d → Fin 2, (dickeIso d)ᴴ i x * T.kroneckerPower (Fin d) x y * dickeIso d y j) =
          if hammingWeight x = i.1 then
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
              (((Real.sqrt (Nat.choose d i.1 : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Nat.choose d j.1 : ℝ) : ℝ) : ℂ)⁻¹) *
                T.kroneckerPower (Fin d) x y
          else 0 := by
      simp_rw [hterm]
      by_cases hx : hammingWeight x = i.1
      · simp [hx, Finset.sum_ite]
      · simp [hx]
    simp_rw [hsplit_x, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hpull :
        (∑ x ∈ Finset.univ.filter (fun x : Fin d → Fin 2 ↦ hammingWeight x = i.1),
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
              (((Real.sqrt (Nat.choose d i.1 : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Nat.choose d j.1 : ℝ) : ℝ) : ℂ)⁻¹) *
                T.kroneckerPower (Fin d) x y) =
          (Nat.choose d i.1 : ℂ) *
            (((Real.sqrt (Nat.choose d i.1 : ℝ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Nat.choose d j.1 : ℝ) : ℝ) : ℂ)⁻¹) *
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
              T.kroneckerPower (Fin d) x₀ y := by
      have hcongr :
          ∀ x ∈ Finset.univ.filter (fun x : Fin d → Fin 2 ↦ hammingWeight x = i.1),
            (∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
                (((Real.sqrt (Nat.choose d i.1 : ℝ) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt (Nat.choose d j.1 : ℝ) : ℝ) : ℂ)⁻¹) *
                  T.kroneckerPower (Fin d) x y) =
              (((Real.sqrt (Nat.choose d i.1 : ℝ) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt (Nat.choose d j.1 : ℝ) : ℝ) : ℂ)⁻¹) *
                ∑ y ∈ Finset.univ.filter (fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1),
                  T.kroneckerPower (Fin d) x₀ y := by
        intro x hx
        rw [← Finset.mul_sum, hinner_eq x (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, card_hammingWeight]
      ring
    rw [hpull]
    congr 1
    have hci_pos : (0 : ℝ) < Nat.choose d i.1 := Nat.cast_pos.mpr (Nat.choose_pos hi_le)
    have hsqrt_ne : (Real.sqrt (Nat.choose d i.1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hci_pos).ne'
    have hreal :
        (Nat.choose d i.1 : ℝ) * ((Real.sqrt (Nat.choose d i.1 : ℝ))⁻¹ *
            (Real.sqrt (Nat.choose d j.1 : ℝ))⁻¹) =
          Real.sqrt ((Nat.choose d i.1 : ℝ) / (Nat.choose d j.1 : ℝ)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, ← mul_assoc]
      congr 1
      have hsq : Real.sqrt (Nat.choose d i.1 : ℝ) * Real.sqrt (Nat.choose d i.1 : ℝ) =
          (Nat.choose d i.1 : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc
        (Nat.choose d i.1 : ℝ) * (Real.sqrt (Nat.choose d i.1 : ℝ))⁻¹
            = (Real.sqrt (Nat.choose d i.1 : ℝ) * Real.sqrt (Nat.choose d i.1 : ℝ)) *
                (Real.sqrt (Nat.choose d i.1 : ℝ))⁻¹ := by rw [hsq]
        _ = Real.sqrt (Nat.choose d i.1 : ℝ) := by rw [mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
    exact_mod_cast hreal
  -- Step 2: identify the square-root ratio.
  have hratio :
      (Nat.choose d i.1 : ℝ) / (Nat.choose d j.1 : ℝ) =
        ((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
          ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ) := by
    have hci : (Nat.choose d i.1 : ℝ) * ((Nat.factorial i.1 * Nat.factorial (d - i.1) : ℕ) : ℝ) =
        (Nat.factorial d : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hi_le
      rw [mul_assoc] at h
      exact_mod_cast h
    have hcj : (Nat.choose d j.1 : ℝ) * ((Nat.factorial j.1 * Nat.factorial (d - j.1) : ℕ) : ℝ) =
        (Nat.factorial d : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hj_le
      rw [mul_assoc] at h
      exact_mod_cast h
    have hci_ne : (Nat.choose d j.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hj_le)).ne'
    have hfv_ne : ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.factorial_pos v) (Nat.factorial_pos (d - v))).ne'
    rw [div_eq_div_iff hci_ne hfv_ne]
    rw [hdu, hdv]
    have hcomm1 : ((Nat.factorial v * Nat.factorial i.1 : ℕ) : ℝ) =
        ((Nat.factorial i.1 * Nat.factorial (d - i.1) : ℕ) : ℝ) := by
      simp [v, mul_comm]
    have hcomm2 : ((Nat.factorial u * Nat.factorial j.1 : ℕ) : ℝ) =
        ((Nat.factorial j.1 * Nat.factorial (d - j.1) : ℕ) : ℝ) := by
      simp [u, mul_comm]
    rw [hcomm1, hcomm2, hci, ← hcj]
    ring
  -- Step 3: evaluate the sum over `wt(y) = j` by partitioning on `s = #{t < v | y t = 0}`.
  let Yset : Finset (Fin d → Fin 2) :=
    Finset.univ.filter fun y : Fin d → Fin 2 ↦ hammingWeight y = j.1
  let sOf (y : Fin d → Fin 2) : ℕ :=
    (Finset.univ.filter fun t : Fin d ↦ t.1 < v ∧ y t = 0).card
  have hY_term (y : Fin d → Fin 2) (hy : y ∈ Yset) :
      T.kroneckerPower (Fin d) x₀ y =
        T 0 0 ^ sOf y * T 0 1 ^ (v - sOf y) * T 1 0 ^ (u - sOf y) *
          T 1 1 ^ (d + sOf y - u - v) := by
    have hywt : hammingWeight y = j.1 := (Finset.mem_filter.mp hy).2
    let A00 := Finset.univ.filter fun t : Fin d ↦ t.1 < v ∧ y t = 0
    let A01 := Finset.univ.filter fun t : Fin d ↦ t.1 < v ∧ y t = 1
    let A10 := Finset.univ.filter fun t : Fin d ↦ v ≤ t.1 ∧ y t = 0
    let A11 := Finset.univ.filter fun t : Fin d ↦ v ≤ t.1 ∧ y t = 1
    have hlt_card : (Finset.univ.filter fun t : Fin d ↦ t.1 < v).card = v := hcard_lt
    have hge_card : (Finset.univ.filter fun t : Fin d ↦ v ≤ t.1).card = d - v := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun t : Fin d ↦ t.1 < v)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hadd
      omega
    have hy0_card : (Finset.univ.filter fun t : Fin d ↦ y t = 0).card = u := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun t : Fin d ↦ y t = 1)
      have hnot : (Finset.univ.filter fun t : Fin d ↦ ¬y t = 1) =
          Finset.univ.filter fun t : Fin d ↦ y t = 0 := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht := (y t).2
        omega
      rw [hnot] at hadd
      have hwt : (Finset.univ.filter fun t : Fin d ↦ y t = 1).card = j.1 := hywt
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have hA0_union : A00 ∪ A01 = Finset.univ.filter fun t : Fin d ↦ t.1 < v := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A00, A01]
      have ht := (y t).2
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hy2 : y t = 0 ∨ y t = 1 := by omega
        rcases hy2 with h0 | h0 <;> simp [h, h0]
    have hA0_disj : Disjoint A00 A01 := by
      rw [Finset.disjoint_left]
      intro t ht0 ht1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A00, A01] at ht0 ht1
      have : (0 : Fin 2) = 1 := ht0.2.symm.trans ht1.2
      exact absurd this (by decide)
    have hA1_union : A10 ∪ A11 = Finset.univ.filter fun t : Fin d ↦ v ≤ t.1 := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A10, A11]
      have ht := (y t).2
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hy2 : y t = 0 ∨ y t = 1 := by omega
        rcases hy2 with h0 | h0 <;> simp [h, h0]
    have hA1_disj : Disjoint A10 A11 := by
      rw [Finset.disjoint_left]
      intro t ht0 ht1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A10, A11] at ht0 ht1
      have : (0 : Fin 2) = 1 := ht0.2.symm.trans ht1.2
      exact absurd this (by decide)
    have hAz_union : A00 ∪ A10 = Finset.univ.filter fun t : Fin d ↦ y t = 0 := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A00, A10]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; by_cases hlt : t.1 < v
        · left; exact ⟨hlt, h⟩
        · right; exact ⟨not_lt.mp hlt, h⟩
    have hAz_disj : Disjoint A00 A10 := by
      rw [Finset.disjoint_left]
      intro t ht0 ht1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A00, A10] at ht0 ht1
      omega
    have hA01_card : A01.card = v - sOf y := by
      have h := Finset.card_union_of_disjoint hA0_disj
      rw [hA0_union, hlt_card] at h
      change v = A00.card + A01.card at h
      change A01.card = v - A00.card
      omega
    have hA10_card : A10.card = u - sOf y := by
      have h := Finset.card_union_of_disjoint hAz_disj
      rw [hAz_union, hy0_card] at h
      change u = A00.card + A10.card at h
      change A10.card = u - A00.card
      omega
    have hA11_card : A11.card = d + sOf y - u - v := by
      have h := Finset.card_union_of_disjoint hA1_disj
      rw [hA1_union, hge_card, hA10_card] at h
      have hle_u : sOf y ≤ u := by
        have hz := Finset.card_union_of_disjoint hAz_disj
        rw [hAz_union, hy0_card] at hz
        change u = sOf y + A10.card at hz
        omega
      omega
    have huniv : (A00 ∪ A01) ∪ (A10 ∪ A11) = Finset.univ := by
      rw [hA0_union, hA1_union]
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge t.1 v
    have hdisj_top : Disjoint (A00 ∪ A01) (A10 ∪ A11) := by
      rw [hA0_union, hA1_union, Finset.disjoint_left]
      intro t ht0 ht1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht0 ht1
      omega
    rw [Matrix.kroneckerPower_apply, ← huniv, Finset.prod_union hdisj_top,
      Finset.prod_union hA0_disj, Finset.prod_union hA1_disj]
    have hP00 : ∏ t ∈ A00, T (x₀ t) (y t) = T 0 0 ^ sOf y := by
      have hc : ∀ t ∈ A00, T (x₀ t) (y t) = T 0 0 := fun t ht ↦ by
        have h := (Finset.mem_filter.mp ht).2
        simp [x₀, h.1, h.2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have hP01 : ∏ t ∈ A01, T (x₀ t) (y t) = T 0 1 ^ (v - sOf y) := by
      have hc : ∀ t ∈ A01, T (x₀ t) (y t) = T 0 1 := fun t ht ↦ by
        have h := (Finset.mem_filter.mp ht).2
        simp [x₀, h.1, h.2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hA01_card]
    have hP10 : ∏ t ∈ A10, T (x₀ t) (y t) = T 1 0 ^ (u - sOf y) := by
      have hc : ∀ t ∈ A10, T (x₀ t) (y t) = T 1 0 := fun t ht ↦ by
        have h := (Finset.mem_filter.mp ht).2
        simp [x₀, not_lt.mpr h.1, h.2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hA10_card]
    have hP11 : ∏ t ∈ A11, T (x₀ t) (y t) = T 1 1 ^ (d + sOf y - u - v) := by
      have hc : ∀ t ∈ A11, T (x₀ t) (y t) = T 1 1 := fun t ht ↦ by
        have h := (Finset.mem_filter.mp ht).2
        simp [x₀, not_lt.mpr h.1, h.2]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, hA11_card]
    rw [hP00, hP01, hP10, hP11]
    ring
  -- Check fiber range and fiber cardinality for `sOf`.
  have hsOf_mem (y : Fin d → Fin 2) (hy : y ∈ Yset) :
      sOf y ∈ Finset.Icc (u + v - d) (min u v) := by
    have hywt : hammingWeight y = j.1 := (Finset.mem_filter.mp hy).2
    have hlt_card : (Finset.univ.filter fun t : Fin d ↦ t.1 < v).card = v := hcard_lt
    have hy0_card : (Finset.univ.filter fun t : Fin d ↦ y t = 0).card = u := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun t : Fin d ↦ y t = 1)
      have hnot : (Finset.univ.filter fun t : Fin d ↦ ¬y t = 1) =
          Finset.univ.filter fun t : Fin d ↦ y t = 0 := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht := (y t).2
        omega
      rw [hnot] at hadd
      have hwt : (Finset.univ.filter fun t : Fin d ↦ y t = 1).card = j.1 := hywt
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have hle_v : sOf y ≤ v := by
      calc sOf y ≤ (Finset.univ.filter fun t : Fin d ↦ t.1 < v).card :=
            Finset.card_le_card fun t ht ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.1
        _ = v := hlt_card
    have hle_u : sOf y ≤ u := by
      calc sOf y ≤ (Finset.univ.filter fun t : Fin d ↦ y t = 0).card :=
            Finset.card_le_card fun t ht ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
        _ = u := hy0_card
    have hge_low : u + v - d ≤ sOf y := by
      let S1 := Finset.univ.filter fun t : Fin d ↦ t.1 < v
      let S2 := Finset.univ.filter fun t : Fin d ↦ y t = 0
      have hinter : S1 ∩ S2 = Finset.univ.filter fun t : Fin d ↦ t.1 < v ∧ y t = 0 := by
        ext t; simp [S1, S2]
      have hiu := Finset.card_union_add_card_inter S1 S2
      have hun_le : (S1 ∪ S2).card ≤ d := by
        simpa using Finset.card_le_univ (S1 ∪ S2)
      rw [hlt_card, hy0_card, hinter] at hiu
      change (S1 ∪ S2).card + sOf y = v + u at hiu
      omega
    exact Finset.mem_Icc.mpr ⟨hge_low, le_min hle_u hle_v⟩
  have hfiber_card (s : ℕ) (hs : s ∈ Finset.Icc (u + v - d) (min u v)) :
      (Yset.filter fun y ↦ sOf y = s).card = Nat.choose v s * Nat.choose (d - v) (u - s) := by
    have hs1 : u + v - d ≤ s := (Finset.mem_Icc.mp hs).1
    have hs2 : s ≤ u := le_trans (Finset.mem_Icc.mp hs).2 (min_le_left _ _)
    have hs3 : s ≤ v := le_trans (Finset.mem_Icc.mp hs).2 (min_le_right _ _)
    let L : Finset (Fin d) := Finset.univ.filter fun t : Fin d ↦ t.1 < v
    let R : Finset (Fin d) := Finset.univ.filter fun t : Fin d ↦ v ≤ t.1
    have hL_card : L.card = v := hcard_lt
    have hR_card : R.card = d - v := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun t : Fin d ↦ t.1 < v)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hadd
      change L.card + R.card = d at hadd
      omega
    have hLR_disj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro t htL htR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R] at htL htR
      omega
    have hbij :
        (Yset.filter fun y ↦ sOf y = s).card =
          (L.powersetCard s ×ˢ R.powersetCard (u - s)).card := by
      refine Finset.card_bij
        (fun y _ ↦ (L.filter fun t ↦ y t = 0, R.filter fun t ↦ y t = 0)) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Yset, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        have hLc : (L.filter fun t ↦ y t = 0).card = s := by
          have hEq : L.filter (fun t ↦ y t = 0) =
              Finset.univ.filter fun t : Fin d ↦ t.1 < v ∧ y t = 0 := by
            ext t; simp [L]
          rw [hEq]; exact hy.2
        have hRc : (R.filter fun t ↦ y t = 0).card = u - s := by
          have hy0 : (Finset.univ.filter fun t : Fin d ↦ y t = 0).card = u := by
            have hadd := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (Fin d))) (p := fun t : Fin d ↦ y t = 1)
            have hnot : (Finset.univ.filter fun t : Fin d ↦ ¬y t = 1) =
                Finset.univ.filter fun t : Fin d ↦ y t = 0 := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have ht := (y t).2
              omega
            rw [hnot] at hadd
            have hwt : (Finset.univ.filter fun t : Fin d ↦ y t = 1).card = j.1 := hy.1
            simp only [Finset.card_univ, Fintype.card_fin] at hadd
            omega
          have hun : (L.filter fun t ↦ y t = 0) ∪ (R.filter fun t ↦ y t = 0) =
              Finset.univ.filter fun t : Fin d ↦ y t = 0 := by
            ext t
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, R]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            · intro h; by_cases hlt : t.1 < v
              · left; exact ⟨hlt, h⟩
              · right; exact ⟨not_lt.mp hlt, h⟩
          have hd : Disjoint (L.filter fun t ↦ y t = 0) (R.filter fun t ↦ y t = 0) :=
            hLR_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hc := Finset.card_union_of_disjoint hd
          rw [hun, hy0, hLc] at hc
          omega
        exact ⟨⟨Finset.filter_subset _ _, hLc⟩, ⟨Finset.filter_subset _ _, hRc⟩⟩
      · intro y₁ _ y₂ _ heq
        rcases Prod.mk.inj heq with ⟨hL, hR⟩
        funext t
        have h0 : y₁ t = 0 ↔ y₂ t = 0 := by
          by_cases hlt : t.1 < v
          · have hm := Finset.ext_iff.mp hL t
            simpa [L, hlt] using hm
          · have hm := Finset.ext_iff.mp hR t
            simpa [R, not_lt.mp hlt] using hm
        have h1 := (y₁ t).2
        have h2 := (y₂ t).2
        by_cases hy1 : y₁ t = 0
        · rw [hy1, h0.mp hy1]
        · have hy2 : y₂ t ≠ 0 := mt h0.mpr hy1
          have h11 : y₁ t = 1 := by omega
          have h12 : y₂ t = 1 := by omega
          rw [h11, h12]
      · rintro ⟨A, B⟩ hAB
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
        rcases hAB with ⟨⟨hAL, hAc⟩, ⟨hBR, hBc⟩⟩
        let y : Fin d → Fin 2 := fun t ↦ if t ∈ A ∪ B then 0 else 1
        have hAB_disj : Disjoint A B := hLR_disj.mono hAL hBR
        have hLy : L.filter (fun t ↦ y t = 0) = A := by
          ext t
          simp only [Finset.mem_filter, y, Finset.mem_union]
          constructor
          · rintro ⟨htL, hy0⟩
            have htAB : t ∈ A ∨ t ∈ B := by
              by_contra h
              push Not at h
              simp [h.1, h.2] at hy0
            rcases htAB with hA | hB
            · exact hA
            · exact absurd (hBR hB) (Finset.disjoint_left.mp hLR_disj htL)
          · intro hA
            exact ⟨hAL hA, by simp [hA]⟩
        have hRy : R.filter (fun t ↦ y t = 0) = B := by
          ext t
          simp only [Finset.mem_filter, y, Finset.mem_union]
          constructor
          · rintro ⟨htR, hy0⟩
            have htAB : t ∈ A ∨ t ∈ B := by
              by_contra h
              push Not at h
              simp [h.1, h.2] at hy0
            rcases htAB with hA | hB
            · exact absurd htR (Finset.disjoint_left.mp hLR_disj (hAL hA))
            · exact hB
          · intro hB
            exact ⟨hBR hB, by simp [hB]⟩
        refine ⟨y, ?_, Prod.ext hLy hRy⟩
        simp only [Finset.mem_filter, Yset, Finset.mem_univ, true_and]
        have hy0_eq : (Finset.univ.filter fun t : Fin d ↦ y t = 0) = A ∪ B := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
          by_cases ht : t ∈ A ∪ B <;> simp [ht]
        have hy_wt : hammingWeight y = j.1 := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
            (p := fun t : Fin d ↦ y t = 1)
          have hnot : (Finset.univ.filter fun t : Fin d ↦ ¬y t = 1) =
              Finset.univ.filter fun t : Fin d ↦ y t = 0 := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have ht := (y t).2
            omega
          rw [hnot, hy0_eq, Finset.card_union_of_disjoint hAB_disj, hAc, hBc] at hadd
          simp only [Finset.card_univ, Fintype.card_fin] at hadd
          unfold hammingWeight
          omega
        have hs_eq : sOf y = s := by
          have hEq : (Finset.univ.filter fun t : Fin d ↦ t.1 < v ∧ y t = 0) =
              L.filter fun t ↦ y t = 0 := by
            ext t; simp [L]
          unfold sOf
          rw [hEq, hLy, hAc]
        exact ⟨hy_wt, hs_eq⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hL_card, hR_card]
  have hsum_eq :
      (∑ y ∈ Yset, T.kroneckerPower (Fin d) x₀ y) = symPowerPoly d u v T := by
    rw [Finset.sum_congr rfl hY_term]
    rw [← Finset.sum_fiberwise_of_maps_to (g := sOf) (t := Finset.Icc (u + v - d) (min u v))
      hsOf_mem]
    unfold symPowerPoly
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hconst :
        ∀ y ∈ Yset.filter (fun y ↦ sOf y = s),
          T 0 0 ^ sOf y * T 0 1 ^ (v - sOf y) * T 1 0 ^ (u - sOf y) *
              T 1 1 ^ (d + sOf y - u - v) =
            T 0 0 ^ s * T 0 1 ^ (v - s) * T 1 0 ^ (u - s) * T 1 1 ^ (d + s - u - v) := by
      intro y hy
      rw [(Finset.mem_filter.mp hy).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card s hs]
    ring
  rw [hstep1, hratio, hsum_eq]

end Papers.arxiv_2608_15870
