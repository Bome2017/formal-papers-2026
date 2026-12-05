module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2609_15757.BalancedGraph
public import Papers.arxiv_2609_15757.FourierWaves
public import Papers.arxiv_2609_15757.SourceCoding
public import Papers.arxiv_2609_15757.SymmetricFourier

import Mathlib.Tactic.Linarith

/-!
# Balanced Source Coding Protocols, Optimal Coding Alphabets, and Near-Balanced Coding

This module formalizes the balanced-difference source-coding protocols and optimality corollaries in
Section 6 (`\label{sec:source-coding}`) from Julius A. Zeiss, *"Optimal entanglement-assisted
source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`), under standard Lean
axioms:

1. **Odd-parity optimality (`\label{lem:odd-source-coding}`)**:
   `χ*(Ω) = 2` via the deterministic 1-bit `oddBipartitionLabel` protocol and odd-parity
   `thm:main`.
2. **Even-parity Fourier rank-1 protocol and optimality (`\label{cor:source-coding}`)**:
   explicit Fourier projectors `P_{x,a}` onto columns of `diag(ζ_q^{x_j}) F_n`, maximally
   entangled state `|Φ_n⟩⟨Φ_n|`, conditional state formula `R_{x,a} = P_{x,a}ᵀ / n`, and
   `χ*(Ω) = n`.
3. **Parity preprocessing obstruction (`\label{rem:parity-preprocessing}`) and one missing
   occurrence (`\label{cor:near-balanced-coding}`)**:
   nonexistence of graph homomorphisms from even-parity to odd-parity balanced graphs, and
   `χ*(H) = q * ℓ` for length `q * ℓ - 1` words with one deficient residue.

## Main declarations

* `Papers.«arxiv-2609.15757».oddSourceProtocol`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_balancedHadamardGraph_of_odd`.
* `Papers.«arxiv-2609.15757».fourierBasisVec`, `Papers.«arxiv-2609.15757».fourierProj`,
  `Papers.«arxiv-2609.15757».maxEntangledKet`,
  `Papers.«arxiv-2609.15757».maxEntangledDensity`,
  `Papers.«arxiv-2609.15757».isDensityMatrix_maxEntangledDensity`,
  `Papers.«arxiv-2609.15757».partialTraceLeft_kronecker_mul_maxEntangledDensity`,
  `Papers.«arxiv-2609.15757».fourierSourceProtocol`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_balancedHadamardGraph_le`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_balancedHadamardGraph_of_even`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».coding_optimality_both_parities`.
* `Papers.«arxiv-2609.15757».no_hom_balanced_even_to_odd`,
  `Papers.«arxiv-2609.15757».nearBalancedGraph`,
  `Papers.«arxiv-2609.15757».checksumHom`, `Papers.«arxiv-2609.15757».dropLastHom`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_nearBalancedGraph`.

## Source correspondence

* Informal theorem (`sec:introduction`), `\label{lem:odd-source-coding}`,
  `\label{cor:source-coding}` (`\label{eq:source-maximally-entangled-transpose}`):
  `oddSourceProtocol`, `entAssistedChromaticNumber_balancedHadamardGraph_of_odd`, `fourierBasisVec`,
  `fourierProj`, `maxEntangledKet`, `maxEntangledDensity`,
  `partialTraceLeft_kronecker_mul_maxEntangledDensity`,
  `fourierSourceProtocol`, `entAssistedChromaticNumber_balancedHadamardGraph_le`,
  `entAssistedChromaticNumber_balancedHadamardGraph_of_even`,
  `entAssistedChromaticNumber_balancedHadamardGraph`, `coding_optimality_both_parities`.
* `\label{rem:parity-preprocessing}`: `no_hom_balanced_even_to_odd`.
* `\label{cor:near-balanced-coding}`: `nearBalancedGraph`, `checksumHom`, `dropLastHom`,
  `entAssistedChromaticNumber_nearBalancedGraph`.
-/

@[expose] public section

open scoped Finset BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2609_15757

/-! ### 1. Odd-Parity Source Coding (`lem:odd-source-coding`) -/

/-- Explicit deterministic 1-bit (`2`-message) source protocol for `balancedHadamardGraph q ℓ n`
in the odd-parity regime `Odd ((q - 1) * ℓ)`, requiring no shared entanglement (`dA = dB = 1`). -/
noncomputable def oddSourceProtocol {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hodd : Odd ((q - 1) * ℓ)) :
    EntAssistedSourceProtocol (balancedHadamardGraph q ℓ n) 2 :=
  EntAssistedSourceProtocol.ofColoring
    (SimpleGraph.Coloring.mk
      (fun x ↦ ⟨oddBipartitionLabel x, by
        rcases oddBipartitionLabel_eq_zero_or_one x with h | h <;> omega⟩)
      (fun {u v} huv hEq ↦ by
        have hval : oddBipartitionLabel u = oddBipartitionLabel v := by
          simpa using congrArg Fin.val hEq
        have hflip := oddBipartitionLabel_eq_one_sub_of_adj hq hℓ hodd huv
        rcases oddBipartitionLabel_eq_zero_or_one u with h | h <;> omega))

/-- Lemma `lem:odd-source-coding`: for `2 ≤ q`, `1 ≤ ℓ`, `n = q * ℓ`, and `Odd ((q - 1) * ℓ)`,
`entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = 2`, with fixed-length binary cost
`Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = 1`. -/
theorem entAssistedChromaticNumber_balancedHadamardGraph_of_odd {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hodd : Odd ((q - 1) * ℓ)) [NeZero q] :
    entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = 2 ∧
      Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = 1 := by
  have hle : entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) ≤ 2 :=
    entAssistedChromaticNumber_le_of_protocol (oddSourceProtocol hq hℓ hodd)
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hτ : minAdjEigenvalue (balancedHadamardGraph q ℓ n) = -(balancedDegree q ℓ n : ℝ) :=
    minAdjEigenvalue_balancedHadamardGraph_of_odd hq hℓ hn hodd
  have hτ_neg : minAdjEigenvalue (balancedHadamardGraph q ℓ n) < 0 := by linarith
  have hlow := one_sub_div_minAdjEigenvalue_le_entAssistedChromaticNumber
    (isRegularOfDegree_balancedHadamardGraph hq hℓ hn) hτ_neg
  rw [hτ, div_neg, div_self hDpos.ne', sub_neg_eq_add] at hlow
  have hge : 2 ≤ entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) := by
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (entAssistedChromaticNumber
      (balancedHadamardGraph q ℓ n) : ℝ))
  have heq : entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = 2 := le_antisymm hle hge
  exact ⟨heq, by rw [heq]; exact Nat.clog_eq_one le_rfl le_rfl⟩

/-! ### 2. Even-Parity Fourier Rank-1 Protocol and Optimality (`cor:source-coding`) -/

/-- The primitive `n`-th root of unity `exp (2 * π * i / n)` for the discrete Fourier matrix
`F_n`. -/
noncomputable def dftRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Definitional expansion of `dftRoot`. -/
theorem dftRoot_def (n : ℕ) :
    dftRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) :=
  rfl

private lemma isPrimitiveRoot_dftRoot {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (dftRoot n) n :=
  Complex.isPrimitiveRoot_exp n hn

private lemma norm_dftRoot (n : ℕ) : ‖dftRoot n‖ = 1 := by
  rw [dftRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / (n : ℂ) =
    ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma inv_sqrt_mul_inv_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (Real.sqrt (n : ℝ) : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← mul_inv]
  have hsq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hn_pos.le
  rw [hsq]

private lemma star_dftRoot_pow_mul_dftRoot_pow (n a b : ℕ) :
    star (dftRoot n ^ a) * dftRoot n ^ b =
      if a ≤ b then dftRoot n ^ (b - a) else star (dftRoot n ^ (a - b)) := by
  have hunit : star (dftRoot n) * dftRoot n = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_dftRoot]
    simp
  have hpow_unit : ∀ k : ℕ, star (dftRoot n ^ k) * dftRoot n ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, star_mul]
      calc (star (dftRoot n) * star (dftRoot n ^ k)) * (dftRoot n ^ k * dftRoot n)
        _ = star (dftRoot n) * (star (dftRoot n ^ k) * dftRoot n ^ k) * dftRoot n := by ring
        _ = 1 := by rw [ih, mul_one, hunit]
  split_ifs with hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, ← mul_assoc, hpow_unit, one_mul, Nat.add_sub_cancel_left]
  · have hba : b ≤ a := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    rw [pow_add, star_mul, Nat.add_sub_cancel_left]
    calc (star (dftRoot n ^ d) * star (dftRoot n ^ b)) * dftRoot n ^ b
      _ = star (dftRoot n ^ d) * (star (dftRoot n ^ b) * dftRoot n ^ b) := by ring
      _ = star (dftRoot n ^ d) := by rw [hpow_unit, mul_one]

/-- Column `a` of `U_x = diag(ζ_q^{x_1}, ..., ζ_q^{x_n}) F_n`, where `F_n` is the normalized
order-`n` discrete Fourier matrix. -/
noncomputable def fourierBasisVec (q n : ℕ) (x : Fin n → ZMod q) (a : Fin n) : Fin n → ℂ :=
  fun j ↦ ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * zmodPow q (x j) * dftRoot n ^ ((j : ℕ) * (a : ℕ))

/-- Definitional expansion of `fourierBasisVec`. -/
theorem fourierBasisVec_def (q n : ℕ) (x : Fin n → ZMod q) (a j : Fin n) :
    fourierBasisVec q n x a j =
      ((Real.sqrt (n : ℝ))⁻¹ : ℂ) * zmodPow q (x j) * dftRoot n ^ ((j : ℕ) * (a : ℕ)) :=
  rfl

/-- Orthonormality of the columns `{fourierBasisVec q n x a}_{a : Fin n}` for fixed `x`. -/
theorem star_fourierBasisVec_dotProduct_self {q n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod q)
    (a b : Fin n) :
    star (fourierBasisVec q n x a) ⬝ᵥ fourierBasisVec q n x b = if a = b then 1 else 0 := by
  have hsqrt_inv := inv_sqrt_mul_inv_sqrt hn
  have hterm : ∀ j : Fin n,
      star (fourierBasisVec q n x a j) * fourierBasisVec q n x b j =
        (n : ℂ)⁻¹ * (star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (b : ℕ))) := by
    intro j
    have hzx : star (zmodPow q (x j)) * zmodPow q (x j) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', norm_zmodPow]
      simp
    simp only [fourierBasisVec_def, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
    calc ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (zmodPow q (x j)) *
          (starRingEnd ℂ) (dftRoot n ^ ((j : ℕ) * (a : ℕ)))) *
          ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * zmodPow q (x j) * dftRoot n ^ ((j : ℕ) * (b : ℕ)))
      _ = ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ)⁻¹) *
            ((starRingEnd ℂ) (zmodPow q (x j)) * zmodPow q (x j)) *
            ((starRingEnd ℂ) (dftRoot n ^ ((j : ℕ) * (a : ℕ))) *
              dftRoot n ^ ((j : ℕ) * (b : ℕ))) := by ring
      _ = (n : ℂ)⁻¹ *
            (star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (b : ℕ))) := by
          rw [hsqrt_inv, ← Complex.star_def, hzx, mul_one]
  simp only [dotProduct, Pi.star_apply]
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with hab
  · subst hab
    have hone : ∀ j : Fin n,
        star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (a : ℕ)) = 1 := by
      intro j
      simpa using star_dftRoot_pow_mul_dftRoot_pow n ((j : ℕ) * (a : ℕ)) ((j : ℕ) * (a : ℕ))
    simp_rw [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  · have hprim := isPrimitiveRoot_dftRoot (n := n) (by omega)
    have hgeom : ∀ (d : ℕ), 0 < d → d < n →
        ∑ j : Fin n, dftRoot n ^ ((j : ℕ) * d) = 0 := by
      intro d hd0 hdn
      have hne1 : dftRoot n ^ d ≠ 1 := hprim.pow_ne_one_of_pos_of_lt hd0.ne' hdn
      have hpow_n : (dftRoot n ^ d) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
      have hsum := geom_sum_eq hne1 n
      rw [hpow_n, sub_self, zero_div] at hsum
      have hfin : ∑ j : Fin n, dftRoot n ^ ((j : ℕ) * d) =
          ∑ k ∈ Finset.range n, (dftRoot n ^ d) ^ k := by
        calc ∑ j : Fin n, dftRoot n ^ ((j : ℕ) * d)
          _ = ∑ j : Fin n, (dftRoot n ^ d) ^ (j : ℕ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm d (j : ℕ)]
          _ = ∑ k ∈ Finset.range n, (dftRoot n ^ d) ^ k := Fin.sum_univ_eq_sum_range _ n
      rw [hfin, hsum]
    rcases Nat.lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
    · have hzero : ∑ j : Fin n,
          star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (b : ℕ)) = 0 := by
        have hcongr : ∀ j : Fin n,
            star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (b : ℕ)) =
              dftRoot n ^ ((j : ℕ) * ((b : ℕ) - (a : ℕ))) := by
          intro j
          have hle : (j : ℕ) * (a : ℕ) ≤ (j : ℕ) * (b : ℕ) :=
            Nat.mul_le_mul_left (j : ℕ) hlt.le
          rw [star_dftRoot_pow_mul_dftRoot_pow]
          simp only [hle, ↓reduceIte, Nat.mul_sub_left_distrib]
        simp_rw [hcongr]
        exact hgeom ((b : ℕ) - (a : ℕ)) (by omega) (by omega)
      rw [hzero, mul_zero]
    · exact (hab (Fin.ext heq)).elim
    · have hzero : ∑ j : Fin n,
          star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (b : ℕ)) = 0 := by
        have hcongr : ∀ j : Fin n,
            star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (b : ℕ)) =
              star (dftRoot n ^ ((j : ℕ) * ((a : ℕ) - (b : ℕ)))) := by
          intro j
          by_cases hj : (j : ℕ) = 0
          · simp [hj]
          · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
            have hlt_mul : (j : ℕ) * (b : ℕ) < (j : ℕ) * (a : ℕ) :=
              Nat.mul_lt_mul_of_pos_left hgt hj_pos
            have hnotle : ¬ (j : ℕ) * (a : ℕ) ≤ (j : ℕ) * (b : ℕ) := not_le.mpr hlt_mul
            rw [star_dftRoot_pow_mul_dftRoot_pow]
            simp only [hnotle, ↓reduceIte, Nat.mul_sub_left_distrib]
        simp_rw [hcongr, ← star_sum, hgeom ((a : ℕ) - (b : ℕ)) (by omega) (by omega), star_zero]
      rw [hzero, mul_zero]

/-- Rank-1 Fourier projection matrix $P_{x, a} = |u_{x,a}\rangle\langle u_{x,a}|$. -/
noncomputable def fourierProj (q n : ℕ) (x : Fin n → ZMod q) (a : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec (fourierBasisVec q n x a) (star (fourierBasisVec q n x a))

/-- Definitional expansion of `fourierProj`. -/
theorem fourierProj_def (q n : ℕ) (x : Fin n → ZMod q) (a : Fin n) :
    fourierProj q n x a =
      Matrix.vecMulVec (fourierBasisVec q n x a) (star (fourierBasisVec q n x a)) :=
  rfl

/-- `fourierProj q n x a` is positive semidefinite. -/
theorem fourierProj_posSemidef (q n : ℕ) (x : Fin n → ZMod q) (a : Fin n) :
    (fourierProj q n x a).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (fourierBasisVec q n x a)

/-- `fourierProj q n x a` is Hermitian. -/
theorem fourierProj_isHermitian (q n : ℕ) (x : Fin n → ZMod q) (a : Fin n) :
    (fourierProj q n x a).IsHermitian :=
  (fourierProj_posSemidef q n x a).isHermitian

/-- Idempotence and orthogonality of `fourierProj` at fixed vertex `x`:
`fourierProj q n x a * fourierProj q n x b = if a = b then fourierProj q n x a else 0`. -/
theorem fourierProj_mul_eq_ite {q n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod q) (a b : Fin n) :
    fourierProj q n x a * fourierProj q n x b = if a = b then fourierProj q n x a else 0 := by
  have hinner := star_fourierBasisVec_dotProduct_self hn x a b
  ext i j
  simp only [fourierProj_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hfac :
      (∑ k : Fin n,
          (fourierBasisVec q n x a i * star (fourierBasisVec q n x a k)) *
            (fourierBasisVec q n x b k * star (fourierBasisVec q n x b j))) =
        fourierBasisVec q n x a i *
          (∑ k : Fin n, star (fourierBasisVec q n x a k) * fourierBasisVec q n x b k) *
          star (fourierBasisVec q n x b j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfac]
  change fourierBasisVec q n x a i *
      (star (fourierBasisVec q n x a) ⬝ᵥ fourierBasisVec q n x b) *
      star (fourierBasisVec q n x b j) = _
  rw [hinner]
  split_ifs with hab
  · subst hab
    simp [Matrix.vecMulVec_apply]
  · simp

/-- `fourierProj q n x a` has trace `1` when `1 ≤ n`. -/
theorem trace_fourierProj {q n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod q) (a : Fin n) :
    (fourierProj q n x a).trace = 1 := by
  have hinner := star_fourierBasisVec_dotProduct_self hn x a a
  simp only [↓reduceIte] at hinner
  simpa [Matrix.trace, Matrix.diag_apply, fourierProj_def, Matrix.vecMulVec_apply, dotProduct,
    mul_comm] using hinner

/-- Completeness of the Fourier rank-1 projections: `∑ a, fourierProj q n x a = 1`. -/
theorem sum_fourierProj {q n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod q) :
    ∑ a : Fin n, fourierProj q n x a = 1 := by
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i a ↦ fourierBasisVec q n x a i
  have hUU : Uᴴ * U = 1 := by
    ext a b
    have h := star_fourierBasisVec_dotProduct_self hn x a b
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using h
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  rw [← hUU']
  ext i j
  simp [U, Matrix.sum_apply, fourierProj_def, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- Orthogonality of `fourierProj` on adjacent vertices of `balancedHadamardGraph q ℓ n`:
for `u ~ v`, `fourierProj q n u a * fourierProj q n v a = 0`. -/
theorem fourierProj_mul_eq_zero_of_adj {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ)
    [NeZero q] {u v : Fin n → ZMod q} (huv : (balancedHadamardGraph q ℓ n).Adj u v) (a : Fin n) :
    fourierProj q n u a * fourierProj q n v a = 0 := by
  have hbal : IsBalancedShift q ℓ n (v - u) := (balancedHadamardGraph_adj_iff hq hℓ).mp huv
  have hinner : star (fourierBasisVec q n u a) ⬝ᵥ fourierBasisVec q n v a = 0 := by
    have hn1 : 1 ≤ n := by nlinarith
    have hsqrt_inv := inv_sqrt_mul_inv_sqrt hn1
    have hterm : ∀ j : Fin n,
        star (fourierBasisVec q n u a j) * fourierBasisVec q n v a j =
          (n : ℂ)⁻¹ * zmodPow q (v j - u j) := by
      intro j
      have hphase : star (zmodPow q (u j)) * zmodPow q (v j) = zmodPow q (v j - u j) := by
        rw [star_zmodPow, ← zmodPow_add, neg_add_eq_sub]
      have hdft : star (dftRoot n ^ ((j : ℕ) * (a : ℕ))) * dftRoot n ^ ((j : ℕ) * (a : ℕ)) = 1 := by
        simpa using star_dftRoot_pow_mul_dftRoot_pow n ((j : ℕ) * (a : ℕ)) ((j : ℕ) * (a : ℕ))
      simp only [fourierBasisVec_def, star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
      calc ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (zmodPow q (u j)) *
            (starRingEnd ℂ) (dftRoot n ^ ((j : ℕ) * (a : ℕ)))) *
            ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * zmodPow q (v j) *
              dftRoot n ^ ((j : ℕ) * (a : ℕ)))
        _ = ((Real.sqrt (n : ℝ) : ℂ)⁻¹ * (Real.sqrt (n : ℝ) : ℂ)⁻¹) *
              ((starRingEnd ℂ) (zmodPow q (u j)) * zmodPow q (v j)) *
              ((starRingEnd ℂ) (dftRoot n ^ ((j : ℕ) * (a : ℕ))) *
                dftRoot n ^ ((j : ℕ) * (a : ℕ))) := by ring
        _ = (n : ℂ)⁻¹ * zmodPow q (v j - u j) := by
            rw [hsqrt_inv, ← Complex.star_def, hphase, hdft, mul_one]
    simp only [dotProduct, Pi.star_apply]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_bal : ∑ j : Fin n, zmodPow q ((v - u) j) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := v - u) (t := Finset.univ)
        (fun j _ ↦ Finset.mem_univ ((v - u) j))]
      have hcongr : ∀ c : ZMod q,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (v - u) j = c), zmodPow q ((v - u) j) =
            (ℓ : ℂ) * zmodPow q c := by
        intro c
        have h1 := Finset.sum_congr rfl fun j
            (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ (v - u) j = c)) ↦
          congrArg (zmodPow q) (Finset.mem_filter.mp hj).2
        rw [h1, Finset.sum_const, ← letterCount_def, hbal c, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, ← Finset.mul_sum, sum_zmodPow_univ hq,
        mul_zero]
    rw [show (∑ j : Fin n, zmodPow q (v j - u j)) = ∑ j : Fin n, zmodPow q ((v - u) j) from rfl,
      hsum_bal, mul_zero]
  ext i j
  simp only [fourierProj_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hfac :
      (∑ k : Fin n,
          (fourierBasisVec q n u a i * star (fourierBasisVec q n u a k)) *
            (fourierBasisVec q n v a k * star (fourierBasisVec q n v a j))) =
        fourierBasisVec q n u a i *
          (∑ k : Fin n, star (fourierBasisVec q n u a k) * fourierBasisVec q n v a k) *
          star (fourierBasisVec q n v a j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfac]
  change fourierBasisVec q n u a i *
      (star (fourierBasisVec q n u a) ⬝ᵥ fourierBasisVec q n v a) *
      star (fourierBasisVec q n v a j) = 0
  rw [hinner, mul_zero, zero_mul]

/-- The maximally entangled state vector
$|\Phi_n\rangle = n^{-1/2} \sum_{i=1}^n |i\rangle \otimes |i\rangle$ on `Fin n × Fin n`. -/
noncomputable def maxEntangledKet (n : ℕ) : Fin n × Fin n → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt (n : ℝ))⁻¹ : ℂ) else 0

/-- The maximally entangled density matrix $|\Phi_n\rangle\langle\Phi_n|$ on `Fin n × Fin n`. -/
noncomputable def maxEntangledDensity (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.vecMulVec (maxEntangledKet n) (star (maxEntangledKet n))

/-- `maxEntangledDensity n` is a density matrix whenever `1 ≤ n`. -/
theorem isDensityMatrix_maxEntangledDensity {n : ℕ} (hn : 1 ≤ n) :
    (maxEntangledDensity n).IsDensityMatrix := by
  have hsqrt_inv := inv_sqrt_mul_inv_sqrt hn
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star (maxEntangledKet n), ?_⟩
  simp only [maxEntangledDensity, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, maxEntangledKet, Complex.star_def, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n,
          (if i = j then (Real.sqrt (n : ℝ) : ℂ)⁻¹ else 0) *
            (starRingEnd ℂ (if i = j then (Real.sqrt (n : ℝ) : ℂ)⁻¹ else 0)) =
        ((n : ℂ)⁻¹) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal, hsqrt_inv]
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Equation `eq:source-maximally-entangled-transpose`: for any `n × n` matrix `M`,
`Tr_A[(M ⊗ I) |Φ_n⟩⟨Φ_n|] = n⁻¹ • Mᵀ`. -/
theorem partialTraceLeft_kronecker_mul_maxEntangledDensity {n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    condState (maxEntangledDensity n) M = ((n : ℂ)⁻¹) • Mᵀ := by
  have hsqrt_inv := inv_sqrt_mul_inv_sqrt hn
  ext i j
  simp only [condState_def, Matrix.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, maxEntangledDensity, Matrix.vecMulVec_apply,
    Pi.star_apply, maxEntangledKet, Complex.star_def, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  have hinner_k' : ∀ x k : Fin n,
      ∑ k' : Fin n,
        (M x k * (if i = k' then (1 : ℂ) else 0)) *
          ((if k = k' then (Real.sqrt (n : ℝ) : ℂ)⁻¹ else 0) *
            starRingEnd ℂ (if x = j then (Real.sqrt (n : ℝ) : ℂ)⁻¹ else 0)) =
        (if k = i then (if x = j then M j i * (n : ℂ)⁻¹ else 0) else 0) := by
    intro x k
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      by_cases hki : k = i
      · subst hki
        by_cases hxj : x = j
        · subst hxj
          simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal, hsqrt_inv]
        · simp [hxj]
      · simp [hki]
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner_k']
  have hinner_k : ∀ x : Fin n,
      ∑ k : Fin n, (if k = i then (if x = j then M j i * (n : ℂ)⁻¹ else 0) else 0) =
        if x = j then M j i * (n : ℂ)⁻¹ else 0 := by
    intro x
    simp
  simp_rw [hinner_k]
  simp [Finset.sum_ite_eq', mul_comm]

/-- The Fourier rank-1 projective `n`-message protocol for `balancedHadamardGraph q ℓ n`, valid
for all `q ≥ 2`, `ℓ ≥ 1`, `n = q * ℓ` (without a parity assumption). -/
noncomputable def fourierSourceProtocol {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ)
    [NeZero q] :
    EntAssistedSourceProtocol (balancedHadamardGraph q ℓ n) n where
  dA := n
  dB := n
  σ := maxEntangledDensity n
  isDensity_σ := isDensityMatrix_maxEntangledDensity (by nlinarith)
  alicePOVM x a := fourierProj q n x a
  alicePOVM_isPOVM x := ⟨fun a ↦ fourierProj_posSemidef q n x a,
    sum_fourierProj (by nlinarith) x⟩
  bobEffect L a x :=
    if x = L.out.1 then (fourierProj q n L.out.1 a)ᵀ else 1 - (fourierProj q n L.out.1 a)ᵀ
  bobEffect_posSemidef u v huv a := by
    have hn1 : 1 ≤ n := by nlinarith
    have hP_proj : ∀ y : Fin n → ZMod q,
        (fourierProj q n y a)ᵀ * (fourierProj q n y a)ᵀ = (fourierProj q n y a)ᵀ := by
      intro y
      rw [← Matrix.transpose_mul, fourierProj_mul_eq_ite hn1 y a a]
      simp
    have hP_herm : ∀ y : Fin n → ZMod q, ((fourierProj q n y a)ᵀ)ᴴ = (fourierProj q n y a)ᵀ := by
      intro y
      have hh := (fourierProj_isHermitian q n y a).eq
      ext i j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congr_fun (congr_fun hh j) i
    split_ifs
    · have hp := hP_proj s(u, v).out.1
      have hh := hP_herm s(u, v).out.1
      have hsq : ((fourierProj q n s(u, v).out.1 a)ᵀ)ᴴ * (fourierProj q n s(u, v).out.1 a)ᵀ =
          (fourierProj q n s(u, v).out.1 a)ᵀ := by
        rw [hh, hp]
      rw [← hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · have hp := hP_proj s(u, v).out.1
      have hh := hP_herm s(u, v).out.1
      have hsq :
          (1 - (fourierProj q n s(u, v).out.1 a)ᵀ)ᴴ *
            (1 - (fourierProj q n s(u, v).out.1 a)ᵀ) =
          1 - (fourierProj q n s(u, v).out.1 a)ᵀ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh, Matrix.sub_mul,
          Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp]
        abel
      rw [← hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
  bobEffect_add u v huv a := by
    have hne : u ≠ v := (balancedHadamardGraph q ℓ n).ne_of_adj huv
    have hout : s(u, v).out.1 = u ∨ s(u, v).out.1 = v := by
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    rcases hout with h | h
    · simp [h, hne.symm]
    · simp [h, hne]
  zero_error u v huv a := by
    have hn1 : 1 ≤ n := by nlinarith
    have hne : u ≠ v := (balancedHadamardGraph q ℓ n).ne_of_adj huv
    have hout : s(u, v).out.1 = u ∨ s(u, v).out.1 = v := by
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    rw [trace_kronecker_mul_eq_trace_mul_condState,
      partialTraceLeft_kronecker_mul_maxEntangledDensity hn1]
    rcases hout with h | h
    · simp only [h, hne.symm, ↓reduceIte]
      have hP : (fourierProj q n u a)ᵀ * (fourierProj q n u a)ᵀ = (fourierProj q n u a)ᵀ := by
        rw [← Matrix.transpose_mul, fourierProj_mul_eq_ite hn1 u a a]
        simp
      rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, smul_zero,
        Matrix.trace_zero]
    · simp only [h, ↓reduceIte]
      have hP : (fourierProj q n v a)ᵀ * (fourierProj q n u a)ᵀ = 0 := by
        rw [← Matrix.transpose_mul, fourierProj_mul_eq_zero_of_adj hq hℓ hn huv a,
          Matrix.transpose_zero]
      rw [Matrix.mul_smul, hP, smul_zero, Matrix.trace_zero]

/-- Upper bound `χ*(Ω) ≤ n` valid in both parities (`\label{sec:source-coding}` /
`\label{app:prior-regimes}`). -/
theorem entAssistedChromaticNumber_balancedHadamardGraph_le {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] :
    entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) ≤ n :=
  entAssistedChromaticNumber_le_of_protocol (fourierSourceProtocol hq hℓ hn)

/-- Corollary `cor:source-coding`: for `2 ≤ q`, `1 ≤ ℓ`, `n = q * ℓ`, and `Even ((q - 1) * ℓ)`,
`entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n` and the fixed-length binary cost
is `Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = Nat.clog 2 n`. -/
theorem entAssistedChromaticNumber_balancedHadamardGraph_of_even {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] :
    entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n ∧
      Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = Nat.clog 2 n := by
  have hle := entAssistedChromaticNumber_balancedHadamardGraph_le hq hℓ hn
  have hτ := minAdjEigenvalue_balancedHadamardGraph_of_even hq hℓ hn hpar
  have hn3 : 3 ≤ n := three_le_of_even_balanced hq hℓ hn hpar
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hτ_neg : minAdjEigenvalue (balancedHadamardGraph q ℓ n) < 0 := by
    rw [hτ]
    exact div_neg_of_neg_of_pos (Left.neg_neg_iff.mpr hDpos) hn1_pos
  have hlow := one_sub_div_minAdjEigenvalue_le_entAssistedChromaticNumber
    (isRegularOfDegree_balancedHadamardGraph hq hℓ hn) hτ_neg
  have hcalc : 1 - (balancedDegree q ℓ n : ℝ) / minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
      (n : ℝ) := by
    rw [hτ]
    field_simp [hDpos.ne', hn1_pos.ne']
    ring
  rw [hcalc] at hlow
  have hge : n ≤ entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) := by exact_mod_cast hlow
  have heq : entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n := le_antisymm hle hge
  exact ⟨heq, by rw [heq]⟩

/-- Combined parity classification of `entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)`:
`n` when `(q - 1) * ℓ` is even and `2` when `(q - 1) * ℓ` is odd. -/
theorem entAssistedChromaticNumber_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] :
    (Even ((q - 1) * ℓ) → entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n) ∧
    (Odd ((q - 1) * ℓ) → entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = 2) :=
  ⟨fun h ↦ (entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn h).1,
   fun h ↦ (entAssistedChromaticNumber_balancedHadamardGraph_of_odd hq hℓ hn h).1⟩

/-- Informal theorem (Coding optimality in both parity cases, `\label{sec:introduction}`):
for `2 ≤ q`, `1 ≤ ℓ`, and `n = q * ℓ`, the minimum classical message alphabet size for
entanglement-assisted zero-error source coding under the balanced-difference promise is `n`
(fixed-length binary cost `Nat.clog 2 n`, attained by `fourierSourceProtocol`) when `(q - 1) * ℓ`
is even, and `2` (fixed-length cost `1` bit, attained without entanglement by `oddSourceProtocol`
with `dA = dB = 1`) when `(q - 1) * ℓ` is odd. -/
theorem coding_optimality_both_parities {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ)
    [NeZero q] :
    (Even ((q - 1) * ℓ) →
      entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n ∧
        Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = Nat.clog 2 n) ∧
    (∀ hodd : Odd ((q - 1) * ℓ),
      entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = 2 ∧
        Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = 1 ∧
        (oddSourceProtocol (n := n) hq hℓ hodd).dA = 1 ∧
        (oddSourceProtocol (n := n) hq hℓ hodd).dB = 1) :=
  ⟨fun h ↦ entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn h,
   fun hodd ↦
     let hres := entAssistedChromaticNumber_balancedHadamardGraph_of_odd hq hℓ hn hodd
     ⟨hres.1, hres.2, rfl, rfl⟩⟩

/-! ### 3. Parity Preprocessing Obstruction (`rem:parity-preprocessing`) and Near-Balanced Coding
(`cor:near-balanced-coding`) -/

/-- Remark `rem:parity-preprocessing`: no graph homomorphism exists from an even-parity balanced
Hadamard graph to any odd-parity balanced Hadamard graph. -/
theorem no_hom_balanced_even_to_odd {q ℓ n q' ℓ' n' : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] (hq' : 2 ≤ q') (hℓ' : 1 ≤ ℓ')
    (hn' : n' = q' * ℓ') (hodd : Odd ((q' - 1) * ℓ')) [NeZero q'] :
    IsEmpty (balancedHadamardGraph q ℓ n →g balancedHadamardGraph q' ℓ' n') := by
  refine ⟨fun f ↦ ?_⟩
  have hle := entAssistedChromaticNumber_le_of_hom f
  rw [(entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn hpar).1,
    (entAssistedChromaticNumber_balancedHadamardGraph_of_odd hq' hℓ' hn' hodd).1] at hle
  have hn3 : 3 ≤ n := three_le_of_even_balanced hq hℓ hn hpar
  omega

/-- The near-balanced characteristic graph on length `q * ℓ - 1` words over `ZMod q`: distinct
words `u, v` are adjacent iff there exists a deficient residue `r : ZMod q` such that in `v - u`,
`r` occurs `ℓ - 1` times and every other residue occurs `ℓ` times
(`\label{cor:near-balanced-coding}`). -/
def nearBalancedGraph (q ℓ : ℕ) : SimpleGraph (Fin (q * ℓ - 1) → ZMod q) where
  Adj u v :=
    u ≠ v ∧ ∃ r : ZMod q, ∀ a : ZMod q, letterCount (v - u) a = if a = r then ℓ - 1 else ℓ
  symm := ⟨fun u v ⟨hne, r, hr⟩ ↦ ⟨hne.symm, -r, fun a ↦ by
    have hneg : u - v = -(v - u) := (neg_sub v u).symm
    rw [hneg, letterCount_neg, hr (-a)]
    simp [neg_eq_iff_eq_neg]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma sum_nsmul_univ_zmod_eq_zero_of_even {q ℓ : ℕ} [NeZero q]
    (hpar : Even ((q - 1) * ℓ)) :
    ∑ c : ZMod q, ℓ • c = 0 := by
  have hsum_zmod : (∑ c' : ZMod q, c') = ((∑ k ∈ Finset.range q, k : ℕ) : ZMod q) := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun (c' : ZMod q) _ ↦ c'.val)
      (fun c' _ ↦ Finset.mem_range.mpr (ZMod.val_lt c'))
      (fun _ _ _ _ h ↦ ZMod.val_injective q h)
      (fun k hk ↦ ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt
        (Finset.mem_range.mp hk)⟩)
      (fun c' _ ↦ (ZMod.natCast_zmod_val c').symm)
  rcases hpar with ⟨m, hm⟩
  have h2 : (∑ k ∈ Finset.range q, k) * 2 = q * (q - 1) := Finset.sum_range_id_mul_two q
  have hnat : ℓ * (∑ k ∈ Finset.range q, k) = q * m := by
    have hmul : (ℓ * (∑ k ∈ Finset.range q, k)) * 2 = (q * m) * 2 := by
      calc (ℓ * (∑ k ∈ Finset.range q, k)) * 2
        _ = ℓ * ((∑ k ∈ Finset.range q, k) * 2) := by ring
        _ = ℓ * (q * (q - 1)) := by rw [h2]
        _ = q * ((q - 1) * ℓ) := by ring
        _ = q * (m + m) := by rw [hm]
        _ = (q * m) * 2 := by ring
    exact Nat.mul_right_cancel two_pos hmul
  rw [← Finset.smul_sum, hsum_zmod, nsmul_eq_mul, ← Nat.cast_mul, hnat]
  push_cast
  simp

/-- Checksum embedding `E(x) = (x_1, ..., x_{n-1}, -∑ x_j)` from `nearBalancedGraph q ℓ` to
`balancedHadamardGraph q ℓ (q * ℓ)`. -/
def checksumHom {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hpar : Even ((q - 1) * ℓ)) :
    nearBalancedGraph q ℓ →g balancedHadamardGraph q ℓ (q * ℓ) where
  toFun x := (Fin.snoc (α := fun _ ↦ ZMod q) x (-∑ j : Fin (q * ℓ - 1), x j)) ∘
    finCongr (Nat.sub_add_cancel (by nlinarith : 1 ≤ q * ℓ)).symm
  map_rel' {u v} huv := by
    have : NeZero q := ⟨by omega⟩
    rcases huv with ⟨_, r, hr⟩
    rw [balancedHadamardGraph_adj_iff hq hℓ]
    intro c
    have hcast : q * ℓ - 1 + 1 = q * ℓ := Nat.sub_add_cancel (by nlinarith)
    let d : Fin (q * ℓ) → ZMod q :=
      ((Fin.snoc (α := fun _ ↦ ZMod q) v (-∑ j, v j)) ∘ finCongr hcast.symm) -
        ((Fin.snoc (α := fun _ ↦ ZMod q) u (-∑ j, u j)) ∘ finCongr hcast.symm)
    have hd_def :
        d = (Fin.snoc (α := fun _ ↦ ZMod q) (v - u) (-∑ j, (v - u) j)) ∘
          finCongr hcast.symm := by
      ext j
      simp only [d, Pi.sub_apply, Function.comp_apply]
      obtain ⟨k, rfl⟩ := (finCongr hcast).surjective j
      have hcancel : finCongr hcast.symm (finCongr hcast k) = k := Fin.ext rfl
      simp only [hcancel]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [Fin.snoc_last, Finset.sum_sub_distrib]
        ring
      · simp
    have hsum_d : (-∑ j : Fin (q * ℓ - 1), (v - u) j) = r := by
      have hfib : ∑ j : Fin (q * ℓ - 1), (v - u) j =
          ∑ a : ZMod q, (letterCount (v - u) a) • a := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := v - u) (t := Finset.univ)
          (fun j _ ↦ Finset.mem_univ ((v - u) j))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h1 := Finset.sum_congr rfl fun j
            (hj : j ∈ Finset.univ.filter (fun j : Fin (q * ℓ - 1) ↦ (v - u) j = a)) ↦
          (Finset.mem_filter.mp hj).2
        rw [h1, Finset.sum_const, ← letterCount_def]
      have hsum_r : ∑ a : ZMod q, (letterCount (v - u) a) • a + r = ∑ a : ZMod q, ℓ • a := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase Finset.univ (fun a ↦ ℓ • a) (Finset.mem_univ r)]
        have hrest : ∑ a ∈ Finset.univ.erase r, (letterCount (v - u) a) • a =
            ∑ a ∈ Finset.univ.erase r, ℓ • a := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [hr a, Finset.ne_of_mem_erase ha, ↓reduceIte]
        rw [hrest]
        simp only [hr r, ↓reduceIte]
        have hl : (ℓ - 1) • r + r = ℓ • r := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          have hadd : (((ℓ - 1 : ℕ) : ZMod q) + 1) = ((ℓ : ℕ) : ZMod q) := by
            have hsub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
            calc (((ℓ - 1 : ℕ) : ZMod q) + 1) = ((ℓ - 1 + 1 : ℕ) : ZMod q) := by push_cast; rfl
              _ = ((ℓ : ℕ) : ZMod q) := by rw [hsub]
          calc ((ℓ - 1 : ℕ) : ZMod q) * r + r = (((ℓ - 1 : ℕ) : ZMod q) + 1) * r := by ring
            _ = ((ℓ : ℕ) : ZMod q) * r := by rw [hadd]
        rw [add_comm ((ℓ - 1) • r), add_assoc, hl, add_comm (ℓ • r)]
      rw [sum_nsmul_univ_zmod_eq_zero_of_even hpar] at hsum_r
      rw [hfib]
      exact neg_eq_of_add_eq_zero_right hsum_r
    rw [show (((Fin.snoc (α := fun _ ↦ ZMod q) v (-∑ j, v j)) ∘ finCongr hcast.symm) -
          ((Fin.snoc (α := fun _ ↦ ZMod q) u (-∑ j, u j)) ∘ finCongr hcast.symm)) = d from rfl,
      hd_def, hsum_d]
    have hcard_snoc :
        letterCount ((Fin.snoc (α := fun _ ↦ ZMod q) (v - u) r) ∘ finCongr hcast.symm) c =
          letterCount (Fin.snoc (α := fun _ ↦ ZMod q) (v - u) r) c := by
      simp only [letterCount_def]
      refine Finset.card_bij (fun j _ ↦ finCongr hcast.symm j)
        (fun j hj ↦ by simpa using hj)
        (fun _ _ _ _ h ↦ (finCongr hcast.symm).injective h)
        (fun k hk ↦ ⟨finCongr hcast k, by simpa using hk, by simp⟩)
    rw [hcard_snoc, letterCount_def]
    have hlast_card :
        (Finset.univ.filter fun j : Fin (q * ℓ - 1 + 1) ↦
          Fin.snoc (α := fun _ ↦ ZMod q) (v - u) r j = c).card =
          (if r = c then 1 else 0) +
            (Finset.univ.filter fun j : Fin (q * ℓ - 1) ↦ (v - u) j = c).card := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.card_filter]
      omega
    rw [hlast_card, ← letterCount_def, hr c]
    by_cases hrc : c = r
    · subst hrc; simp only [↓reduceIte]; omega
    · simp only [hrc, ↓reduceIte, Ne.symm hrc, zero_add]

/-- Deletion map `x ↦ (x₁, ..., x_{qℓ-1})` from `balancedHadamardGraph q ℓ (q * ℓ)` to
`nearBalancedGraph q ℓ`. -/
def dropLastHom {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hpar : Even ((q - 1) * ℓ)) :
    balancedHadamardGraph q ℓ (q * ℓ) →g nearBalancedGraph q ℓ where
  toFun x j := x (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))
  map_rel' {u v} huv := by
    have : NeZero q := ⟨by omega⟩
    have hn3 : 3 ≤ q * ℓ := three_le_of_even_balanced hq hℓ rfl hpar
    have hbal : IsBalancedShift q ℓ (q * ℓ) (v - u) :=
      (balancedHadamardGraph_adj_iff hq hℓ).mp huv
    let lastIdx : Fin (q * ℓ) := ⟨q * ℓ - 1, by omega⟩
    let r : ZMod q := (v - u) lastIdx
    have hne :
        (fun j : Fin (q * ℓ - 1) ↦
            u (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))) ≠
          (fun j : Fin (q * ℓ - 1) ↦
            v (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))) := by
      intro hEq
      have hzero : q * ℓ - 1 ≤ letterCount (v - u) 0 := by
        have hsub :
            (Finset.univ.image (fun j : Fin (q * ℓ - 1) ↦
              Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))) ⊆
            Finset.univ.filter (fun k : Fin (q * ℓ) ↦ (v - u) k = 0) := by
          intro k hk
          rw [Finset.mem_image] at hk
          rcases hk with ⟨j, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply]
          exact sub_eq_zero.mpr (congrFun hEq j).symm
        calc q * ℓ - 1 = (Finset.univ : Finset (Fin (q * ℓ - 1))).card := by simp
          _ = (Finset.univ.image (fun j : Fin (q * ℓ - 1) ↦
                Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))).card := by
              rw [Finset.card_image_of_injective]
              intro j₁ j₂ hj
              exact Fin.ext (by simpa using congrArg Fin.val hj)
          _ ≤ (Finset.univ.filter (fun k : Fin (q * ℓ) ↦ (v - u) k = 0)).card :=
              Finset.card_le_card hsub
          _ = letterCount (v - u) 0 := rfl
      rw [hbal 0] at hzero
      have h21 : (q - 1) * ℓ ≥ 2 := by
        rcases hpar with ⟨m, hm⟩
        have hpos : 0 < (q - 1) * ℓ := Nat.mul_pos (by omega) hℓ
        omega
      have hql : q * ℓ = (q - 1) * ℓ + ℓ := by
        calc q * ℓ = (q - 1 + 1) * ℓ := by rw [Nat.sub_add_cancel (by omega)]
          _ = (q - 1) * ℓ + ℓ := by ring
      omega
    refine ⟨hne, r, fun a ↦ ?_⟩
    have hpart :
        letterCount (v - u) a =
          letterCount
              ((fun j : Fin (q * ℓ - 1) ↦
                  v (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))) -
                (fun j : Fin (q * ℓ - 1) ↦
                  u (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1))))) a +
            if r = a then 1 else 0 := by
      have hcast : q * ℓ - 1 + 1 = q * ℓ := by omega
      have hsum_full :
          letterCount (v - u) a =
            ∑ k : Fin (q * ℓ - 1 + 1), if (v - u) (finCongr hcast k) = a then 1 else 0 := by
        rw [letterCount_def, Finset.card_filter]
        exact (Equiv.sum_comp (finCongr hcast)
          (fun k : Fin (q * ℓ) ↦ if (v - u) k = a then 1 else 0)).symm
      rw [hsum_full, Fin.sum_univ_castSucc]
      have hfirst :
          (∑ j : Fin (q * ℓ - 1), if (v - u) (finCongr hcast j.castSucc) = a then 1 else 0) =
            letterCount
              ((fun j : Fin (q * ℓ - 1) ↦
                  v (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1)))) -
                (fun j : Fin (q * ℓ - 1) ↦
                  u (Fin.castLT j (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (q * ℓ) 1))))) a := by
        rw [letterCount_def, Finset.card_filter]
        rfl
      have hlast : (finCongr hcast (Fin.last (q * ℓ - 1))) = lastIdx := by
        ext; simp [lastIdx]
      rw [hfirst, hlast]
    rw [hbal a] at hpart
    split_ifs with ha
    · subst ha
      simp only [↓reduceIte] at hpart
      omega
    · simp only [Ne.symm ha, ↓reduceIte, add_zero] at hpart
      exact hpart.symm

/-- Corollary `cor:near-balanced-coding` (one missing occurrence):
for `q ≥ 2`, `ℓ ≥ 1`, and `Even ((q - 1) * ℓ)`, the source-coding task on length `q * ℓ - 1`
words where one residue is deficient by `1` has optimal message alphabet size `q * ℓ` and
optimal fixed-length bit cost `Nat.clog 2 (q * ℓ)`. -/
theorem entAssistedChromaticNumber_nearBalancedGraph {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hpar : Even ((q - 1) * ℓ)) [NeZero q] :
    entAssistedChromaticNumber (nearBalancedGraph q ℓ) = q * ℓ ∧
      Nat.clog 2 (entAssistedChromaticNumber (nearBalancedGraph q ℓ)) = Nat.clog 2 (q * ℓ) := by
  have h1 := entAssistedChromaticNumber_le_of_hom (checksumHom hq hℓ hpar)
  have h2 := entAssistedChromaticNumber_le_of_hom (dropLastHom hq hℓ hpar)
  have hbal := (entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ rfl hpar).1
  rw [hbal] at h1 h2
  have heq : entAssistedChromaticNumber (nearBalancedGraph q ℓ) = q * ℓ := le_antisymm h1 h2
  exact ⟨heq, by rw [heq]⟩

end Papers.arxiv_2609_15757
