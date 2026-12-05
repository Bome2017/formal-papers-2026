module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo A. Pachon, Andres D. Gomez, "Path
   integral formulation of finite-dimensional quantum mechanics in discrete phase space",
   arXiv:2604.20776 (v1), https://arxiv.org/abs/2604.20776. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2604_20776.DiscreteWeyl
public import Papers.arxiv_2604_20776.WignerPropagator
public import Papers.arxiv_2604_20776.PathIntegral

/-!
# Applications to Single- and Two-Qutrit Systems (`d = 3`)

This module formalizes Section 6 of Pachón and Gómez (`arXiv:2604.20776v1`),
applying the discrete phase-space path integral to odd-prime qutrit systems (`d = 3`, where
`ω = exp(2π i / 3)` and `2⁻¹ = 2 (mod 3)`):

1. **Single qutrit under a diagonal Hamiltonian**:
   - The Hamiltonian `Ĥ = ℏ χ x̂ = ℏ χ diag(0, 1, 2)` and unitary evolution
     `Û(t) = diag(1, e^{-i χ t}, e^{-2 i χ t})`.
   - Initial momentum eigenstate `|p, 0⟩ = (1/√3)(1, 1, 1)^T`, density matrix `ρ̂(0) = (1/3) J`,
     Weyl symbol `ρ̃(k, j) = δ_{k, 0}`, and initial Wigner function `W_0(m, n) = (1/3) δ_{n, 0}`.
   - Exact time-evolved Wigner function at `χ t = π`, exhibiting Wigner negativity
     `W(0, 0, π/χ) = W(2, 0, π/χ) = -1/9 < 0` outside the qutrit Clifford group.
   - Exactness of the `N`-step discrete path integral at any finite `N ≥ 1`.

2. **Two interacting qutrits beyond the DTWA**:
   - Bipartite interaction `Ĥ = ℏ χ (x̂₁ ⊗ x̂₂)` on `(ℤ/3ℤ)⁴` (`81`
     phase-space points) and collapse of the `ξ = 0` sector to the uniform kernel `1 / 81` as
     `N → ∞`.
   - Exact reduced density matrix `(ρ̂₁)_{m m'}(t) = (1/9) ∑_{n=0}^2 e^{-i χ t n (m - m')}` and
     closed-form purity `Tr[ρ̂₁²(t)] = [27 + 4(1 + 2 cos χ t)² + 2(1 + 2 cos 2 χ t)²] / 81`.
   - Linear entropy `S_L(t) = 1 - Tr[ρ̂₁²(t)]`, short-time expansion
     `S_L(t) = 8 χ² t² / 9 + O(t⁴)`, periodicity `2π / χ`, symmetry
     about `χ t = π`, global maxima `S_L^{max} = 2 / 3` at `χ t = 2π / 3, 4π / 3`, revival at
     `χ t = 2π`, and exact values from Eq..
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_20776

open scoped ComplexConjugate ComplexOrder Matrix
open Complex WeylHeisenberg

private lemma inv_sqrt_three_mul_self :
    ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = ((3 : ℂ)⁻¹) := by
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = (3 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [← mul_inv, hsq]

/-! ### 1. Single qutrit under a diagonal Hamiltonian (`d = 3`) -/

section SingleQutrit

/-- Oddness of the qutrit Hilbert-space dimension `d = 3`. -/
theorem odd_three : Odd (3 : ℕ) := ⟨1, rfl⟩

/-- Cube of the primitive cube root of unity `ω = exp(2π i / 3)` is `1`. -/
theorem rootOfUnity_three_pow_three (a : ZMod 3) :
    rootOfUnity a ^ 3 = 1 := by
  rw [rootOfUnity_pow]
  have h3 : ((3 : ℕ) : ZMod 3) * a = 0 := by
    have : ((3 : ℕ) : ZMod 3) = 0 := rfl
    rw [this, zero_mul]
  rw [h3, rootOfUnity_zero]

private lemma zmod3_cases {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : ZMod 3) :
    P x := by
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

private lemma zmod3_sum {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma zmod3_inv_two : (2 : ZMod 3)⁻¹ = 2 := by
  have h : (2 : ZMod 3) * 2 = 1 := rfl
  exact inv_eq_of_mul_eq_one_right h

/-- Sum of the three cube roots of unity `1 + ω + ω² = 0`. -/
theorem sum_rootOfUnity_three :
    (1 : ℂ) + rootOfUnity (1 : ZMod 3) + rootOfUnity (2 : ZMod 3) = 0 := by
  have h := sum_rootOfUnity_mul (1 : ZMod 3)
  rw [zmod3_sum] at h
  simp only [one_mul, rootOfUnity_zero, show (1 : ZMod 3) ≠ 0 by decide, ite_false] at h
  linear_combination h

/-- Single-qutrit diagonal Hamiltonian `Ĥ = ℏ χ x̂ = ℏ χ diag(0, 1, 2)`. -/
def singleQutritH (chi hbar : ℝ) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  ((hbar : ℂ) * (chi : ℂ)) • positionOp 3

/-- Matrix entries of `singleQutritH`: `diag(0, ℏ χ, 2 ℏ χ)`. -/
theorem singleQutritH_apply (chi hbar : ℝ) (m n : ZMod 3) :
    singleQutritH chi hbar m n =
      if m = n then (hbar : ℂ) * (chi : ℂ) * (m.val : ℂ) else 0 := by
  simp only [singleQutritH, Matrix.smul_apply, positionOp_apply, smul_eq_mul]
  split_ifs with hmn
  · subst hmn; rfl
  · simp

/-- Single-qutrit unitary time-evolution operator
`Û(t) = diag(1, e^{-i χ t}, e^{-2 i χ t})`. -/
def singleQutritU (chi t : ℝ) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.diagonal fun m : ZMod 3 ↦
    Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (m.val : ℂ))

/-- Matrix entries of `singleQutritU`. -/
theorem singleQutritU_apply (chi t : ℝ) (m n : ZMod 3) :
    singleQutritU chi t m n =
      if m = n then Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (m.val : ℂ)) else 0 := by
  simp [singleQutritU, Matrix.diagonal_apply]

/-- `singleQutritU` equals the matrix exponential `exp(-(i t / ℏ) Ĥ)` for `ℏ ≠ 0`. -/
theorem singleQutritU_eq_exp {chi t hbar : ℝ} (hhbar : hbar ≠ 0) :
    singleQutritU chi t =
      NormedSpace.exp ((-Complex.I * (t : ℂ) / (hbar : ℂ)) • singleQutritH chi hbar) := by
  have hhbar_c : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hdiag : ((-Complex.I * (t : ℂ) / (hbar : ℂ)) • singleQutritH chi hbar) =
      Matrix.diagonal fun m : ZMod 3 ↦
        -Complex.I * (chi : ℂ) * (t : ℂ) * (m.val : ℂ) := by
    ext m n
    simp only [Matrix.smul_apply, singleQutritH_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hmn
    · field_simp [hhbar_c]
    · ring
  rw [hdiag, Matrix.exp_diagonal]
  ext m n
  simp [singleQutritU_apply, Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]

/-- Initial qutrit momentum eigenstate `|p, 0⟩ = (1 / √3)(1, 1, 1)^T`. -/
def singleQutritInitKet : ZMod 3 → ℂ :=
  momentumKet 3 0

/-- Initial qutrit density matrix `ρ̂(0) = |p, 0⟩⟨p, 0| = (1 / 3) J`. -/
def singleQutritInitRho : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.vecMulVec singleQutritInitKet (star singleQutritInitKet)

/-- Every matrix entry of `singleQutritInitRho` equals `1 / 3`. -/
theorem singleQutritInitRho_apply (m n : ZMod 3) :
    singleQutritInitRho m n = (3 : ℂ)⁻¹ := by
  simp only [singleQutritInitRho, Matrix.vecMulVec_apply, singleQutritInitKet, momentumKet_apply,
    mul_zero, rootOfUnity_zero, mul_one, Pi.star_apply, star_inv₀, Complex.star_def,
    Complex.conj_ofReal]
  exact inv_sqrt_three_mul_self

/-- Hermiticity of `singleQutritInitRho`. -/
theorem isHermitian_singleQutritInitRho :
    singleQutritInitRho.IsHermitian := by
  ext m n
  simp [Matrix.conjTranspose_apply, singleQutritInitRho_apply]

/-- `singleQutritInitRho` is a valid density matrix (`PosSemidef` and `trace = 1`). -/
theorem isDensityMatrix_singleQutritInitRho :
    singleQutritInitRho.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · simpa [singleQutritInitRho] using Matrix.posSemidef_vecMulVec_self_star singleQutritInitKet
  · simp only [Matrix.trace, Matrix.diag_apply, singleQutritInitRho_apply,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num

/-- Weyl symbol of the initial qutrit state: `ρ̃(k, j) = δ_{k, 0}` (independent of `j`). -/
theorem weylSymbol_singleQutritInitRho (k j : ZMod 3) :
    weylSymbol singleQutritInitRho k j = if k = 0 then 1 else 0 := by
  rw [weylSymbol_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, singleQutritInitRho_apply, dispOp_apply odd_three]
  rw [zmod3_sum]
  simp only [zmod3_sum, zmod3_inv_two]
  have hsum3 : (3 : ℂ)⁻¹ + (3 : ℂ)⁻¹ * rootOfUnity (1 : ZMod 3) +
      (3 : ℂ)⁻¹ * rootOfUnity (2 : ZMod 3) = 0 := by
    linear_combination (3 : ℂ)⁻¹ * sum_rootOfUnity_three
  induction k using zmod3_cases <;> induction j using zmod3_cases
  all_goals
    simp only [add_zero, zero_add, mul_zero, zero_mul, one_mul, mul_one,
      show (1 : ZMod 3) + 1 = 2 from rfl,
      show (1 : ZMod 3) + 2 = 0 from rfl,
      show (2 : ZMod 3) + 1 = 0 from rfl,
      show (2 : ZMod 3) + 2 = 1 from rfl,
      show (2 : ZMod 3) * 2 = 1 from rfl,
      show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide,
      ite_true, ite_false, rootOfUnity_zero]
  all_goals norm_num
  all_goals linear_combination hsum3

/-- Initial discrete Wigner function of `|p, 0⟩`: `W_0(m, n) = (1 / 3) δ_{n, 0}`. -/
theorem wignerFn_singleQutritInitRho (m n : ZMod 3) :
    wignerFn singleQutritInitRho m n = if n = 0 then 1 / 3 else 0 := by
  rw [wignerFn_def, wignerFnComplex_def]
  rw [Finset.sum_eq_single (0 : ZMod 3)]
  · simp only [weylSymbol_singleQutritInitRho, ite_true, one_mul, zero_mul, sub_zero]
    rw [zmod3_sum]
    induction n using zmod3_cases
    · simp only [mul_zero, rootOfUnity_zero, ite_true]
      norm_num
    · simp only [show (1 : ZMod 3) ≠ 0 by decide, ite_false, mul_one, Nat.cast_ofNat]
      have hsum := sum_rootOfUnity_three
      have hzero : (3 : ℂ)⁻¹ * ((3 : ℂ)⁻¹ *
          (rootOfUnity (0 : ZMod 3) + rootOfUnity (1 : ZMod 3) +
            rootOfUnity (2 : ZMod 3))) = 0 := by
        rw [rootOfUnity_zero]
        linear_combination (1 / 9 : ℂ) * hsum
      rw [hzero, Complex.zero_re]
    · simp only [show (2 : ZMod 3) ≠ 0 by decide, ite_false, zero_mul, one_mul, Nat.cast_ofNat]
      have hsum := sum_rootOfUnity_three
      have h2 : (2 : ZMod 3) * 2 = 1 := rfl
      rw [h2]
      have hzero : (3 : ℂ)⁻¹ * ((3 : ℂ)⁻¹ *
          (rootOfUnity (0 : ZMod 3) + rootOfUnity (2 : ZMod 3) +
            rootOfUnity (1 : ZMod 3))) = 0 := by
        rw [rootOfUnity_zero]
        linear_combination (1 / 9 : ℂ) * hsum
      rw [hzero, Complex.zero_re]
  · intro k _ hk
    simp [weylSymbol_singleQutritInitRho, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- At `χ t = π`, the evolution operator is `Û(π / χ) = diag(1, -1, 1)` (outside the qutrit
Clifford group). -/
theorem singleQutritU_pi {chi : ℝ} (hchi : chi ≠ 0) :
    singleQutritU chi (Real.pi / chi) =
      Matrix.diagonal fun m : ZMod 3 ↦ if m = 1 then (-1 : ℂ) else 1 := by
  have hchi_c : (chi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hchi
  ext m n
  simp only [singleQutritU_apply, Matrix.diagonal_apply]
  induction m using zmod3_cases <;> induction n using zmod3_cases
  all_goals
    simp only [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
      show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide, ite_false]
  · simp
  · have hval : ((1 : ZMod 3).val : ℂ) = 1 := Nat.cast_one
    simp only [ite_true, hval, Complex.ofReal_div]
    have harg : -Complex.I * (chi : ℂ) * ((Real.pi : ℂ) / (chi : ℂ)) * 1 =
        -(Real.pi * Complex.I) := by
      field_simp [hchi_c]
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · have hval : ((2 : ZMod 3).val : ℂ) = 2 := Nat.cast_ofNat
    simp only [ite_true, hval, Complex.ofReal_div]
    have harg : -Complex.I * (chi : ℂ) * ((Real.pi : ℂ) / (chi : ℂ)) * 2 =
        -(2 * Real.pi * Complex.I) := by
      field_simp [hchi_c]
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma phasePointOp_three_eq (m n b a : ZMod 3) :
    phasePointOp (d := 3) m n b a =
      if m - b - (a - b) * 2 = 0 then rootOfUnity (-(a - b) * n) else 0 := by
  rw [phasePointOp_def, Matrix.smul_apply, smul_eq_mul]
  change ((3 : ℂ)⁻¹ *
      (∑ k : ZMod 3, (∑ j : ZMod 3, rootOfUnity (k * m - j * n) • (dispOp k j)ᴴ)) b a) = _
  rw [Matrix.sum_apply]
  have hinner :
      (∑ k : ZMod 3, (∑ j : ZMod 3, rootOfUnity (k * m - j * n) • (dispOp k j)ᴴ) b a) =
        ∑ k : ZMod 3,
          rootOfUnity (k * (m - b - (a - b) * 2) - (a - b) * n) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      dispOp_apply odd_three, smul_eq_mul]
    rw [Finset.sum_eq_single (a - b)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by ring) h), rootOfUnity_star,
        ← rootOfUnity_add, zmod3_inv_two]
      congr 1
      ring
    · intro j _ hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by rw [h]; ring) hj), star_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hinner]
  have hfactor :
      (∑ k : ZMod 3, rootOfUnity (k * (m - b - (a - b) * 2) - (a - b) * n)) =
        rootOfUnity (-(a - b) * n) *
          ∑ k : ZMod 3, rootOfUnity (k * (m - b - (a - b) * 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← rootOfUnity_add]
    congr 1
    ring
  rw [hfactor]
  set c : ZMod 3 := m - b - (a - b) * 2
  by_cases hc : c = 0
  · simp only [hc, ite_true, mul_zero, rootOfUnity_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    have hsum0 : (∑ k : ZMod 3, rootOfUnity (k * c)) = 0 := by
      rw [zmod3_sum]
      revert hc
      induction c using zmod3_cases
      · intro hc; exact absurd rfl hc
      · intro _; simpa using sum_rootOfUnity_three
      · intro _
        have h2 : (2 : ZMod 3) * 2 = 1 := rfl
        have h1 : (1 : ZMod 3) * 2 = 2 := rfl
        have h0 : (0 : ZMod 3) * 2 = 0 := rfl
        simp only [h0, h1, h2, rootOfUnity_zero]
        linear_combination sum_rootOfUnity_three
    rw [hsum0, mul_zero, mul_zero]

/-- Time-evolved qutrit Wigner function at `χ t = π`:
`W(m, n, π/χ) = -1/9` for `(m, n) ∈ {(0, 0), (2, 0)}`, `1/3` for `(1, 0)`,
`2/9` for `m ∈ {0, 2}, n ∈ {1, 2}`, and `0` otherwise. -/
theorem wignerFn_singleQutrit_pi {chi : ℝ} (hchi : chi ≠ 0) (m n : ZMod 3) :
    wignerFn (singleQutritU chi (Real.pi / chi) * singleQutritInitRho *
        (singleQutritU chi (Real.pi / chi))ᴴ) m n =
      if n = 0 then
        if m = 1 then 1 / 3 else -(1 / 9)
      else
        if m = 1 then 0 else 2 / 9 := by
  rw [singleQutritU_pi hchi]
  set U : Matrix (ZMod 3) (ZMod 3) ℂ :=
    Matrix.diagonal fun a : ZMod 3 ↦ if a = 1 then (-1 : ℂ) else 1
  have hrho_t : ∀ a b : ZMod 3, (U * singleQutritInitRho * Uᴴ) a b =
      (((1 / 3 : ℝ) * (if a = 1 then (-1 : ℝ) else 1) *
        (if b = 1 then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
    intro a b
    simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      singleQutritInitRho_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp only [ite_true]
        split_ifs <;> norm_num
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact (h (Finset.mem_univ b)).elim
  rw [wignerFn_def, wignerFnComplex_eq_inv_card_mul_trace_phasePointOp odd_three, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, hrho_t, phasePointOp_three_eq]
  have hre1 : (rootOfUnity (1 : ZMod 3)).re + (rootOfUnity (2 : ZMod 3)).re = -1 := by
    have hre0 : ((1 : ℂ) + rootOfUnity (1 : ZMod 3) + rootOfUnity (2 : ZMod 3)).re = 0 := by
      rw [sum_rootOfUnity_three, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre0
    linarith
  have hstar12 : (rootOfUnity (2 : ZMod 3)).re = (rootOfUnity (1 : ZMod 3)).re := by
    have hs : star (rootOfUnity (1 : ZMod 3)) = rootOfUnity (2 : ZMod 3) := by
      rw [rootOfUnity_star]
      rfl
    rw [← hs, Complex.star_def, Complex.conj_re]
  have hroot_re : ∀ x : ZMod 3, (rootOfUnity x).re = if x = 0 then 1 else -(1 / 2) := by
    intro x
    induction x using zmod3_cases
    · simp only [ite_true, rootOfUnity_zero, Complex.one_re]
    · simp only [show (1 : ZMod 3) ≠ 0 by decide, ite_false]
      linarith
    · simp only [show (2 : ZMod 3) ≠ 0 by decide, ite_false]
      linarith
  have houter : ∀ z : ℂ, (((3 : ℕ) : ℂ)⁻¹ * z).re = (1 / 3 : ℝ) * z.re := by
    intro z; simp [Complex.mul_re]
  rw [houter]
  have hcollapse : ∀ a : ZMod 3,
      (∑ b : ZMod 3,
        (((1 / 3 : ℝ) * (if a = 1 then (-1 : ℝ) else 1) *
          (if b = 1 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
          if m - b - (a - b) * 2 = 0 then rootOfUnity (-(a - b) * n) else 0) =
      (((1 / 3 : ℝ) * (if a = 1 then (-1 : ℝ) else 1) *
        (if 2 * a - m = 1 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
        rootOfUnity (-(a - (2 * a - m)) * n) := by
    intro a
    rw [Finset.sum_eq_single (2 * a - m)]
    · congr 1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by ring) h)]
    · intro b _ hb
      refine mul_eq_zero_of_right _ ?_
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by linear_combination h) hb)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hite_true : ∀ {c : Prop} [Decidable c], c → ∀ (x y : ℝ),
      (if c then x else y) = x := fun hc x y ↦ by simp [hc]
  have hite_false : ∀ {c : Prop} [Decidable c], ¬c → ∀ (x y : ℝ),
      (if c then x else y) = y := fun hc x y ↦ by simp [hc]
  simp only [hcollapse, zmod3_sum, Complex.add_re, Complex.re_ofReal_mul, hroot_re]
  induction m using zmod3_cases <;> induction n using zmod3_cases
  all_goals
    repeat'
      first
      | rw [hite_true (by decide)]
      | rw [hite_false (by decide)]
    norm_num

/-- Wigner negativity at `(0, 0)` and `(2, 0)` for the evolved qutrit state at `χ t = π`. -/
theorem wignerFn_singleQutrit_pi_negativity {chi : ℝ} (hchi : chi ≠ 0) :
    wignerFn (singleQutritU chi (Real.pi / chi) * singleQutritInitRho *
        (singleQutritU chi (Real.pi / chi))ᴴ) 0 0 < 0 ∧
    wignerFn (singleQutritU chi (Real.pi / chi) * singleQutritInitRho *
        (singleQutritU chi (Real.pi / chi))ᴴ) 2 0 < 0 := by
  rw [wignerFn_singleQutrit_pi hchi 0 0, wignerFn_singleQutrit_pi hchi 2 0]
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp only [ite_true, h21, ite_false]
  norm_num

/-- Exactness of the `N`-step discrete Wigner propagator for the diagonal qutrit Hamiltonian
`singleQutritH` at any finite `N ≥ 1` (`τ = t / N`). -/
theorem singleQutrit_pathIntegral_exact {chi t : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (μ μ₀ : ZMod 3 × ZMod 3) :
    wignerPropagator (singleQutritU chi t) μ.1 μ.2 μ₀.1 μ₀.2 =
      ∑ γ : Fin (N - 1) → ZMod 3 × ZMod 3,
        ∏ i : Fin N,
          wignerPropagator (singleQutritU chi (t / (N : ℝ)))
            (slicePoint μ₀ μ γ (i.succ.cast (by omega))).1
            (slicePoint μ₀ μ γ (i.succ.cast (by omega))).2
            (slicePoint μ₀ μ γ (i.castSucc.cast (by omega))).1
            (slicePoint μ₀ μ γ (i.castSucc.cast (by omega))).2 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hU_pow : singleQutritU chi (t / ((M + 1 : ℕ) : ℝ)) ^ (M + 1) = singleQutritU chi t := by
    ext m n
    have hpow : ∀ k : ℕ, (singleQutritU chi (t / ((M + 1 : ℕ) : ℝ)) ^ k) m n =
        if m = n then
          Complex.exp (-Complex.I * (chi : ℂ) *
            ((t / ((M + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (m.val : ℂ)) ^ k
        else 0 := by
      intro k
      induction k generalizing n with
      | zero =>
        simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single m]
        · rw [ih m, singleQutritU_apply]
          simp only [ite_true]
          split_ifs with hmn
          · subst hmn; simp [pow_succ]
          · simp
        · intro r _ hr
          rw [ih r, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hr), zero_mul]
        · intro h; exact (h (Finset.mem_univ m)).elim
    rw [hpow (M + 1), singleQutritU_apply]
    split_ifs with hmn
    · subst hmn
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
      have hM_c : ((M + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hM_c]
    · rfl
  have hs := wignerPropagator_pow odd_three (singleQutritU chi (t / ((M + 1 : ℕ) : ℝ))) M μ μ₀
  rw [hU_pow] at hs
  simpa using hs

end SingleQutrit

/-! ### 2. Beyond the DTWA: two interacting qutrits (`d = 3`, `n = 2`) -/

section TwoQutrits

/-- Cardinality of the two-qutrit discrete phase space `(ℤ/3ℤ)⁴` is `3⁴ = 81`. -/
theorem card_twoQutritPhaseSpace :
    Fintype.card (PhasePoint 2 3) = 81 := by
  simp

/-- Two-qutrit interaction Hamiltonian `Ĥ = ℏ χ (x̂₁ ⊗ x̂₂)`
in the joint position basis `|x, m₁⟩ |x, m₂⟩` indexed by `ZMod 3 × ZMod 3`. -/
def twoQutritH (chi hbar : ℝ) :
    Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ :=
  Matrix.diagonal fun p : ZMod 3 × ZMod 3 ↦
    (hbar : ℂ) * (chi : ℂ) * (p.1.val : ℂ) * (p.2.val : ℂ)

/-- Two-qutrit unitary evolution operator `Û(t) = exp(-i χ t x̂₁ ⊗ x̂₂)`. -/
def twoQutritU (chi t : ℝ) :
    Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ :=
  Matrix.diagonal fun p : ZMod 3 × ZMod 3 ↦
    Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (p.1.val : ℂ) * (p.2.val : ℂ))

/-- `twoQutritU` equals the matrix exponential `exp(-(i t / ℏ) Ĥ)` for `ℏ ≠ 0`. -/
theorem twoQutritU_eq_exp {chi t hbar : ℝ} (hhbar : hbar ≠ 0) :
    twoQutritU chi t =
      NormedSpace.exp ((-Complex.I * (t : ℂ) / (hbar : ℂ)) • twoQutritH chi hbar) := by
  have hhbar_c : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hdiag : ((-Complex.I * (t : ℂ) / (hbar : ℂ)) • twoQutritH chi hbar) =
      Matrix.diagonal fun p : ZMod 3 × ZMod 3 ↦
        -Complex.I * (chi : ℂ) * (t : ℂ) * (p.1.val : ℂ) * (p.2.val : ℂ) := by
    ext p q
    simp only [Matrix.smul_apply, twoQutritH, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hpq
    · field_simp [hhbar_c]
    · ring
  rw [hdiag, Matrix.exp_diagonal]
  ext p q
  simp [twoQutritU, Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ]

/-- In the continuum limit `N → ∞`, the `ξ = 0` sector of the two-qutrit path integral
(`d = 3`, `n = 2`) collapses to the uniform kernel `1 / 81`, carrying zero dynamical
information. -/
theorem twoQutrit_xiZeroSector_lim (Hfn : PhasePoint 2 3 → ℂ) (t hbar : ℂ)
    (μ_N μ_0 : PhasePoint 2 3) :
    Filter.Tendsto (fun N : ℕ ↦ xiZeroSector Hfn t hbar N μ_N μ_0)
      Filter.atTop (nhds ((81 : ℂ)⁻¹)) := by
  have h := tendsto_xiZeroSector_atTop (n := 2) (d := 3) Hfn t hbar μ_N μ_0
  norm_num at h
  simpa using h

/-- Initial two-qutrit product state `|ψ(0)⟩ = |p, 0⟩ ⊗ |p, 0⟩ = (1 / 3) ∑_{m, n} |x, m⟩ |x, n⟩`. -/
def twoQutritInitKet : ZMod 3 × ZMod 3 → ℂ :=
  fun p ↦ singleQutritInitKet p.1 * singleQutritInitKet p.2

/-- Every amplitude of `twoQutritInitKet` equals `1 / 3`. -/
theorem twoQutritInitKet_apply (p : ZMod 3 × ZMod 3) :
    twoQutritInitKet p = (3 : ℂ)⁻¹ := by
  simp only [twoQutritInitKet, singleQutritInitKet, momentumKet_apply, mul_zero,
    rootOfUnity_zero, mul_one]
  exact inv_sqrt_three_mul_self

/-- Initial product Wigner function `W_0(μ) = W^{(1)}_0(m₁, n₁) W^{(2)}_0(m₂, n₂)` on
`PhasePoint 2 3`. -/
def twoQutritInitWigner (μ : PhasePoint 2 3) : ℝ :=
  wignerFn singleQutritInitRho (μ 0).1 (μ 0).2 *
    wignerFn singleQutritInitRho (μ 1).1 (μ 1).2

/-- Closed-form evaluation of `twoQutritInitWigner`: `1 / 9` on the 9 points with `n₁ = n₂ = 0`,
and `0` elsewhere on `(ℤ/3ℤ)⁴`. -/
theorem twoQutritInitWigner_apply (μ : PhasePoint 2 3) :
    twoQutritInitWigner μ =
      if (μ 0).2 = 0 ∧ (μ 1).2 = 0 then 1 / 9 else 0 := by
  by_cases h0 : (μ 0).2 = 0 <;> by_cases h1 : (μ 1).2 = 0 <;>
    simp only [twoQutritInitWigner, wignerFn_singleQutritInitRho, h0, h1,
      and_self, and_true, and_false, ite_true, ite_false] <;>
    norm_num

/-- Total phase-space weight of `twoQutritInitWigner` over all `81` points of `(ℤ/3ℤ)⁴` is `1`. -/
theorem sum_twoQutritInitWigner_eq_one :
    ∑ μ : PhasePoint 2 3, twoQutritInitWigner μ = 1 := by
  simp only [twoQutritInitWigner]
  have hprod : (∑ μ : Fin 2 → ZMod 3 × ZMod 3,
      ∏ i : Fin 2, wignerFn singleQutritInitRho (μ i).1 (μ i).2) =
      ∏ i : Fin 2, ∑ x : ZMod 3 × ZMod 3, wignerFn singleQutritInitRho x.1 x.2 :=
    (Fintype.prod_sum fun _ : Fin 2 ↦ fun x : ZMod 3 × ZMod 3 ↦
      wignerFn singleQutritInitRho x.1 x.2).symm
  have h1 : (∑ x : ZMod 3 × ZMod 3, wignerFn singleQutritInitRho x.1 x.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact sum_wignerFn_eq_one isDensityMatrix_singleQutritInitRho
  calc ∑ μ : PhasePoint 2 3,
        wignerFn singleQutritInitRho (μ 0).1 (μ 0).2 *
          wignerFn singleQutritInitRho (μ 1).1 (μ 1).2
      = ∑ μ : Fin 2 → ZMod 3 × ZMod 3,
          ∏ i : Fin 2, wignerFn singleQutritInitRho (μ i).1 (μ i).2 := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Fin.prod_univ_two]
    _ = ∏ i : Fin 2, ∑ x : ZMod 3 × ZMod 3, wignerFn singleQutritInitRho x.1 x.2 := hprod
    _ = 1 := by simp [h1]

/-- Time-evolved two-qutrit pure state
`|ψ(t)⟩ = (1 / 3) ∑_{m, n} e^{-i χ t m n} |x, m⟩ |x, n⟩`. -/
def twoQutritEvolvedKet (chi t : ℝ) (p : ZMod 3 × ZMod 3) : ℂ :=
  (3 : ℂ)⁻¹ * Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (p.1.val : ℂ) * (p.2.val : ℂ))

/-- `twoQutritEvolvedKet` equals `twoQutritU chi t *ᵥ twoQutritInitKet`. -/
theorem twoQutritEvolvedKet_eq_mulVec (chi t : ℝ) :
    twoQutritEvolvedKet chi t = Matrix.mulVec (twoQutritU chi t) twoQutritInitKet := by
  ext p
  simp only [twoQutritEvolvedKet, Matrix.mulVec, dotProduct, twoQutritU, Matrix.diagonal_apply,
    twoQutritInitKet_apply]
  rw [Finset.sum_eq_single p]
  · simp [mul_comm]
  · intro q _ hq; simp [Ne.symm hq]
  · intro h; exact (h (Finset.mem_univ p)).elim

/-- Joint density matrix `ρ̂(t) = |ψ(t)⟩⟨ψ(t)|` of the two interacting qutrits. -/
def twoQutritEvolvedRho (chi t : ℝ) :
    Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ :=
  Matrix.vecMulVec (twoQutritEvolvedKet chi t) (star (twoQutritEvolvedKet chi t))

/-- Reduced density matrix `ρ̂₁(t) = Tr₂[ρ̂(t)]` of the first qutrit. -/
def twoQutritReducedRho (chi t : ℝ) : Matrix (ZMod 3) (ZMod 3) ℂ :=
  Matrix.partialTraceRight (twoQutritEvolvedRho chi t)

/-- Closed-form matrix elements of the reduced density matrix:
`(ρ̂₁)_{m m'}(t) = (1 / 9) ∑_{n : ZMod 3} e^{-i χ t n (m - m')}`. -/
theorem twoQutritReducedRho_apply (chi t : ℝ) (m m' : ZMod 3) :
    twoQutritReducedRho chi t m m' =
      (9 : ℂ)⁻¹ * ∑ n : ZMod 3,
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (n.val : ℂ) *
          ((m.val : ℂ) - (m'.val : ℂ))) := by
  simp only [twoQutritReducedRho, Matrix.partialTraceRight_apply, twoQutritEvolvedRho,
    Matrix.vecMulVec_apply, Pi.star_apply, twoQutritEvolvedKet, star_mul', star_inv₀,
    star_ofNat, ← Complex.exp_conj, Complex.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcoeff : (3 : ℂ)⁻¹ * (3 : ℂ)⁻¹ = (9 : ℂ)⁻¹ := by norm_num
  calc (3 : ℂ)⁻¹ * Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (m.val : ℂ) * (n.val : ℂ)) *
        ((3 : ℂ)⁻¹ * Complex.exp
          ((starRingEnd ℂ) (-Complex.I * (chi : ℂ) * (t : ℂ) * (m'.val : ℂ) * (n.val : ℂ))))
      = ((3 : ℂ)⁻¹ * (3 : ℂ)⁻¹) *
          (Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * (m.val : ℂ) * (n.val : ℂ)) *
           Complex.exp
            ((starRingEnd ℂ) (-Complex.I * (chi : ℂ) * (t : ℂ) * (m'.val : ℂ) * (n.val : ℂ)))) := by
        ring
    _ = (9 : ℂ)⁻¹ * Complex.exp
          (-Complex.I * (chi : ℂ) * (t : ℂ) * (m.val : ℂ) * (n.val : ℂ) +
           (starRingEnd ℂ) (-Complex.I * (chi : ℂ) * (t : ℂ) * (m'.val : ℂ) * (n.val : ℂ))) := by
        rw [hcoeff, ← Complex.exp_add]
    _ = (9 : ℂ)⁻¹ * Complex.exp
          (-Complex.I * (chi : ℂ) * (t : ℂ) * (n.val : ℂ) * ((m.val : ℂ) - (m'.val : ℂ))) := by
        congr 2
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
        ring

/-- Hermiticity of the reduced density matrix `ρ̂₁(t)`. -/
theorem isHermitian_twoQutritReducedRho (chi t : ℝ) :
    (twoQutritReducedRho chi t).IsHermitian := by
  ext m m'
  simp only [Matrix.conjTranspose_apply, twoQutritReducedRho_apply, star_mul', star_inv₀,
    star_ofNat, star_sum, ← Complex.exp_conj, Complex.star_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  simp only [map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  ring

/-- Unit trace `Tr[ρ̂₁(t)] = 1` of the reduced density matrix. -/
theorem trace_twoQutritReducedRho (chi t : ℝ) :
    (twoQutritReducedRho chi t).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, twoQutritReducedRho_apply, sub_self, mul_zero,
    Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

/-- Helper trigonometric identity:
`(1 + e^{i θ} + e^{2 i θ}) * (1 + e^{-i θ} + e^{-2 i θ}) = (1 + 2 cos θ)²` in `ℂ`. -/
private theorem trig_sum_mul_conj (θ : ℝ) :
    (1 + Complex.exp (Complex.I * θ) + Complex.exp (2 * Complex.I * θ)) *
      (1 + Complex.exp (-Complex.I * θ) + Complex.exp (-2 * Complex.I * θ)) =
    ((1 + 2 * Real.cos θ) ^ 2 : ℝ) := by
  have h1 : Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) =
      2 * (Real.cos θ : ℂ) := by
    have ha : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    have hb : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have h2 : Complex.exp (2 * Complex.I * θ) + Complex.exp (-2 * Complex.I * θ) =
      2 * (Real.cos (2 * θ) : ℂ) := by
    have ha : 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : -2 * Complex.I * (θ : ℂ) = ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    have hneg : -2 * θ = -(2 * θ) := by ring
    rw [hneg, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hprod1 : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]
    have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hprod2 : Complex.exp (2 * Complex.I * θ) * Complex.exp (-2 * Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]
    have h0 : 2 * Complex.I * (θ : ℂ) + -2 * Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hcross1 : Complex.exp (Complex.I * θ) * Complex.exp (-2 * Complex.I * θ) =
      Complex.exp (-Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hcross2 : Complex.exp (2 * Complex.I * θ) * Complex.exp (-Complex.I * θ) =
      Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hcomm : Complex.exp (-Complex.I * θ) + Complex.exp (Complex.I * θ) =
      Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) := add_comm _ _
  have hexpand :
      (1 + Complex.exp (Complex.I * θ) + Complex.exp (2 * Complex.I * θ)) *
        (1 + Complex.exp (-Complex.I * θ) + Complex.exp (-2 * Complex.I * θ)) =
      1 + Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) +
        Complex.exp (2 * Complex.I * θ) * Complex.exp (-2 * Complex.I * θ) +
        (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) +
        (Complex.exp (2 * Complex.I * θ) + Complex.exp (-2 * Complex.I * θ)) +
        (Complex.exp (Complex.I * θ) * Complex.exp (-2 * Complex.I * θ) +
         Complex.exp (2 * Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by ring
  rw [hexpand, hprod1, hprod2, hcross1, hcross2, hcomm, h1, h2, Real.cos_two_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

/-- Closed-form purity of the reduced density matrix:
`Tr[ρ̂₁²(t)] = [27 + 4(1 + 2 cos χ t)² + 2(1 + 2 cos 2 χ t)²] / 81`. -/
theorem trace_twoQutritReducedRho_sq (chi t : ℝ) :
    (twoQutritReducedRho chi t * twoQutritReducedRho chi t).trace =
      (((27 + 4 * (1 + 2 * Real.cos (chi * t)) ^ 2 +
        2 * (1 + 2 * Real.cos (2 * chi * t)) ^ 2) / 81 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, twoQutritReducedRho_apply]
  change ∑ i : Fin 3, ∑ j : Fin 3,
      ((9 : ℂ)⁻¹ * ∑ k : Fin 3,
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * ((k : ZMod 3).val : ℂ) *
          (((i : ZMod 3).val : ℂ) - ((j : ZMod 3).val : ℂ)))) *
      ((9 : ℂ)⁻¹ * ∑ k : Fin 3,
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * ((k : ZMod 3).val : ℂ) *
          (((j : ZMod 3).val : ℂ) - ((i : ZMod 3).val : ℂ)))) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  have hv0 : (((0 : Fin 3) : ZMod 3).val : ℂ) = 0 := Nat.cast_zero
  have hv1 : (((1 : Fin 3) : ZMod 3).val : ℂ) = 1 := Nat.cast_one
  have hv2 : (((2 : Fin 3) : ZMod 3).val : ℂ) = 2 := Nat.cast_ofNat
  simp only [hv0, hv1, hv2, mul_zero, sub_self, Complex.exp_zero]
  have h1 := trig_sum_mul_conj (chi * t)
  have h2 := trig_sum_mul_conj (2 * chi * t)
  simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at h1 h2
  have hpair1 :
      (1 + Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (0 - 1)) +
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (0 - 1))) *
      (1 + Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (1 - 0)) +
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (1 - 0))) =
      (1 + 2 * (Real.cos (chi * t) : ℂ)) ^ 2 := by
    have ha1 : -Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (0 - 1) =
        Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    have ha2 : -Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (0 - 1) =
        2 * Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    have hb1 : -Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (1 - 0) =
        -Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    have hb2 : -Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (1 - 0) =
        -2 * Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    rw [ha1, ha2, hb1, hb2]
    exact h1
  have hpair2 :
      (1 + Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (1 - 2)) +
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (1 - 2))) *
      (1 + Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (2 - 1)) +
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (2 - 1))) =
      (1 + 2 * (Real.cos (chi * t) : ℂ)) ^ 2 := by
    have ha1 : -Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (1 - 2) =
        Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    have ha2 : -Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (1 - 2) =
        2 * Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    have hb1 : -Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (2 - 1) =
        -Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    have hb2 : -Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (2 - 1) =
        -2 * Complex.I * ((chi : ℂ) * (t : ℂ)) := by ring
    rw [ha1, ha2, hb1, hb2]
    exact h1
  have hpair02 :
      (1 + Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (0 - 2)) +
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (0 - 2))) *
      (1 + Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (2 - 0)) +
        Complex.exp (-Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (2 - 0))) =
      (1 + 2 * (Real.cos (2 * chi * t) : ℂ)) ^ 2 := by
    have ha1 : -Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (0 - 2) =
        Complex.I * (2 * (chi : ℂ) * (t : ℂ)) := by ring
    have ha2 : -Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (0 - 2) =
        2 * Complex.I * (2 * (chi : ℂ) * (t : ℂ)) := by ring
    have hb1 : -Complex.I * (chi : ℂ) * (t : ℂ) * 1 * (2 - 0) =
        -Complex.I * (2 * (chi : ℂ) * (t : ℂ)) := by ring
    have hb2 : -Complex.I * (chi : ℂ) * (t : ℂ) * 2 * (2 - 0) =
        -2 * Complex.I * (2 * (chi : ℂ) * (t : ℂ)) := by ring
    rw [ha1, ha2, hb1, hb2]
    exact h2
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one, zero_mul, Complex.exp_zero]
  linear_combination (2 / 81 : ℂ) * hpair1 + (2 / 81 : ℂ) * hpair2 + (2 / 81 : ℂ) * hpair02

/-- Linear entropy `S_L(t) = 1 - Tr[ρ̂₁²(t)]` of the first qutrit. -/
def twoQutritLinearEntropy (chi t : ℝ) : ℝ :=
  1 - ((twoQutritReducedRho chi t * twoQutritReducedRho chi t).trace).re

/-- Exact closed-form expression for `twoQutritLinearEntropy`:
`S_L(t) = 1 - [27 + 4(1 + 2 cos χ t)² + 2(1 + 2 cos 2 χ t)²] / 81`. -/
theorem twoQutritLinearEntropy_eq (chi t : ℝ) :
    twoQutritLinearEntropy chi t =
      1 - (27 + 4 * (1 + 2 * Real.cos (chi * t)) ^ 2 +
        2 * (1 + 2 * Real.cos (2 * chi * t)) ^ 2) / 81 := by
  rw [twoQutritLinearEntropy, trace_twoQutritReducedRho_sq, Complex.ofReal_re]

/-- Polynomial identity expressing `S_L(t)` in terms of `c = cos(χ t)`:
`S_L(t) = (16 / 81) (1 - c) (2 c³ + 2 c² + 2 c + 3)`. -/
theorem twoQutritLinearEntropy_eq_poly_cos (chi t : ℝ) :
    twoQutritLinearEntropy chi t =
      (16 / 81) * (1 - Real.cos (chi * t)) *
        (2 * Real.cos (chi * t) ^ 3 + 2 * Real.cos (chi * t) ^ 2 +
          2 * Real.cos (chi * t) + 3) := by
  rw [twoQutritLinearEntropy_eq]
  have h2 : 2 * chi * t = 2 * (chi * t) := by ring
  rw [h2, Real.cos_two_mul]
  ring

/-- Non-negativity `0 ≤ S_L(t)` at all times `t`. -/
theorem twoQutritLinearEntropy_nonneg (chi t : ℝ) :
    0 ≤ twoQutritLinearEntropy chi t := by
  rw [twoQutritLinearEntropy_eq_poly_cos]
  have hle : Real.cos (chi * t) ≤ 1 := Real.cos_le_one _
  have hge : -1 ≤ Real.cos (chi * t) := Real.neg_one_le_cos _
  have h1 : 0 ≤ 1 - Real.cos (chi * t) := by linarith
  have h2 : 0 ≤ 2 * Real.cos (chi * t) ^ 3 + 2 * Real.cos (chi * t) ^ 2 +
      2 * Real.cos (chi * t) + 3 := by
    nlinarith [sq_nonneg (Real.cos (chi * t) + 1)]
  positivity

/-- Global upper bound `S_L(t) ≤ 2 / 3` (maximally mixed qutrit bound) at all times `t`. -/
theorem twoQutritLinearEntropy_le_two_thirds (chi t : ℝ) :
    twoQutritLinearEntropy chi t ≤ 2 / 3 := by
  rw [twoQutritLinearEntropy_eq]
  have hsq1 : 0 ≤ (1 + 2 * Real.cos (chi * t)) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (1 + 2 * Real.cos (2 * chi * t)) ^ 2 := sq_nonneg _
  linarith

/-- Short-time quantitative error bound:
`|S_L(t) - 8 χ² t² / 9| ≤ (40 / 27) χ⁴ t⁴` for all `t ∈ ℝ`. -/
theorem twoQutritLinearEntropy_shortTime_bound (chi t : ℝ) :
    |twoQutritLinearEntropy chi t - 8 * chi ^ 2 * t ^ 2 / 9| ≤
      (40 / 27) * chi ^ 4 * t ^ 4 := by
  set θ : ℝ := chi * t
  set c : ℝ := Real.cos θ
  set s : ℝ := Real.sin (θ / 2)
  have h1sub : 1 - c = 2 * s ^ 2 := by
    have hcos : c = Real.cos (2 * (θ / 2)) := by
      dsimp only [c]
      congr 1; ring
    rw [hcos, Real.cos_two_mul']
    have hpyth := Real.cos_sq_add_sin_sq (θ / 2)
    dsimp only [s]
    linarith
  have hs_le : |s| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hs_sq : s ^ 2 ≤ θ ^ 2 / 4 := by
    have h : s ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr hs_le
    linarith [show (θ / 2) ^ 2 = θ ^ 2 / 4 by ring]
  have hc_le : c ≤ 1 := Real.cos_le_one θ
  have hc_ge : -1 ≤ c := Real.neg_one_le_cos θ
  have hpoly_bound : |2 * c ^ 3 + 2 * c ^ 2 + 2 * c - 6| ≤ 24 * s ^ 2 := by
    have hfac : 2 * c ^ 3 + 2 * c ^ 2 + 2 * c - 6 =
        -(1 - c) * (2 * c ^ 2 + 4 * c + 6) := by ring
    rw [hfac, h1sub, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2)]
    have hquad_pos : 0 ≤ 2 * c ^ 2 + 4 * c + 6 := by nlinarith [sq_nonneg (c + 1)]
    have hquad_le : 2 * c ^ 2 + 4 * c + 6 ≤ 12 := by nlinarith
    rw [abs_of_nonneg hquad_pos]
    nlinarith [sq_nonneg s]
  have hdiff1 : |twoQutritLinearEntropy chi t - (16 / 9) * (1 - c)| ≤
      (16 / 27) * θ ^ 4 := by
    rw [twoQutritLinearEntropy_eq_poly_cos]
    have hrew : (16 / 81) * (1 - c) * (2 * c ^ 3 + 2 * c ^ 2 + 2 * c + 3) -
        (16 / 9) * (1 - c) =
        (16 / 81) * (1 - c) * (2 * c ^ 3 + 2 * c ^ 2 + 2 * c - 6) := by ring
    change |(16 / 81) * (1 - c) * (2 * c ^ 3 + 2 * c ^ 2 + 2 * c + 3) - (16 / 9) * (1 - c)| ≤ _
    rw [hrew, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ (16 / 81) * (1 - c)), h1sub]
    have hs4 : s ^ 4 ≤ θ ^ 4 / 16 := by
      have h : (s ^ 2) ^ 2 ≤ (θ ^ 2 / 4) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg s) hs_sq 2
      linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring, show (θ ^ 2 / 4) ^ 2 = θ ^ 4 / 16 by ring]
    have hstep : (16 / 81) * (2 * s ^ 2) * |2 * c ^ 3 + 2 * c ^ 2 + 2 * c - 6| ≤
        (16 / 81) * (2 * s ^ 2) * (24 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly_bound (by positivity)
    linarith [show (16 / 81) * (2 * s ^ 2) * (24 * s ^ 2) = (256 / 27) * s ^ 4 by ring]
  have hsin_cub : |θ / 2 - s| ≤ 2 * |θ / 2| ^ 3 := by
    set u : ℝ := θ / 2
    by_cases hu : |u| ≤ 1
    · have hb := Real.sin_bound hu
      have htri : |u - Real.sin u| ≤
          |Real.sin u - (u - u ^ 3 / 6)| + |u ^ 3 / 6| := by
        have hdecomp : u - Real.sin u =
            -(Real.sin u - (u - u ^ 3 / 6)) + u ^ 3 / 6 := by ring
        rw [hdecomp]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have hu3 : |u ^ 3 / 6| = |u| ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      have hu5 : |u| ^ 5 ≤ |u| ^ 3 := by
        have h5 : |u| ^ 5 = |u| ^ 3 * |u| ^ 2 := by ring
        have hu2 : |u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg u]
        nlinarith [pow_nonneg (abs_nonneg u) 3]
      have hpos3 : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
      change |u - Real.sin u| ≤ 2 * |u| ^ 3
      linarith
    · push Not at hu
      have htri : |u - Real.sin u| ≤ |u| + |Real.sin u| := by
        simpa [sub_eq_add_neg] using abs_add_le u (-Real.sin u)
      have hsin1 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one u
      have hu_lt : |u| ≤ |u| ^ 3 := by nlinarith [sq_nonneg (|u| - 1)]
      have h1_lt : (1 : ℝ) ≤ |u| ^ 3 := by nlinarith
      change |u - Real.sin u| ≤ 2 * |u| ^ 3
      linarith
  have hdiff2 : |(16 / 9) * (1 - c) - 8 * chi ^ 2 * t ^ 2 / 9| ≤
      (8 / 9) * θ ^ 4 := by
    have hrew : (16 / 9) * (1 - c) - 8 * chi ^ 2 * t ^ 2 / 9 =
        -(32 / 9) * ((θ / 2 - s) * (θ / 2 + s)) := by
      rw [h1sub]
      simp only [θ]
      ring
    rw [hrew, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32 / 9)]
    have hsum_le : |θ / 2 + s| ≤ 2 * |θ / 2| := by
      calc |θ / 2 + s| ≤ |θ / 2| + |s| := abs_add_le _ _
        _ ≤ |θ / 2| + |θ / 2| := by linarith [hs_le]
        _ = 2 * |θ / 2| := by ring
    have hprod : |θ / 2 - s| * |θ / 2 + s| ≤ 4 * (θ / 2) ^ 4 := by
      calc |θ / 2 - s| * |θ / 2 + s|
          ≤ (2 * |θ / 2| ^ 3) * (2 * |θ / 2|) :=
            mul_le_mul hsin_cub hsum_le (abs_nonneg _) (by positivity)
        _ = 4 * |θ / 2| ^ 4 := by ring
        _ = 4 * (θ / 2) ^ 4 := by
            have h4 : |θ / 2| ^ 4 = ((θ / 2) ^ 2) ^ 2 := by
              rw [show |θ / 2| ^ 4 = (|θ / 2| ^ 2) ^ 2 by ring, sq_abs]
            rw [h4]; ring
    linarith [show (4 * (θ / 2) ^ 4 : ℝ) = θ ^ 4 / 4 by ring]
  have htri : |twoQutritLinearEntropy chi t - 8 * chi ^ 2 * t ^ 2 / 9| ≤
      |twoQutritLinearEntropy chi t - (16 / 9) * (1 - c)| +
      |(16 / 9) * (1 - c) - 8 * chi ^ 2 * t ^ 2 / 9| := by
    have hdecomp : twoQutritLinearEntropy chi t - 8 * chi ^ 2 * t ^ 2 / 9 =
        (twoQutritLinearEntropy chi t - (16 / 9) * (1 - c)) +
        ((16 / 9) * (1 - c) - 8 * chi ^ 2 * t ^ 2 / 9) := by ring
    rw [hdecomp]
    exact abs_add_le _ _
  have hθ4 : θ ^ 4 = chi ^ 4 * t ^ 4 := by simp only [θ]; ring
  linarith

/-- Periodicity `S_L(t + 2π / χ) = S_L(t)`. -/
theorem twoQutritLinearEntropy_periodic {chi : ℝ} (hchi : chi ≠ 0) (t : ℝ) :
    twoQutritLinearEntropy chi (t + 2 * Real.pi / chi) = twoQutritLinearEntropy chi t := by
  rw [twoQutritLinearEntropy_eq, twoQutritLinearEntropy_eq]
  have h1 : chi * (t + 2 * Real.pi / chi) = chi * t + 2 * Real.pi := by
    field_simp [hchi]
  have h2 : 2 * chi * (t + 2 * Real.pi / chi) = (2 * chi * t + 2 * Real.pi) + 2 * Real.pi := by
    field_simp [hchi]
    ring
  rw [h1, h2, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- Symmetry of the linear entropy about `χ t = π`:
`S_L(2π / χ - t) = S_L(t)`. -/
theorem twoQutritLinearEntropy_symm_pi {chi : ℝ} (hchi : chi ≠ 0) (t : ℝ) :
    twoQutritLinearEntropy chi (2 * Real.pi / chi - t) = twoQutritLinearEntropy chi t := by
  rw [twoQutritLinearEntropy_eq, twoQutritLinearEntropy_eq]
  have h1 : chi * (2 * Real.pi / chi - t) = 2 * Real.pi - chi * t := by
    field_simp [hchi]
  have h2 : 2 * chi * (2 * Real.pi / chi - t) =
      (2 * Real.pi - 2 * chi * t) + 2 * Real.pi := by
    field_simp [hchi]
    ring
  rw [h1, h2, Real.cos_two_pi_sub, Real.cos_add_two_pi, Real.cos_two_pi_sub]

/-- Exact values of `S_L(t)` at `χ t ∈ {0, π/2, 2π/3, π, 4π/3, 2π}` from
Eq.:
- `S_L(0) = 0` and `S_L(2π / χ) = 0` (exact revival),
- `S_L(π / (2χ)) = 16 / 27 ≈ 0.593`,
- `S_L(2π / (3χ)) = S_L(4π / (3χ)) = 2 / 3 ≈ 0.667` (twin global maxima),
- `S_L(π / χ) = 32 / 81 ≈ 0.395`. -/
theorem twoQutritLinearEntropy_table_values {chi : ℝ} (hchi : chi ≠ 0) :
    twoQutritLinearEntropy chi 0 = 0 ∧
    twoQutritLinearEntropy chi (Real.pi / (2 * chi)) = 16 / 27 ∧
    twoQutritLinearEntropy chi (2 * Real.pi / (3 * chi)) = 2 / 3 ∧
    twoQutritLinearEntropy chi (Real.pi / chi) = 32 / 81 ∧
    twoQutritLinearEntropy chi (4 * Real.pi / (3 * chi)) = 2 / 3 ∧
    twoQutritLinearEntropy chi (2 * Real.pi / chi) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [twoQutritLinearEntropy_eq]; norm_num
  · rw [twoQutritLinearEntropy_eq]
    have h1 : chi * (Real.pi / (2 * chi)) = Real.pi / 2 := by field_simp [hchi]
    have h2 : 2 * chi * (Real.pi / (2 * chi)) = Real.pi := by field_simp [hchi]
    rw [h1, h2, Real.cos_pi_div_two, Real.cos_pi]
    norm_num
  · rw [twoQutritLinearEntropy_eq]
    have h1 : chi * (2 * Real.pi / (3 * chi)) = 2 * Real.pi / 3 := by field_simp [hchi]
    have h2 : 2 * chi * (2 * Real.pi / (3 * chi)) = 4 * Real.pi / 3 := by
      field_simp [hchi]; norm_num
    have hcos1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hcos2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
      rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    rw [h1, h2, hcos1, hcos2]
    norm_num
  · rw [twoQutritLinearEntropy_eq]
    have h1 : chi * (Real.pi / chi) = Real.pi := by field_simp [hchi]
    have h2 : 2 * chi * (Real.pi / chi) = 2 * Real.pi := by field_simp [hchi]
    rw [h1, h2, Real.cos_pi, Real.cos_two_pi]
    norm_num
  · rw [twoQutritLinearEntropy_eq]
    have h1 : chi * (4 * Real.pi / (3 * chi)) = 4 * Real.pi / 3 := by field_simp [hchi]
    have h2 : 2 * chi * (4 * Real.pi / (3 * chi)) = 8 * Real.pi / 3 := by
      field_simp [hchi]; norm_num
    have hcos1 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
      rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    have hcos2 : Real.cos (8 * Real.pi / 3) = -(1 / 2) := by
      rw [show (8 * Real.pi / 3 : ℝ) = (Real.pi - Real.pi / 3) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [h1, h2, hcos1, hcos2]
    norm_num
  · rw [twoQutritLinearEntropy_eq]
    have h1 : chi * (2 * Real.pi / chi) = 2 * Real.pi := by field_simp [hchi]
    have h2 : 2 * chi * (2 * Real.pi / chi) = 2 * Real.pi + 2 * Real.pi := by
      field_simp [hchi]
      ring
    rw [h1, h2, Real.cos_two_pi, Real.cos_add_two_pi, Real.cos_two_pi]
    norm_num

end TwoQutrits

end Papers.arxiv_2604_20776
