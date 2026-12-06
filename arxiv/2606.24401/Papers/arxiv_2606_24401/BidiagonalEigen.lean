module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Morse momentum
   wavefunctions and rational functions", arXiv:2606.24401 (v1),
   https://arxiv.org/abs/2606.24401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24401.Defs

/-!
# Rational Eigenfunctions and Bidiagonal Action of the Morse Operator

This module formalizes the ground-state intertwining identity, the finite-dimensional rational
function space $\mathcal{R}_n$ and its polynomial-quotient characterization, the bidiagonal
action of the conjugated difference operator $W$ on the rational basis $\{\chi_k\}$, and the
resulting rational and bound-state momentum-space eigenfunctions of the Morse Hamiltonian,
all proved under standard Lean axioms.

## Main declarations

* Ground-state eigenfunction and intertwining operator:
  `Papers.«arxiv-2606.24401».shiftOp_one_morseGroundMomPsi`,
  `Papers.«arxiv-2606.24401».shiftOp_two_morseGroundMomPsi`,
  `Papers.«arxiv-2606.24401».morseMomHam_morseGroundMomPsi_mul`,
  `Papers.«arxiv-2606.24401».morseWOp_one`,
  `Papers.«arxiv-2606.24401».morseMomHam_morseGroundMomPsi`,
  `Papers.«arxiv-2606.24401».morseMomHam_morseGroundMomPsi_of_half_lt`.
* Rational subspace $\mathcal{R}_n$ and polynomial-quotient characterization:
  `Papers.«arxiv-2606.24401».morseRationalSpace`,
  `Papers.«arxiv-2606.24401».chiBasis_mem_morseRationalSpace`,
  `Papers.«arxiv-2606.24401».morseRationalR_mem_morseRationalSpace`,
  `Papers.«arxiv-2606.24401».morseRationalSpace_eq_poly_div`,
  `Papers.«arxiv-2606.24401».poly_div_mem_on_locus`.
* Bidiagonal action of $W$ on the rational basis:
  `Papers.«arxiv-2606.24401».shiftOp_one_chiBasis`,
  `Papers.«arxiv-2606.24401».shiftOp_two_chiBasis`,
  `Papers.«arxiv-2606.24401».morseWOp_chiBasis_zero`,
  `Papers.«arxiv-2606.24401».morseWOp_chiBasis_succ`,
  `Papers.«arxiv-2606.24401».morseWOp_chiBasis`.
* Recurrence, rational eigenfunctions, and bound-state solutions:
  `Papers.«arxiv-2606.24401».morseCoeffA_recurrence`,
  `Papers.«arxiv-2606.24401».eq_morseCoeffA_of_recurrence`,
  `Papers.«arxiv-2606.24401».morseWOp_morseRationalR`,
  `Papers.«arxiv-2606.24401».morseMomHam_morseMomPsi`,
  `Papers.«arxiv-2606.24401».morseMomHam_morseMomPsi_boundState`,
  `Papers.«arxiv-2606.24401».morseMomHam_morseMomPsi_of_ne_zero`.
-/

public section

namespace Papers.arxiv_2606_24401

noncomputable section

open Finset Polynomial
open scoped Nat

/-! ### 1. Ground State and Intertwining Operator -/

/-- First imaginary shift of the ground-state momentum-space Morse wavefunction:
$T\Psi_0(p) = g^{-1}(g - 1/2 + \mathrm{i}p)\Psi_0(p)$. -/
theorem shiftOp_one_morseGroundMomPsi {g p : ℂ} (hg : g ≠ 0)
    (h1 : g - 1 / 2 + Complex.I * p ≠ 0) :
    shiftOp 1 (morseGroundMomPsi g) p =
      g⁻¹ * (g - 1 / 2 + Complex.I * p) * morseGroundMomPsi g p := by
  rw [shiftOp_apply, morseGroundMomPsi_apply, morseGroundMomPsi_apply]
  have hexp :
      -Complex.I * (p - ((1 : ℤ) : ℂ) * Complex.I) = -Complex.I * p + (-1 : ℂ) := by
    push_cast
    calc
      -Complex.I * (p - 1 * Complex.I) = -Complex.I * p + Complex.I ^ 2 := by ring
      _ = -Complex.I * p + (-1 : ℂ) := by rw [Complex.I_sq]
  have harg :
      g - 1 / 2 + Complex.I * (p - ((1 : ℤ) : ℂ) * Complex.I) =
        (g - 1 / 2 + Complex.I * p) + 1 := by
    push_cast
    calc
      g - 1 / 2 + Complex.I * (p - 1 * Complex.I) =
          g - 1 / 2 + Complex.I * p - Complex.I ^ 2 := by ring
      _ = (g - 1 / 2 + Complex.I * p) + 1 := by rw [Complex.I_sq]; ring
  rw [hexp, harg, Complex.cpow_add _ _ hg, Complex.cpow_neg_one, Complex.Gamma_add_one _ h1]
  ring

/-- Second imaginary shift of the ground-state momentum-space Morse wavefunction:
$T^2\Psi_0(p) = g^{-2}((g + \mathrm{i}p)^2 - 1/4)\Psi_0(p)$. -/
theorem shiftOp_two_morseGroundMomPsi {g p : ℂ} (hg : g ≠ 0)
    (h1 : g - 1 / 2 + Complex.I * p ≠ 0) (h2 : g + 1 / 2 + Complex.I * p ≠ 0) :
    shiftOp 2 (morseGroundMomPsi g) p =
      (g ^ 2)⁻¹ * ((g + Complex.I * p) ^ 2 - 1 / 4) * morseGroundMomPsi g p := by
  rw [shiftOp_apply, morseGroundMomPsi_apply, morseGroundMomPsi_apply]
  have hexp :
      -Complex.I * (p - ((2 : ℤ) : ℂ) * Complex.I) =
        -Complex.I * p + (-((2 : ℕ) : ℂ)) := by
    push_cast
    calc
      -Complex.I * (p - 2 * Complex.I) = -Complex.I * p + 2 * Complex.I ^ 2 := by ring
      _ = -Complex.I * p + (-((2 : ℕ) : ℂ)) := by rw [Complex.I_sq]; push_cast; ring
  have harg :
      g - 1 / 2 + Complex.I * (p - ((2 : ℤ) : ℂ) * Complex.I) =
        (g + 1 / 2 + Complex.I * p) + 1 := by
    push_cast
    calc
      g - 1 / 2 + Complex.I * (p - 2 * Complex.I) =
          g - 1 / 2 + Complex.I * p - 2 * Complex.I ^ 2 := by ring
      _ = (g + 1 / 2 + Complex.I * p) + 1 := by rw [Complex.I_sq]; ring
  have harg1 : g + 1 / 2 + Complex.I * p = (g - 1 / 2 + Complex.I * p) + 1 := by ring
  rw [hexp, harg, Complex.cpow_add _ _ hg, Complex.cpow_neg, Complex.cpow_natCast,
    Complex.Gamma_add_one _ h2, harg1, Complex.Gamma_add_one _ h1]
  ring

/-- Intertwining identity relating the momentum-space Morse Hamiltonian $H$ and the conjugated
difference operator $W$: $H(\Psi_0 F)(p) = \Psi_0(p)\, W F(p)$. -/
theorem morseMomHam_morseGroundMomPsi_mul {g p : ℂ} (F : ℂ → ℂ) (hg : g ≠ 0)
    (h1 : g - 1 / 2 + Complex.I * p ≠ 0) (h2 : g + 1 / 2 + Complex.I * p ≠ 0) :
    morseMomHam g (fun q ↦ morseGroundMomPsi g q * F q) p =
      morseGroundMomPsi g p * morseWOp g F p := by
  have hs1 :
      shiftOp 1 (fun q ↦ morseGroundMomPsi g q * F q) p =
        shiftOp 1 (morseGroundMomPsi g) p * shiftOp 1 F p := by
    simp only [shiftOp_apply]
  have hs2 :
      shiftOp 2 (fun q ↦ morseGroundMomPsi g q * F q) p =
        shiftOp 2 (morseGroundMomPsi g) p * shiftOp 2 F p := by
    simp only [shiftOp_apply]
  rw [morseMomHam_apply, hs1, hs2, shiftOp_one_morseGroundMomPsi hg h1,
    shiftOp_two_morseGroundMomPsi hg h1 h2, morseWOp_apply]
  have hsq : g ^ 2 * (g ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hg)
  have hlin : g ^ 2 * g⁻¹ = g := by rw [sq, mul_assoc, mul_inv_cancel₀ hg, mul_one]
  calc
    p ^ 2 * (morseGroundMomPsi g p * F p) +
        g ^ 2 * ((g ^ 2)⁻¹ * ((g + Complex.I * p) ^ 2 - 1 / 4) * morseGroundMomPsi g p *
          shiftOp 2 F p -
          2 * (g⁻¹ * (g - 1 / 2 + Complex.I * p) * morseGroundMomPsi g p * shiftOp 1 F p))
        = morseGroundMomPsi g p * (p ^ 2 * F p +
            (g ^ 2 * (g ^ 2)⁻¹) * ((g + Complex.I * p) ^ 2 - 1 / 4) * shiftOp 2 F p -
            2 * (g ^ 2 * g⁻¹) * (g - 1 / 2 + Complex.I * p) * shiftOp 1 F p) := by ring
    _ = morseGroundMomPsi g p * (p ^ 2 * F p +
          ((g + Complex.I * p) ^ 2 - 1 / 4) * shiftOp 2 F p -
          2 * g * (g - 1 / 2 + Complex.I * p) * shiftOp 1 F p) := by rw [hsq, hlin, one_mul]

/-- Action of the conjugated operator $W$ on the constant function $1$:
$W\{1\} = -(g - 1/2)^2$. -/
theorem morseWOp_one (g p : ℂ) : morseWOp g (fun _ ↦ 1) p = -((g - 1 / 2) ^ 2) := by
  rw [morseWOp_apply, shiftOp_apply, shiftOp_apply]
  have hIp : (Complex.I * p) ^ 2 = -(p ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
  calc
    p ^ 2 * 1 + ((g + Complex.I * p) ^ 2 - 1 / 4) * 1 -
        2 * g * (g - 1 / 2 + Complex.I * p) * 1
        = p ^ 2 + (Complex.I * p) ^ 2 - g ^ 2 + g - 1 / 4 := by ring
    _ = -((g - 1 / 2) ^ 2) := by rw [hIp]; ring

/-- The unnormalized ground-state momentum-space Morse wavefunction $\Psi_0(p)$ satisfies the
momentum-space Schrödinger eigenvalue equation with energy $E_0 = -(g - 1/2)^2$. -/
theorem morseMomHam_morseGroundMomPsi {g p : ℂ} (hg : g ≠ 0)
    (h1 : g - 1 / 2 + Complex.I * p ≠ 0) (h2 : g + 1 / 2 + Complex.I * p ≠ 0) :
    morseMomHam g (morseGroundMomPsi g) p = -((g - 1 / 2) ^ 2) * morseGroundMomPsi g p := by
  have hfun : morseGroundMomPsi g = fun q ↦ morseGroundMomPsi g q * 1 := by
    funext q
    exact (mul_one _).symm
  conv_lhs => rw [hfun]
  rw [morseMomHam_morseGroundMomPsi_mul (fun _ ↦ 1) hg h1 h2, morseWOp_one, mul_comm]

/-- Real-parameter ground-state eigenvalue equation for $g > 1/2$ and $p \in \mathbb{R}$,
where all denominator nonvanishing conditions hold automatically. -/
theorem morseMomHam_morseGroundMomPsi_of_half_lt {g : ℝ} (hg : 1 / 2 < g) (p : ℝ) :
    morseMomHam (g : ℂ) (morseGroundMomPsi (g : ℂ)) (p : ℂ) =
      (morseEnergy g 0 : ℂ) * morseGroundMomPsi (g : ℂ) (p : ℂ) := by
  have hg0 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (g : ℂ) - 1 / 2 + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
    linarith
  have h2 : (g : ℂ) + 1 / 2 + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero, Complex.zero_re] at hre
    linarith
  rw [morseMomHam_morseGroundMomPsi hg0 h1 h2, morseEnergy_zero]
  push_cast
  ring

/-! ### 2. Finite-Dimensional Rational Space $\mathcal{R}_n$ -/

/-- The finite-dimensional subspace $\mathcal{R}_n = \mathrm{span}\{\chi_0,\dots,\chi_n\}$
of rational functions spanned by the first $n+1$ Pochhammer basis elements. -/
@[nolint defsWithUnderscore]
def morseRationalSpace (g : ℂ) (n : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun k : Fin (n + 1) ↦ chiBasis g k)

/-- Function-level unfolding of `morseRationalSpace`. -/
theorem morseRationalSpace_def :
    morseRationalSpace = fun (g : ℂ) (n : ℕ) ↦
      Submodule.span ℂ (Set.range fun k : Fin (n + 1) ↦ chiBasis g k) := by
  rfl

/-- Pointwise evaluation formula for `morseRationalSpace`. -/
@[simp]
theorem morseRationalSpace_apply (g : ℂ) (n : ℕ) :
    morseRationalSpace g n =
      Submodule.span ℂ (Set.range fun k : Fin (n + 1) ↦ chiBasis g k) := by
  rfl

/-- Every basis element $\chi_k$ with $k \le n$ belongs to $\mathcal{R}_n$. -/
theorem chiBasis_mem_morseRationalSpace (g : ℂ) {k n : ℕ} (hk : k ≤ n) :
    chiBasis g k ∈ morseRationalSpace g n := by
  rw [morseRationalSpace_apply]
  exact Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

/-- The rational eigenfunction $R_n$ belongs to $\mathcal{R}_n$. -/
theorem morseRationalR_mem_morseRationalSpace (g : ℂ) (n : ℕ) :
    morseRationalR g n ∈ morseRationalSpace g n := by
  have hfun :
      morseRationalR g n = ∑ k ∈ Finset.range (n + 1), morseCoeffA g n k • chiBasis g k := by
    funext p
    rw [morseRationalR_eq_sum_chiBasis, Finset.sum_apply]
    rfl
  rw [hfun]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _
      (chiBasis_mem_morseRationalSpace g (Nat.lt_succ_iff.mp (mem_range.mp hk)))

/-- Monotonicity of the rational subspaces: $\mathcal{R}_m \le \mathcal{R}_n$ for $m \le n$. -/
theorem morseRationalSpace_mono (g : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    morseRationalSpace g m ≤ morseRationalSpace g n := by
  rw [morseRationalSpace_apply, morseRationalSpace_apply]
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  exact ⟨⟨k, lt_of_lt_of_le hk (Nat.add_le_add_right hmn 1)⟩, rfl⟩

/-- Each rational space $\mathcal{R}_n$ is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_morseRationalSpace (g : ℂ) (n : ℕ) :
    Module.Finite ℂ (morseRationalSpace g n) := by
  rw [morseRationalSpace_apply]
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

private def shiftFactorPoly (g : ℂ) (k m : ℕ) : ℂ[X] :=
  (ascPochhammer ℂ m).comp
    (Polynomial.C (-g + 3 / 2 + (k : ℂ)) + Polynomial.C (-Complex.I) * Polynomial.X)

private lemma shiftFactorPoly_zero (g : ℂ) (k : ℕ) : shiftFactorPoly g k 0 = 1 := by
  rw [shiftFactorPoly, ascPochhammer_zero, Polynomial.one_comp]

private lemma shiftFactorPoly_natDegree (g : ℂ) (k m : ℕ) :
    (shiftFactorPoly g k m).natDegree = m := by
  dsimp [shiftFactorPoly]
  have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_C_add,
    Polynomial.natDegree_C_mul_X _ hI, mul_one]

private lemma shiftFactorPoly_ne_zero (g : ℂ) (k m : ℕ) : shiftFactorPoly g k m ≠ 0 := by
  cases m with
  | zero =>
    rw [shiftFactorPoly_zero]
    exact one_ne_zero
  | succ m =>
    exact Polynomial.ne_zero_of_natDegree_gt
      (by rw [shiftFactorPoly_natDegree]; exact Nat.succ_pos m)

private lemma shiftFactorPoly_eval (g : ℂ) (k m : ℕ) (p : ℂ) :
    (shiftFactorPoly g k m).eval p =
      (ascPochhammer ℂ m).eval (-Complex.I * p - g + 3 / 2 + (k : ℂ)) := by
  dsimp [shiftFactorPoly]
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  ring

private lemma chiBasis_eq_shiftFactorPoly_div (g : ℂ) {k n : ℕ} (hk : k ≤ n) {p : ℂ}
    (hden : (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) ≠ 0) :
    chiBasis g k p =
      (shiftFactorPoly g k (n - k)).eval p /
        (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) := by
  have hmul :
      (ascPochhammer ℂ k).eval (-Complex.I * p - g + 3 / 2) *
          (shiftFactorPoly g k (n - k)).eval p =
        (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) := by
    have hpoly := congrArg (Polynomial.eval (-Complex.I * p - g + 3 / 2))
      (ascPochhammer_mul ℂ k (n - k))
    rw [Nat.add_sub_of_le hk] at hpoly
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast] at hpoly
    rw [shiftFactorPoly_eval]
    exact hpoly
  have hpk : (ascPochhammer ℂ k).eval (-Complex.I * p - g + 3 / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hden hmul.symm
  rw [chiBasis_apply, eq_div_iff hden, inv_mul_eq_iff_eq_mul₀ hpk]
  exact hmul.symm

private lemma poly_eq_sum_shiftFactorPoly (g : ℂ) (n : ℕ) :
    ∀ (d : ℕ) (Q : ℂ[X]), Q.natDegree ≤ d →
      ∃ c : ℕ → ℂ,
        Q = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * shiftFactorPoly g (n - j) j
  | 0, Q, hQ => by
    refine ⟨fun _ ↦ Q.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, shiftFactorPoly_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hQ
  | d + 1, Q, hQ => by
    let B : ℂ[X] := shiftFactorPoly g (n - (d + 1)) (d + 1)
    have hBdeg : B.natDegree = d + 1 := shiftFactorPoly_natDegree g (n - (d + 1)) (d + 1)
    have hBcoeff : B.coeff (d + 1) ≠ 0 := by
      rw [← hBdeg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (shiftFactorPoly_ne_zero g (n - (d + 1)) (d + 1))
    let α : ℂ := Q.coeff (d + 1) / B.coeff (d + 1)
    let Q' : ℂ[X] := Q - Polynomial.C α * B
    have hQ'deg : Q'.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm'
      · rw [div_mul_cancel₀ _ hBcoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hm'),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hBdeg]; exact hm'), mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := poly_eq_sum_shiftFactorPoly g n d Q' hQ'deg
    refine ⟨fun j ↦ if j = d + 1 then α else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsub :
        ∑ j ∈ Finset.range (d + 1),
            Polynomial.C (if j = d + 1 then α else c' j) * shiftFactorPoly g (n - j) j =
          Q' := by
      rw [hc']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt (Finset.mem_range.mp hj))]
    rw [hsub]
    dsimp [Q', B]
    ring

/-- Forward direction of the polynomial-quotient characterization of $\mathcal{R}_n$:
every element of $\mathcal{R}_n$ agrees away from the poles with $Q(p)/(-\mathrm{i}p-g+3/2)_n$
for some polynomial $Q \in \mathbb{C}[X]$ of degree at most $n$. -/
theorem morseRationalSpace_eq_poly_div {g : ℂ} {n : ℕ} {f : ℂ → ℂ}
    (hf : f ∈ morseRationalSpace g n) :
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧
      ∀ p : ℂ, (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) ≠ 0 →
        f p = Q.eval p / (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) := by
  rw [morseRationalSpace_apply, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, hc⟩ := hf
  let Q : ℂ[X] := ∑ k : Fin (n + 1), Polynomial.C (c k) * shiftFactorPoly g (k : ℕ) (n - k)
  refine ⟨Q, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [shiftFactorPoly_natDegree]
    exact Nat.sub_le n k
  · intro p hden
    have hfp : f p = ∑ k : Fin (n + 1), c k * chiBasis g k p := by
      rw [← hc, Finset.sum_apply]
      rfl
    rw [hfp]
    have hQeval : Q.eval p = ∑ k : Fin (n + 1), c k * (shiftFactorPoly g k (n - k)).eval p := by
      dsimp [Q]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hQeval, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [chiBasis_eq_shiftFactorPoly_div g (Nat.le_of_lt_succ k.isLt) hden, mul_div_assoc']

/-- Converse direction of the polynomial-quotient characterization of $\mathcal{R}_n$:
for every polynomial $Q \in \mathbb{C}[X]$ of degree at most $n$, there exists an element of
$\mathcal{R}_n$ agreeing with $Q(p)/(-\mathrm{i}p-g+3/2)_n$ away from the poles. -/
theorem poly_div_mem_on_locus (g : ℂ) (n : ℕ) {Q : ℂ[X]} (hQ : Q.natDegree ≤ n) :
    ∃ f ∈ morseRationalSpace g n,
      ∀ p : ℂ, (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) ≠ 0 →
        f p = Q.eval p / (ascPochhammer ℂ n).eval (-Complex.I * p - g + 3 / 2) := by
  obtain ⟨c, hc⟩ := poly_eq_sum_shiftFactorPoly g n n Q hQ
  let f : ℂ → ℂ := ∑ j ∈ Finset.range (n + 1), c j • chiBasis g (n - j)
  refine ⟨f, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (chiBasis_mem_morseRationalSpace g (Nat.sub_le n j))
  · intro p hden
    have hfp : f p = ∑ j ∈ Finset.range (n + 1), c j * chiBasis g (n - j) p := by
      dsimp [f]
      rw [Finset.sum_apply]
      rfl
    have hQeval :
        Q.eval p = ∑ j ∈ Finset.range (n + 1), c j * (shiftFactorPoly g (n - j) j).eval p := by
      conv_lhs => rw [hc]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hfp, hQeval, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk := chiBasis_eq_shiftFactorPoly_div g (Nat.sub_le n j) hden
    rw [Nat.sub_sub_self hjle] at hk
    rw [hk, mul_div_assoc']

/-! ### 3. Bidiagonal Action of $W$ on the Rational Basis -/

/-- First imaginary shift of the rational basis element $\chi_k$:
$T\chi_k(p) = (-\mathrm{i}p - g + 1/2)_k^{-1}$. -/
theorem shiftOp_one_chiBasis (g : ℂ) (k : ℕ) (p : ℂ) :
    shiftOp 1 (chiBasis g k) p =
      ((ascPochhammer ℂ k).eval (-Complex.I * p - g + 1 / 2))⁻¹ := by
  rw [shiftOp_apply, chiBasis_apply]
  congr 2
  push_cast
  calc
    -Complex.I * (p - 1 * Complex.I) - g + 3 / 2 =
        -Complex.I * p + Complex.I ^ 2 - g + 3 / 2 := by ring
    _ = -Complex.I * p - g + 1 / 2 := by rw [Complex.I_sq]; ring

/-- Second imaginary shift of the rational basis element $\chi_k$:
$T^2\chi_k(p) = (-\mathrm{i}p - g - 1/2)_k^{-1}$. -/
theorem shiftOp_two_chiBasis (g : ℂ) (k : ℕ) (p : ℂ) :
    shiftOp 2 (chiBasis g k) p =
      ((ascPochhammer ℂ k).eval (-Complex.I * p - g - 1 / 2))⁻¹ := by
  rw [shiftOp_apply, chiBasis_apply]
  congr 2
  push_cast
  calc
    -Complex.I * (p - 2 * Complex.I) - g + 3 / 2 =
        -Complex.I * p + 2 * Complex.I ^ 2 - g + 3 / 2 := by ring
    _ = -Complex.I * p - g - 1 / 2 := by rw [Complex.I_sq]; ring

private lemma ascPochhammer_eval_ne_zero_of_forall {n : ℕ} {u : ℂ}
    (hu : ∀ j < n, u + (j : ℂ) ≠ 0) :
    (ascPochhammer ℂ n).eval u ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hju⟩
  apply hu j hj
  rw [hju]
  ring

private lemma ascPochhammer_succ_left_eval (n : ℕ) (x : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- Base case $k = 0$ of the bidiagonal action:
$W\chi_0(p) = -(g - 1/2)^2 \chi_0(p)$. -/
theorem morseWOp_chiBasis_zero (g p : ℂ) :
    morseWOp g (chiBasis g 0) p = -((g - 1 / 2) ^ 2) * chiBasis g 0 p := by
  have hfun : chiBasis g 0 = fun _ ↦ 1 := by
    funext q
    exact chiBasis_zero g q
  rw [hfun, morseWOp_one, mul_one]

/-- Inductive case $k + 1$ of the bidiagonal action of $W$ on $\chi_{k+1}$:
$W\chi_{k+1}(p) = -(g - (k+1) - 1/2)^2 \chi_{k+1}(p) + 2(k+1)\chi_k(p)$
away from the shifted Pochhammer poles. -/
theorem morseWOp_chiBasis_succ (g : ℂ) (k : ℕ) (p : ℂ)
    (hk : ∀ j < k + 3, -Complex.I * p - g - 1 / 2 + (j : ℂ) ≠ 0) :
    morseWOp g (chiBasis g (k + 1)) p =
      -((g - ((k : ℂ) + 1) - 1 / 2) ^ 2) * chiBasis g (k + 1) p +
        2 * ((k : ℂ) + 1) * chiBasis g k p := by
  let v : ℂ := -Complex.I * p - g - 1 / 2
  let P : ℂ := (ascPochhammer ℂ k).eval (v + 2)
  have hv0 : v ≠ 0 := by
    simpa [v] using hk 0 (by omega)
  have hv1 : v + 1 ≠ 0 := by
    simpa [v] using hk 1 (by omega)
  have hvk1 : v + ((k : ℂ) + 1) ≠ 0 := by
    have h := hk (k + 1) (by omega)
    push_cast at h
    simpa [v, add_assoc] using h
  have hvk2 : v + ((k : ℂ) + 2) ≠ 0 := by
    have h := hk (k + 2) (by omega)
    push_cast at h
    simpa [v, add_assoc] using h
  have hP : P ≠ 0 := by
    dsimp [P]
    refine ascPochhammer_eval_ne_zero_of_forall fun j hj ↦ ?_
    have h := hk (j + 2) (by omega)
    have heq : v + 2 + (j : ℂ) = -Complex.I * p - g - 1 / 2 + ((j + 2 : ℕ) : ℂ) := by
      dsimp [v]
      push_cast
      ring
    rw [heq]
    exact h
  have hu3 : -Complex.I * p - g + 3 / 2 = v + 2 := by dsimp [v]; ring
  have hu1 : -Complex.I * p - g + 1 / 2 = v + 1 := by dsimp [v]; ring
  have hv_eq : -Complex.I * p - g - 1 / 2 = v := rfl
  have hchi_k : chiBasis g k p = P⁻¹ := by
    rw [chiBasis_apply, hu3]
  have hchi_succ : chiBasis g (k + 1) p = (P * (v + ((k : ℂ) + 2)))⁻¹ := by
    rw [chiBasis_apply, hu3, ascPochhammer_succ_eval]
    congr 1
    dsimp [P]
    ring
  have hs1 : shiftOp 1 (chiBasis g (k + 1)) p = ((v + 1) * P)⁻¹ := by
    rw [shiftOp_one_chiBasis, hu1, ascPochhammer_succ_left_eval]
    have h2 : v + 1 + 1 = v + 2 := by ring
    rw [h2]
  have hs2_mul :
      (ascPochhammer ℂ (k + 1)).eval v * (v + ((k : ℂ) + 1)) = v * (v + 1) * P := by
    calc
      (ascPochhammer ℂ (k + 1)).eval v * (v + ((k : ℂ) + 1))
          = (ascPochhammer ℂ (k + 2)).eval v := by
            rw [ascPochhammer_succ_eval (k + 1) v]
            push_cast
            ring
      _ = v * (ascPochhammer ℂ (k + 1)).eval (v + 1) := ascPochhammer_succ_left_eval (k + 1) v
      _ = v * ((v + 1) * P) := by
            rw [ascPochhammer_succ_left_eval k (v + 1)]
            have h2 : v + 1 + 1 = v + 2 := by ring
            rw [h2]
      _ = v * (v + 1) * P := by ring
  have hs2 : shiftOp 2 (chiBasis g (k + 1)) p = (v + ((k : ℂ) + 1)) / (v * (v + 1) * P) := by
    rw [shiftOp_two_chiBasis, hv_eq]
    have heq : (ascPochhammer ℂ (k + 1)).eval v = v * (v + 1) * P / (v + ((k : ℂ) + 1)) :=
      eq_div_of_mul_eq hvk1 hs2_mul
    rw [heq, inv_div]
  have hip : Complex.I * p = -(v + g + 1 / 2) := by
    dsimp [v]
    ring
  have hp2 : p ^ 2 = -((v + g + 1 / 2) ^ 2) := by
    calc
      p ^ 2 = -((Complex.I * p) ^ 2) := by rw [mul_pow, Complex.I_sq]; ring
      _ = -((v + g + 1 / 2) ^ 2) := by rw [hip]; ring
  rw [morseWOp_apply, hs1, hs2, hchi_succ, hchi_k, hp2, hip]
  field_simp
  ring

/-- Bidiagonal action of the conjugated operator $W$ on the rational basis
$\{\chi_k\}_{k \ge 0}$: $W\chi_k(p) = -(g - k - 1/2)^2 \chi_k(p) + 2k\chi_{k-1}(p)$
(with the convention $\chi_{-1} = 0$). -/
theorem morseWOp_chiBasis (g : ℂ) (k : ℕ) (p : ℂ)
    (hk : k ≠ 0 → ∀ j < k + 2, -Complex.I * p - g - 1 / 2 + (j : ℂ) ≠ 0) :
    morseWOp g (chiBasis g k) p =
      -((g - (k : ℂ) - 1 / 2) ^ 2) * chiBasis g k p +
        2 * (k : ℂ) * (if k = 0 then 0 else chiBasis g (k - 1) p) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, ↓reduceIte, mul_zero, add_zero]
    exact morseWOp_chiBasis_zero g p
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    exact morseWOp_chiBasis_succ g m p (hk (Nat.succ_ne_zero m))

/-! ### 4. Recurrence, Rational Eigenfunctions, and Bound-State Solutions -/

/-- Two-term recurrence satisfied by the expansion coefficients $A_{n,k}$:
$A_{n,k+1} = \frac{(k-n)(k+n+1-2g)}{2(k+1)} A_{n,k}$. -/
theorem morseCoeffA_recurrence (g : ℂ) (n k : ℕ) :
    morseCoeffA g n (k + 1) =
      ((k : ℂ) - (n : ℂ)) * ((k : ℂ) + (n : ℂ) + 1 - 2 * g) / (2 * ((k : ℂ) + 1)) *
        morseCoeffA g n k := by
  rw [morseCoeffA_apply, morseCoeffA_apply, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hkfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp
  ring

/-- Uniqueness of the expansion coefficients $A_{n,k}$ for $k \le n$ from the eigenvalue
recurrence relation and initial normalization $c_0 = 1$. -/
theorem eq_morseCoeffA_of_recurrence (g : ℂ) (n : ℕ) (c : ℕ → ℂ) (hc0 : c 0 = 1)
    (hrec : ∀ k < n, 2 * ((k : ℂ) + 1) * c (k + 1) =
      ((g - (k : ℂ) - 1 / 2) ^ 2 - (g - (n : ℂ) - 1 / 2) ^ 2) * c k) :
    ∀ k ≤ n, c k = morseCoeffA g n k := by
  intro k hk
  induction k with
  | zero => rw [hc0, morseCoeffA_zero]
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le hk
    have hk1 : (2 : ℂ) * ((m : ℂ) + 1) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero m)
    have hcm : c (m + 1) =
        ((g - (m : ℂ) - 1 / 2) ^ 2 - (g - (n : ℂ) - 1 / 2) ^ 2) / (2 * ((m : ℂ) + 1)) * c m := by
      have hdiv :
          c (m + 1) =
            ((g - (m : ℂ) - 1 / 2) ^ 2 - (g - (n : ℂ) - 1 / 2) ^ 2) * c m /
              (2 * ((m : ℂ) + 1)) :=
        eq_div_of_mul_eq hk1 (by rw [mul_comm, hrec m hm])
      rw [hdiv]
      ring
    rw [hcm, ih (Nat.le_of_lt hm), morseCoeffA_recurrence]
    congr 1
    field_simp
    ring

/-- The rational factor $R_n(p)$ is an eigenfunction of $W$ with eigenvalue $-(g - n - 1/2)^2$
away from the shifted Pochhammer poles. -/
theorem morseWOp_morseRationalR (g : ℂ) (n : ℕ) (p : ℂ)
    (hn : n ≠ 0 → ∀ j < n + 2, -Complex.I * p - g - 1 / 2 + (j : ℂ) ≠ 0) :
    morseWOp g (morseRationalR g n) p =
      -((g - (n : ℂ) - 1 / 2) ^ 2) * morseRationalR g n p := by
  have hRfun :
      morseRationalR g n =
        fun q ↦ ∑ k ∈ Finset.range (n + 1), morseCoeffA g n k * chiBasis g k q := by
    funext q
    exact morseRationalR_eq_sum_chiBasis g n q
  rw [hRfun, morseWOp_finset_sum]
  have hterm :
      ∑ k ∈ Finset.range (n + 1), morseWOp g (fun q ↦ morseCoeffA g n k * chiBasis g k q) p =
        ∑ k ∈ Finset.range (n + 1),
          (morseCoeffA g n k * (-((g - (k : ℂ) - 1 / 2) ^ 2) * chiBasis g k p) +
            morseCoeffA g n k * (2 * (k : ℂ) * (if k = 0 then 0 else chiBasis g (k - 1) p))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkh : k ≠ 0 → ∀ j < k + 2, -Complex.I * p - g - 1 / 2 + (j : ℂ) ≠ 0 := by
      intro hk0 j hj
      exact hn (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hk_le)) j
        (lt_of_lt_of_le hj (Nat.add_le_add_right hk_le 2))
    rw [morseWOp_const_mul, morseWOp_chiBasis g k p hkh, mul_add]
  rw [hterm, Finset.sum_add_distrib]
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
          morseCoeffA g n k * (2 * (k : ℂ) * (if k = 0 then 0 else chiBasis g (k - 1) p)) =
        ∑ k ∈ Finset.range (n + 1),
          2 * ((k : ℂ) + 1) * morseCoeffA g n (k + 1) * chiBasis g k p := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, ↓reduceIte, add_zero]
    rw [Finset.sum_range_succ, morseCoeffA_eq_zero_of_lt g (Nat.lt_succ_self n), mul_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [hshift, ← Finset.sum_add_distrib]
  calc
    ∑ k ∈ Finset.range (n + 1),
        (morseCoeffA g n k * (-((g - (k : ℂ) - 1 / 2) ^ 2) * chiBasis g k p) +
          2 * ((k : ℂ) + 1) * morseCoeffA g n (k + 1) * chiBasis g k p)
        = ∑ k ∈ Finset.range (n + 1),
            (-((g - (n : ℂ) - 1 / 2) ^ 2) * (morseCoeffA g n k * chiBasis g k p)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [morseCoeffA_recurrence]
          have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          field_simp
          ring
    _ = -((g - (n : ℂ) - 1 / 2) ^ 2) *
          ∑ k ∈ Finset.range (n + 1), morseCoeffA g n k * chiBasis g k p := by
          rw [← Finset.mul_sum]

/-- The factored momentum-space wavefunction $\Psi_n(p) = \kappa_n \Psi_0(p) R_n(p)$ solves the
momentum-space Schrödinger eigenvalue equation $H\Psi_n(p) = E_n\Psi_n(p)$ away from the
ground-state and rational poles. -/
theorem morseMomHam_morseMomPsi {g : ℂ} (κ_n : ℂ) {n : ℕ} {p : ℂ}
    (hg : g ≠ 0) (h1 : g - 1 / 2 + Complex.I * p ≠ 0)
    (h2 : g + 1 / 2 + Complex.I * p ≠ 0)
    (hn : n ≠ 0 → ∀ j < n + 2, -Complex.I * p - g - 1 / 2 + (j : ℂ) ≠ 0) :
    morseMomHam g (morseMomPsi g κ_n n) p =
      -((g - (n : ℂ) - 1 / 2) ^ 2) * morseMomPsi g κ_n n p := by
  have hfun :
      morseMomPsi g κ_n n = fun q ↦ morseGroundMomPsi g q * (κ_n * morseRationalR g n q) := by
    funext q
    rw [morseMomPsi_apply]
    ring
  conv_lhs => rw [hfun]
  rw [morseMomHam_morseGroundMomPsi_mul _ hg h1 h2, morseWOp_const_mul,
    morseWOp_morseRationalR g n p hn, morseMomPsi_apply]
  ring

/-- Bound-state specialization: for $n < g - 1/2$ and every real momentum $p \in \mathbb{R}$
(including $p = 0$), all denominator nonvanishing conditions hold automatically and
$H\Psi_n(p) = E_n \Psi_n(p)$. -/
theorem morseMomHam_morseMomPsi_boundState {g : ℝ} {n : ℕ} (κ_n : ℂ) (p : ℝ)
    (hn : (n : ℝ) < g - 1 / 2) :
    morseMomHam (g : ℂ) (morseMomPsi (g : ℂ) κ_n n) (p : ℂ) =
      (morseEnergy g n : ℂ) * morseMomPsi (g : ℂ) κ_n n (p : ℂ) := by
  have hg0 : (g : ℂ) ≠ 0 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (g : ℂ) - 1 / 2 + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.div_ofNat_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re] at hre
    linarith
  have h2 : (g : ℂ) + 1 / 2 + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero, Complex.zero_re] at hre
    linarith
  have hpoles : n ≠ 0 → ∀ j < n + 2, -Complex.I * (p : ℂ) - (g : ℂ) - 1 / 2 + (j : ℂ) ≠ 0 := by
    intro _ j hj h
    have hre := congrArg Complex.re h
    have hjle : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ hj
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, neg_zero,
      Complex.one_re, Complex.div_ofNat_re, Complex.natCast_re, zero_sub] at hre
    rw [Complex.zero_re] at hre
    linarith
  rw [morseMomHam_morseMomPsi κ_n hg0 h1 h2 hpoles, morseEnergy_apply]
  push_cast
  rfl

/-- Real-momentum eigenvalue equation away from $p = 0$: for any $g \neq 0$, $n \in \mathbb{N}$,
and nonzero real momentum $p \neq 0$, $H\Psi_n(p) = E_n\Psi_n(p)$. -/
theorem morseMomHam_morseMomPsi_of_ne_zero {g : ℝ} (hg : g ≠ 0) (κ_n : ℂ) (n : ℕ)
    {p : ℝ} (hp : p ≠ 0) :
    morseMomHam (g : ℂ) (morseMomPsi (g : ℂ) κ_n n) (p : ℂ) =
      (morseEnergy g n : ℂ) * morseMomPsi (g : ℂ) κ_n n (p : ℂ) := by
  have hg0 : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have h1 : (g : ℂ) - 1 / 2 + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
      Complex.div_ofNat_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.zero_im] at him
    apply hp
    linarith
  have h2 : (g : ℂ) + 1 / 2 + Complex.I * (p : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.one_im, Complex.div_ofNat_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.zero_im] at him
    apply hp
    linarith
  have hpoles : n ≠ 0 → ∀ j < n + 2, -Complex.I * (p : ℂ) - (g : ℂ) - 1 / 2 + (j : ℂ) ≠ 0 := by
    intro _ j _ h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.div_ofNat_im,
      Complex.natCast_im, Complex.zero_im] at him
    apply hp
    linarith
  rw [morseMomHam_morseMomPsi κ_n hg0 h1 h2 hpoles, morseEnergy_apply]
  push_cast
  rfl

end

end Papers.arxiv_2606_24401
