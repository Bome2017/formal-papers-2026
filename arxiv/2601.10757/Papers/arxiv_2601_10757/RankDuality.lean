module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Rank Duality of
   Circulant Matrices from Primitive Roots", arXiv:2601.10757 (v1),
   https://arxiv.org/abs/2601.10757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10757.Defs
public import Papers.arxiv_2601_10757.GaussJacobi
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Decomposition and Rank Duality for Primitive-Root Circulant Matrices

Formalizes Corollary 1 (`cor:count`) and the Main Theorem (`sec:main`, Theorem 1) of Kenichi
Takemura, *Rank Duality of Circulant Matrices from Primitive Roots* (`arXiv:2601.10757v1`).

## Main declarations

- `primRootCirculantEigenvalue_eq_firstMoment`: the $k$-th circulant eigenvalue of $T_p$ at
  $\omega = \exp(2\pi i / (p - 1))$ equals the first-moment character sum $S(\chi_k)$.
- `primRootCirculantComplex_conj_fourierVandermonde`: discrete Fourier diagonalization
  $F^{-1} T_p F = \mathrm{diag}(S(\chi_0), \dots, S(\chi_{p-2}))$ over $\mathbb{C}$.
- `charpoly_primRootCirculantComplex`, `roots_charpoly_primRootCirculantComplex`: characteristic
  polynomial and multiset of eigenvalues of $T_p$ over $\mathbb{C}$.
- `card_nonzero_primRootCirculantEigenvalues`: exact count $(p + 1) / 2$ of nonzero eigenvalues
  among $S(\chi_0), \dots, S(\chi_{p-2})$ for an odd prime $p$ (Corollary 1).
- `rank_primRootCirculantComplex`, `rank_primRootCirculantReal`:
  $\mathrm{rank}_{\mathbb{C}}(T_p) = \mathrm{rank}_{\mathbb{R}}(T_p) = (p + 1) / 2$ (Corollary 1
  and Theorem 1(1)).
- `primRootFirstRowZMod`, `primRootCirculantZMod_row_eq_smul`,
  `primRootCirculantZMod_eq_vecMulVec`, `rank_primRootCirculantZMod`: row proportionality over
  $\mathbb{F}_p$ and $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$ (Theorem 1(2)).
- `rank_duality_primRootCirculant`: combined rank duality
  $\mathrm{rank}_{\mathbb{R}}(T_p) = (p + 1) / 2$ and $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$
  (Theorem 1).

## Source correspondence

- `main.tex` (Section 3, Corollary 1, lines 200–213; Section 4,
  Theorem 1, lines 215–238)

## Formalization notes

The nonvanishing of $S(\chi_k)$ for odd $k$ used in Corollary 1 holds unconditionally; in
Theorem 1(2) (`main.tex:237`), right cyclic shifts yield $R_i = g^{-i} R_0$ (rather than
$g^i R_0$), which still yields $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$. See
`Papers/arxiv_2601_10757/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2601_10757

open Complex Finset Matrix PaperLib Polynomial

/-! ### Discrete Fourier diagonalization and spectrum of $T_p$ over $\mathbb{C}$ -/

section ComplexSpectrum

/-- The primitive $(p - 1)$-st root of unity $\omega = \exp(2\pi i / (p - 1)) \in \mathbb{C}$ used
in the discrete Fourier diagonalization of $T_p$. -/
noncomputable def primRootFourierOmega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))

/-- Definitional unfolding of `primRootFourierOmega`. -/
theorem primRootFourierOmega_def (p : ℕ) :
    primRootFourierOmega p = Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ)) := by rfl

/-- For a prime $p$, `primRootFourierOmega p` is a primitive $(p - 1)$-st root of unity. -/
theorem isPrimitiveRoot_primRootFourierOmega (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (primRootFourierOmega p) (p - 1) := by
  have hp : p.Prime := Fact.out
  exact Complex.isPrimitiveRoot_exp (p - 1) (Nat.sub_ne_zero_of_lt hp.one_lt)

/-- **Corollary 1 (eigenvalue identification)** (`main.tex:201`): for every $k \in \{0, \dots,
p - 2\}$, the $k$-th circulant eigenvalue of $T_p$ at $\omega = \exp(2\pi i / (p - 1))$ equals
the first moment $S(\chi_k)$. -/
theorem primRootCirculantEigenvalue_eq_firstMoment {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    Matrix.circulantEigenvalue (fun r : Fin (p - 1) ↦ (primRootSeq p g (-r) : ℂ))
      (primRootFourierOmega p) k =
      firstMoment p (primRootChar p hg k) := by
  rw [Matrix.circulantEigenvalue_def, firstMoment_eq_sum_primRootSeq hg]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [neg_neg, primRootChar_apply_pow, primRootFourierOmega]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Corollary 1 (eigenvalue membership)** (`main.tex:201`): for every $k \in \{0, \dots, p - 2\}$,
the first moment $S(\chi_k)$ is an eigenvalue of $T_p$ over $\mathbb{C}$ (with eigenvector
given by the $k$-th Fourier mode at $\omega = \exp(2\pi i / (p - 1))$). -/
theorem hasEigenvalue_primRootCirculantComplex {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    Module.End.HasEigenvalue (primRootCirculantComplex p g).mulVecLin
      (firstMoment p (primRootChar p hg k)) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have hω := isPrimitiveRoot_primRootFourierOmega p
  have hevec := Matrix.hasEigenvector_circulant_fourierMode
    (fun r : Fin (p - 1) ↦ (primRootSeq p g (-r) : ℂ)) hω.pow_eq_one k
  rw [primRootCirculantComplex_eq_rowCirculant, Matrix.rowCirculant_eq_circulant_neg,
    ← primRootCirculantEigenvalue_eq_firstMoment hg k]
  exact Module.End.hasEigenvalue_of_hasEigenvector hevec

/-- **Corollary 1 & Theorem 1(1) (DFT diagonalization)** (`main.tex:201, 231`): the discrete
Fourier Vandermonde matrix $F = (\omega^{rj})_{0 \le r,j \le p-2}$ diagonalizes $T_p$ over
$\mathbb{C}$ with diagonal entries $\lambda_k = S(\chi_k)$. -/
theorem primRootCirculantComplex_conj_fourierVandermonde {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    (Matrix.fourierVandermonde (k := p - 1) (primRootFourierOmega p))⁻¹ *
      primRootCirculantComplex p g *
      Matrix.fourierVandermonde (k := p - 1) (primRootFourierOmega p) =
      Matrix.diagonal (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k)) := by
  have hω := isPrimitiveRoot_primRootFourierOmega p
  rw [primRootCirculantComplex_eq_rowCirculant, Matrix.rowCirculant_eq_circulant_neg,
    Matrix.inv_fourierVandermonde_mul_circulant_mul _ hω]
  congr 1
  ext k
  exact primRootCirculantEigenvalue_eq_firstMoment hg k

/-- Characteristic polynomial of $T_p$ over $\mathbb{C}$:
$\det(X I - T_p) = \prod_{k=0}^{p-2} (X - S(\chi_k))$. -/
theorem charpoly_primRootCirculantComplex {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    (primRootCirculantComplex p g).charpoly =
      ∏ k : Fin (p - 1), (Polynomial.X - Polynomial.C (firstMoment p (primRootChar p hg k))) := by
  have hω := isPrimitiveRoot_primRootFourierOmega p
  rw [primRootCirculantComplex_eq_rowCirculant, Matrix.rowCirculant_eq_circulant_neg,
    Matrix.charpoly_circulant _ hω]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [primRootCirculantEigenvalue_eq_firstMoment hg k]

/-- Multiset of roots of the characteristic polynomial of $T_p$ over $\mathbb{C}$:
$(S(\chi_0), S(\chi_1), \dots, S(\chi_{p-2}))$. -/
theorem roots_charpoly_primRootCirculantComplex {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    (primRootCirculantComplex p g).charpoly.roots =
      Finset.univ.val.map (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k)) := by
  have hω := isPrimitiveRoot_primRootFourierOmega p
  rw [primRootCirculantComplex_eq_rowCirculant, Matrix.rowCirculant_eq_circulant_neg,
    Matrix.roots_charpoly_circulant _ hω]
  congr 1
  ext k
  exact primRootCirculantEigenvalue_eq_firstMoment hg k

end ComplexSpectrum

/-! ### Nonzero eigenvalue count and rank over $\mathbb{C}$ and $\mathbb{R}$
(Corollary 1 & Theorem 1(1)) -/

section RealAndComplexRank

private lemma card_filter_zero_or_odd_fin {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Finset.univ.filter (fun k : Fin (p - 1) ↦ (k : ℕ) = 0 ∨ Odd (k : ℕ))).card =
      (p + 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp1 : 0 < p - 1 := by omega
  let k0 : Fin (p - 1) := ⟨0, hp1⟩
  let S_odd : Finset (Fin (p - 1)) := Finset.univ.filter (fun k : Fin (p - 1) ↦ Odd (k : ℕ))
  have hsplit : Finset.univ.filter (fun k : Fin (p - 1) ↦ (k : ℕ) = 0 ∨ Odd (k : ℕ)) =
      insert k0 S_odd := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_odd, k0,
      Fin.ext_iff]
  have hk0_not_mem : k0 ∉ S_odd := by
    simp [S_odd, k0]
  have hodd_card : S_odd.card = (p - 1) / 2 := by
    have himg : S_odd.image Fin.val = (Finset.range (p - 1)).filter Odd := by
      ext m
      simp only [S_odd, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨k, hkodd, rfl⟩
        exact ⟨k.isLt, hkodd⟩
      · rintro ⟨hm, hmodd⟩
        exact ⟨⟨m, hm⟩, hmodd, rfl⟩
    have hcard_img : S_odd.card = ((Finset.range (p - 1)).filter Odd).card := by
      rw [← himg, Finset.card_image_of_injective _ Fin.val_injective]
    have heven_sub : Even (p - 1) := hp.even_sub_one hp2
    obtain ⟨m, hm⟩ := heven_sub
    have hm2 : p - 1 = 2 * m := by omega
    have hrange_odd : ((Finset.range (2 * m)).filter Odd).card = m := by
      clear hp hp3 hp1 k0 S_odd hsplit hk0_not_mem himg hcard_img hm hm2
      induction m with
      | zero => simp
      | succ n ih =>
        have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2n, Finset.range_add_one, Finset.filter_insert]
        have hodd_2n1 : Odd (2 * n + 1) := ⟨n, rfl⟩
        have hnot_odd_2n : ¬ Odd (2 * n) := by simp
        simp only [hodd_2n1, ↓reduceIte, Finset.range_add_one, Finset.filter_insert, hnot_odd_2n]
        rw [Finset.card_insert_of_notMem (by simp), ih]
    rw [hcard_img, hm2, hrange_odd]
    omega
  rw [hsplit, Finset.card_insert_of_notMem hk0_not_mem, hodd_card]
  omega

/-- **Corollary 1 (nonzero eigenvalue count)** (`main.tex:202–208`): for an odd prime $p$,
exactly $(p + 1) / 2$ of the eigenvalues $S(\chi_0), \dots, S(\chi_{p-2})$ of $T_p$ are nonzero
(namely $k = 0$ and the $(p - 1) / 2$ odd indices $k \in \{1, 3, \dots, p - 2\}$). -/
theorem card_nonzero_primRootCirculantEigenvalues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    (Finset.univ.filter (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k) ≠ 0)).card =
      (p + 1) / 2 := by
  have hcongr : Finset.univ.filter (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k) ≠ 0) =
      Finset.univ.filter (fun k : Fin (p - 1) ↦ (k : ℕ) = 0 ∨ Odd (k : ℕ)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact firstMoment_primRootChar_ne_zero_iff hp2 hg k
  rw [hcongr]
  exact card_filter_zero_or_odd_fin hp2

/-- **Corollary 1 (complex rank)** (`main.tex:211`): for an odd prime $p$,
$\mathrm{rank}_{\mathbb{C}}(T_p) = (p + 1) / 2$. -/
theorem rank_primRootCirculantComplex {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    (primRootCirculantComplex p g).rank = (p + 1) / 2 := by
  classical
  have hω := isPrimitiveRoot_primRootFourierOmega p
  have hunit : IsUnit (Matrix.fourierVandermonde (k := p - 1) (primRootFourierOmega p)) :=
    Matrix.isUnit_fourierVandermonde hω
  let u : Matrix.GeneralLinearGroup (Fin (p - 1)) ℂ := hunit.unit
  have hu : (u : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ) =
      Matrix.fourierVandermonde (k := p - 1) (primRootFourierOmega p) := rfl
  have huinv : ((u⁻¹ : Matrix.GeneralLinearGroup (Fin (p - 1)) ℂ) :
      Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ) =
      (Matrix.fourierVandermonde (k := p - 1) (primRootFourierOmega p))⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  have hconj : ((ConjAct.toConjAct u⁻¹) • primRootCirculantComplex p g) =
      Matrix.diagonal (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k)) := by
    change ((u⁻¹ : Matrix.GeneralLinearGroup (Fin (p - 1)) ℂ) :
        Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ) *
      primRootCirculantComplex p g *
      ((u : Matrix.GeneralLinearGroup (Fin (p - 1)) ℂ) :
        Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ) = _
    rw [huinv, hu, primRootCirculantComplex_conj_fourierVandermonde hg]
  have hrank_eq : (primRootCirculantComplex p g).rank =
      (Matrix.diagonal (fun k : Fin (p - 1) ↦ firstMoment p (primRootChar p hg k))).rank := by
    rw [← hconj, Matrix.rank_conjAct_smul]
  rw [hrank_eq, Matrix.rank_diagonal, Fintype.card_subtype]
  exact card_nonzero_primRootCirculantEigenvalues hp2 hg

/-- **Corollary 1 & Theorem 1(1) (real rank)** (`main.tex:211, 221`): for an odd prime $p$,
$\mathrm{rank}_{\mathbb{R}}(T_p) = (p + 1) / 2$. -/
theorem rank_primRootCirculantReal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    (primRootCirculantReal p g).rank = (p + 1) / 2 := by
  have hmap : (primRootCirculantComplex p g).rank = (primRootCirculantReal p g).rank := by
    rw [primRootCirculantComplex_eq_map_ofReal, Matrix.rank_map]
  rw [← hmap]
  exact rank_primRootCirculantComplex hp2 hg

/-- **Corollary 1 (real vs. complex rank equality)** (`main.tex:211`): for any prime $p$ and
primitive root $g$ modulo $p$, $\mathrm{rank}_{\mathbb{R}}(T_p) =
  \mathrm{rank}_{\mathbb{C}}(T_p)$. -/
theorem rank_real_eq_rank_complex_primRootCirculant {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) :
    (primRootCirculantReal p g).rank = (primRootCirculantComplex p g).rank := by
  rw [primRootCirculantComplex_eq_map_ofReal, Matrix.rank_map]

end RealAndComplexRank

/-! ### Row proportionality and rank collapse over $\mathbb{F}_p$ (Theorem 1(2)) -/

section ZModRank

/-- First row $R_1 = (1, g, g^2, \dots, g^{p-2}) \in (\mathbb{F}_p)^{p-1}$ of $T_p \bmod p$. -/
@[expose] def primRootFirstRowZMod (p : ℕ) (g : (ZMod p)ˣ) : Fin (p - 1) → ZMod p :=
  fun j ↦ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p)

/-- Definitional unfolding of `primRootFirstRowZMod`. -/
theorem primRootFirstRowZMod_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootFirstRowZMod p g = fun j ↦ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p) := rfl

@[simp, grind =]
theorem primRootFirstRowZMod_apply (p : ℕ) (g : (ZMod p)ˣ) (j : Fin (p - 1)) :
    primRootFirstRowZMod p g j = ((g ^ j.1 : (ZMod p)ˣ) : ZMod p) := rfl

/-- Row `0` of `primRootCirculantZMod p g` is `primRootFirstRowZMod p g`. -/
theorem primRootCirculantZMod_row_zero {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) :
    let hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
    primRootCirculantZMod p g ⟨0, hp1⟩ = primRootFirstRowZMod p g := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have : NeZero (p - 1) := ⟨hp1.ne'⟩
  ext j
  have h0 : (⟨0, hp1⟩ : Fin (p - 1)) = 0 := rfl
  simp [primRootCirculantZMod_apply, h0]

/-- The first row $R_1 \in (\mathbb{F}_p)^{p-1}$ is nonzero because its $0$-th entry is $1$. -/
theorem primRootFirstRowZMod_ne_zero {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) :
    primRootFirstRowZMod p g ≠ 0 := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  intro h0
  have hval := congrFun h0 ⟨0, hp1⟩
  simp at hval

/-- **Theorem 1(2), row proportionality** (`main.tex:233–237`): modulo $p$, every row $i$ of $T_p$
is a scalar multiple of the first row $R_1 = (1, g, \dots, g^{p-2})$, specifically
$R_i = g^{-i} R_1$. -/
theorem primRootCirculantZMod_row_eq_smul {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (i : Fin (p - 1)) :
    primRootCirculantZMod p g i =
      (((g⁻¹) ^ i.1 : (ZMod p)ˣ) : ZMod p) • primRootFirstRowZMod p g := by
  ext j
  simp only [primRootCirculantZMod_apply, natCast_primRootSeq, Pi.smul_apply,
    primRootFirstRowZMod_apply, smul_eq_mul]
  rw [← Units.val_mul]
  congr 1
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hsub : (j - i).1 = (j.1 + (p - 1 - i.1)) % (p - 1) := by
    rw [Fin.val_sub]
    have hi : i.1 < p - 1 := i.isLt
    have hj : j.1 < p - 1 := j.isLt
    have heq : p - 1 - i.1 + j.1 = j.1 + (p - 1 - i.1) := by omega
    rw [heq]
  have hpow_mod : g ^ ((j.1 + (p - 1 - i.1)) % (p - 1)) = g ^ (j.1 + (p - 1 - i.1)) := by
    have hdiv : (j.1 + (p - 1 - i.1)) % (p - 1) + (p - 1) * ((j.1 + (p - 1 - i.1)) / (p - 1)) =
        j.1 + (p - 1 - i.1) := Nat.mod_add_div _ _
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hg.pow_eq_one, one_pow, mul_one]
  have hinv_pow : (g⁻¹) ^ i.1 = g ^ (p - 1 - i.1) := by
    apply mul_right_cancel (b := g ^ i.1)
    rw [← mul_pow, inv_mul_cancel, one_pow, ← pow_add]
    have hsum : p - 1 - i.1 + i.1 = p - 1 := Nat.sub_add_cancel i.isLt.le
    rw [hsum, hg.pow_eq_one]
  rw [hsub, hpow_mod, pow_add, mul_comm (g ^ j.1), ← hinv_pow]

/-- **Right-shift exponent note (`main.tex:237`)**: for $p = 5$ and $g = 2$, right cyclic shifting
gives row $1$ equal to $2^{-1} R_0 = (3, 1, 2, 4) \neq 2 R_0 = (2, 4, 3, 1)$ over $\mathbb{F}_5$,
so the row scaling factor in the proof of Theorem 1(2) is $g^{-i}$ (or $g^{-(j-1)}$ in 1-based
indexing) rather than $g^{j-1}$. -/
theorem primRootCirculantZMod_five_two_row_one_ne_g_smul :
    let g : (ZMod 5)ˣ := ⟨2, 3, rfl, rfl⟩
    primRootCirculantZMod 5 g 1 ≠ (g : ZMod 5) • primRootFirstRowZMod 5 g := by
  intro g h
  have h0 := congrFun h 0
  revert h0
  decide

/-- Outer-product factorization $T_p \bmod p = u \otimes R_1$ over $\mathbb{F}_p$, where
$u_i = g^{-i}$ and $R_1 = (1, g, \dots, g^{p-2})$. -/
theorem primRootCirculantZMod_eq_vecMulVec {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    primRootCirculantZMod p g =
      Matrix.vecMulVec (fun i : Fin (p - 1) ↦ (((g⁻¹) ^ i.1 : (ZMod p)ˣ) : ZMod p))
        (primRootFirstRowZMod p g) := by
  ext i j
  have hrow := congrFun (primRootCirculantZMod_row_eq_smul hg i) j
  simpa [Matrix.vecMulVec_apply, smul_eq_mul] using hrow

/-- **Theorem 1(2) (rank over $\mathbb{F}_p$)** (`main.tex:225, 237`): for any prime $p$ and
primitive root $g$ modulo $p$, $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$. -/
theorem rank_primRootCirculantZMod {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    (primRootCirculantZMod p g).rank = 1 := by
  classical
  have hle : (primRootCirculantZMod p g).rank ≤ 1 := by
    rw [primRootCirculantZMod_eq_vecMulVec hg]
    exact Matrix.rank_vecMulVec_le _ _
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hge : 1 ≤ (primRootCirculantZMod p g).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨fun _ ↦ ⟨0, hp1⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
      ⟨fun _ ↦ ⟨0, hp1⟩, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
    simp [primRootCirculantZMod_apply]
  omega

end ZModRank

/-! ### Main Theorem: Rank Duality of Circulant Matrices from Primitive Roots -/

section MainTheorem

/-- **Main Theorem (Rank duality of Circulant Matrices from Primitive Roots)** (`main.tex:216–228`):
for any odd prime $p$ and primitive root $g$ modulo $p$, the circulant matrix $T_p$ satisfies
1. $\mathrm{rank}_{\mathbb{R}}(T_p) = (p + 1) / 2$, and
2. $\mathrm{rank}_{\mathbb{F}_p}(T_p) = 1$. -/
theorem rank_duality_primRootCirculant {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    (primRootCirculantReal p g).rank = (p + 1) / 2 ∧
      (primRootCirculantZMod p g).rank = 1 :=
  ⟨rank_primRootCirculantReal hp2 hg, rank_primRootCirculantZMod hg⟩

end MainTheorem

end Papers.arxiv_2601_10757
