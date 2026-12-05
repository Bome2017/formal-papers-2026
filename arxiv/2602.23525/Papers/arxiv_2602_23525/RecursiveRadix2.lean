module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven G. Johnson and Matteo Frigo, "Implementing FFTs in Practice", arXiv:2602.23525 (2026-02-26;
originally Ch. 11 in Fast Fourier Transforms, ed. C. S. Burrus, Rice Univ.: Connexions, 2008),
https://arxiv.org/abs/2602.23525. Original paper copyright (c) 2008 Steven G. Johnson and Matteo
Frigo, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FastFourier.Factorization
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Count

/-!
# Recursive Radix-2 Cooley–Tukey FFT and Section 2 Array DFT Factorizations

This module formalizes Section 2 of Steven G. Johnson and Matteo Frigo,
*Implementing FFTs in Practice* (`arXiv:2602.23525`):

1. **One-dimensional array DFT**:
   `Papers.arxiv_2602_23525.Radix2.dftArray` defines the forward length-$n$ DFT
   $Y[k] = \sum_{\ell=0}^{n-1} X[\ell]\,\omega_n^{\ell k}$ on index-addressed complex arrays
   $X \colon \mathbb{N} \to \mathbb{C}$, together with periodicity and the exact bridge
   `dftArray_eq_zmodDft` to `ZMod.dft`.
2. **Cooley–Tukey composite array factorization**:
   `dftArray_cooleyTukey` derives the $n = n_1 n_2$ factorization at $k = k_1 + k_2 n_1$ into
   $n_2$ inner transforms of size $n_1$, twiddle multiplications $\omega_n^{\ell_2 k_1}$, and $n_1$
   outer transforms of size $n_2$, alongside the decimation-in-time (`dftArray_dit`) and
   decimation-in-frequency (`dftArray_dif`) specializations.
3. **Depth-first recursive radix-2 DIT FFT**:
   `recfft2` formalizes the out-of-place strided recursive radix-2 algorithm on sizes $n = 2^m$
   with input stride $\iota$. The main theorem `recfft2_eq_dftArray` proves by induction on $m$
   that `recfft2 m X ι k` computes the exact strided DFT `dftArray (2 ^ m) (fun ℓ ↦ X (ℓ * ι)) k`
   in-order for all $k < 2^m$ without a separate bit-reversal permutation stage, and
   `two_mul_recfft2ComplexOps` establishes the $3 m \cdot 2^{m-1}$ complex arithmetic count.
4. **Non-Cooley–Tukey array DFT reductions**:
   `dftArray_primeFactor`, `dftArray_rader`, and `dftArray_bluestein` connect `dftArray` to the
   Good–Thomas prime-factor algorithm ($\gcd(n_1, n_2) = 1$), Rader's prime-size cyclic
   convolution, and Bluestein's chirp-$z$ algorithm ($M \ge 2N - 1$).
5. **Concrete size-8 witness**:
   `witness_recfft2_size8_stride3` and `witness_recfft2_size8_stride3_eval` instantiate `recfft2`
   on the Figure 2 size-$8 = 2^3$ recursion tree with stride $\iota = 3$ and $X[\ell] = \ell$.

## Main declarations

* `Papers.arxiv_2602_23525.Radix2.dftArray`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_def`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_apply`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_periodic`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_eq_zmodDft`.
* `Papers.arxiv_2602_23525.Radix2.dftArray_cooleyTukey`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_dit`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_dif`.
* `Papers.arxiv_2602_23525.Radix2.recfft2`,
  `Papers.arxiv_2602_23525.Radix2.recfft2_zero`,
  `Papers.arxiv_2602_23525.Radix2.recfft2_succ_lt`,
  `Papers.arxiv_2602_23525.Radix2.recfft2_succ_ge`,
  `Papers.arxiv_2602_23525.Radix2.recfft2_eq_dftArray`,
  `Papers.arxiv_2602_23525.Radix2.recfft2_unitStride_eq_dftArray`,
  `Papers.arxiv_2602_23525.Radix2.recfft2_eq_zmodDft`,
  `Papers.arxiv_2602_23525.Radix2.recfft2ComplexOps`,
  `Papers.arxiv_2602_23525.Radix2.two_mul_recfft2ComplexOps`.
* `Papers.arxiv_2602_23525.Radix2.dftArray_primeFactor`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_rader`,
  `Papers.arxiv_2602_23525.Radix2.dftArray_bluestein`.
* `Papers.arxiv_2602_23525.Radix2.witnessSignal`,
  `Papers.arxiv_2602_23525.Radix2.witness_recfft2_size8_stride3`,
  `Papers.arxiv_2602_23525.Radix2.witness_recfft2_size8_stride3_eval`.

## Source correspondence

Formalizes Section 2 of `ffts-in-practice.tex` (`arXiv:2602.23525`):
* `\label{sec:fftintro}` and `\label{eq:dft}`: `dftArray`, `dftArray_def`, `dftArray_apply`,
  `dftArray_periodic`, `dftArray_eq_zmodDft`.
* `\label{eq:ct}`: `dftArray_cooleyTukey`, `dftArray_dit`, `dftArray_dif`.
* `\label{fig:breadthdepth}` and `\label{alg:radix2-rec}`: `recfft2`, `recfft2_zero`,
  `recfft2_succ_lt`, `recfft2_succ_ge`, `recfft2_eq_dftArray`, `recfft2_unitStride_eq_dftArray`,
  `recfft2_eq_zmodDft`, `recfft2ComplexOps`, `two_mul_recfft2ComplexOps`.
* Non-Cooley–Tukey algorithms in `\label{sec:fftintro}`: `dftArray_primeFactor`,
  `dftArray_rader_zero`, `dftArray_rader`, `dftArray_bluestein`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators FastFourier

namespace Papers.arxiv_2602_23525.Radix2

/-! ### 1D Array Discrete Fourier Transform -/

section ArrayDFT

/-- Forward one-dimensional discrete Fourier transform of an array $X$ of length $n$:
$Y[k] = \sum_{\ell = 0}^{n - 1} X[\ell]\, \omega_n^{\ell k}$, where
$\omega_n = \exp(-2\pi i / n)$. -/
noncomputable def dftArray (n : ℕ) (X : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ ℓ ∈ Finset.range n, X ℓ * FastFourier.omega n ^ (ℓ * k)

/-- Function-level definitional formula for `dftArray`. -/
theorem dftArray_def (n : ℕ) (X : ℕ → ℂ) :
    dftArray n X = fun k ↦ ∑ ℓ ∈ Finset.range n, X ℓ * FastFourier.omega n ^ (ℓ * k) := by
  rfl

/-- Pointwise evaluation formula for `dftArray`. -/
@[simp]
theorem dftArray_apply (n : ℕ) (X : ℕ → ℂ) (k : ℕ) :
    dftArray n X k = ∑ ℓ ∈ Finset.range n, X ℓ * FastFourier.omega n ^ (ℓ * k) := by
  rfl

/-- A length-$0$ array DFT vanishes identically. -/
theorem dftArray_zero (X : ℕ → ℂ) (k : ℕ) : dftArray 0 X k = 0 := by
  simp [dftArray_apply]

/-- A length-$1$ array DFT returns the leading entry $X[0]$. -/
theorem dftArray_one (X : ℕ → ℂ) (k : ℕ) : dftArray 1 X k = X 0 := by
  simp [dftArray_apply]

/-- Periodicity of the length-$n$ array DFT in the output frequency index $k$:
$Y[k + n] = Y[k]$. -/
theorem dftArray_periodic (n : ℕ) (X : ℕ → ℂ) (k : ℕ) :
    dftArray n X (k + n) = dftArray n X k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [dftArray_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_add, pow_add,
      show FastFourier.omega n ^ (ℓ * n) = (FastFourier.omega n ^ n) ^ ℓ by
        rw [← pow_mul, mul_comm],
      FastFourier.omega_pow_self hn, one_pow, mul_one]

/-- Exact equivalence between `dftArray` on $X \colon \mathbb{N} \to \mathbb{C}$ and Mathlib's
group-theoretic `ZMod.dft` on $\mathbb{Z}/n\mathbb{Z}$. -/
theorem dftArray_eq_zmodDft {n : ℕ} [NeZero n] (X : ℕ → ℂ) (k : ℕ) :
    dftArray n X k = ZMod.dft (fun j : ZMod n ↦ X j.val) (k : ZMod n) := by
  have hrhs :
      ∑ j : ZMod n, ZMod.stdAddChar (-(j * (k : ZMod n))) • X j.val =
        ∑ j : ZMod n, ZMod.stdAddChar (-((j.val : ZMod n) * (k : ZMod n))) • X j.val :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.natCast_zmod_val]
  rw [dftArray_apply, ZMod.dft_apply, hrhs,
    ZMod.sum_val_eq_sum_range
      (fun ℓ ↦ ZMod.stdAddChar (-((ℓ : ZMod n) * (k : ZMod n))) • X ℓ)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [smul_eq_mul, mul_comm, FastFourier.omega_pow_eq_stdAddChar]

/-- Strided array DFT bridge: computing `dftArray n` on the stride-$\iota$ subarray
$\ell \mapsto X[\ell \iota]$ agrees with `ZMod.dft` on $j \mapsto X[j.\mathrm{val} \cdot \iota]$. -/
theorem dftArray_strided_eq_zmodDft {n : ℕ} [NeZero n] (X : ℕ → ℂ) (ι k : ℕ) :
    dftArray n (fun ℓ ↦ X (ℓ * ι)) k =
      ZMod.dft (fun j : ZMod n ↦ X (j.val * ι)) (k : ZMod n) :=
  dftArray_eq_zmodDft (fun ℓ ↦ X (ℓ * ι)) k

end ArrayDFT

/-! ### Cooley–Tukey Composite Array Factorization -/

section CooleyTukeyArray

/-- Cooley–Tukey composite array factorization: for $n = n_1 n_2$ and indices
$0 \le k_1 < n_1$, $0 \le k_2 < n_2$,
$$Y[k_1 + k_2 n_1] = \sum_{\ell_2 = 0}^{n_2 - 1} \left[\left(\sum_{\ell_1 = 0}^{n_1 - 1}
X[\ell_1 n_2 + \ell_2]\,\omega_{n_1}^{\ell_1 k_1}\right)\omega_n^{\ell_2 k_1}\right]
\omega_{n_2}^{\ell_2 k_2}.$$ -/
theorem dftArray_cooleyTukey {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (X : ℕ → ℂ) (k₁ k₂ : ℕ) (hk₁ : k₁ < n₁) (hk₂ : k₂ < n₂) :
    dftArray (n₁ * n₂) X (k₁ + k₂ * n₁) =
      ∑ ℓ₂ ∈ Finset.range n₂,
        (∑ ℓ₁ ∈ Finset.range n₁, X (ℓ₁ * n₂ + ℓ₂) * FastFourier.omega n₁ ^ (ℓ₁ * k₁)) *
          FastFourier.omega (n₁ * n₂) ^ (ℓ₂ * k₁) * FastFourier.omega n₂ ^ (ℓ₂ * k₂) := by
  have hkBound : k₁ + k₂ * n₁ < n₁ * n₂ := by
    calc k₁ + k₂ * n₁ < n₁ + k₂ * n₁ := Nat.add_lt_add_right hk₁ (k₂ * n₁)
      _ = (k₂ + 1) * n₁ := by ring
      _ ≤ n₂ * n₁ := Nat.mul_le_mul_right n₁ hk₂
      _ = n₁ * n₂ := mul_comm n₂ n₁
  have hkFin : (⟨k₁ + k₂ * n₁, hkBound⟩ : Fin (n₁ * n₂)).val = k₁ + k₂ * n₁ := rfl
  rw [dftArray_eq_zmodDft, ← hkFin,
    FastFourier.dft_cooleyTukey_range (E := ℂ) (fun j : ZMod (n₁ * n₂) ↦ X j.val) k₁ k₂]
  refine Finset.sum_congr rfl fun ℓ₂ hℓ₂ ↦ ?_
  have hℓ₂lt : ℓ₂ < n₂ := Finset.mem_range.mp hℓ₂
  simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
  have hℓ₁lt : ℓ₁ < n₁ := Finset.mem_range.mp hℓ₁
  have hidx : ℓ₁ * n₂ + ℓ₂ < n₁ * n₂ := by
    calc ℓ₁ * n₂ + ℓ₂ < ℓ₁ * n₂ + n₂ := Nat.add_lt_add_left hℓ₂lt (ℓ₁ * n₂)
      _ = (ℓ₁ + 1) * n₂ := by ring
      _ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ hℓ₁lt
  have hval : (((ℓ₁ * n₂ + ℓ₂ : ℕ) : ZMod (n₁ * n₂))).val = ℓ₁ * n₂ + ℓ₂ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hidx]
  rw [hval]
  ring

/-- Decimation-in-time (DIT) array decomposition with radix $r = n_2$ ($n = m r$): expresses
`dftArray (m * r) X (k₁ + k₂ * m)` as a length-$r$ outer DFT of twiddle-scaled length-$m$
stride-$r$ sub-DFTs. -/
theorem dftArray_dit {m r : ℕ} [NeZero m] [NeZero r]
    (X : ℕ → ℂ) (k₁ k₂ : ℕ) (hk₁ : k₁ < m) (hk₂ : k₂ < r) :
    dftArray (m * r) X (k₁ + k₂ * m) =
      ∑ ℓ₂ ∈ Finset.range r,
        dftArray m (fun ℓ₁ ↦ X (ℓ₁ * r + ℓ₂)) k₁ *
          FastFourier.omega (m * r) ^ (ℓ₂ * k₁) * FastFourier.omega r ^ (ℓ₂ * k₂) := by
  rw [dftArray_cooleyTukey X k₁ k₂ hk₁ hk₂]
  refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  simp only [dftArray_apply]

/-- Decimation-in-frequency (DIF) array decomposition with radix $r = n_1$ ($n = r m$): expresses
`dftArray (r * m) X (k₁ + k₂ * r)` as length-$m$ sub-DFTs of twiddle-multiplied radix-$r$
stride-$m$ butterflies. -/
theorem dftArray_dif {r m : ℕ} [NeZero r] [NeZero m]
    (X : ℕ → ℂ) (k₁ k₂ : ℕ) (hk₁ : k₁ < r) (hk₂ : k₂ < m) :
    dftArray (r * m) X (k₁ + k₂ * r) =
      dftArray m (fun ℓ₂ ↦
        dftArray r (fun ℓ₁ ↦ X (ℓ₁ * m + ℓ₂)) k₁ *
          FastFourier.omega (r * m) ^ (ℓ₂ * k₁)) k₂ := by
  rw [dftArray_cooleyTukey X k₁ k₂ hk₁ hk₂, dftArray_apply]
  refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  simp only [dftArray_apply]

end CooleyTukeyArray

/-! ### Depth-First Recursive Radix-2 DIT FFT -/

section RecursiveRadix2

/-- Depth-first recursive radix-2 decimation-in-time (DIT) Cooley–Tukey FFT: `recfft2 m X ι k`
computes entry
$k \in \{0, \dots, 2^m - 1\}$ of the length-$2^m$ DFT of the stride-$\iota$ array
$\ell \mapsto X[\ell \iota]$ out-of-place and in-order without a separate bit-reversal stage. -/
noncomputable def recfft2 : ℕ → (ℕ → ℂ) → ℕ → ℕ → ℂ
  | 0, X, _, _ => X 0
  | m + 1, X, ι, k =>
    let h := 2 ^ m
    if k < h then
      recfft2 m X (2 * ι) k +
        FastFourier.omega (2 * h) ^ k * recfft2 m (fun ℓ ↦ X (ℓ + ι)) (2 * ι) k
    else
      recfft2 m X (2 * ι) (k - h) -
        FastFourier.omega (2 * h) ^ (k - h) * recfft2 m (fun ℓ ↦ X (ℓ + ι)) (2 * ι) (k - h)

/-- Base case $n = 2^0 = 1$ of `recfft2`: returns $X[0]$. -/
@[simp]
theorem recfft2_zero (X : ℕ → ℂ) (ι k : ℕ) : recfft2 0 X ι k = X 0 := rfl

/-- Unfolding equation for `recfft2` at size $2^{m+1}$. -/
theorem recfft2_succ (m : ℕ) (X : ℕ → ℂ) (ι k : ℕ) :
    recfft2 (m + 1) X ι k =
      if k < 2 ^ m then
        recfft2 m X (2 * ι) k +
          FastFourier.omega (2 * 2 ^ m) ^ k * recfft2 m (fun ℓ ↦ X (ℓ + ι)) (2 * ι) k
      else
        recfft2 m X (2 * ι) (k - 2 ^ m) -
          FastFourier.omega (2 * 2 ^ m) ^ (k - 2 ^ m) *
            recfft2 m (fun ℓ ↦ X (ℓ + ι)) (2 * ι) (k - 2 ^ m) := rfl

/-- Upper butterfly branch ($0 \le k < 2^m$) of `recfft2` at size $2^{m+1}$:
$Y[k] = E[k] + \omega_{2^{m+1}}^k O[k]$. -/
@[simp]
theorem recfft2_succ_lt (m : ℕ) (X : ℕ → ℂ) (ι : ℕ) {k : ℕ} (hk : k < 2 ^ m) :
    recfft2 (m + 1) X ι k =
      recfft2 m X (2 * ι) k +
        FastFourier.omega (2 * 2 ^ m) ^ k * recfft2 m (fun ℓ ↦ X (ℓ + ι)) (2 * ι) k :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

/-- Lower butterfly branch ($2^m \le k < 2^{m+1}$) of `recfft2` at size $2^{m+1}$:
$Y[k] = E[k - 2^m] - \omega_{2^{m+1}}^{k - 2^m} O[k - 2^m]$. -/
@[simp]
theorem recfft2_succ_ge (m : ℕ) (X : ℕ → ℂ) (ι : ℕ) {k : ℕ} (hk : 2 ^ m ≤ k) :
    recfft2 (m + 1) X ι k =
      recfft2 m X (2 * ι) (k - 2 ^ m) -
        FastFourier.omega (2 * 2 ^ m) ^ (k - 2 ^ m) *
          recfft2 m (fun ℓ ↦ X (ℓ + ι)) (2 * ι) (k - 2 ^ m) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hk)

/-- In-order correctness of `recfft2`: for every exponent $m$, input
array $X$, stride $\iota$, and frequency index $k < 2^m$, `recfft2 m X ι k` equals the length-$2^m$
DFT of $\ell \mapsto X[\ell \iota]$ at frequency $k$, with no separate bit-reversal stage. -/
theorem recfft2_eq_dftArray (m : ℕ) (X : ℕ → ℂ) (ι : ℕ) {k : ℕ} (hk : k < 2 ^ m) :
    recfft2 m X ι k = dftArray (2 ^ m) (fun ℓ ↦ X (ℓ * ι)) k := by
  induction m generalizing X ι k with
  | zero =>
    simp [recfft2_zero]
  | succ m ih =>
    set h := 2 ^ m
    have hh : NeZero h := ⟨pow_ne_zero m two_ne_zero⟩
    have hpow : 2 ^ (m + 1) = h * 2 := by
      rw [pow_succ]
    by_cases hlt : k < h
    · rw [recfft2_succ_lt m X ι hlt, ih X (2 * ι) hlt, ih (fun ℓ ↦ X (ℓ + ι)) (2 * ι) hlt]
      conv_rhs =>
        rw [hpow, show k = k + 0 * h by ring,
          dftArray_dit (fun ℓ ↦ X (ℓ * ι)) k 0 hlt (by decide : 0 < 2),
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add]
      simp only [mul_zero, add_zero, pow_zero, mul_one, one_mul, FastFourier.omega_two]
      have hidx0 : (fun ℓ₁ ↦ X ((ℓ₁ * 2) * ι)) = (fun ℓ₁ ↦ X (ℓ₁ * (2 * ι))) := by
        ext ℓ₁
        ring_nf
      have hidx1 : (fun ℓ₁ ↦ X ((ℓ₁ * 2 + 1) * ι)) = (fun ℓ₁ ↦ X (ℓ₁ * (2 * ι) + ι)) := by
        ext ℓ₁
        ring_nf
      rw [hidx0, hidx1, mul_comm h 2]
      ring
    · have hge : h ≤ k := Nat.not_lt.mp hlt
      have hsub : k - h < h := by
        have hk' : k < 2 * h := by simpa [hpow, mul_comm] using hk
        omega
      rw [recfft2_succ_ge m X ι hge, ih X (2 * ι) hsub, ih (fun ℓ ↦ X (ℓ + ι)) (2 * ι) hsub]
      conv_rhs =>
        rw [hpow, show k = (k - h) + 1 * h by omega,
          dftArray_dit (fun ℓ ↦ X (ℓ * ι)) (k - h) 1 hsub (by decide : 1 < 2),
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add]
      simp only [add_zero, pow_zero, mul_one, one_mul, pow_one, FastFourier.omega_two]
      have hidx0 : (fun ℓ₁ ↦ X ((ℓ₁ * 2) * ι)) = (fun ℓ₁ ↦ X (ℓ₁ * (2 * ι))) := by
        ext ℓ₁
        ring_nf
      have hidx1 : (fun ℓ₁ ↦ X ((ℓ₁ * 2 + 1) * ι)) = (fun ℓ₁ ↦ X (ℓ₁ * (2 * ι) + ι)) := by
        ext ℓ₁
        ring_nf
      rw [hidx0, hidx1, mul_comm h 2]
      ring

/-- Unit-stride specialization ($\iota = 1$) of `recfft2_eq_dftArray`: `recfft2 m X 1 k` computes
the in-order DFT `dftArray (2 ^ m) X k` for all $k < 2^m$. -/
theorem recfft2_unitStride_eq_dftArray (m : ℕ) (X : ℕ → ℂ) {k : ℕ} (hk : k < 2 ^ m) :
    recfft2 m X 1 k = dftArray (2 ^ m) X k := by
  simpa only [mul_one] using recfft2_eq_dftArray m X 1 hk

/-- Direct equivalence between `recfft2` and `ZMod.dft` on $\mathbb{Z}/2^m\mathbb{Z}$. -/
theorem recfft2_eq_zmodDft (m : ℕ) (X : ℕ → ℂ) (ι : ℕ) {k : ℕ} (hk : k < 2 ^ m) :
    recfft2 m X ι k = ZMod.dft (fun j : ZMod (2 ^ m) ↦ X (j.val * ι)) (k : ZMod (2 ^ m)) := by
  have hne : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  rw [recfft2_eq_dftArray m X ι hk, dftArray_strided_eq_zmodDft]

/-- Complex arithmetic operation count (1 complex multiplication and 2 complex
additions/subtractions per radix-2 butterfly) of `recfft2` at size $n = 2^m$. -/
def recfft2ComplexOps : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * recfft2ComplexOps m + 3 * 2 ^ m

/-- Base-case operation count at $n = 2^0 = 1$. -/
@[simp]
theorem recfft2ComplexOps_zero : recfft2ComplexOps 0 = 0 := rfl

/-- Recursive operation count at $n = 2^{m+1}$. -/
@[simp]
theorem recfft2ComplexOps_succ (m : ℕ) :
    recfft2ComplexOps (m + 1) = 2 * recfft2ComplexOps m + 3 * 2 ^ m := rfl

/-- Closed-form complex arithmetic operation count $2 \cdot \mathrm{ops}(2^m) = 3 m \cdot 2^m$
(i.e. $\frac{3}{2} n \log_2 n$ complex operations) for `recfft2`. -/
theorem two_mul_recfft2ComplexOps (m : ℕ) :
    2 * recfft2ComplexOps m = 3 * m * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recfft2ComplexOps_succ]
    calc 2 * (2 * recfft2ComplexOps m + 3 * 2 ^ m)
        = 2 * (2 * recfft2ComplexOps m) + 6 * 2 ^ m := by ring
      _ = 2 * (3 * m * 2 ^ m) + 6 * 2 ^ m := by rw [ih]
      _ = 3 * (m + 1) * 2 ^ (m + 1) := by
        rw [pow_succ]
        ring

end RecursiveRadix2

/-! ### Non-Cooley–Tukey Array DFT Reductions -/

section NonCooleyTukey

/-- Good–Thomas prime-factor array reduction ($\gcd(n_1, n_2) = 1$): reindexing $X$ via the
Ruritanian bijection `FastFourier.pfaIndex n₁ n₂` turns `dftArray (n₁ * n₂) X k` into a 2D
rectangular DFT `ZMod.dft2D` at $(k \bmod n_1, k \bmod n_2)$ with zero twiddle factors. -/
theorem dftArray_primeFactor {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hcop : Nat.Coprime n₁ n₂) (X : ℕ → ℂ) (k : ℕ) :
    dftArray (n₁ * n₂) X k =
      ZMod.dft2D (fun p : ZMod n₁ × ZMod n₂ ↦
        X (FastFourier.pfaIndex n₁ n₂ p).val) ((k : ZMod n₁), (k : ZMod n₂)) := by
  rw [dftArray_eq_zmodDft, FastFourier.dft_primeFactor hcop]
  refine congrArg (ZMod.dft2D
    (fun p : ZMod n₁ × ZMod n₂ ↦ X (FastFourier.pfaIndex n₁ n₂ p).val)) (Prod.ext ?_ ?_)
  · exact ZMod.cast_natCast (dvd_mul_right n₁ n₂) k
  · exact ZMod.cast_natCast (dvd_mul_left n₂ n₁) k

/-- Zero-frequency component of a prime-size array DFT: $Y[0] = \sum_{\ell=0}^{p-1} X[\ell]$. -/
theorem dftArray_rader_zero (p : ℕ) (X : ℕ → ℂ) :
    dftArray p X 0 = ∑ ℓ ∈ Finset.range p, X ℓ := by
  simp [dftArray_apply]

/-- Rader's prime-size array DFT reduction: for prime $p$ and any primitive root
$g \in (\mathbb{Z}/p\mathbb{Z})^\times$, the nonzero-frequency entries of `dftArray p X` equal
$X[0]$ plus a length-$(p - 1)$ cyclic convolution `ZMod.cyclicConv`. -/
theorem dftArray_rader {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g)
    (X : ℕ → ℂ) (q : ZMod (p - 1)) :
    dftArray p X (((g⁻¹ ^ q.val : (ZMod p)ˣ) : ZMod p).val) =
      X 0 + ZMod.cyclicConv
        (FastFourier.raderInput (fun j : ZMod p ↦ X j.val) g)
        (FastFourier.raderKernel p g) q := by
  have hp : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [dftArray_eq_zmodDft, ZMod.natCast_zmod_val, FastFourier.dft_rader hg]
  simp only [ZMod.val_zero]

/-- Bluestein's chirp-$z$ array DFT reduction: for any nonzero $N, M$ with $2N - 1 \le M$ and any
$k < N$, `dftArray N X k` equals the chirp factor $\omega_N^{k^2 / 2}$ times a length-$M$ cyclic
convolution `ZMod.cyclicConv` of zero-padded chirp-weighted sequences. -/
theorem dftArray_bluestein {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 * N - 1 ≤ M)
    (X : ℕ → ℂ) {k : ℕ} (hk : k < N) :
    dftArray N X k =
      FastFourier.chirp N k *
        ZMod.cyclicConv
          (FastFourier.bluesteinInput (fun j : ZMod N ↦ X j.val) M)
          (FastFourier.bluesteinKernel N M) (k : ZMod M) := by
  rw [dftArray_eq_zmodDft, FastFourier.dft_bluestein hM (fun j : ZMod N ↦ X j.val) hk]

end NonCooleyTukey

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete ramp test signal $X[\ell] = \ell$ on the Figure 2 size-$8 = 2^3$ recursion tree. -/
def witnessSignal (ℓ : ℕ) : ℂ := (ℓ : ℂ)

/-- Function-level definitional formula for `witnessSignal`. -/
theorem witnessSignal_def : witnessSignal = fun ℓ : ℕ ↦ (ℓ : ℂ) := rfl

/-- Pointwise evaluation formula for `witnessSignal`. -/
@[simp]
theorem witnessSignal_apply (ℓ : ℕ) : witnessSignal ℓ = (ℓ : ℂ) := rfl

/-- Non-vacuity witness on $n = 8 = 2^3$ with stride $\iota = 3$:
`recfft2 3 witnessSignal 3 k` equals `dftArray 8 (fun ℓ ↦ witnessSignal (ℓ * 3)) k` for every
frequency $k < 8$. -/
theorem witness_recfft2_size8_stride3 {k : ℕ} (hk : k < 8) :
    recfft2 3 witnessSignal 3 k = dftArray 8 (fun ℓ ↦ witnessSignal (ℓ * 3)) k :=
  recfft2_eq_dftArray 3 witnessSignal 3 (by simpa using hk)

/-- Explicit evaluation on the size-$8$, stride-$3$ ramp input $X[\ell] = \ell$ (whose strided
samples are $0, 3, 6, 9, 12, 15, 18, 21$): the DC output ($k = 0$) is $84$ and the Nyquist output
($k = 4$) is $-12$. -/
theorem witness_recfft2_size8_stride3_eval :
    recfft2 3 witnessSignal 3 0 = 84 ∧ recfft2 3 witnessSignal 3 4 = -12 := by
  rw [witness_recfft2_size8_stride3 (by decide : 0 < 8),
    witness_recfft2_size8_stride3 (by decide : 4 < 8)]
  simp only [dftArray_apply, witnessSignal_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have h8 : (8 : ℕ) = 4 * 2 := rfl
  have hω4 : FastFourier.omega 8 ^ 4 = -1 := by
    rw [h8, show (4 : ℕ) = 4 * 1 by rfl,
      FastFourier.omega_pow_mul_right (by decide : 4 ≠ 0) 1, pow_one, FastFourier.omega_two]
  have hω8 : FastFourier.omega 8 ^ 8 = 1 :=
    FastFourier.omega_pow_self (by decide : 8 ≠ 0)
  have hω12 : FastFourier.omega 8 ^ 12 = -1 := by
    calc FastFourier.omega 8 ^ 12 = FastFourier.omega 8 ^ 8 * FastFourier.omega 8 ^ 4 := by ring
      _ = -1 := by rw [hω8, hω4]; ring
  have hω16 : FastFourier.omega 8 ^ 16 = 1 := by
    calc FastFourier.omega 8 ^ 16 = (FastFourier.omega 8 ^ 8) ^ 2 := by ring
      _ = 1 := by rw [hω8]; ring
  have hω20 : FastFourier.omega 8 ^ 20 = -1 := by
    calc FastFourier.omega 8 ^ 20 = FastFourier.omega 8 ^ 16 * FastFourier.omega 8 ^ 4 := by ring
      _ = -1 := by rw [hω16, hω4]; ring
  have hω24 : FastFourier.omega 8 ^ 24 = 1 := by
    calc FastFourier.omega 8 ^ 24 = (FastFourier.omega 8 ^ 8) ^ 3 := by ring
      _ = 1 := by rw [hω8]; ring
  have hω28 : FastFourier.omega 8 ^ 28 = -1 := by
    calc FastFourier.omega 8 ^ 28 = FastFourier.omega 8 ^ 24 * FastFourier.omega 8 ^ 4 := by ring
      _ = -1 := by rw [hω24, hω4]; ring
  norm_num [hω4, hω8, hω12, hω16, hω20, hω24, hω28]

end Witnesses

end Papers.arxiv_2602_23525.Radix2
