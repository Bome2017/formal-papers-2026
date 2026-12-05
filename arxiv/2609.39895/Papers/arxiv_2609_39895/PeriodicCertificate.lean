module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_39895.EnergyCertificate
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discrete Fourier Lower Bound for Periodic Inputs on Finite Horizons

Formalizes Lemma 2 (`\label{lem:periodic}`, `\eqref{eq:periodic}`) of Peregudin and Dinh
(`arXiv:2609.39895v1`), constructing a periodic dual multiplier sequence via discrete Fourier
analysis on `Finset.range p` and bounding the endpoint boundary errors on arbitrary finite
horizons `T ≥ 1`.

## Main declarations

* `Papers.«arxiv-2609.39895».IsPeriodicSeq`: predicate asserting `p ≥ 1` and `q_{k+p} = q_k`.
* `Papers.«arxiv-2609.39895».dftCoeff`: discrete Fourier coefficient
  `\widehat q_j = p⁻¹ ∑_{k=0}^{p-1} q_k e^{-2π i j k / p}`.
* `Papers.«arxiv-2609.39895».fourierFreq`: discrete Fourier frequency `ω_j = 2π j / p`.
* `Papers.«arxiv-2609.39895».trigKernel`, `Papers.«arxiv-2609.39895».trigKernel_nonneg`:
  trigonometric kernel `D_t(ω) = 1 + t² - 2 t cos ω = |e^{iω} - t|² ≥ 0`.
* `Papers.«arxiv-2609.39895».periodic_finite_record_bound`: spectral lower bound on
  `J_{c,λ,T}(q)` up to a uniform `O(1)` endpoint constant `C` independent of `T` and `λ ∈ [-1, 1]`.

## Source correspondence

* Lemma 2 (`\label{lem:periodic}`, `\eqref{eq:periodic}`): `IsPeriodicSeq`, `dftCoeff`,
  `fourierFreq`, `trigKernel`, `trigKernel_nonneg`, `periodic_finite_record_bound`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Periodic Sequences, Discrete Fourier Coefficients, and Lemma 2 -/

/-- A real sequence `q` is `p`-periodic (`p ≥ 1` and `q_{k+p} = q_k`). -/
def IsPeriodicSeq (p : ℕ) (q : ℕ → ℝ) : Prop :=
  1 ≤ p ∧ ∀ k : ℕ, q (k + p) = q k

theorem isPeriodicSeq_def (p : ℕ) (q : ℕ → ℝ) :
    IsPeriodicSeq p q = (1 ≤ p ∧ ∀ k : ℕ, q (k + p) = q k) := by
  unfold IsPeriodicSeq; rfl

theorem IsPeriodicSeq.add_mul {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q) (m k : ℕ) :
    q (k + m * p) = q k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc, hp.2, ih]

theorem IsPeriodicSeq.mod_eq {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q) (k : ℕ) :
    q (k % p) = q k := by
  conv_rhs => rw [← Nat.mod_add_div k p, mul_comm]
  exact (hp.add_mul (k / p) (k % p)).symm

/-- Discrete Fourier coefficient `\widehat q_j = p⁻¹ ∑_{k=0}^{p-1} q_k e^{-2π i j k / p}`. -/
noncomputable def dftCoeff (p : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℂ :=
  (1 / (p : ℂ)) * ∑ k ∈ Finset.range p,
    (q k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ))

theorem dftCoeff_def (p : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    dftCoeff p q j =
      (1 / (p : ℂ)) * ∑ k ∈ Finset.range p,
        (q k : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ)) := by
  unfold dftCoeff; rfl

/-- Discrete Fourier frequency `ω_j = 2π j / p`. -/
noncomputable def fourierFreq (p j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) / (p : ℝ)

theorem fourierFreq_def (p j : ℕ) :
    fourierFreq p j = 2 * Real.pi * (j : ℝ) / (p : ℝ) := by
  unfold fourierFreq; rfl

/-- Trigonometric kernel `D_t(ω) = 1 + t² - 2 t cos ω = |e^{iω} - t|²`. -/
noncomputable def trigKernel (t omega : ℝ) : ℝ :=
  1 + t ^ 2 - 2 * t * Real.cos omega

theorem trigKernel_def (t omega : ℝ) :
    trigKernel t omega = 1 + t ^ 2 - 2 * t * Real.cos omega := by
  unfold trigKernel; rfl

theorem trigKernel_nonneg (t omega : ℝ) : 0 ≤ trigKernel t omega := by
  rw [trigKernel_def]
  have hcos : Real.cos omega ≤ 1 := Real.cos_le_one omega
  have hcos' : -1 ≤ Real.cos omega := Real.neg_one_le_cos omega
  nlinarith [sq_nonneg (1 - t), sq_nonneg (1 + t)]

private noncomputable def fourierMode (p j k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ))

private theorem norm_fourierMode (p j k : ℕ) : ‖fourierMode p j k‖ = 1 := by
  have harg : (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ)) =
      ((2 * Real.pi * (j : ℝ) * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [fourierMode, harg, Complex.norm_exp_ofReal_mul_I]

private theorem star_fourierMode (p j k : ℕ) :
    star (fourierMode p j k) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ)) := by
  rw [fourierMode, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

private theorem fourierMode_add_period {p : ℕ} (hp : 1 ≤ p) (j k : ℕ) :
    fourierMode p j (k + p) = fourierMode p j k := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) * ((k + p : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ) +
        (j : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hp0]
  rw [fourierMode, fourierMode, harg, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem fourierMode_succ (p j k : ℕ) :
    fourierMode p j (k + 1) =
      Complex.exp (Complex.I * (fourierFreq p j : ℂ)) * fourierMode p j k := by
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) * ((k + 1 : ℕ) : ℂ) / (p : ℂ) =
      Complex.I * (fourierFreq p j : ℂ) +
        2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ) := by
    rw [fourierFreq_def]
    push_cast
    ring
  rw [fourierMode, fourierMode, harg, Complex.exp_add]

private theorem fourierMode_prev {p : ℕ} (hp : 1 ≤ p) (j k : ℕ) :
    fourierMode p j ((k + p - 1) % p) =
      Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) * fourierMode p j k := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod : fourierMode p j ((k + p - 1) % p) = fourierMode p j (k + p - 1) := by
    have hdiv : ∀ m n : ℕ, fourierMode p j (n + m * p) = fourierMode p j n := by
      intro m
      induction m with
      | zero => intro n; simp
      | succ m ih =>
        intro n
        rw [Nat.succ_mul, ← add_assoc, fourierMode_add_period hp, ih]
    conv_rhs => rw [← Nat.mod_add_div (k + p - 1) p, mul_comm]
    exact (hdiv ((k + p - 1) / p) ((k + p - 1) % p)).symm
  rw [hmod]
  have hcast : ((k + p - 1 : ℕ) : ℂ) = (k : ℂ) + (p : ℂ) - 1 := by
    have hge : 1 ≤ k + p := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one]
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) * ((k + p - 1 : ℕ) : ℂ) / (p : ℂ) =
      (-Complex.I * (fourierFreq p j : ℂ) +
        2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ)) +
        (j : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hcast, fourierFreq_def]
    push_cast
    field_simp [hp0]
    ring
  rw [fourierMode, fourierMode, harg, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem fourierMode_orthog {p j j' : ℕ}
    (hj : j ∈ Finset.range p) (hj' : j' ∈ Finset.range p) :
    ∑ k ∈ Finset.range p, fourierMode p j k * star (fourierMode p j' k) =
      if j = j' then (p : ℂ) else 0 := by
  have hj_lt : j < p := Finset.mem_range.mp hj
  have hj'_lt : j' < p := Finset.mem_range.mp hj'
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (j' : ℂ)) / (p : ℂ))
  have hterm : ∀ k : ℕ, fourierMode p j k * star (fourierMode p j' k) = w ^ k := by
    intro k
    rw [fourierMode, star_fourierMode, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with heq
  · subst heq
    have hw1 : w = 1 := by simp [w]
    simp [hw1]
  · have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hwp : w ^ p = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * Real.pi * Complex.I * ((j : ℂ) - (j' : ℂ)) / (p : ℂ)) =
          (((j : ℤ) - (j' : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := by
      intro hw1
      rcases Complex.exp_eq_one_iff.mp hw1 with ⟨n, hn⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : ((j : ℂ) - (j' : ℂ)) = (n : ℂ) * (p : ℂ) := by
        have hmul := congr_arg (fun z : ℂ ↦ z * (p : ℂ)) hn
        rw [div_mul_cancel₀ _ hp0] at hmul
        have hmul2 : (2 * Real.pi * Complex.I) * ((j : ℂ) - (j' : ℂ)) =
            (2 * Real.pi * Complex.I) * ((n : ℂ) * (p : ℂ)) := by
          linear_combination hmul
        exact mul_left_cancel₀ h2pi hmul2
      have h2 : (j : ℤ) - (j' : ℤ) = n * (p : ℤ) := by
        exact_mod_cast h1
      have hle : (n * (p : ℤ)).natAbs < (p : ℤ).natAbs := by
        rw [← h2]
        omega
      rw [Int.natAbs_mul] at hle
      have hn0 : n.natAbs = 0 := by
        by_contra hn0
        have : (p : ℤ).natAbs ≤ n.natAbs * (p : ℤ).natAbs :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hn_zero : n = 0 := Int.natAbs_eq_zero.mp hn0
      rw [hn_zero, zero_mul] at h2
      omega
    rw [geom_sum_eq hw_ne p, hwp, sub_self, zero_div]

private theorem normSq_exp_sub_real (t omega : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (omega : ℂ)) - (t : ℂ)) = trigKernel t omega := by
  have hexp : Complex.exp (Complex.I * (omega : ℂ)) =
      (Real.cos omega : ℂ) + (Real.sin omega : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, trigKernel_def]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    zero_add]
  have hcs := Real.cos_sq_add_sin_sq omega
  linear_combination hcs

private theorem normSq_exp_neg_sub_real (t omega : ℝ) :
    Complex.normSq (Complex.exp (-Complex.I * (omega : ℂ)) - (t : ℂ)) = trigKernel t omega := by
  have h1 : -Complex.I * (omega : ℂ) = Complex.I * ((-omega : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, normSq_exp_sub_real, trigKernel_def, trigKernel_def, Real.cos_neg]

private theorem normSq_one_sub_mul_exp (t omega : ℝ) :
    Complex.normSq (1 - (t : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) =
      trigKernel t omega := by
  have h1 : 1 - (t : ℂ) * Complex.exp (Complex.I * (omega : ℂ)) =
      Complex.exp (Complex.I * (omega : ℂ)) *
        (Complex.exp (-Complex.I * (omega : ℂ)) - (t : ℂ)) := by
    rw [mul_sub, ← Complex.exp_add]
    have h0 : Complex.I * (omega : ℂ) + -Complex.I * (omega : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
    ring
  rw [h1, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow,
    one_mul, normSq_exp_neg_sub_real]

private theorem fourier_inversion_periodic {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q) (k : ℕ) :
    (q k : ℂ) = ∑ j ∈ Finset.range p, dftCoeff p q j * fourierMode p j k := by
  have hp1 : 1 ≤ p := hp.1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [dftCoeff_def, ← star_fourierMode, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.range p,
      ∑ j ∈ Finset.range p,
        (1 / (p : ℂ) * ((q m : ℂ) * star (fourierMode p j m))) * fourierMode p j k =
      if k % p = m then (q m : ℂ) else 0 := by
    intro m hm
    have hfactor : ∀ j ∈ Finset.range p,
        (1 / (p : ℂ) * ((q m : ℂ) * star (fourierMode p j m))) * fourierMode p j k =
        ((q m : ℂ) / (p : ℂ)) * (fourierMode p j k * star (fourierMode p j m)) := by
      intro j _; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have horth : ∑ j ∈ Finset.range p, fourierMode p j k * star (fourierMode p j m) =
        if k % p = m then (p : ℂ) else 0 := by
      have hkmod : ∀ j : ℕ, fourierMode p j k = fourierMode p j (k % p) := by
        intro j
        have hdiv : ∀ r n : ℕ, fourierMode p j (n + r * p) = fourierMode p j n := by
          intro r
          induction r with
          | zero => intro n; simp
          | succ r ih => intro n; rw [Nat.succ_mul, ← add_assoc, fourierMode_add_period hp1, ih]
        conv_lhs => rw [← Nat.mod_add_div k p, mul_comm]
        exact hdiv (k / p) (k % p)
      have hswap : ∀ j : ℕ,
          fourierMode p j (k % p) * star (fourierMode p j m) =
            fourierMode p (k % p) j * star (fourierMode p m j) := by
        intro j
        have h1 : fourierMode p j (k % p) = fourierMode p (k % p) j := by
          simp only [fourierMode]; congr 1; ring
        have h2 : fourierMode p j m = fourierMode p m j := by
          simp only [fourierMode]; congr 1; ring
        rw [h1, h2]
      simp_rw [hkmod, hswap]
      exact fourierMode_orthog (Finset.mem_range.mpr (Nat.mod_lt k hp1)) hm
    rw [horth]
    split_ifs with hkm
    · rw [div_mul_cancel₀ _ hp0]
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.mod_lt k hp1)) h), hp.mod_eq]

private noncomputable def dualMultiplier (a c lam : ℝ) (p : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℂ :=
  if trigKernel a (fourierFreq p j) = 0 then 0
  else
    ((c : ℂ) * (Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)) /
      ((trigKernel a (fourierFreq p j) : ℂ) +
        (c : ℂ) * (trigKernel lam (fourierFreq p j) : ℂ))) * dftCoeff p q j

private noncomputable def dualSeqC (a c lam : ℝ) (p : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range p, dualMultiplier a c lam p q j * fourierMode p j k

private noncomputable def dualSeq (a c lam : ℝ) (p : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (dualSeqC a c lam p q k).re

private theorem dualSeqC_add_period {p : ℕ} (hp : 1 ≤ p) (a c lam : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    dualSeqC a c lam p q (k + p) = dualSeqC a c lam p q k := by
  simp only [dualSeqC, fourierMode_add_period hp]

private theorem dualSeqC_mod_eq {p : ℕ} (hp : 1 ≤ p) (a c lam : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    dualSeqC a c lam p q (n % p) = dualSeqC a c lam p q n := by
  have hmul : ∀ m r : ℕ, dualSeqC a c lam p q (r + m * p) = dualSeqC a c lam p q r := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih => intro r; rw [Nat.succ_mul, ← add_assoc, dualSeqC_add_period hp, ih]
  conv_rhs => rw [← Nat.mod_add_div n p, mul_comm]
  exact (hmul (n / p) (n % p)).symm

private theorem dualSeq_add_period {p : ℕ} (hp : 1 ≤ p) (a c lam : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    dualSeq a c lam p q (k + p) = dualSeq a c lam p q k := by
  simp only [dualSeq, dualSeqC_add_period hp]

private theorem dualSeqC_isReal {p : ℕ} (hp : 1 ≤ p) (a c lam : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    (dualSeq a c lam p q k : ℂ) = dualSeqC a c lam p q k := by
  suffices hconj : star (dualSeqC a c lam p q k) = dualSeqC a c lam p q k by
    have him := congr_arg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him
    apply Complex.ext
    · rfl
    · simp only [dualSeq, Complex.ofReal_im]
      linarith
  rw [dualSeqC, star_sum]
  let idx : ℕ → ℕ := fun j ↦ (p - j) % p
  have hfreq_refl : ∀ j ∈ Finset.range p,
      Complex.exp (-Complex.I * (fourierFreq p (idx j) : ℂ)) =
        star (Complex.exp (-Complex.I * (fourierFreq p j : ℂ))) := by
    intro j hj
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.star_def, ← Complex.exp_conj]
    by_cases hj0 : j = 0
    · subst hj0; simp [idx, fourierFreq]
    · have hidx : idx j = p - j := Nat.mod_eq_of_lt (by omega)
      rw [hidx, fourierFreq_def, fourierFreq_def]
      have hcast : ((p - j : ℕ) : ℂ) = (p : ℂ) - (j : ℂ) := Nat.cast_sub hj_lt.le
      have harg : -Complex.I * ((2 * Real.pi * ((p - j : ℕ) : ℝ) / (p : ℝ) : ℝ) : ℂ) =
          starRingEnd ℂ (-Complex.I * ((2 * Real.pi * (j : ℝ) / (p : ℝ) : ℝ) : ℂ)) +
            (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast, hcast, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
          Complex.conj_natCast, map_div₀, map_ofNat]
        field_simp [hp0]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcos_refl : ∀ j ∈ Finset.range p,
      trigKernel a (fourierFreq p (idx j)) = trigKernel a (fourierFreq p j) ∧
        trigKernel lam (fourierFreq p (idx j)) = trigKernel lam (fourierFreq p j) := by
    intro j hj
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hj0 : j = 0
    · subst hj0; simp [idx, fourierFreq]
    · have hidx : idx j = p - j := Nat.mod_eq_of_lt (by omega)
      have hcos : Real.cos (fourierFreq p (p - j)) = Real.cos (fourierFreq p j) := by
        rw [fourierFreq_def, fourierFreq_def, Nat.cast_sub hj_lt.le]
        have harg : 2 * Real.pi * ((p : ℝ) - (j : ℝ)) / (p : ℝ) =
            2 * Real.pi - 2 * Real.pi * (j : ℝ) / (p : ℝ) := by
          field_simp [hp0]
        rw [harg, Real.cos_two_pi_sub]
      simp only [hidx, trigKernel_def, hcos, and_self]
  have hdft_refl : ∀ j ∈ Finset.range p,
      dftCoeff p q (idx j) = star (dftCoeff p q j) := by
    intro j hj
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [dftCoeff_def, ← star_fourierMode, Complex.star_def, map_mul, map_div₀, map_one,
      Complex.conj_natCast, map_sum, Complex.conj_ofReal, Complex.conj_conj]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    by_cases hj0 : j = 0
    · subst hj0; simp [idx, fourierMode]
    · have hidx : idx j = p - j := Nat.mod_eq_of_lt (by omega)
      rw [hidx, ← Complex.star_def, star_fourierMode, fourierMode]
      have hcast : ((p - j : ℕ) : ℂ) = (p : ℂ) - (j : ℂ) := Nat.cast_sub hj_lt.le
      have harg : -2 * Real.pi * Complex.I * ((p - j : ℕ) : ℂ) * (m : ℂ) / (p : ℂ) =
          2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (p : ℂ) +
            ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hcast]
        push_cast
        field_simp [hp0]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hmode_refl : ∀ j ∈ Finset.range p,
      fourierMode p (idx j) k = star (fourierMode p j k) := by
    intro j hj
    have hj_lt : j < p := Finset.mem_range.mp hj
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hj0 : j = 0
    · subst hj0; simp [idx, fourierMode]
    · have hidx : idx j = p - j := Nat.mod_eq_of_lt (by omega)
      rw [hidx, fourierMode, star_fourierMode]
      have hcast : ((p - j : ℕ) : ℂ) = (p : ℂ) - (j : ℂ) := Nat.cast_sub hj_lt.le
      have harg : 2 * Real.pi * Complex.I * ((p - j : ℕ) : ℂ) * (k : ℂ) / (p : ℂ) =
          -2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ) +
            (k : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [hcast]
        push_cast
        field_simp [hp0]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hterm_refl : ∀ j ∈ Finset.range p,
      star (dualMultiplier a c lam p q j * fourierMode p j k) =
        dualMultiplier a c lam p q (idx j) * fourierMode p (idx j) k := by
    intro j hj
    rw [Complex.star_def, map_mul, ← Complex.star_def, hmode_refl j hj]
    congr 1
    rcases hcos_refl j hj with ⟨hDa, hDl⟩
    simp only [dualMultiplier, hDa, hDl]
    split_ifs with h0
    · simp
    · rw [Complex.star_def]
      simp only [map_mul, map_div₀, map_add, map_sub, Complex.conj_ofReal]
      rw [← Complex.star_def, hfreq_refl j hj, hdft_refl j hj]
  rw [Finset.sum_congr rfl hterm_refl]
  refine Finset.sum_bij (fun j _ ↦ idx j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro j₁ hj₁ j₂ hj₂ h12
    have hlt₁ : j₁ < p := Finset.mem_range.mp hj₁
    have hlt₂ : j₂ < p := Finset.mem_range.mp hj₂
    by_cases h0₁ : j₁ = 0 <;> by_cases h0₂ : j₂ = 0
    · omega
    · simp only [idx, h0₁, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (show p - j₂ < p by omega)] at h12
      omega
    · simp only [idx, h0₂, Nat.sub_zero, Nat.mod_self,
        Nat.mod_eq_of_lt (show p - j₁ < p by omega)] at h12
      omega
    · simp only [idx, Nat.mod_eq_of_lt (show p - j₁ < p by omega),
        Nat.mod_eq_of_lt (show p - j₂ < p by omega)] at h12
      omega
  · intro b hb
    have hltb : b < p := Finset.mem_range.mp hb
    refine ⟨idx b, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    by_cases hb0 : b = 0
    · subst hb0; simp [idx]
    · simp only [idx, Nat.mod_eq_of_lt (show p - b < p by omega),
        Nat.mod_eq_of_lt (show p - (p - b) < p by omega)]
      omega

private theorem parseval_inner (p : ℕ) (α β : ℕ → ℂ) :
    ∑ k ∈ Finset.range p,
      (∑ j ∈ Finset.range p, α j * fourierMode p j k) *
        star (∑ j' ∈ Finset.range p, β j' * fourierMode p j' k) =
    (p : ℂ) * ∑ j ∈ Finset.range p, α j * star (β j) := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ y ∈ Finset.range p,
      ∑ k ∈ Finset.range p,
        α y * fourierMode p y k * star (β j * fourierMode p j k) =
      if y = j then (p : ℂ) * (α j * star (β j)) else 0 := by
    intro y hy
    have hfac : ∀ k ∈ Finset.range p,
        α y * fourierMode p y k * star (β j * fourierMode p j k) =
        (α y * star (β j)) * (fourierMode p y k * star (fourierMode p j k)) := by
      intro k _
      rw [star_mul']
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, fourierMode_orthog hy hj]
    split_ifs with heq
    · subst heq; ring
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range p) j,
    ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

private theorem parseval_normSq (p : ℕ) (α : ℕ → ℂ) :
    ∑ k ∈ Finset.range p, Complex.normSq (∑ j ∈ Finset.range p, α j * fourierMode p j k) =
      (p : ℝ) * ∑ j ∈ Finset.range p, Complex.normSq (α j) := by
  have hre : ((∑ k ∈ Finset.range p,
      Complex.normSq (∑ j ∈ Finset.range p, α j * fourierMode p j k) : ℝ) : ℂ) =
    (((p : ℝ) * ∑ j ∈ Finset.range p, Complex.normSq (α j) : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj]
    exact parseval_inner p α α
  exact Complex.ofReal_injective hre

private theorem fourier_opG_prev {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q) (lam : ℝ) (k : ℕ) :
    ((q ((k + p - 1) % p) - lam * q k : ℝ) : ℂ) =
      ∑ j ∈ Finset.range p,
        (dftCoeff p q j * (Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ))) *
          fourierMode p j k := by
  push_cast
  rw [fourier_inversion_periodic hp ((k + p - 1) % p), fourier_inversion_periodic hp k,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierMode_prev hp.1 j k]
  ring

private theorem fourier_opGAdj_cyc {p : ℕ} (hp : 1 ≤ p) (a c lam : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    ((dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k : ℝ) : ℂ) =
      ∑ j ∈ Finset.range p,
        (dualMultiplier a c lam p q j *
          (Complex.exp (Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ))) *
          fourierMode p j k := by
  push_cast
  rw [dualSeqC_isReal hp a c lam q ((k + 1) % p), dualSeqC_isReal hp a c lam q k,
    dualSeqC_mod_eq hp]
  simp only [dualSeqC, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierMode_succ p j k]
  ring

private theorem fourier_opFAdj_cyc {p : ℕ} (hp : 1 ≤ p) (a c lam : ℝ) (q : ℕ → ℝ) (k : ℕ) :
    ((dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range p,
        (dualMultiplier a c lam p q j *
          (1 - (a : ℂ) * Complex.exp (Complex.I * (fourierFreq p j : ℂ)))) *
          fourierMode p j k := by
  push_cast
  rw [dualSeqC_isReal hp a c lam q ((k + 1) % p), dualSeqC_isReal hp a c lam q k,
    dualSeqC_mod_eq hp]
  simp only [dualSeqC, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierMode_succ p j k]
  ring

private theorem cyclic_dual_term_identity {a c lam : ℝ} (hc : 0 < c) (p : ℕ) (q : ℕ → ℝ) (j : ℕ)
    (hpos : dftCoeff p q j ≠ 0 → 0 < trigKernel a (fourierFreq p j)) :
    2 * (dftCoeff p q j * (Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)) *
      star (dualMultiplier a c lam p q j)).re -
      Complex.normSq (dualMultiplier a c lam p q j) * trigKernel lam (fourierFreq p j) -
      c⁻¹ * (Complex.normSq (dualMultiplier a c lam p q j) * trigKernel a (fourierFreq p j)) =
    (c * trigKernel lam (fourierFreq p j)) /
      (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) *
      Complex.normSq (dftCoeff p q j) := by
  by_cases hqj : dftCoeff p q j = 0
  · simp [dualMultiplier, hqj]
  · have hDa_pos : 0 < trigKernel a (fourierFreq p j) := hpos hqj
    have hDa_ne : trigKernel a (fourierFreq p j) ≠ 0 := hDa_pos.ne'
    have hDl_nonneg : 0 ≤ trigKernel lam (fourierFreq p j) := trigKernel_nonneg lam _
    set Da := trigKernel a (fourierFreq p j)
    set Dl := trigKernel lam (fourierFreq p j)
    set denom := Da + c * Dl
    have hdenom_pos : 0 < denom := by positivity
    have hdenom_ne : denom ≠ 0 := hdenom_pos.ne'
    set w : ℂ := Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)
    have hw_sq : Complex.normSq w = Dl := normSq_exp_neg_sub_real lam _
    have hhHat : dualMultiplier a c lam p q j = ((c : ℂ) * w / (denom : ℂ)) * dftCoeff p q j := by
      simp [dualMultiplier, hDa_ne, Da, Dl, denom, w]
    have hterm1 : (dftCoeff p q j * w * star (dualMultiplier a c lam p q j)).re =
        (c * Dl / denom) * Complex.normSq (dftCoeff p q j) := by
      rw [hhHat]
      have hprod : dftCoeff p q j * w * star (((c : ℂ) * w / (denom : ℂ)) * dftCoeff p q j) =
          (((c * Dl / denom : ℝ) * Complex.normSq (dftCoeff p q j) : ℝ) : ℂ) := by
        have hstar : star (((c : ℂ) * w / (denom : ℂ)) * dftCoeff p q j) =
            ((c : ℂ) * star w / (denom : ℂ)) * star (dftCoeff p q j) := by
          simp only [RCLike.star_def, map_mul, map_div₀, Complex.conj_ofReal]
        rw [hstar]
        have h1 : dftCoeff p q j * w * (((c : ℂ) * star w / (denom : ℂ)) * star (dftCoeff p q j)) =
            ((c : ℂ) * (w * star w) / (denom : ℂ)) * (dftCoeff p q j * star (dftCoeff p q j)) := by
          ring
        rw [h1, Complex.star_def, Complex.mul_conj, Complex.mul_conj, hw_sq]
        simp
      rw [hprod, Complex.ofReal_re]
    have hterm2 : Complex.normSq (dualMultiplier a c lam p q j) =
        (c ^ 2 * Dl / denom ^ 2) * Complex.normSq (dftCoeff p q j) := by
      rw [hhHat, map_mul, map_div₀, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, hw_sq]
      ring
    rw [hterm1, hterm2]
    field_simp [hc.ne', hdenom_ne]
    ring

private theorem cyclic_dual_identity {a c lam : ℝ} (hc : 0 < c) {p : ℕ} {q : ℕ → ℝ}
    (hp : IsPeriodicSeq p q)
    (hpos : ∀ j ∈ Finset.range p, dftCoeff p q j ≠ 0 → 0 < trigKernel a (fourierFreq p j)) :
    2 * ∑ k ∈ Finset.range p, (q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k -
      ∑ k ∈ Finset.range p, (dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2 -
      c⁻¹ * ∑ k ∈ Finset.range p,
        (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2 =
    (p : ℝ) * ∑ j ∈ Finset.range p,
      (c * trigKernel lam (fourierFreq p j)) /
        (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) *
        Complex.normSq (dftCoeff p q j) := by
  have hS1 : ∑ k ∈ Finset.range p, (q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k =
      ((p : ℂ) * ∑ j ∈ Finset.range p,
        dftCoeff p q j * (Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)) *
          star (dualMultiplier a c lam p q j)).re := by
    have h1 : ∑ k ∈ Finset.range p,
        (q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k =
        (∑ k ∈ Finset.range p,
          ((q ((k + p - 1) % p) - lam * q k : ℝ) : ℂ) * star (dualSeqC a c lam p q k)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [← dualSeqC_isReal hp.1 a c lam q k]
    rw [h1]
    simp_rw [fourier_opG_prev hp lam, dualSeqC]
    rw [parseval_inner]
  have hS2 : ∑ k ∈ Finset.range p,
      (dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2 =
      (p : ℝ) * ∑ j ∈ Finset.range p,
        Complex.normSq (dualMultiplier a c lam p q j) * trigKernel lam (fourierFreq p j) := by
    have h1 : ∀ k : ℕ,
        (dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2 =
        Complex.normSq
          ((dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k : ℝ) : ℂ) := by
      intro k; rw [Complex.normSq_ofReal, sq]
    simp_rw [h1, fourier_opGAdj_cyc hp.1 a c lam q]
    rw [parseval_normSq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, normSq_exp_sub_real]
  have hS3 : ∑ k ∈ Finset.range p,
      (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2 =
      (p : ℝ) * ∑ j ∈ Finset.range p,
        Complex.normSq (dualMultiplier a c lam p q j) * trigKernel a (fourierFreq p j) := by
    have h1 : ∀ k : ℕ,
        (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2 =
        Complex.normSq
          ((dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p) : ℝ) : ℂ) := by
      intro k; rw [Complex.normSq_ofReal, sq]
    simp_rw [h1, fourier_opFAdj_cyc hp.1 a c lam q]
    rw [parseval_normSq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, normSq_one_sub_mul_exp]
  rw [hS1, hS2, hS3]
  have hp_re : ∀ z : ℂ, ((p : ℂ) * z).re = (p : ℝ) * z.re := by
    intro z; simp
  rw [hp_re, Complex.re_sum]
  have hcomb : 2 * ((p : ℝ) * ∑ j ∈ Finset.range p,
      (dftCoeff p q j * (Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)) *
        star (dualMultiplier a c lam p q j)).re) -
      (p : ℝ) * ∑ j ∈ Finset.range p,
        Complex.normSq (dualMultiplier a c lam p q j) * trigKernel lam (fourierFreq p j) -
      c⁻¹ * ((p : ℝ) * ∑ j ∈ Finset.range p,
        Complex.normSq (dualMultiplier a c lam p q j) * trigKernel a (fourierFreq p j)) =
      (p : ℝ) * ∑ j ∈ Finset.range p,
        (2 * (dftCoeff p q j * (Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)) *
          star (dualMultiplier a c lam p q j)).re -
          Complex.normSq (dualMultiplier a c lam p q j) * trigKernel lam (fourierFreq p j) -
          c⁻¹ *
            (Complex.normSq (dualMultiplier a c lam p q j) * trigKernel a (fourierFreq p j))) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub, mul_left_comm]
  rw [hcomb]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact cyclic_dual_term_identity hc p q j (hpos j hj)

private theorem dualSeq_uniform_bound {a c : ℝ} (hc : 0 < c) {p : ℕ} {q : ℕ → ℝ}
    (hpos : ∀ j ∈ Finset.range p, dftCoeff p q j ≠ 0 → 0 < trigKernel a (fourierFreq p j)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℕ, |dualSeq a c lam p q k| ≤ H := by
  let B : ℕ → ℝ := fun j ↦
    if trigKernel a (fourierFreq p j) = 0 then 0
    else (2 * c / trigKernel a (fourierFreq p j)) * ‖dftCoeff p q j‖
  refine ⟨∑ j ∈ Finset.range p, B j, Finset.sum_nonneg fun j _ ↦ ?_, fun lam hlam k ↦ ?_⟩
  · dsimp [B]
    split_ifs with h0
    · exact le_rfl
    · have hDa : 0 ≤ trigKernel a (fourierFreq p j) := trigKernel_nonneg a _
      exact mul_nonneg (div_nonneg (by linarith) hDa) (norm_nonneg _)
  · calc
      |dualSeq a c lam p q k| ≤ ‖dualSeqC a c lam p q k‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ j ∈ Finset.range p, ‖dualMultiplier a c lam p q j * fourierMode p j k‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range p, B j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [norm_mul, norm_fourierMode, mul_one]
        by_cases hqj : dftCoeff p q j = 0
        · simp [dualMultiplier, hqj, B]
        · have hDa_pos : 0 < trigKernel a (fourierFreq p j) := hpos j hj hqj
          have hDa_ne : trigKernel a (fourierFreq p j) ≠ 0 := hDa_pos.ne'
          have hDl_nonneg : 0 ≤ trigKernel lam (fourierFreq p j) := trigKernel_nonneg lam _
          have hdenom_ge : trigKernel a (fourierFreq p j) ≤
              trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j) := by
            nlinarith
          have hw_norm : ‖Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)‖ ≤ 2 := by
            have hexp1 : ‖Complex.exp (-Complex.I * (fourierFreq p j : ℂ))‖ = 1 := by
              have harg : -Complex.I * (fourierFreq p j : ℂ) =
                  ((-fourierFreq p j : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            have hlam_abs : |lam| ≤ 1 := abs_le.mpr hlam
            calc
              ‖Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)‖ ≤
                  ‖Complex.exp (-Complex.I * (fourierFreq p j : ℂ))‖ + ‖(lam : ℂ)‖ :=
                norm_sub_le _ _
              _ = 1 + |lam| := by rw [hexp1, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ 2 := by linarith
          have hdenom_ofReal : ((trigKernel a (fourierFreq p j) : ℂ) +
              (c : ℂ) * (trigKernel lam (fourierFreq p j) : ℂ)) =
              ((trigKernel a (fourierFreq p j) +
                c * trigKernel lam (fourierFreq p j) : ℝ) : ℂ) := by
            push_cast; rfl
          simp only [dualMultiplier, B, hDa_ne, ↓reduceIte, norm_mul, norm_div, hdenom_ofReal,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
            abs_of_pos (lt_of_lt_of_le hDa_pos hdenom_ge)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc
            c * ‖Complex.exp (-Complex.I * (fourierFreq p j : ℂ)) - (lam : ℂ)‖ /
                (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) ≤
              (c * 2) / trigKernel a (fourierFreq p j) := by
              refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw_norm hc.le)
                hDa_pos hdenom_ge
            _ = 2 * c / trigKernel a (fourierFreq p j) := by ring

private noncomputable def cycDualTerm (a c lam : ℝ) (p : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * ((q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k) -
    (dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2 -
    c⁻¹ * (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2

private noncomputable def finDualTerm (a c lam : ℝ) (T p : ℕ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * (opG lam q k * dualSeq a c lam p q k) -
    (opGAdj lam T (dualSeq a c lam p q) k) ^ 2 -
    c⁻¹ * (opFAdj a T (dualSeq a c lam p q) k) ^ 2

private noncomputable def cycBoundConst (a c H : ℝ) (p : ℕ) (q : ℕ → ℝ) : ℝ :=
  let Q : ℝ := ∑ k ∈ Finset.range p, |q k|
  2 * ((2 * Q) * H) + (2 * H) ^ 2 + c⁻¹ * ((1 + |a|) * H) ^ 2

private theorem cycBoundConst_nonneg {a c H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (p : ℕ) (q : ℕ → ℝ) :
    0 ≤ cycBoundConst a c H p q := by
  dsimp [cycBoundConst]
  have hQ : 0 ≤ ∑ k ∈ Finset.range p, |q k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  positivity

private theorem cycDualTerm_add_period {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (a c lam : ℝ) (k : ℕ) :
    cycDualTerm a c lam p q (k + p) = cycDualTerm a c lam p q k := by
  have hq1 : q ((k + p + p - 1) % p) = q ((k + p - 1) % p) := by
    have heq : k + p + p - 1 = (k + p - 1) + p := by omega
    rw [heq, Nat.add_mod_right]
  have hh1 : dualSeq a c lam p q ((k + p + 1) % p) = dualSeq a c lam p q ((k + 1) % p) := by
    have heq : k + p + 1 = (k + 1) + p := by omega
    rw [heq, Nat.add_mod_right]
  simp only [cycDualTerm, hp.2, dualSeq_add_period hp.1, hq1, hh1]

private theorem cycDualTerm_abs_le {a c lam H : ℝ} (hc : 0 < c) (hlam : |lam| ≤ 1)
    {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (hH : ∀ k : ℕ, |dualSeq a c lam p q k| ≤ H) (k : ℕ) :
    |cycDualTerm a c lam p q k| ≤ cycBoundConst a c H p q := by
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0)
  set Q : ℝ := ∑ i ∈ Finset.range p, |q i|
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hq_bound : ∀ n : ℕ, |q n| ≤ Q := by
    intro n
    rw [← hp.mod_eq n]
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (q i))
      (Finset.mem_range.mpr (Nat.mod_lt n hp.1))
  have h1 : |q ((k + p - 1) % p) - lam * q k| ≤ 2 * Q := by
    calc
      |q ((k + p - 1) % p) - lam * q k| ≤ |q ((k + p - 1) % p)| + |lam| * |q k| := by
        rw [← abs_mul]; exact abs_sub _ _
      _ ≤ Q + 1 * Q := add_le_add (hq_bound _)
        (le_trans (mul_le_mul_of_nonneg_right hlam (abs_nonneg (q k)))
          (mul_le_mul_of_nonneg_left (hq_bound k) zero_le_one))
      _ = 2 * Q := by ring
  have h2 : |dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k| ≤ 2 * H := by
    calc
      |dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k| ≤
          |dualSeq a c lam p q ((k + 1) % p)| + |lam| * |dualSeq a c lam p q k| := by
        rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + 1 * H := add_le_add (hH _)
        (le_trans (mul_le_mul_of_nonneg_right hlam (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hH k) zero_le_one))
      _ = 2 * H := by ring
  have h3 : |dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)| ≤ (1 + |a|) * H := by
    calc
      |dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)| ≤
          |dualSeq a c lam p q k| + |a| * |dualSeq a c lam p q ((k + 1) % p)| := by
        rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + |a| * H :=
        add_le_add (hH k) (mul_le_mul_of_nonneg_left (hH _) (abs_nonneg a))
      _ = (1 + |a|) * H := by ring
  have ht1 : 2 * (|q ((k + p - 1) % p) - lam * q k| * |dualSeq a c lam p q k|) ≤
      2 * ((2 * Q) * H) :=
    mul_le_mul_of_nonneg_left (mul_le_mul h1 (hH k) (abs_nonneg _) (by positivity)) (by norm_num)
  have ht2 : |dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k| ^ 2 ≤
      (2 * H) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h2 2
  have ht3 : c⁻¹ * |dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)| ^ 2 ≤
      c⁻¹ * ((1 + |a|) * H) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h3 2) (inv_nonneg.mpr hc.le)
  calc
    |cycDualTerm a c lam p q k| ≤
        |2 * ((q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k)| +
        |(dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2| +
        |c⁻¹ * (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2| := by
      have htri := abs_sub
        (2 * ((q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k) -
          (dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2)
        (c⁻¹ * (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2)
      have htri2 := abs_sub
        (2 * ((q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k))
        ((dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2)
      dsimp [cycDualTerm]
      linarith
    _ = 2 * (|q ((k + p - 1) % p) - lam * q k| * |dualSeq a c lam p q k|) +
        |dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k| ^ 2 +
        c⁻¹ * |dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)| ^ 2 := by
      simp only [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hc)]
      norm_num
    _ ≤ cycBoundConst a c H p q := by
      dsimp [cycBoundConst]
      linarith

private theorem finDualTerm_sum_eq (a c lam : ℝ) (T p : ℕ) (q : ℕ → ℝ) :
    ∑ k ∈ Finset.range T, finDualTerm a c lam T p q k =
      2 * innerProd T (opG lam q) (dualSeq a c lam p q) -
        l2NormSq T (opGAdj lam T (dualSeq a c lam p q)) -
        c⁻¹ * l2NormSq T (opFAdj a T (dualSeq a c lam p q)) := by
  simp only [finDualTerm, innerProd_def, l2NormSq_def, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem finDualTerm_eq_cycDualTerm {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (a c lam : ℝ) (T k : ℕ) (hk1 : 1 ≤ k) (hkT : k + 1 < T) :
    finDualTerm a c lam T p q k = cycDualTerm a c lam p q k := by
  have hq_shift : shiftBackward q k = q ((k + p - 1) % p) := by
    simp only [shiftBackward_def, Nat.ne_of_gt hk1, ↓reduceIte]
    have hper : q ((k - 1) + p) = q (k - 1) := hp.2 (k - 1)
    have heq : (k - 1) + p = k + p - 1 := by omega
    rw [← hper, heq, ← hp.mod_eq (k + p - 1)]
  have hh_next : dualSeq a c lam p q (k + 1) = dualSeq a c lam p q ((k + 1) % p) := by
    have hmul : ∀ n r : ℕ, dualSeq a c lam p q (r + n * p) = dualSeq a c lam p q r := by
      intro n
      induction n with
      | zero => intro r; simp
      | succ n ihn => intro r; rw [Nat.succ_mul, ← add_assoc, dualSeq_add_period hp.1, ihn]
    conv_lhs => rw [← Nat.mod_add_div (k + 1) p, mul_comm]
    exact hmul ((k + 1) / p) ((k + 1) % p)
  simp only [finDualTerm, cycDualTerm, opG_apply, opGAdj_apply, opFAdj_apply, hkT, ↓reduceIte,
    hq_shift, hh_next]

private theorem finDualTerm_abs_le {a c lam H : ℝ} (hc : 0 < c) (hlam : |lam| ≤ 1)
    {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (hH : ∀ k : ℕ, |dualSeq a c lam p q k| ≤ H) (T k : ℕ) :
    |finDualTerm a c lam T p q k| ≤ cycBoundConst a c H p q := by
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0)
  set Q : ℝ := ∑ i ∈ Finset.range p, |q i|
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hq_bound : ∀ n : ℕ, |q n| ≤ Q := by
    intro n
    rw [← hp.mod_eq n]
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (q i))
      (Finset.mem_range.mpr (Nat.mod_lt n hp.1))
  have hG_abs : |opG lam q k| ≤ 2 * Q := by
    simp only [opG_apply, shiftBackward_def]
    split_ifs
    · calc
        |0 - lam * q k| = |lam| * |q k| := by simp [abs_mul]
        _ ≤ 1 * Q := mul_le_mul hlam (hq_bound k) (abs_nonneg _) zero_le_one
        _ ≤ 2 * Q := by linarith
    · calc
        |q (k - 1) - lam * q k| ≤ |q (k - 1)| + |lam| * |q k| := by
          rw [← abs_mul]; exact abs_sub _ _
        _ ≤ Q + 1 * Q := add_le_add (hq_bound _)
          (le_trans (mul_le_mul_of_nonneg_right hlam (abs_nonneg (q k)))
            (mul_le_mul_of_nonneg_left (hq_bound k) zero_le_one))
        _ = 2 * Q := by ring
  have hGA_abs : |opGAdj lam T (dualSeq a c lam p q) k| ≤ 2 * H := by
    simp only [opGAdj_apply]
    split_ifs
    · calc
        |dualSeq a c lam p q (k + 1) - lam * dualSeq a c lam p q k| ≤
            |dualSeq a c lam p q (k + 1)| + |lam| * |dualSeq a c lam p q k| := by
          rw [← abs_mul]; exact abs_sub _ _
        _ ≤ H + 1 * H := add_le_add (hH _)
          (le_trans (mul_le_mul_of_nonneg_right hlam (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hH k) zero_le_one))
        _ = 2 * H := by ring
    · calc
        |0 - lam * dualSeq a c lam p q k| = |lam| * |dualSeq a c lam p q k| := by simp [abs_mul]
        _ ≤ 1 * H := mul_le_mul hlam (hH k) (abs_nonneg _) zero_le_one
        _ ≤ 2 * H := by linarith
  have hFA_abs : |opFAdj a T (dualSeq a c lam p q) k| ≤ (1 + |a|) * H := by
    simp only [opFAdj_apply]
    split_ifs
    · calc
        |dualSeq a c lam p q k - a * dualSeq a c lam p q (k + 1)| ≤
            |dualSeq a c lam p q k| + |a| * |dualSeq a c lam p q (k + 1)| := by
          rw [← abs_mul]; exact abs_sub _ _
        _ ≤ H + |a| * H :=
          add_le_add (hH k) (mul_le_mul_of_nonneg_left (hH _) (abs_nonneg a))
        _ = (1 + |a|) * H := by ring
    · calc
        |dualSeq a c lam p q k - 0| = |dualSeq a c lam p q k| := by simp
        _ ≤ H := hH k
        _ ≤ (1 + |a|) * H := by nlinarith [abs_nonneg a]
  have ht1 : 2 * (|opG lam q k| * |dualSeq a c lam p q k|) ≤ 2 * ((2 * Q) * H) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul hG_abs (hH k) (abs_nonneg _) (by positivity)) (by norm_num)
  have ht2 : |opGAdj lam T (dualSeq a c lam p q) k| ^ 2 ≤ (2 * H) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hGA_abs 2
  have ht3 : c⁻¹ * |opFAdj a T (dualSeq a c lam p q) k| ^ 2 ≤ c⁻¹ * ((1 + |a|) * H) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hFA_abs 2) (inv_nonneg.mpr hc.le)
  calc
    |finDualTerm a c lam T p q k| ≤
        |2 * (opG lam q k * dualSeq a c lam p q k)| +
        |(opGAdj lam T (dualSeq a c lam p q) k) ^ 2| +
        |c⁻¹ * (opFAdj a T (dualSeq a c lam p q) k) ^ 2| := by
      have h1 := abs_sub
        (2 * (opG lam q k * dualSeq a c lam p q k) -
          (opGAdj lam T (dualSeq a c lam p q) k) ^ 2)
        (c⁻¹ * (opFAdj a T (dualSeq a c lam p q) k) ^ 2)
      have h2 := abs_sub
        (2 * (opG lam q k * dualSeq a c lam p q k))
        ((opGAdj lam T (dualSeq a c lam p q) k) ^ 2)
      dsimp [finDualTerm]
      linarith
    _ = 2 * (|opG lam q k| * |dualSeq a c lam p q k|) +
        |opGAdj lam T (dualSeq a c lam p q) k| ^ 2 +
        c⁻¹ * |opFAdj a T (dualSeq a c lam p q) k| ^ 2 := by
      simp only [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hc)]
      norm_num
    _ ≤ cycBoundConst a c H p q := by
      dsimp [cycBoundConst]
      linarith

private theorem cycDualTerm_sum_mul {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (a c lam : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m * p), cycDualTerm a c lam p q k =
      (m : ℝ) * ∑ k ∈ Finset.range p, cycDualTerm a c lam p q k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ k ∈ Finset.range p, cycDualTerm a c lam p q (m * p + k) =
        ∑ k ∈ Finset.range p, cycDualTerm a c lam p q k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hper_m : ∀ n d : ℕ, cycDualTerm a c lam p q (d + n * p) = cycDualTerm a c lam p q d := by
        intro n
        induction n with
        | zero => intro d; simp
        | succ n ihn => intro d; rw [Nat.succ_mul, ← add_assoc, cycDualTerm_add_period hp, ihn]
      rw [add_comm]
      exact hper_m m k
    rw [hshift, Nat.cast_succ]
    ring

private theorem cycDualTerm_sum_period {a c lam : ℝ} (hc : 0 < c) {p : ℕ} {q : ℕ → ℝ}
    (hp : IsPeriodicSeq p q)
    (hpos : ∀ j ∈ Finset.range p, dftCoeff p q j ≠ 0 → 0 < trigKernel a (fourierFreq p j)) :
    ∑ k ∈ Finset.range p, cycDualTerm a c lam p q k =
      (p : ℝ) * ∑ j ∈ Finset.range p,
        (c * trigKernel lam (fourierFreq p j)) /
          (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) *
          Complex.normSq (dftCoeff p q j) := by
  have hsplit : ∑ k ∈ Finset.range p, cycDualTerm a c lam p q k =
      2 * ∑ k ∈ Finset.range p, (q ((k + p - 1) % p) - lam * q k) * dualSeq a c lam p q k -
        ∑ k ∈ Finset.range p,
          (dualSeq a c lam p q ((k + 1) % p) - lam * dualSeq a c lam p q k) ^ 2 -
        c⁻¹ * ∑ k ∈ Finset.range p,
          (dualSeq a c lam p q k - a * dualSeq a c lam p q ((k + 1) % p)) ^ 2 := by
    simp only [cycDualTerm, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit]
  exact cyclic_dual_identity hc hp hpos

private theorem finDualTerm_sub_cycDualTerm_sum_abs_le {a c lam H : ℝ} (hc : 0 < c)
    (hH0 : 0 ≤ H) (hlam : |lam| ≤ 1) {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (hH : ∀ k : ℕ, |dualSeq a c lam p q k| ≤ H) (T : ℕ) :
    |∑ k ∈ Finset.range T, finDualTerm a c lam T p q k -
      ∑ k ∈ Finset.range ((T / p) * p), cycDualTerm a c lam p q k| ≤
      ((p : ℝ) + 4) * cycBoundConst a c H p q := by
  set Bcyc : ℝ := cycBoundConst a c H p q
  have hBcyc0 : 0 ≤ Bcyc := cycBoundConst_nonneg hc hH0 p q
  have hfin_bound := finDualTerm_abs_le hc hlam hp hH T
  have hcyc_bound := cycDualTerm_abs_le hc hlam hp hH
  have hT_eq : T = (T / p) * p + T % p := by
    calc
      T = p * (T / p) + T % p := (Nat.div_add_mod T p).symm
      _ = (T / p) * p + T % p := by rw [Nat.mul_comm]
  have hr_lt : T % p < p := Nat.mod_lt T hp.1
  have hT_split : ∑ k ∈ Finset.range T, finDualTerm a c lam T p q k =
      ∑ k ∈ Finset.range ((T / p) * p), finDualTerm a c lam T p q k +
        ∑ k ∈ Finset.range (T % p), finDualTerm a c lam T p q ((T / p) * p + k) := by
    conv_lhs => arg 1; rw [hT_eq]
    rw [Finset.sum_range_add]
  rw [hT_split]
  have htail : |∑ k ∈ Finset.range (T % p), finDualTerm a c lam T p q ((T / p) * p + k)| ≤
      (p : ℝ) * Bcyc := by
    calc
      |∑ k ∈ Finset.range (T % p), finDualTerm a c lam T p q ((T / p) * p + k)| ≤
          ∑ k ∈ Finset.range (T % p), |finDualTerm a c lam T p q ((T / p) * p + k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (T % p), Bcyc := Finset.sum_le_sum fun k _ ↦ hfin_bound _
      _ = ((T % p : ℕ) : ℝ) * Bcyc := by simp
      _ ≤ (p : ℝ) * Bcyc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) hBcyc0
  have hhead : |∑ k ∈ Finset.range ((T / p) * p), finDualTerm a c lam T p q k -
      ∑ k ∈ Finset.range ((T / p) * p), cycDualTerm a c lam p q k| ≤ 4 * Bcyc := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range ((T / p) * p),
          (finDualTerm a c lam T p q k - cycDualTerm a c lam p q k)| ≤
          ∑ k ∈ Finset.range ((T / p) * p),
            |finDualTerm a c lam T p q k - cycDualTerm a c lam p q k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range ((T / p) * p),
            ((if k = 0 then 2 * Bcyc else 0) + (if k = T - 1 then 2 * Bcyc else 0)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt : k < (T / p) * p := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0
          have hle1 : |finDualTerm a c lam T p q 0 - cycDualTerm a c lam p q 0| ≤ 2 * Bcyc := by
            have := abs_sub (finDualTerm a c lam T p q 0) (cycDualTerm a c lam p q 0)
            linarith [hfin_bound 0, hcyc_bound 0]
          have hnonneg : 0 ≤ (if (0 : ℕ) = T - 1 then 2 * Bcyc else 0) := by
            split_ifs <;> linarith
          simp only [↓reduceIte]
          linarith
        · by_cases hkT : k + 1 < T
          · rw [finDualTerm_eq_cycDualTerm hp a c lam T k (Nat.pos_of_ne_zero hk0) hkT,
              sub_self, abs_zero]
            split_ifs <;> linarith
          · have hk_last : k = T - 1 := by omega
            subst hk_last
            have hle2 : |finDualTerm a c lam T p q (T - 1) - cycDualTerm a c lam p q (T - 1)| ≤
                2 * Bcyc := by
              have := abs_sub (finDualTerm a c lam T p q (T - 1)) (cycDualTerm a c lam p q (T - 1))
              linarith [hfin_bound (T - 1), hcyc_bound (T - 1)]
            have hnonneg : 0 ≤ (if T - 1 = 0 then 2 * Bcyc else 0) := by
              split_ifs; linarith
            simp only [↓reduceIte]
            linarith
      _ = (∑ k ∈ Finset.range ((T / p) * p), if k = 0 then 2 * Bcyc else 0) +
            (∑ k ∈ Finset.range ((T / p) * p), if k = T - 1 then 2 * Bcyc else 0) :=
        Finset.sum_add_distrib
      _ ≤ 2 * Bcyc + 2 * Bcyc := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_ite_eq']
          split_ifs <;> linarith
        · rw [Finset.sum_ite_eq']
          split_ifs <;> linarith
      _ = 4 * Bcyc := by ring
  have htri := abs_add_le
    (∑ k ∈ Finset.range ((T / p) * p), finDualTerm a c lam T p q k -
      ∑ k ∈ Finset.range ((T / p) * p), cycDualTerm a c lam p q k)
    (∑ k ∈ Finset.range (T % p), finDualTerm a c lam T p q ((T / p) * p + k))
  have hrew : (∑ k ∈ Finset.range ((T / p) * p), finDualTerm a c lam T p q k -
      ∑ k ∈ Finset.range ((T / p) * p), cycDualTerm a c lam p q k) +
      ∑ k ∈ Finset.range (T % p), finDualTerm a c lam T p q ((T / p) * p + k) =
      (∑ k ∈ Finset.range ((T / p) * p), finDualTerm a c lam T p q k +
        ∑ k ∈ Finset.range (T % p), finDualTerm a c lam T p q ((T / p) * p + k)) -
      ∑ k ∈ Finset.range ((T / p) * p), cycDualTerm a c lam p q k := by ring
  rw [hrew] at htri
  linarith

/-- **Lemma 2** (`\label{lem:periodic}`, `\eqref{eq:periodic}`): for any `p`-periodic input `q`
whose active frequencies have `D_a(ω_j) > 0`, `J_{c,λ,T}(q)` is bounded below by `T` times the
spectral energy integral minus a constant `C` independent of `T` and `λ ∈ [-1, 1]`. -/
theorem periodic_finite_record_bound {a c : ℝ} (hc : 0 < c) {p : ℕ} {q : ℕ → ℝ}
    (hp : IsPeriodicSeq p q)
    (hpos : ∀ j ∈ Finset.range p, dftCoeff p q j ≠ 0 → 0 < trigKernel a (fourierFreq p j)) :
    ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (T : ℝ) * ∑ j ∈ Finset.range p,
        (c * trigKernel lam (fourierFreq p j)) /
          (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) *
          Complex.normSq (dftCoeff p q j) - C ≤ energyFunctional a c lam T q := by
  rcases dualSeq_uniform_bound hc hpos with ⟨H, hH0, hH⟩
  let Smax : ℝ := ∑ j ∈ Finset.range p, Complex.normSq (dftCoeff p q j)
  refine ⟨(p : ℝ) * Smax + ((p : ℝ) + 4) * cycBoundConst a c H p q, fun T _ lam hlam ↦ ?_⟩
  have hlam_abs : |lam| ≤ 1 := abs_le.mpr hlam
  let Scyc : ℝ := ∑ j ∈ Finset.range p,
    (c * trigKernel lam (fourierFreq p j)) /
      (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) *
      Complex.normSq (dftCoeff p q j)
  have hScyc_le : Scyc ≤ Smax := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hDa := trigKernel_nonneg a (fourierFreq p j)
    have hDl := trigKernel_nonneg lam (fourierFreq p j)
    have hfrac : (c * trigKernel lam (fourierFreq p j)) /
        (trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j)) ≤ 1 := by
      by_cases hden : trigKernel a (fourierFreq p j) + c * trigKernel lam (fourierFreq p j) = 0
      · simp [hden]
      · have hden_pos : 0 < trigKernel a (fourierFreq p j) +
            c * trigKernel lam (fourierFreq p j) :=
          lt_of_le_of_ne (by positivity) (Ne.symm hden)
        rw [div_le_one hden_pos]
        linarith
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) hfrac
  have hScyc_nonneg : 0 ≤ Scyc := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hDa := trigKernel_nonneg a (fourierFreq p j)
    have hDl := trigKernel_nonneg lam (fourierFreq p j)
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (Complex.normSq_nonneg _)
  have hT_eq : T = (T / p) * p + T % p := by
    calc
      T = p * (T / p) + T % p := (Nat.div_add_mod T p).symm
      _ = (T / p) * p + T % p := by rw [Nat.mul_comm]
  have hr_lt : T % p < p := Nat.mod_lt T hp.1
  have hScyc_diff : (T : ℝ) * Scyc - (p : ℝ) * Smax ≤
      ∑ k ∈ Finset.range ((T / p) * p), cycDualTerm a c lam p q k := by
    rw [cycDualTerm_sum_mul hp a c lam (T / p), cycDualTerm_sum_period hc hp hpos]
    have hT_cast : (T : ℝ) = ((T / p : ℕ) : ℝ) * (p : ℝ) + ((T % p : ℕ) : ℝ) := by
      exact_mod_cast hT_eq
    rw [hT_cast]
    have hr_le : ((T % p : ℕ) : ℝ) * Scyc ≤ (p : ℝ) * Smax := by
      calc
        ((T % p : ℕ) : ℝ) * Scyc ≤ (p : ℝ) * Scyc :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) hScyc_nonneg
        _ ≤ (p : ℝ) * Smax :=
          mul_le_mul_of_nonneg_left hScyc_le (Nat.cast_nonneg p)
    change (((T / p : ℕ) : ℝ) * (p : ℝ) + ((T % p : ℕ) : ℝ)) * Scyc - (p : ℝ) * Smax ≤
      ((T / p : ℕ) : ℝ) * ((p : ℝ) * Scyc)
    nlinarith
  have hdiff_sums := finDualTerm_sub_cycDualTerm_sum_abs_le hc hH0 hlam_abs hp (hH lam hlam) T
  have hdual := dual_energy_lower_bound (a := a) (lam := lam) hc T q (dualSeq a c lam p q)
  rw [← finDualTerm_sum_eq] at hdual
  rcases abs_le.mp hdiff_sums with ⟨hdiff_low, _⟩
  linarith

end Papers.arxiv_2609_39895
