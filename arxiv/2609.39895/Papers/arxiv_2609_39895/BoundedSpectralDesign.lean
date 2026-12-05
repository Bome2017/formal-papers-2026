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

public import «Papers».arxiv_2609_39895.PeriodicCertificate
public import «Papers».arxiv_2609_39895.PeriodicWordRealization
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Deterministic Periodic Realization of the Critical Power Spectrum

Completes Section IV-C and the Appendix (`\label{sec:appendix}`) of Peregudin and Dinh
(`arXiv:2609.39895v1`), proving Lemma 3 (`\label{lem:design}`, `\eqref{eq:spectral-design}`):
for every `r ∈ [0, 1)` and `κ > 0`, there exists a zero-mean `{-1, 1}`-valued periodic sequence
whose discrete Fourier power spectrum satisfies the uniform lower bound
`∑_{j=0}^{p-1} (τ D_λ(ω_j) / (D_r(ω_j) + τ D_λ(ω_j))) |\widehat q_j|^2 ≥ τ / (1 + τ) - κ`
across all `λ ∈ [-1, 1]` and `τ ∈ [0, 1]`.

## Main declarations

* `Papers.«arxiv-2609.39895».bounded_spectral_design`: Lemma 3 (`\label{lem:design}`,
  `\eqref{eq:spectral-design}`), realized by concatenating rational-proportion copies of binary
  words from the stationary critical mixture `mixWordProb r m` and applying discrete Fourier
  inversion, the Poisson kernel identity, Cauchy–Schwarz, and a uniform Lipschitz net on
  `[-1, 1] × [0, 1]`.

## Source correspondence

* Lemma 3 (`\label{lem:design}`, `\eqref{eq:spectral-design}`), Section IV-C, and Appendix
  (`\label{sec:appendix}`): `bounded_spectral_design`.
-/

public section

namespace Papers.arxiv_2609_39895

/-! ### Discrete Fourier Inversion and Poisson Kernel Identity -/

private noncomputable def specWeight (p : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ :=
  Complex.normSq (dftCoeff p q j)

private theorem specWeight_nonneg (p : ℕ) (q : ℕ → ℝ) (j : ℕ) :
    0 ≤ specWeight p q j :=
  Complex.normSq_nonneg _

private theorem sum_specWeight_cos_eq_perCorr {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (m : ℕ) :
    ∑ j ∈ Finset.range p, specWeight p q j * Real.cos ((m : ℝ) * fourierFreq p j) =
      perCorr p q m := by
  have hp1 : 1 ≤ p := ((isPeriodicSeq_def p q).mp hp).1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0_real : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : ℕ → ℕ → ℂ := fun j k ↦
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ))
  have he_star : ∀ j k : ℕ, star (e j k) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (p : ℂ)) := by
    intro j k
    dsimp [e]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  have he_mul : ∀ j l : ℕ,
      Complex.exp (Complex.I * (((m : ℝ) * fourierFreq p j : ℝ) : ℂ)) * e j l = e j (l + m) := by
    intro j l
    dsimp [e]
    rw [fourierFreq_def, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have horth_j : ∀ l k : ℕ, k ∈ Finset.range p →
      ∑ j ∈ Finset.range p, e j (l + m) * star (e j k) =
        if (l + m) % p = k then (p : ℂ) else 0 := by
    intro l k hk
    have hk_lt : k < p := Finset.mem_range.mp hk
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((l + m : ℕ) : ℂ) - (k : ℂ)) / (p : ℂ))
    have hterm : ∀ j : ℕ, e j (l + m) * star (e j k) = w ^ j := by
      intro j
      rw [he_star, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hterm]
    split_ifs with hmod
    · have hw1 : w = 1 := by
        dsimp [w]
        have hnat_div : p * ((l + m) / p) + k = l + m := by
          rw [← hmod]
          exact Nat.div_add_mod (l + m) p
        have hk_le : k ≤ l + m := by omega
        have hnat_sub : l + m - k = ((l + m) / p) * p := by
          calc
            l + m - k = (p * ((l + m) / p) + k) - k := by rw [hnat_div]
            _ = p * ((l + m) / p) := Nat.add_sub_cancel _ _
            _ = ((l + m) / p) * p := Nat.mul_comm _ _
        have hdiv_eq : (((l + m : ℕ) : ℂ) - (k : ℂ)) = (((l + m) / p : ℕ) : ℂ) * (p : ℂ) := by
          have h1 : (((l + m - k : ℕ) : ℂ)) = ((((l + m) / p) * p : ℕ) : ℂ) :=
            congrArg Nat.cast hnat_sub
          rw [Nat.cast_sub hk_le, Nat.cast_mul] at h1
          exact h1
        have harg : 2 * Real.pi * Complex.I * (((l + m : ℕ) : ℂ) - (k : ℂ)) / (p : ℂ) =
            ((((l + m) / p : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hdiv_eq]
          simp only [Int.cast_natCast]
          field_simp [hp0]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      simp [hw1]
    · have hwp : w ^ p = 1 := by
        dsimp [w]
        rw [← Complex.exp_nat_mul]
        let d : ℤ := (l + m : ℤ) - (k : ℤ)
        have harg : (p : ℂ) * (2 * Real.pi * Complex.I * (((l + m : ℕ) : ℂ) - (k : ℂ)) /
            (p : ℂ)) = (d : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [d]
          push_cast
          field_simp [hp0]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hw_ne : w ≠ 1 := by
        intro hw1
        rcases Complex.exp_eq_one_iff.mp hw1 with ⟨n, hn⟩
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have h1 : (((l + m : ℕ) : ℂ) - (k : ℂ)) = (n : ℂ) * (p : ℂ) := by
          have hmul : (2 * Real.pi * Complex.I * (((l + m : ℕ) : ℂ) - (k : ℂ)) / (p : ℂ)) *
              (p : ℂ) = (n * (2 * Real.pi * Complex.I)) * (p : ℂ) :=
            congr_arg (fun z : ℂ ↦ z * (p : ℂ)) hn
          rw [div_mul_cancel₀ _ hp0] at hmul
          have hmul2 : (2 * Real.pi * Complex.I) * (((l + m : ℕ) : ℂ) - (k : ℂ)) =
              (2 * Real.pi * Complex.I) * ((n : ℂ) * (p : ℂ)) := by
            linear_combination hmul
          exact mul_left_cancel₀ h2pi hmul2
        have h2 : ((l + m : ℕ) : ℤ) - (k : ℤ) = n * (p : ℤ) := by exact_mod_cast h1
        have hdiv_mod : (p : ℤ) * (((l + m) / p : ℕ) : ℤ) + (((l + m) % p : ℕ) : ℤ) =
            ((l + m : ℕ) : ℤ) := by
          exact_mod_cast Nat.div_add_mod (l + m) p
        have hlt_mod : (((l + m) % p : ℕ) : ℤ) < (p : ℤ) := by
          exact_mod_cast Nat.mod_lt (l + m) (by omega : 0 < p)
        have hlt_k : (k : ℤ) < (p : ℤ) := by exact_mod_cast hk_lt
        have hdiff_lt : |(((l + m) % p : ℕ) : ℤ) - (k : ℤ)| < (p : ℤ) := by
          rw [abs_lt]
          constructor <;> omega
        have hmult : (((l + m) % p : ℕ) : ℤ) - (k : ℤ) =
            (n - (((l + m) / p : ℕ) : ℤ)) * (p : ℤ) := by
          linarith
        have hzero : n - (((l + m) / p : ℕ) : ℤ) = 0 := by
          by_contra hne
          have h1le : 1 ≤ |n - (((l + m) / p : ℕ) : ℤ)| := Int.one_le_abs hne
          have habs : |(((l + m) % p : ℕ) : ℤ) - (k : ℤ)| =
              |n - (((l + m) / p : ℕ) : ℤ)| * |(p : ℤ)| := by
            rw [hmult, abs_mul]
          have hp_abs : |(p : ℤ)| = (p : ℤ) := abs_of_nonneg (by omega)
          rw [hp_abs] at habs
          nlinarith
        have heq_int : (((l + m) % p : ℕ) : ℤ) = (k : ℤ) := by
          have : (((l + m) % p : ℕ) : ℤ) - (k : ℤ) = 0 := by rw [hmult, hzero, zero_mul]
          omega
        exact hmod (by exact_mod_cast heq_int)
      rw [geom_sum_eq hw_ne p, hwp, sub_self, zero_div]
  have hcomplex :
      ∑ j ∈ Finset.range p,
        (specWeight p q j : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * fourierFreq p j : ℝ) : ℂ)) =
      (perCorr p q m : ℂ) := by
    have hdft : ∀ j : ℕ, (specWeight p q j : ℂ) =
        (1 / (p : ℂ) ^ 2) *
          (∑ k ∈ Finset.range p, (q k : ℂ) * star (e j k)) *
          (∑ l ∈ Finset.range p, (q l : ℂ) * e j l) := by
      intro j
      dsimp [specWeight]
      rw [← Complex.mul_conj, dftCoeff_def]
      simp only [← he_star, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum,
        Complex.conj_ofReal]
      simp only [← Complex.star_def, star_star]
      ring
    simp_rw [hdft]
    have hterm : ∀ j ∈ Finset.range p,
        (1 / (p : ℂ) ^ 2) *
          (∑ k ∈ Finset.range p, (q k : ℂ) * star (e j k)) *
          (∑ l ∈ Finset.range p, (q l : ℂ) * e j l) *
          Complex.exp (Complex.I * (((m : ℝ) * fourierFreq p j : ℝ) : ℂ)) =
        (1 / (p : ℂ) ^ 2) *
          ∑ l ∈ Finset.range p, ∑ k ∈ Finset.range p,
            (q l : ℂ) * (q k : ℂ) * (e j (l + m) * star (e j k)) := by
      intro j _
      simp only [Finset.sum_mul, Finset.mul_sum]
      have hterm_inner : ∀ k ∈ Finset.range p, ∀ l ∈ Finset.range p,
          1 / (p : ℂ) ^ 2 * ((q k : ℂ) * star (e j k)) * ((q l : ℂ) * e j l) *
              Complex.exp (Complex.I * (((m : ℝ) * fourierFreq p j : ℝ) : ℂ)) =
            1 / (p : ℂ) ^ 2 * ((q l : ℂ) * (q k : ℂ) * (e j (l + m) * star (e j k))) := by
        intro k _ l _
        calc
          1 / (p : ℂ) ^ 2 * ((q k : ℂ) * star (e j k)) * ((q l : ℂ) * e j l) *
              Complex.exp (Complex.I * (((m : ℝ) * fourierFreq p j : ℝ) : ℂ)) =
            1 / (p : ℂ) ^ 2 * ((q l : ℂ) * (q k : ℂ) *
              ((Complex.exp (Complex.I * (((m : ℝ) * fourierFreq p j : ℝ) : ℂ)) * e j l) *
                star (e j k))) := by ring
          _ = 1 / (p : ℂ) ^ 2 * ((q l : ℂ) * (q k : ℂ) * (e j (l + m) * star (e j k))) := by
            rw [he_mul]
      refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun k hk ↦
        hterm_inner k hk l hl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    have hswap2 :
        (∑ l ∈ Finset.range p, ∑ j ∈ Finset.range p, ∑ k ∈ Finset.range p,
          (q l : ℂ) * (q k : ℂ) * (e j (l + m) * star (e j k))) =
        ∑ l ∈ Finset.range p, ∑ k ∈ Finset.range p,
          (q l : ℂ) * (q k : ℂ) * (∑ j ∈ Finset.range p, e j (l + m) * star (e j k)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hswap2]
    have hinner_l : ∀ l ∈ Finset.range p,
        (∑ k ∈ Finset.range p,
          (q l : ℂ) * (q k : ℂ) * (∑ j ∈ Finset.range p, e j (l + m) * star (e j k))) =
        (p : ℂ) * ((q l : ℂ) * (q (l + m) : ℂ)) := by
      intro l _
      have hite : ∀ k ∈ Finset.range p,
          (q l : ℂ) * (q k : ℂ) * (∑ j ∈ Finset.range p, e j (l + m) * star (e j k)) =
          if (l + m) % p = k then (p : ℂ) * ((q l : ℂ) * (q k : ℂ)) else 0 := by
        intro k hk
        rw [horth_j l k hk]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq (Finset.range p) ((l + m) % p),
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.mod_lt _
          (by omega))))), hp.mod_eq]
    rw [Finset.sum_congr rfl hinner_l, ← Finset.mul_sum, perCorr_def]
    push_cast
    field_simp [hp0]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  refine Eq.trans ?_ hre
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

private theorem sum_specWeight_eq_one {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (hq : ∀ k : ℕ, q k = 1 ∨ q k = -1) :
    ∑ j ∈ Finset.range p, specWeight p q j = 1 := by
  have hp1 : 1 ≤ p := ((isPeriodicSeq_def p q).mp hp).1
  have h := sum_specWeight_cos_eq_perCorr hp 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
  rw [h, perCorr_zero hp1 hq]

private theorem hasSum_cos_series {z : ℝ} (hz : |z| < 1) (omega : ℝ) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) * Real.cos ((m + 1 : ℕ) * omega))
      (((1 - z ^ 2) / trigKernel z omega - 1) / 2) := by
  let u : ℂ := (z : ℂ) * Complex.exp (Complex.I * (omega : ℂ))
  have hu_norm : ‖u‖ < 1 := by
    have hexp : ‖Complex.exp (Complex.I * (omega : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I omega
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]
    exact hz
  have hgeom := hasSum_geometric_of_norm_lt_one hu_norm
  have hshift : HasSum (fun m : ℕ ↦ u ^ (m + 1)) ((1 - u)⁻¹ - 1) := by
    rw [hasSum_nat_add_iff (f := fun m : ℕ ↦ u ^ m) 1]
    simpa using hgeom
  have hre := Complex.reCLM.hasSum hshift
  have hterm : (fun m : ℕ ↦ (u ^ (m + 1)).re) =
      (fun m : ℕ ↦ z ^ (m + 1) * Real.cos ((m + 1 : ℕ) * omega)) := by
    ext m
    dsimp [u]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have harg : (m + 1 : ℕ) * (Complex.I * (omega : ℂ)) =
        (((m + 1 : ℕ) * omega : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hval : (((1 - u)⁻¹ - 1).re) = ((1 - z ^ 2) / trigKernel z omega - 1) / 2 := by
    have h1mu_re : (1 - u).re = 1 - z * Real.cos omega := by
      dsimp [u]
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1mu_normSq : Complex.normSq (1 - u) = trigKernel z omega := by
      have hexp : Complex.exp (Complex.I * (omega : ℂ)) =
          (Real.cos omega : ℂ) + (Real.sin omega : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      dsimp [u]
      rw [hexp, trigKernel_def]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.add_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.sub_im, Complex.one_im,
        Complex.mul_im, Complex.ofReal_im, Complex.add_im, zero_add]
      have hcs := Real.cos_sq_add_sin_sq omega
      calc
        (1 - (z * Real.cos omega - 0 * Real.sin omega)) *
            (1 - (z * Real.cos omega - 0 * Real.sin omega)) +
            (0 - (z * Real.sin omega + 0 * Real.cos omega)) *
            (0 - (z * Real.sin omega + 0 * Real.cos omega)) =
          1 + z ^ 2 * (Real.cos omega ^ 2 + Real.sin omega ^ 2) - 2 * z * Real.cos omega := by ring
        _ = 1 + z ^ 2 - 2 * z * Real.cos omega := by rw [hcs, mul_one]
    have htrig_pos : 0 < trigKernel z omega := by
      rw [trigKernel_def]
      have hcos : Real.cos omega ≤ 1 := Real.cos_le_one omega
      have hcos' : -1 ≤ Real.cos omega := Real.neg_one_le_cos omega
      have hz1 : -1 < z ∧ z < 1 := abs_lt.mp hz
      rcases le_total 0 z with hz0' | hz0'
      · have h1 : 0 < (1 - z) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      · have h1 : 0 < (1 + z) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
    rw [Complex.sub_re, Complex.one_re, Complex.inv_re, h1mu_re, h1mu_normSq]
    field_simp [htrig_pos.ne']
    rw [trigKernel_def]
    ring
  rw [← hterm, ← hval]
  exact hre

private theorem poisson_series_identity {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q)
    (hq : ∀ k : ℕ, q k = 1 ∨ q k = -1) {z : ℝ} (hz : |z| < 1) :
    1 + 2 * ∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1) =
      (1 - z ^ 2) * ∑ j ∈ Finset.range p, specWeight p q j / trigKernel z (fourierFreq p j) := by
  have hsum_j : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range p,
      specWeight p q j * (z ^ (m + 1) * Real.cos ((m + 1 : ℕ) * fourierFreq p j)))
      (∑ j ∈ Finset.range p,
        specWeight p q j * (((1 - z ^ 2) / trigKernel z (fourierFreq p j) - 1) / 2)) :=
    hasSum_sum fun j _ ↦ (hasSum_cos_series hz (fourierFreq p j)).mul_left (specWeight p q j)
  have hterm_m : (fun m : ℕ ↦ ∑ j ∈ Finset.range p,
      specWeight p q j * (z ^ (m + 1) * Real.cos ((m + 1 : ℕ) * fourierFreq p j))) =
      (fun m : ℕ ↦ z ^ (m + 1) * perCorr p q (m + 1)) := by
    ext m
    rw [← sum_specWeight_cos_eq_perCorr hp (m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm_m] at hsum_j
  rw [hsum_j.tsum_eq]
  have h1 : (1 : ℝ) = ∑ j ∈ Finset.range p, specWeight p q j := (sum_specWeight_eq_one hp hq).symm
  calc
    1 + 2 * ∑ j ∈ Finset.range p,
        specWeight p q j * (((1 - z ^ 2) / trigKernel z (fourierFreq p j) - 1) / 2) =
      (∑ j ∈ Finset.range p, specWeight p q j) +
        2 * ∑ j ∈ Finset.range p,
          specWeight p q j * (((1 - z ^ 2) / trigKernel z (fourierFreq p j) - 1) / 2) := by
      rw [← h1]
    _ = ∑ j ∈ Finset.range p,
          (specWeight p q j +
            2 * (specWeight p q j * (((1 - z ^ 2) / trigKernel z (fourierFreq p j) - 1) / 2))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range p,
          (1 - z ^ 2) * (specWeight p q j / trigKernel z (fourierFreq p j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 - z ^ 2) * ∑ j ∈ Finset.range p, specWeight p q j / trigKernel z (fourierFreq p j) := by
      rw [← Finset.mul_sum]

private theorem exists_ratio_approx {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z : ℝ} (hz : |z| < 1) {eta : ℝ} (heta : 0 < eta) :
    ∃ (m₀ : ℕ) (eps : ℝ), 0 < eps ∧
      ∀ {p : ℕ} {q : ℕ → ℝ}, IsPeriodicSeq p q → (∀ k : ℕ, q k = 1 ∨ q k = -1) →
        (∀ j ∈ Finset.Icc 1 m₀, |perCorr p q j - mixCorr r j| ≤ eps) →
        ∑ j ∈ Finset.range p,
          specWeight p q j * (trigKernel r (fourierFreq p j) / trigKernel z (fourierFreq p j)) ≤
          1 + eta := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨1, eta / 2, by linarith, fun {p} {q} hp hq hcorr ↦ ?_⟩
    have h1 : |perCorr p q 1 - mixCorr r 1| ≤ eta / 2 :=
      hcorr 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have hker0 : ∀ omega : ℝ, trigKernel 0 omega = 1 := by
      intro omega; simp [trigKernel_def]
    have hsum :
        ∑ j ∈ Finset.range p,
          specWeight p q j * (trigKernel r (fourierFreq p j) / trigKernel 0 (fourierFreq p j)) =
        1 + r ^ 2 - 2 * r * perCorr p q 1 := by
      simp only [hker0, div_one, trigKernel_def, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have h1' : ∑ j ∈ Finset.range p, specWeight p q j * 1 = 1 := by
        simpa using sum_specWeight_eq_one hp hq
      have h2' : ∑ j ∈ Finset.range p, specWeight p q j * r ^ 2 = r ^ 2 := by
        rw [← Finset.sum_mul, sum_specWeight_eq_one hp hq, one_mul]
      have h3' : ∑ j ∈ Finset.range p, specWeight p q j * (2 * r * Real.cos (fourierFreq p j)) =
          2 * r * perCorr p q 1 := by
        have hcos := sum_specWeight_cos_eq_perCorr hp 1
        simp only [Nat.cast_one, one_mul] at hcos
        rw [← hcos, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1', h2', h3']
    rw [hsum]
    have hmix1 := mixCorr_one_ratio_le_one hr0 hr1
    have herr : 2 * r * |perCorr p q 1 - mixCorr r 1| ≤ eta := by
      have hle : 2 * r * |perCorr p q 1 - mixCorr r 1| ≤ 2 * 1 * (eta / 2) := by
        nlinarith [abs_nonneg (perCorr p q 1 - mixCorr r 1)]
      linarith
    have hdiff : 2 * r * (mixCorr r 1 - perCorr p q 1) ≤ 2 * r * |perCorr p q 1 - mixCorr r 1| := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  · have h1mz_pos : 0 < 1 - |z| := by linarith
    have h1mz2_pos : 0 < 1 - z ^ 2 := by nlinarith [abs_lt.mp hz]
    let C : ℝ := |(z - r) / z| * |(1 - r * z) / (1 - z ^ 2)| + 1
    have hC_pos : 0 < C := by positivity
    have htail_lim : Filter.Tendsto
        (fun m₀ : ℕ ↦ C * (4 * |z| ^ (m₀ + 1) / (1 - |z|))) Filter.atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz
      have hpow1 : Filter.Tendsto (fun m₀ : ℕ ↦ |z| ^ (m₀ + 1)) Filter.atTop (nhds 0) :=
        hpow.comp (Filter.tendsto_add_atTop_nat 1)
      simpa using (hpow1.const_mul (4 : ℝ)).div_const (1 - |z|) |>.const_mul C
    rcases (Metric.tendsto_atTop.mp htail_lim (eta / 2) (by linarith)) with ⟨m₀, hm₀⟩
    have hm₀_bound : C * (4 * |z| ^ (m₀ + 1) / (1 - |z|)) ≤ eta / 2 := by
      have hdist := hm₀ m₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    let eps : ℝ := (eta / 2) * (1 - |z|) / (2 * C)
    have heps_pos : 0 < eps := by positivity
    refine ⟨m₀, eps, heps_pos, fun {p} {q} hp hq hcorr ↦ ?_⟩
    have hp1 : 1 ≤ p := ((isPeriodicSeq_def p q).mp hp).1
    have hker_decomp : ∀ omega : ℝ,
        trigKernel r omega / trigKernel z omega =
        r / z + ((z - r) / z) * ((1 - r * z) / trigKernel z omega) := by
      intro omega
      have hDz_pos : 0 < trigKernel z omega := by
        rw [trigKernel_def]
        have hcos : Real.cos omega ≤ 1 := Real.cos_le_one omega
        have hcos' : -1 ≤ Real.cos omega := Real.neg_one_le_cos omega
        have hz1 : -1 < z ∧ z < 1 := abs_lt.mp hz
        rcases le_total 0 z with hz0' | hz0'
        · have h1 : 0 < (1 - z) ^ 2 := sq_pos_of_pos (by linarith)
          nlinarith
        · have h1 : 0 < (1 + z) ^ 2 := sq_pos_of_pos (by linarith)
          nlinarith
      have hDz_ne : trigKernel z omega ≠ 0 := hDz_pos.ne'
      field_simp [hz0, hDz_ne]
      rw [trigKernel_def, trigKernel_def]
      ring
    have hsum_id :
        ∑ j ∈ Finset.range p,
          specWeight p q j * (trigKernel r (fourierFreq p j) / trigKernel z (fourierFreq p j)) =
        r / z + ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1)) := by
      simp_rw [hker_decomp, mul_add, Finset.sum_add_distrib]
      have h1' : ∑ j ∈ Finset.range p, specWeight p q j * (r / z) = r / z := by
        rw [← Finset.sum_mul, sum_specWeight_eq_one hp hq, one_mul]
      have h2' :
          ∑ j ∈ Finset.range p,
            specWeight p q j * (((z - r) / z) * ((1 - r * z) / trigKernel z (fourierFreq p j))) =
          ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
            (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1)) := by
        rw [poisson_series_identity hp hq hz]
        have hfac : ∀ j ∈ Finset.range p,
            specWeight p q j * (((z - r) / z) * ((1 - r * z) / trigKernel z (fourierFreq p j))) =
            (((z - r) / z) * (1 - r * z)) *
              (specWeight p q j / trigKernel z (fourierFreq p j)) := by
          intro j _; ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
        field_simp [h1mz2_pos.ne']
      rw [h1', h2']
      ring
    rcases mixCorr_ratio_le_one hr0 hr1 hz with ⟨hmix_id, hmix_le, _⟩
    have hmix_rhs :
        r / z + ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * mixCorr r (m + 1)) ≤ 1 := by
      rw [hmix_id]
      have hrew : r / z + ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          ((1 - z ^ 2) * mixGenFunc r z) =
          1 + ((z - r) / z) * ((1 - r * z) * mixGenFunc r z - 1) := by
        field_simp [hz0, h1mz2_pos.ne']
        ring
      rw [hrew]
      linarith [hmix_le hz0]
    have hgeom_summable : Summable (fun m : ℕ ↦ |z| ^ (m + 1)) :=
      (summable_geometric_of_lt_one (abs_nonneg z) hz).comp_injective (add_left_injective 1)
    have hdiff_summable :
        Summable (fun m : ℕ ↦ z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))) := by
      refine Summable.of_norm_bounded (hgeom_summable.mul_left 2) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hbd : |perCorr p q (m + 1) - mixCorr r (m + 1)| ≤ 2 := by
        calc
          _ ≤ |perCorr p q (m + 1)| + |mixCorr r (m + 1)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (abs_perCorr_le_one hp1 hq _) (abs_mixCorr_le_one hr0 hr1 _)
          _ = 2 := by norm_num
      calc
        |z| ^ (m + 1) * |perCorr p q (m + 1) - mixCorr r (m + 1)| ≤ |z| ^ (m + 1) * 2 :=
          mul_le_mul_of_nonneg_left hbd (pow_nonneg (abs_nonneg z) _)
        _ = 2 * |z| ^ (m + 1) := by ring
    have htsum_sub :
        (∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1)) -
          (∑' m : ℕ, z ^ (m + 1) * mixCorr r (m + 1)) =
        ∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1)) := by
      have hs1 : Summable (fun m : ℕ ↦ z ^ (m + 1) * perCorr p q (m + 1)) := by
        refine Summable.of_norm_bounded hgeom_summable fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) _) (abs_perCorr_le_one hp1 hq _)
      have hs2 : Summable (fun m : ℕ ↦ z ^ (m + 1) * mixCorr r (m + 1)) := by
        refine Summable.of_norm_bounded hgeom_summable fun m ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg z) _) (abs_mixCorr_le_one hr0 hr1 _)
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun m ↦ by ring
    have hsplit_tsum :
        ∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1)) =
        (∑ m ∈ Finset.range m₀, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))) +
          ∑' k : ℕ, z ^ (k + m₀ + 1) * (perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1)) := by
      rw [← hdiff_summable.sum_add_tsum_nat_add m₀]
    have hhead_bound :
        |∑ m ∈ Finset.range m₀, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))| ≤
        eps / (1 - |z|) := by
      calc
        _ ≤ ∑ m ∈ Finset.range m₀,
              |z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range m₀, eps * |z| ^ m := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt : m < m₀ := Finset.mem_range.mp hm
          rw [abs_mul, abs_pow, pow_succ']
          have h1 : |perCorr p q (m + 1) - mixCorr r (m + 1)| ≤ eps :=
            hcorr (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have h2 : |z| * |z| ^ m ≤ 1 * |z| ^ m :=
            mul_le_mul_of_nonneg_right hz.le (pow_nonneg (abs_nonneg z) m)
          calc
            |z| * |z| ^ m * |perCorr p q (m + 1) - mixCorr r (m + 1)| ≤
                (1 * |z| ^ m) * eps :=
              mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
            _ = eps * |z| ^ m := by ring
        _ = eps * ∑ m ∈ Finset.range m₀, |z| ^ m := by rw [← Finset.mul_sum]
        _ ≤ eps * (1 - |z|)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
          exact (summable_geometric_of_lt_one (abs_nonneg z) hz).sum_le_tsum (Finset.range m₀)
            (fun m _ ↦ pow_nonneg (abs_nonneg z) m) |>.trans_eq
            (tsum_geometric_of_lt_one (abs_nonneg z) hz)
        _ = eps / (1 - |z|) := div_eq_mul_inv eps (1 - |z|) |>.symm
    have htail_bound :
        |∑' k : ℕ, z ^ (k + m₀ + 1) * (perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1))| ≤
        2 * |z| ^ (m₀ + 1) / (1 - |z|) := by
      have hshift_sum : Summable
          (fun k : ℕ ↦ z ^ (k + m₀ + 1) * (perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1))) := by
        have hs := (summable_nat_add_iff m₀).mpr hdiff_summable
        convert hs using 1
      have hdom : Summable (fun k : ℕ ↦ 2 * |z| ^ (m₀ + 1) * |z| ^ k) :=
        (summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (2 * |z| ^ (m₀ + 1))
      have habs_tsum :
          |∑' k : ℕ, z ^ (k + m₀ + 1) * (perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1))| ≤
          ∑' k : ℕ, |z ^ (k + m₀ + 1) * (perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift_sum.norm
      calc
        |∑' k : ℕ, _| ≤ ∑' k : ℕ,
              |z ^ (k + m₀ + 1) * (perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1))| :=
          habs_tsum
        _ ≤ ∑' k : ℕ, (2 * |z| ^ (m₀ + 1) * |z| ^ k) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hshift_sum.norm hdom
          rw [abs_mul, abs_pow]
          have hbd : |perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1)| ≤ 2 := by
            calc
              _ ≤ |perCorr p q (k + m₀ + 1)| + |mixCorr r (k + m₀ + 1)| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (abs_perCorr_le_one hp1 hq _) (abs_mixCorr_le_one hr0 hr1 _)
              _ = 2 := by norm_num
          have hpow_eq : |z| ^ (k + m₀ + 1) = |z| ^ (m₀ + 1) * |z| ^ k := by
            rw [← pow_add]
            congr 1; omega
          rw [hpow_eq]
          calc
            |z| ^ (m₀ + 1) * |z| ^ k * |perCorr p q (k + m₀ + 1) - mixCorr r (k + m₀ + 1)| ≤
                (|z| ^ (m₀ + 1) * |z| ^ k) * 2 :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
            _ = 2 * |z| ^ (m₀ + 1) * |z| ^ k := by ring
        _ = 2 * |z| ^ (m₀ + 1) / (1 - |z|) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg z) hz, div_eq_mul_inv]
    have htsum_abs :
        |∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))| ≤
        eps / (1 - |z|) + 2 * |z| ^ (m₀ + 1) / (1 - |z|) := by
      rw [hsplit_tsum]
      exact le_trans (abs_add_le _ _) (add_le_add hhead_bound htail_bound)
    have hcoeff_le : |(z - r) / z| * |(1 - r * z) / (1 - z ^ 2)| ≤ C := by
      dsimp [C]; linarith
    have herr_total :
        |((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          (2 * ∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1)))| ≤ eta := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        |(z - r) / z| * |(1 - r * z) / (1 - z ^ 2)| *
            (2 * |∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))|) ≤
          C * (2 * (eps / (1 - |z|) + 2 * |z| ^ (m₀ + 1) / (1 - |z|))) :=
          mul_le_mul hcoeff_le
            (mul_le_mul_of_nonneg_left htsum_abs (by norm_num))
            (by positivity) hC_pos.le
        _ = C * (2 * eps / (1 - |z|)) + C * (4 * |z| ^ (m₀ + 1) / (1 - |z|)) := by ring
        _ = eta / 2 + C * (4 * |z| ^ (m₀ + 1) / (1 - |z|)) := by
          dsimp [eps]
          field_simp [hC_pos.ne', h1mz_pos.ne']
        _ ≤ eta / 2 + eta / 2 := add_le_add_right hm₀_bound _
        _ = eta := by ring
    rw [hsum_id]
    have hdiff_eq :
        (r / z + ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1))) -
        (r / z + ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * mixCorr r (m + 1))) =
        ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
          (2 * ∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))) := by
      have hlin : (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1)) -
          (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * mixCorr r (m + 1)) =
          2 * ∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1)) := by
        linarith [htsum_sub]
      calc
        _ = ((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
              ((1 + 2 * ∑' m : ℕ, z ^ (m + 1) * perCorr p q (m + 1)) -
                (1 + 2 * ∑' m : ℕ, z ^ (m + 1) * mixCorr r (m + 1))) := by ring
        _ = _ := by rw [hlin]
    linarith [le_abs_self (((z - r) / z) * ((1 - r * z) / (1 - z ^ 2)) *
      (2 * ∑' m : ℕ, z ^ (m + 1) * (perCorr p q (m + 1) - mixCorr r (m + 1))))]

/-! ### Cauchy–Schwarz and Uniform Lipschitz Net on `[-1, 1] × [0, 1]` -/

private noncomputable def specObj (r : ℝ) (p : ℕ) (q : ℕ → ℝ) (lam tau : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p,
    (tau * trigKernel lam (fourierFreq p j)) /
      (trigKernel r (fourierFreq p j) + tau * trigKernel lam (fourierFreq p j)) *
      specWeight p q j

private theorem cauchy_schwarz_specObj {r z tau eta : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hz : |z| < 1) (htau : 0 < tau) (heta : 0 ≤ eta) {p : ℕ} {q : ℕ → ℝ}
    (hp : IsPeriodicSeq p q) (hq : ∀ k : ℕ, q k = 1 ∨ q k = -1)
    (hratio : ∑ j ∈ Finset.range p,
      specWeight p q j * (trigKernel r (fourierFreq p j) / trigKernel z (fourierFreq p j)) ≤
      1 + eta) :
    tau / (1 + tau + eta) ≤ specObj r p q z tau := by
  have hDr_pos : ∀ j : ℕ, 0 < trigKernel r (fourierFreq p j) := by
    intro j
    rw [trigKernel_def]
    have hcos : Real.cos (fourierFreq p j) ≤ 1 := Real.cos_le_one _
    have hcos' : -1 ≤ Real.cos (fourierFreq p j) := Real.neg_one_le_cos _
    nlinarith [sq_nonneg (1 - r)]
  have hDz_pos : ∀ j : ℕ, 0 < trigKernel z (fourierFreq p j) := by
    intro j
    rw [trigKernel_def]
    have hcos : Real.cos (fourierFreq p j) ≤ 1 := Real.cos_le_one _
    have hcos' : -1 ≤ Real.cos (fourierFreq p j) := Real.neg_one_le_cos _
    have hz1 : -1 < z ∧ z < 1 := abs_lt.mp hz
    rcases le_total 0 z with hz0' | hz0'
    · have h1 : 0 < (1 - z) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    · have h1 : 0 < (1 + z) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
  let a : ℕ → ℝ := fun j ↦
    Real.sqrt (specWeight p q j * trigKernel z (fourierFreq p j) /
      (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j)))
  let b : ℕ → ℝ := fun j ↦
    Real.sqrt (specWeight p q j *
      (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j)) /
      trigKernel z (fourierFreq p j))
  have hab : ∀ j : ℕ, a j * b j = specWeight p q j := by
    intro j
    have hw0 := specWeight_nonneg p q j
    have hDr := (hDr_pos j).le
    have hDz := hDz_pos j
    have hden : 0 < trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j) := by
      positivity
    dsimp [a, b]
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (specWeight p q j * trigKernel z (fourierFreq p j) /
          (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j))) *
        (specWeight p q j *
          (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j)) /
          trigKernel z (fourierFreq p j)) =
        (specWeight p q j) ^ 2 := by
      field_simp [hDz.ne', hden.ne']
    rw [hprod, Real.sqrt_sq hw0]
  have ha2 : ∀ j : ℕ, a j ^ 2 =
      specWeight p q j * trigKernel z (fourierFreq p j) /
        (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j)) := by
    intro j
    have hw0 := specWeight_nonneg p q j
    have hDr := (hDr_pos j).le
    have hDz := (hDz_pos j).le
    exact Real.sq_sqrt (by positivity)
  have hb2 : ∀ j : ℕ, b j ^ 2 =
      specWeight p q j * (trigKernel r (fourierFreq p j) / trigKernel z (fourierFreq p j)) +
        tau * specWeight p q j := by
    intro j
    have hw0 := specWeight_nonneg p q j
    have hDr := (hDr_pos j).le
    have hDz := hDz_pos j
    have hsq : b j ^ 2 = specWeight p q j *
        (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j)) /
        trigKernel z (fourierFreq p j) :=
      Real.sq_sqrt (by positivity)
    rw [hsq]
    field_simp [hDz.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range p) a b
  simp_rw [hab, ha2, hb2] at hcs
  rw [sum_specWeight_eq_one hp hq, one_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_specWeight_eq_one hp hq, mul_one] at hcs
  set S : ℝ := ∑ j ∈ Finset.range p,
    specWeight p q j * trigKernel z (fourierFreq p j) /
      (trigKernel r (fourierFreq p j) + tau * trigKernel z (fourierFreq p j))
  have hS0 : 0 ≤ S := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hw0 := specWeight_nonneg p q j
    have hDr := (hDr_pos j).le
    have hDz := (hDz_pos j).le
    positivity
  have hprod_ge : 1 ≤ S * (1 + tau + eta) := by
    calc
      1 ≤ S * ((∑ j ∈ Finset.range p,
            specWeight p q j * (trigKernel r (fourierFreq p j) / trigKernel z (fourierFreq p j))) +
          tau) := hcs
      _ ≤ S * ((1 + eta) + tau) := mul_le_mul_of_nonneg_left (by linarith) hS0
      _ = S * (1 + tau + eta) := by ring
  have hden_pos : 0 < 1 + tau + eta := by linarith
  have hS_ge : 1 / (1 + tau + eta) ≤ S := by
    rw [div_le_iff₀ hden_pos]
    exact hprod_ge
  have hobj_eq : specObj r p q z tau = tau * S := by
    simp only [specObj, S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hobj_eq]
  have hmul := mul_le_mul_of_nonneg_left hS_ge htau.le
  have hleft : tau * (1 / (1 + tau + eta)) = tau / (1 + tau + eta) := by ring
  linarith

private theorem trigKernel_bound_and_lipschitz (omega : ℝ) :
    (∀ lam ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ trigKernel lam omega ∧ trigKernel lam omega ≤ 4) ∧
    (∀ lam₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ lam₂ ∈ Set.Icc (-1 : ℝ) 1,
      |trigKernel lam₁ omega - trigKernel lam₂ omega| ≤ 4 * |lam₁ - lam₂|) := by
  have hcos1 : Real.cos omega ≤ 1 := Real.cos_le_one omega
  have hcos2 : -1 ≤ Real.cos omega := Real.neg_one_le_cos omega
  refine ⟨fun lam hlam ↦ ⟨trigKernel_nonneg lam omega, ?_⟩, fun lam₁ h1 lam₂ h2 ↦ ?_⟩
  · rw [trigKernel_def]
    have hlam2 : lam ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
    nlinarith [hlam.1, hlam.2]
  · rw [trigKernel_def, trigKernel_def]
    have hdiff : (1 + lam₁ ^ 2 - 2 * lam₁ * Real.cos omega) -
        (1 + lam₂ ^ 2 - 2 * lam₂ * Real.cos omega) =
        (lam₁ - lam₂) * (lam₁ + lam₂ - 2 * Real.cos omega) := by ring
    rw [hdiff, abs_mul]
    have hfac : |lam₁ + lam₂ - 2 * Real.cos omega| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc
      |lam₁ - lam₂| * |lam₁ + lam₂ - 2 * Real.cos omega| ≤ |lam₁ - lam₂| * 4 :=
        mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
      _ = 4 * |lam₁ - lam₂| := by ring

private theorem specObj_uniform_lipschitz {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {p : ℕ} {q : ℕ → ℝ} (hp : IsPeriodicSeq p q) (hq : ∀ k : ℕ, q k = 1 ∨ q k = -1)
    {lam₁ lam₂ tau₁ tau₂ : ℝ}
    (hlam₁ : lam₁ ∈ Set.Icc (-1 : ℝ) 1) (hlam₂ : lam₂ ∈ Set.Icc (-1 : ℝ) 1)
    (htau₁ : tau₁ ∈ Set.Icc (0 : ℝ) 1) (htau₂ : tau₂ ∈ Set.Icc (0 : ℝ) 1) :
    |specObj r p q lam₁ tau₁ - specObj r p q lam₂ tau₂| ≤
      (4 / (1 - r) ^ 2) * (|lam₁ - lam₂| + |tau₁ - tau₂|) := by
  have hcr_pos : 0 < (1 - r) ^ 2 := by nlinarith
  have hDr_ge : ∀ omega : ℝ, (1 - r) ^ 2 ≤ trigKernel r omega := by
    intro omega
    rw [trigKernel_def]
    have hcos : Real.cos omega ≤ 1 := Real.cos_le_one omega
    nlinarith
  have hterm : ∀ j ∈ Finset.range p,
      |(tau₁ * trigKernel lam₁ (fourierFreq p j)) /
          (trigKernel r (fourierFreq p j) + tau₁ * trigKernel lam₁ (fourierFreq p j)) -
        (tau₂ * trigKernel lam₂ (fourierFreq p j)) /
          (trigKernel r (fourierFreq p j) + tau₂ * trigKernel lam₂ (fourierFreq p j))| ≤
      (4 / (1 - r) ^ 2) * (|lam₁ - lam₂| + |tau₁ - tau₂|) := by
    intro j _
    set omega := fourierFreq p j
    set d := trigKernel r omega
    set u₁ := tau₁ * trigKernel lam₁ omega
    set u₂ := tau₂ * trigKernel lam₂ omega
    have hd_ge : (1 - r) ^ 2 ≤ d := hDr_ge omega
    have hd_pos : 0 < d := lt_of_lt_of_le hcr_pos hd_ge
    rcases trigKernel_bound_and_lipschitz omega with ⟨hbnd, hlip⟩
    have hu₁0 : 0 ≤ u₁ := mul_nonneg htau₁.1 (hbnd lam₁ hlam₁).1
    have hu₂0 : 0 ≤ u₂ := mul_nonneg htau₂.1 (hbnd lam₂ hlam₂).1
    have hdu₁_pos : 0 < d + u₁ := by linarith
    have hdu₂_pos : 0 < d + u₂ := by linarith
    have hdu₂_ge : (1 - r) ^ 2 ≤ d + u₂ := by linarith
    have hu_diff : |u₁ - u₂| ≤ 4 * (|lam₁ - lam₂| + |tau₁ - tau₂|) := by
      have hid : u₁ - u₂ = tau₁ * (trigKernel lam₁ omega - trigKernel lam₂ omega) +
          (tau₁ - tau₂) * trigKernel lam₂ omega := by dsimp [u₁, u₂]; ring
      rw [hid]
      calc
        _ ≤ |tau₁ * (trigKernel lam₁ omega - trigKernel lam₂ omega)| +
              |(tau₁ - tau₂) * trigKernel lam₂ omega| := abs_add_le _ _
        _ = |tau₁| * |trigKernel lam₁ omega - trigKernel lam₂ omega| +
              |tau₁ - tau₂| * |trigKernel lam₂ omega| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (4 * |lam₁ - lam₂|) + |tau₁ - tau₂| * 4 := by
          rw [abs_of_nonneg htau₁.1, abs_of_nonneg (hbnd lam₂ hlam₂).1]
          exact add_le_add
            (mul_le_mul htau₁.2 (hlip lam₁ hlam₁ lam₂ hlam₂) (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (hbnd lam₂ hlam₂).2 (abs_nonneg _))
        _ = 4 * (|lam₁ - lam₂| + |tau₁ - tau₂|) := by ring
    have hfrac : u₁ / (d + u₁) - u₂ / (d + u₂) = d * (u₁ - u₂) / ((d + u₁) * (d + u₂)) := by
      field_simp [hdu₁_pos.ne', hdu₂_pos.ne']
      ring
    rw [hfrac, abs_div, abs_mul, abs_of_pos hd_pos, abs_of_pos (mul_pos hdu₁_pos hdu₂_pos)]
    have hden_ge : d * (1 - r) ^ 2 ≤ (d + u₁) * (d + u₂) :=
      mul_le_mul (by linarith) hdu₂_ge hcr_pos.le hdu₁_pos.le
    calc
      d * |u₁ - u₂| / ((d + u₁) * (d + u₂)) ≤ d * |u₁ - u₂| / (d * (1 - r) ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hd_pos.le (abs_nonneg _))
          (mul_pos hd_pos hcr_pos) hden_ge
      _ = |u₁ - u₂| / (1 - r) ^ 2 := by field_simp [hd_pos.ne']
      _ ≤ (4 * (|lam₁ - lam₂| + |tau₁ - tau₂|)) / (1 - r) ^ 2 :=
        div_le_div_of_nonneg_right hu_diff hcr_pos.le
      _ = (4 / (1 - r) ^ 2) * (|lam₁ - lam₂| + |tau₁ - tau₂|) := by ring
  rw [specObj, specObj, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range p, _| ≤
        ∑ j ∈ Finset.range p,
          |((tau₁ * trigKernel lam₁ (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau₁ * trigKernel lam₁ (fourierFreq p j)) -
            (tau₂ * trigKernel lam₂ (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau₂ * trigKernel lam₂ (fourierFreq p j))) *
            specWeight p q j| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
      have hsub :
          (tau₁ * trigKernel lam₁ (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau₁ * trigKernel lam₁ (fourierFreq p j)) *
              specWeight p q j -
            (tau₂ * trigKernel lam₂ (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau₂ * trigKernel lam₂ (fourierFreq p j)) *
              specWeight p q j =
          ((tau₁ * trigKernel lam₁ (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau₁ * trigKernel lam₁ (fourierFreq p j)) -
            (tau₂ * trigKernel lam₂ (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau₂ * trigKernel lam₂ (fourierFreq p j))) *
            specWeight p q j := by ring
      rw [hsub]
    _ ≤ ∑ j ∈ Finset.range p,
          ((4 / (1 - r) ^ 2) * (|lam₁ - lam₂| + |tau₁ - tau₂|)) * specWeight p q j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_of_nonneg (specWeight_nonneg p q j)]
      exact mul_le_mul_of_nonneg_right (hterm j hj) (specWeight_nonneg p q j)
    _ = (4 / (1 - r) ^ 2) * (|lam₁ - lam₂| + |tau₁ - tau₂|) := by
      rw [← Finset.mul_sum, sum_specWeight_eq_one hp hq, mul_one]

private noncomputable def lamGrid (K i : ℕ) : ℝ :=
  -1 + (2 * (i : ℝ) + 1) / (K : ℝ)

private noncomputable def tauGrid (K s : ℕ) : ℝ :=
  (2 * (s : ℝ) + 1) / (2 * (K : ℝ))

private theorem abs_lamGrid_lt_one {K i : ℕ} (hi : i < K) :
    |lamGrid K i| < 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi_le : (i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hi
  rw [lamGrid, abs_lt]
  constructor
  · have hpos : 0 < (2 * (i : ℝ) + 1) / (K : ℝ) := by positivity
    linarith
  · have hlt2 : (2 * (i : ℝ) + 1) / (K : ℝ) < 2 := by
      rw [div_lt_iff₀ hK_pos]
      linarith
    linarith

private theorem tauGrid_pos_lt_one {K s : ℕ} (hs : s < K) :
    0 < tauGrid K s ∧ tauGrid K s < 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hs_le : (s : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hs
  dsimp [tauGrid]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by linarith)]
    linarith

private theorem exists_lamGrid_near {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ i < K, |lam - lamGrid K i| ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (lam + 1) * (K : ℝ) / 2
  have hx0 : 0 ≤ x := by dsimp [x]; nlinarith [hlam.1]
  have hxK : x ≤ (K : ℝ) := by dsimp [x]; nlinarith [hlam.2]
  by_cases hfl : Nat.floor x ≤ K - 1
  · let i := Nat.floor x
    have hi_lt : i < K := by omega
    refine ⟨i, hi_lt, ?_⟩
    have hi_le_x : (i : ℝ) ≤ x := Nat.floor_le hx0
    have hx_lt_i1 : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
    have heq : lam - lamGrid K i = (2 * x - (2 * (i : ℝ) + 1)) / (K : ℝ) := by
      dsimp [x, lamGrid]
      field_simp [hK_pos.ne']
      ring
    rw [heq, abs_div, abs_of_pos hK_pos]
    refine div_le_div_of_nonneg_right ?_ hK_pos.le
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨K - 1, by omega, ?_⟩
    have hK_le_fl : K ≤ Nat.floor x := by omega
    have hK_le_x : (K : ℝ) ≤ x := le_trans (by exact_mod_cast hK_le_fl) (Nat.floor_le hx0)
    have hx_eq : x = (K : ℝ) := le_antisymm hxK hK_le_x
    have hlam_eq : lam = 1 := by
      dsimp [x] at hx_eq
      have hmul : (lam + 1) * (K : ℝ) = 2 * (K : ℝ) := by linarith
      nlinarith
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
    have heq : lam - lamGrid K (K - 1) = 1 / (K : ℝ) := by
      rw [hlam_eq, lamGrid, hcast]
      field_simp [hK_pos.ne']
      ring
    rw [heq, abs_of_pos (one_div_pos.mpr hK_pos)]

private theorem exists_tauGrid_near {K : ℕ} (hK : 1 ≤ K) {tau : ℝ}
    (htau : tau ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s < K, |tau - tauGrid K s| ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := tau * (K : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg htau.1 hK_pos.le
  have hxK : x ≤ (K : ℝ) := by nlinarith [htau.2]
  by_cases hfl : Nat.floor x ≤ K - 1
  · let s := Nat.floor x
    refine ⟨s, by omega, ?_⟩
    have hs_le_x : (s : ℝ) ≤ x := Nat.floor_le hx0
    have hx_lt_s1 : x < (s : ℝ) + 1 := Nat.lt_floor_add_one x
    have heq : tau - tauGrid K s = (2 * x - (2 * (s : ℝ) + 1)) / (2 * (K : ℝ)) := by
      dsimp [x, tauGrid]
      field_simp [hK_pos.ne']
    rw [heq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (K : ℝ))]
    calc
      |2 * x - (2 * (s : ℝ) + 1)| / (2 * (K : ℝ)) ≤ 1 / (2 * (K : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        rw [abs_le]
        constructor <;> linarith
      _ ≤ 1 / (K : ℝ) := by
        refine div_le_div_of_nonneg_left zero_le_one hK_pos (by linarith)
  · refine ⟨K - 1, by omega, ?_⟩
    have hK_le_fl : K ≤ Nat.floor x := by omega
    have hK_le_x : (K : ℝ) ≤ x := le_trans (by exact_mod_cast hK_le_fl) (Nat.floor_le hx0)
    have hx_eq : x = (K : ℝ) := le_antisymm hxK hK_le_x
    have htau_eq : tau = 1 := by
      dsimp [x] at hx_eq
      nlinarith
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK, Nat.cast_one]
    have heq : tau - tauGrid K (K - 1) = 1 / (2 * (K : ℝ)) := by
      rw [htau_eq, tauGrid, hcast]
      field_simp [hK_pos.ne']
      ring
    rw [heq, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one hK_pos (by linarith)

/-- **Lemma 3** (`\label{lem:design}`, `\eqref{eq:spectral-design}`): for every `0 ≤ r < 1` and
`κ > 0`, there exists a zero-mean `{-1, 1}`-valued periodic sequence `q` whose discrete Fourier
power spectrum satisfies `∑_{j=0}^{p-1} (τ D_λ(ω_j) / (D_r(ω_j) + τ D_λ(ω_j))) |\widehat q_j|^2
≥ τ / (1 + τ) - κ` uniformly over all `λ ∈ [-1, 1]` and `τ ∈ [0, 1]`. -/
theorem bounded_spectral_design {r kappa : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hkappa : 0 < kappa) :
    ∃ (p : ℕ) (q : ℕ → ℝ),
      IsPeriodicSeq p q ∧
      (∀ k : ℕ, q k = 1 ∨ q k = -1) ∧
      (∑ k ∈ Finset.range p, q k = 0) ∧
      ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
        tau / (1 + tau) - kappa ≤
          ∑ j ∈ Finset.range p,
            (tau * trigKernel lam (fourierFreq p j)) /
              (trigKernel r (fourierFreq p j) + tau * trigKernel lam (fourierFreq p j)) *
              Complex.normSq (dftCoeff p q j) := by
  have hcr_pos : 0 < (1 - r) ^ 2 := by nlinarith
  let L : ℝ := 4 / (1 - r) ^ 2
  have hL_pos : 0 < L := by positivity
  let K : ℕ := Nat.ceil (9 * L / kappa) + 1
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_mesh : 3 * L / (K : ℝ) ≤ kappa / 3 := by
    have h1 : 9 * L / kappa < (K : ℝ) := by
      have hcast : (Nat.ceil (9 * L / kappa) : ℝ) + 1 = (K : ℝ) := by simp [K]
      linarith [Nat.le_ceil (9 * L / kappa)]
    have h2 : 9 * L < (K : ℝ) * kappa := (div_lt_iff₀ hkappa).mp h1
    rw [div_le_iff₀ hK_pos]
    nlinarith
  have hgrid_spec : ∀ i ∈ Finset.range K,
      ∃ (m₀ : ℕ) (eps : ℝ), 0 < eps ∧
        ∀ {p : ℕ} {q : ℕ → ℝ}, IsPeriodicSeq p q → (∀ k : ℕ, q k = 1 ∨ q k = -1) →
          (∀ j ∈ Finset.Icc 1 m₀, |perCorr p q j - mixCorr r j| ≤ eps) →
          ∑ j ∈ Finset.range p,
            specWeight p q j *
              (trigKernel r (fourierFreq p j) / trigKernel (lamGrid K i) (fourierFreq p j)) ≤
            1 + kappa / 3 := by
    intro i hi
    exact exists_ratio_approx hr0 hr1 (abs_lamGrid_lt_one (Finset.mem_range.mp hi))
      (by linarith)
  choose M epsGrid hepsGrid_pos hratio_grid using hgrid_spec
  let Mmax : ℕ := (Finset.range K).attach.sup (fun i ↦ M i.1 i.2)
  let epsMin : ℝ :=
    ((Finset.range K).attach.image (fun i ↦ epsGrid i.1 i.2)).min'
      ⟨epsGrid 0 (Finset.mem_range.mpr (by omega)),
        Finset.mem_image.mpr ⟨⟨0, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hepsMin_pos : 0 < epsMin :=
    (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hepsGrid_pos i.1 i.2
  rcases exists_wordSeq_corr_approx hr0 hr1 Mmax hepsMin_pos with
    ⟨m, Q, hm1, hmm₀, hQ_gt, hcorr_all⟩
  let P : ℕ := wordPeriod r m Q
  let q : ℕ → ℝ := wordSeq r m Q
  have hp : IsPeriodicSeq P q := wordSeq_isPeriodicSeq r hm1 Q
  have hq : ∀ k : ℕ, q k = 1 ∨ q k = -1 := wordSeq_eq_one_or_neg_one r m Q
  have hmean : ∑ k ∈ Finset.range P, q k = 0 := wordSeq_zero_mean r hm1 Q
  have hgrid_pt : ∀ (i : ℕ) (hi : i < K) (s : ℕ) (hs : s < K),
      tauGrid K s / (1 + tauGrid K s) - kappa / 3 ≤ specObj r P q (lamGrid K i) (tauGrid K s) := by
    intro i hi s hs
    have hi_mem : i ∈ Finset.range K := Finset.mem_range.mpr hi
    have hM_le : M i hi_mem ≤ Mmax :=
      Finset.le_sup (f := fun x : {x // x ∈ Finset.range K} ↦ M x.1 x.2)
        (Finset.mem_attach _ ⟨i, hi_mem⟩)
    have heps_le : epsMin ≤ epsGrid i hi_mem :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨i, hi_mem⟩, Finset.mem_attach _ _, rfl⟩)
    have hrat := hratio_grid i hi_mem hp hq fun j hj ↦ by
      have hj' : j ∈ Finset.Icc 1 Mmax :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hM_le⟩
      exact le_trans (hcorr_all j hj') heps_le
    have htau_s := tauGrid_pos_lt_one hs
    have hcs := cauchy_schwarz_specObj hr0 hr1 (abs_lamGrid_lt_one hi) htau_s.1
      (by linarith : 0 ≤ kappa / 3) hp hq hrat
    have htau_diff :
        tauGrid K s / (1 + tauGrid K s) - tauGrid K s / (1 + tauGrid K s + kappa / 3) ≤
        kappa / 3 := by
      have hden1 : 0 < 1 + tauGrid K s := by linarith [htau_s.1]
      have hden2 : 0 < 1 + tauGrid K s + kappa / 3 := by linarith [htau_s.1]
      have hden_ge : 1 ≤ (1 + tauGrid K s) * (1 + tauGrid K s + kappa / 3) := by
        nlinarith [htau_s.1]
      have hid : tauGrid K s / (1 + tauGrid K s) - tauGrid K s / (1 + tauGrid K s + kappa / 3) =
          (tauGrid K s * (kappa / 3)) / ((1 + tauGrid K s) * (1 + tauGrid K s + kappa / 3)) := by
        field_simp [hden1.ne', hden2.ne']
        ring
      rw [hid, div_le_iff₀ (mul_pos hden1 hden2)]
      nlinarith [htau_s.2]
    linarith
  refine ⟨P, q, hp, hq, hmean, fun lam hlam tau htau ↦ ?_⟩
  rcases exists_lamGrid_near hK1 hlam with ⟨i, hi, hlam_near⟩
  rcases exists_tauGrid_near hK1 htau with ⟨s, hs, htau_near⟩
  have hlam_i_mem : lamGrid K i ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 := abs_lt.mp (abs_lamGrid_lt_one hi)
    exact ⟨h1.1.le, h1.2.le⟩
  have htau_s_mem : tauGrid K s ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := tauGrid_pos_lt_one hs
    exact ⟨h1.1.le, h1.2.le⟩
  have hlip := specObj_uniform_lipschitz hr0 hr1 hp hq hlam_i_mem hlam htau_s_mem htau
  have hobj_diff : specObj r P q (lamGrid K i) (tauGrid K s) - specObj r P q lam tau ≤
      L * (|lamGrid K i - lam| + |tauGrid K s - tau|) :=
    le_trans (le_abs_self _) hlip
  have htarget_diff :
      tau / (1 + tau) - tauGrid K s / (1 + tauGrid K s) ≤ L * |tau - tauGrid K s| := by
    have hden1 : 0 < 1 + tau := by linarith [htau.1]
    have hden2 : 0 < 1 + tauGrid K s := by linarith [htau_s_mem.1]
    have hid : tau / (1 + tau) - tauGrid K s / (1 + tauGrid K s) =
        (tau - tauGrid K s) / ((1 + tau) * (1 + tauGrid K s)) := by
      field_simp [hden1.ne', hden2.ne']
      ring
    have hL_ge1 : 1 ≤ L := by
      have hcr_le1 : (1 - r) ^ 2 ≤ 1 := by nlinarith
      dsimp [L]
      rw [le_div_iff₀ hcr_pos]
      linarith
    rw [hid]
    calc
      (tau - tauGrid K s) / ((1 + tau) * (1 + tauGrid K s)) ≤
          |tau - tauGrid K s| / ((1 + tau) * (1 + tauGrid K s)) :=
        div_le_div_of_nonneg_right (le_abs_self _) (mul_pos hden1 hden2).le
      _ ≤ |tau - tauGrid K s| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by nlinarith [htau.1, htau_s_mem.1])
      _ = 1 * |tau - tauGrid K s| := by ring
      _ ≤ L * |tau - tauGrid K s| := mul_le_mul_of_nonneg_right hL_ge1 (abs_nonneg _)
  have hnear_sum : L * (|lamGrid K i - lam| + |tauGrid K s - tau|) + L * |tau - tauGrid K s| ≤
      3 * L / (K : ℝ) := by
    rw [abs_sub_comm (lamGrid K i) lam, abs_sub_comm (tauGrid K s) tau]
    have h1 : |lam - lamGrid K i| + |tau - tauGrid K s| ≤ 2 * (1 / (K : ℝ)) := by linarith
    calc
      L * (|lam - lamGrid K i| + |tau - tauGrid K s|) + L * |tau - tauGrid K s| ≤
          L * (2 * (1 / (K : ℝ))) + L * (1 / (K : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hL_pos.le)
          (mul_le_mul_of_nonneg_left htau_near hL_pos.le)
      _ = 3 * L / (K : ℝ) := by ring
  have hgoal_eq :
      ∑ j ∈ Finset.range P,
        (tau * trigKernel lam (fourierFreq P j)) /
          (trigKernel r (fourierFreq P j) + tau * trigKernel lam (fourierFreq P j)) *
          Complex.normSq (dftCoeff P q j) =
      specObj r P q lam tau := rfl
  rw [hgoal_eq]
  have hpt := hgrid_pt i hi s hs
  linarith

/-- Non-degenerate witness instantiating the bounded spectral design at `r = 1 / 2` and
`κ = 1 / 4`, verifying joint satisfiability of the hypotheses with positive period `1 ≤ p`. -/
theorem bounded_spectral_design_nondegenerate_witness :
    ∃ (p : ℕ) (q : ℕ → ℝ),
      1 ≤ p ∧
      IsPeriodicSeq p q ∧
      (∀ k : ℕ, q k = 1 ∨ q k = -1) ∧
      (∑ k ∈ Finset.range p, q k = 0) ∧
      ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ tau ∈ Set.Icc (0 : ℝ) 1,
        tau / (1 + tau) - (1 / 4 : ℝ) ≤
          ∑ j ∈ Finset.range p,
            (tau * trigKernel lam (fourierFreq p j)) /
              (trigKernel (1 / 2) (fourierFreq p j) +
                tau * trigKernel lam (fourierFreq p j)) *
              Complex.normSq (dftCoeff p q j) := by
  rcases bounded_spectral_design (r := 1 / 2) (kappa := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) with ⟨p, q, hp, hq, hmean, hbound⟩
  exact ⟨p, q, ((isPeriodicSeq_def p q).mp hp).1, hp, hq, hmean, hbound⟩

end Papers.arxiv_2609_39895
