module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duaa Abdullah, "Quantum Fractional Revival
   and Entanglement Entropy in Unitary Cayley Graphs", arXiv:2605.13645,
   https://arxiv.org/abs/2605.13645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13645.LaplacianAndRevival

/-!
# Antipodal Perfect State Transfer and Periodicity in Unitary Cayley Graphs

This module formalizes the antipodal perfect state transfer (PST) classification and periodicity
analysis for unitary Cayley graphs `X_n`:

1. **Antipodal PST classification**: for even `n ≥ 2`, `unitaryCayleyGraph n` admits PST between
   the antipodal pair `(0, n / 2)` under the adjacency Hamiltonian if and only if `n ∈ {2, 4}`.
2. **Minimal period and revival count per period**: every vertex of `unitaryCayleyGraph n`
   (`2 ≤ n`) is periodic with period `2π`; for `n = 2p` (`p` odd prime), `T = 2π` is the minimal
   positive period and QFR occurs at `k * (2π / p)` for `1 ≤ k ≤ p - 1` (precisely `p - 1` times
   per period `(0, 2π]`, failing at `t = p t^* = 2π` where `β(2π) = 0`).

## Main declarations

* `Papers.arxiv_2605_13645.hasPerfectStateTransfer_antipodal_iff`: antipodal PST classification
  `n ∈ {2, 4}` for even `n ≥ 2`.
* `Papers.arxiv_2605_13645.isPeriodicAt_two_pi`,
  `Papers.arxiv_2605_13645.isPeriodicAt_iff_isPeriodicAt_zero`,
  `Papers.arxiv_2605_13645.minimal_period_two_mul_prime`: `2π`-periodicity and minimality of
  `T = 2π` for `n = 2p` (`p` odd prime).
* `Papers.arxiv_2605_13645.not_hasFractionalRevivalAt_two_mul_prime_two_pi`,
  `Papers.arxiv_2605_13645.revival_times_in_period_two_mul_prime`,
  `Papers.arxiv_2605_13645.setOf_revival_times_in_period_two_mul_prime`,
  `Papers.arxiv_2605_13645.card_revival_times_in_period_two_mul_prime`,
  `Papers.arxiv_2605_13645.ncard_revival_times_in_period_two_mul_prime`,
  `Papers.arxiv_2605_13645.erratum_prop002pst_counterexample_six`: repaired `p - 1` revivals per
  period `(0, 2π]` and counterexample at `p = 3` (`n = 6`, `t = 2π`).

## Source correspondence

`Art05.tex` (`arXiv:2605.13645v1`):
* `\label{prop001pst}`: `hasPerfectStateTransfer_antipodal_iff`.
* `\label{prop002pst}`: `isPeriodicAt_two_pi`, `minimal_period_two_mul_prime`,
  `not_hasFractionalRevivalAt_two_mul_prime_two_pi`, `revival_times_in_period_two_mul_prime`,
  `setOf_revival_times_in_period_two_mul_prime`, `card_revival_times_in_period_two_mul_prime`,
  `ncard_revival_times_in_period_two_mul_prime`, `erratum_prop002pst_counterexample_six`.

## Formalization Notes

* `\label{prop002pst}`: claims that QFR occurs `p` times per full period `[0, T]` at
  `t^*, 2t^*, ..., p t^* = T = 2π`. At `t = p t^* = 2π`, the off-diagonal amplitude
  `β(2π) = i sin(2π) = 0` vanishes, so QFR fails at `t = 2π` and occurs `p - 1` times
  (`k t^*` for `1 ≤ k ≤ p - 1`) within `(0, 2π]`. Repaired in
  `revival_times_in_period_two_mul_prime` with witness `erratum_prop002pst_counterexample_six`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2605_13645

section PSTAndPeriodicity

private lemma exp_neg_I_add_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      (2 * Real.cos θ : ℂ) := by
  have h := Complex.two_cos θ
  rw [show ((θ : ℂ) * Complex.I : ℂ) = Complex.I * (θ : ℂ) by ring,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring] at h
  push_cast
  linear_combination -h

private lemma exp_neg_I_sub_exp_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ)) =
      -Complex.I * (2 * Complex.sin (θ : ℂ)) := by
  have h := Complex.two_sin θ
  rw [show ((θ : ℂ) * Complex.I : ℂ) = Complex.I * (θ : ℂ) by ring,
    show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring] at h
  calc
    Complex.exp (-Complex.I * (θ : ℂ)) - Complex.exp (Complex.I * (θ : ℂ))
        = -Complex.I * ((Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ))) * Complex.I) := by
          linear_combination (Complex.exp (-Complex.I * (θ : ℂ)) -
            Complex.exp (Complex.I * (θ : ℂ))) * Complex.I_sq
    _ = -Complex.I * (2 * Complex.sin (θ : ℂ)) := by rw [← h]

private lemma star_stdAddChar {n : ℕ} [NeZero n] (a : ZMod n) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, ZMod.stdAddChar_apply]
    simp [Complex.normSq_eq_norm_sq]
  linear_combination ZMod.stdAddChar (-a) * h2 - star (ZMod.stdAddChar a) * h1

private lemma dotProduct_star_fourierVec_hamiltonianEvolution {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (t : ℝ) (κ : ZMod n) :
    (fun x : ZMod n ↦ star (fourierVec n κ x)) ⬝ᵥ
      (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph n).adjMatrix ℂ) t *ᵥ
        Pi.single 0 1) =
      Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n κ : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, fourierVec_apply,
    star_stdAddChar, neg_mul]
  simp_rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply hn t _ 0, sub_zero]
  have hterm0 (x : ZMod n) :
      ZMod.stdAddChar (-(κ * x)) *
        ((1 / (n : ℂ)) * ∑ μ : ZMod n,
          Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
            ZMod.stdAddChar (μ * x)) =
        ∑ μ : ZMod n,
          ZMod.stdAddChar (-(κ * x)) *
            ((1 / (n : ℂ)) *
              (Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
                ZMod.stdAddChar (μ * x))) := by
    simp only [Finset.mul_sum]
  simp_rw [hterm0]
  rw [Finset.sum_comm]
  have hterm (μ : ZMod n) :
      ∑ x : ZMod n,
        ZMod.stdAddChar (-(κ * x)) *
          ((1 / (n : ℂ)) *
            (Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
              ZMod.stdAddChar (μ * x))) =
        Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
          (if μ = κ then 1 else 0) := by
    have hsum_x : ∑ x : ZMod n, ZMod.stdAddChar (-(κ * x)) * ZMod.stdAddChar (μ * x) =
        if μ = κ then (n : ℂ) else 0 := by
      have harg : ∀ x : ZMod n,
          ZMod.stdAddChar (-(κ * x)) * ZMod.stdAddChar (μ * x) =
            ZMod.stdAddChar (x * (μ - κ)) := fun x ↦ by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      have hsum_orth : ∑ x : ZMod n, ZMod.stdAddChar (x * (μ - κ)) =
          if μ - κ = 0 then (n : ℂ) else 0 := by
        simpa [ZMod.card] using AddChar.sum_mulShift (μ - κ) (ZMod.isPrimitive_stdAddChar n)
      simp_rw [harg, hsum_orth, sub_eq_zero]
    calc
      ∑ x : ZMod n,
          ZMod.stdAddChar (-(κ * x)) *
            ((1 / (n : ℂ)) *
              (Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
                ZMod.stdAddChar (μ * x)))
          = (1 / (n : ℂ)) *
              Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
              ∑ x : ZMod n, ZMod.stdAddChar (-(κ * x)) * ZMod.stdAddChar (μ * x) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            ring
      _ = Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue n μ : ℂ)) *
            (if μ = κ then 1 else 0) := by
          rw [hsum_x]
          split_ifs
          · simp only [one_div, mul_one]
            rw [mul_comm _ (n : ℂ), ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
          · simp
  simp_rw [hterm]
  simp

private lemma pst_antipodal_two :
    (SimpleGraph.unitaryCayleyGraph 2).HasPerfectStateTransfer 0 1 := by
  rw [SimpleGraph.hasPerfectStateTransfer_def]
  refine ⟨Real.pi / 2, ?_⟩
  rw [← hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero,
    hasFractionalRevivalAt_iff_of_isHermitian
      ((SimpleGraph.unitaryCayleyGraph 2).isHermitian_adjMatrix ℂ)]
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have he0 : eigenvalue 2 0 = 1 := by
    have hdiv : 2 / Nat.gcd (0 : ZMod 2).val 2 = 1 := by decide
    have htot : (2 : ℕ).totient / (1 : ℕ).totient = 1 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
    norm_num
  have he1 : eigenvalue 2 1 = -1 := by
    have hdiv : 2 / Nat.gcd (1 : ZMod 2).val 2 = 2 := by decide
    have htot : (2 : ℕ).totient / (2 : ℕ).totient = 1 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have h00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ)
      (Real.pi / 2) 0 0 = 0 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv2,
      Finset.sum_pair (by decide)]
    simp [he0, he1]
    have hsum := exp_neg_I_add_exp_I (Real.pi / 2)
    rw [Real.cos_pi_div_two] at hsum
    simpa using hsum
  have h10 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 2).adjMatrix ℂ)
      (Real.pi / 2) 1 0 = -Complex.I := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv2,
      Finset.sum_pair (by decide)]
    have hω : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
      rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by decide, ZMod.stdAddChar_coe,
        show (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    have hsub := exp_neg_I_sub_exp_I (Real.pi / 2)
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two] at hsub
    simp only [Nat.cast_ofNat, one_div, sub_zero, he0, Int.cast_one, mul_one,
      AddChar.map_zero_eq_one, he1, Int.cast_neg, hω, mul_neg, neg_mul, neg_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one] at hsub ⊢
    linear_combination (1 / 2 : ℂ) * hsub
  refine ⟨⟨by decide, by positivity, ?_, by rw [h10]; simp⟩, h00⟩
  rw [h00, h10]
  simp

private lemma pst_antipodal_four :
    (SimpleGraph.unitaryCayleyGraph 4).HasPerfectStateTransfer 0 2 := by
  rw [SimpleGraph.hasPerfectStateTransfer_def]
  refine ⟨Real.pi / 2, ?_⟩
  rw [← hasFractionalRevivalAt_iff_hasPerfectStateTransferAt_of_diag_eq_zero,
    hasFractionalRevivalAt_iff_of_isHermitian
      ((SimpleGraph.unitaryCayleyGraph 4).isHermitian_adjMatrix ℂ)]
  have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hnsf4 : ¬ Squarefree 4 := by decide
  have he0 : eigenvalue 4 0 = 2 := by
    have hdiv : 4 / Nat.gcd (0 : ZMod 4).val 4 = 1 := by decide
    have htot : (4 : ℕ).totient / (1 : ℕ).totient = 2 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_one]
    norm_num
  have he1 : eigenvalue 4 1 = 0 := by
    have hdiv : 4 / Nat.gcd (1 : ZMod 4).val 4 = 4 := by decide
    rw [eigenvalue_eq_holder, hdiv, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf4,
      zero_mul]
  have he2 : eigenvalue 4 2 = -2 := by
    have hdiv : 4 / Nat.gcd (2 : ZMod 4).val 4 = 2 := by decide
    have htot : (4 : ℕ).totient / (2 : ℕ).totient = 2 := by decide
    rw [eigenvalue_eq_holder, hdiv, htot, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have he3 : eigenvalue 4 3 = 0 := by
    have hdiv : 4 / Nat.gcd (3 : ZMod 4).val 4 = 4 := by decide
    rw [eigenvalue_eq_holder, hdiv, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf4,
      zero_mul]
  have hexp_neg : Complex.exp (-(Complex.I * (Real.pi / 2 : ℂ) * 2)) = -1 := by
    rw [show -(Complex.I * (Real.pi / 2 : ℂ) * 2) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp_pos : Complex.exp (Complex.I * (Real.pi / 2 : ℂ) * 2) = -1 := by
    rw [show Complex.I * (Real.pi / 2 : ℂ) * 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have h00 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ)
      (Real.pi / 2) 0 0 = 0 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [he0, he1, he2, he3, hexp_neg, hexp_pos]
  have h20 : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph 4).adjMatrix ℂ)
      (Real.pi / 2) 2 0 = -1 := by
    rw [hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply (by decide), huniv4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h22 : (2 * 2 : ZMod 4) = 0 := by decide
    have h32 : (3 * 2 : ZMod 4) = 2 := by decide
    have hω2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
      rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe,
        show (2 * Real.pi * Complex.I * ((2 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring,
        Complex.exp_pi_mul_I]
    simp [he0, he1, he2, he3, hexp_neg, hexp_pos, h22, h32, hω2]
    norm_num
  refine ⟨⟨by decide, by positivity, ?_, by rw [h20]; simp⟩, h00⟩
  rw [h00, h20]
  simp

private lemma pst_fourier_phase {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m) {t : ℝ} {γ : ℂ}
    (hmul : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * m)).adjMatrix ℂ) t *ᵥ
      Pi.single 0 1 = γ • Pi.single (m : ZMod (2 * m)) 1) (κ : ZMod (2 * m)) :
    Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue (2 * m) κ : ℂ)) = γ * (-1 : ℂ) ^ κ.val := by
  have hdot : (fun x : ZMod (2 * m) ↦ star (fourierVec (2 * m) κ x)) ⬝ᵥ
      (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * m)).adjMatrix ℂ) t *ᵥ
        Pi.single 0 1) =
      (fun x : ZMod (2 * m) ↦ star (fourierVec (2 * m) κ x)) ⬝ᵥ
        (γ • Pi.single (m : ZMod (2 * m)) 1) := by
    rw [hmul]
  have hrhs : (fun x : ZMod (2 * m) ↦ star (fourierVec (2 * m) κ x)) ⬝ᵥ
      (γ • Pi.single (m : ZMod (2 * m)) 1) = γ * (-1 : ℂ) ^ κ.val := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, fourierVec_apply, star_stdAddChar]
    rw [Finset.sum_eq_single (m : ZMod (2 * m))]
    · simp only [Pi.single_eq_same, mul_one]
      have hchar : ZMod.stdAddChar (-(κ * (m : ZMod (2 * m)))) = (-1 : ℂ) ^ κ.val := by
        rw [← ZMod.natCast_zmod_val κ, ← Nat.cast_mul, ← Int.cast_natCast, ← Int.cast_neg,
          ZMod.stdAddChar_coe]
        have harg : (2 * Real.pi * Complex.I * ((-(κ.val * m : ℕ) : ℤ) : ℂ) /
            ((2 * m : ℕ) : ℂ)) = -((κ.val : ℂ) * (Real.pi * Complex.I)) := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp
        rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← inv_pow,
          inv_neg, inv_one, ZMod.val_natCast_of_lt (ZMod.val_lt κ)]
      rw [hchar, mul_comm]
    · intro x _ hx
      simp [hx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact (dotProduct_star_fourierVec_hamiltonianEvolution (by omega) t κ).symm.trans
    (hdot.trans hrhs)

private lemma eq_odd_mul_pi_of_exp_I_mul_eq_neg_one {x : ℝ}
    (h : Complex.exp (Complex.I * (x : ℂ)) = -1) :
    ∃ j : ℤ, x = (2 * j - 1 : ℤ) * Real.pi := by
  have h1 : Complex.exp (((x + Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((x + Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.I * (x : ℂ) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, h]
    norm_num
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
  rw [show (j : ℂ) * (2 * Real.pi * Complex.I) =
      (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hj
  have him := congrArg Complex.im hj
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  exact ⟨j, by push_cast; linarith⟩

private lemma not_pst_antipodal_of_six_le {m : ℕ} [NeZero (2 * m)] (hm : 3 ≤ m) :
    ¬ (SimpleGraph.unitaryCayleyGraph (2 * m)).HasPerfectStateTransfer 0 (m : ZMod (2 * m)) := by
  rw [SimpleGraph.hasPerfectStateTransfer_def]
  simp_rw [SimpleGraph.hasPerfectStateTransferAt_def]
  rintro ⟨t, _, ht, γ, _, hmul_qw⟩
  have hmul : hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * m)).adjMatrix ℂ) t *ᵥ
      Pi.single 0 1 = star γ • Pi.single (m : ZMod (2 * m)) 1 := by
    have hmap := congrArg (fun x : ZMod (2 * m) → ℂ ↦ fun i ↦ star (x i)) hmul_qw
    ext i
    have hi := congrFun hmap i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply,
      ← hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk, Pi.smul_apply, smul_eq_mul,
      star_mul'] at hi ⊢
    by_cases him : i = (m : ZMod (2 * m))
    · subst him; simpa [mul_comm] using hi
    · simpa [him] using hi
  have hphase := fun κ : ZMod (2 * m) ↦ pst_fourier_phase (by omega) hmul κ
  have h0 : Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue (2 * m) 0 : ℂ)) = star γ := by
    simpa using hphase 0
  have heig0 : eigenvalue (2 * m) 0 = ((2 * m).totient : ℤ) := by
    rw [eigenvalue_eq_holder, ZMod.val_zero, Nat.gcd_zero_left, Nat.div_self (by omega),
      ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.div_one, one_mul]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | hm_odd
  · have hk2 : 2 ≤ k := by omega
    have hm_eq : m = 2 * k := by omega
    have h4_dvd : 4 ∣ 2 * m := ⟨k, by omega⟩
    have hval1 : (1 : ZMod (2 * m)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    have heig1 : eigenvalue (2 * m) 1 = 0 := by
      rw [eigenvalue_eq_holder, hval1, Nat.gcd_one_left, Nat.div_one]
      obtain ⟨q, hq⟩ := h4_dvd
      have hsq : ¬ Squarefree (2 * m) := fun hsf ↦ by
        have h22 : 2 * 2 ∣ 2 * m := ⟨q, by omega⟩
        have hunit : IsUnit 2 := hsf 2 h22
        rw [Nat.isUnit_iff] at hunit
        omega
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, zero_mul]
    have hγ' : star γ = -1 := by
      have h1 := hphase 1
      rw [heig1, Int.cast_zero, mul_zero, Complex.exp_zero, hval1, pow_one, mul_neg_one] at h1
      linear_combination h1
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | hk_odd
    · have hval2 : (2 : ZMod (2 * m)).val = 2 := by
        rw [show (2 : ZMod (2 * m)) = ((2 : ℕ) : ZMod (2 * m)) from rfl,
          ZMod.val_natCast_of_lt (by omega)]
      have heig2 : eigenvalue (2 * m) 2 = 0 := by
        have hgcd2 : Nat.gcd 2 (2 * m) = 2 := Nat.gcd_eq_left ⟨m, by ring⟩
        have hdiv2 : 2 * m / 2 = m := Nat.mul_div_right m two_pos
        rw [eigenvalue_eq_holder, hval2, hgcd2, hdiv2]
        have hsq : ¬ Squarefree m := fun hsf ↦ by
          have h22 : 2 * 2 ∣ m := ⟨r, by omega⟩
          have hunit : IsUnit 2 := hsf 2 h22
          rw [Nat.isUnit_iff] at hunit
          omega
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, zero_mul]
      have h2 := hphase 2
      rw [heig2, Int.cast_zero, mul_zero, Complex.exp_zero, hval2, hγ'] at h2
      norm_num at h2
    · obtain ⟨s, hs⟩ := hk_odd
      have hk3 : 3 ≤ k := by omega
      have h4_lt : 4 < 2 * m := by omega
      have hval4 : (4 : ZMod (2 * m)).val = 4 := by
        rw [show (4 : ZMod (2 * m)) = ((4 : ℕ) : ZMod (2 * m)) from rfl,
          ZMod.val_natCast_of_lt h4_lt]
      have h2m_eq : 2 * m = 4 * k := by omega
      have hgcd4 : Nat.gcd 4 (2 * m) = 4 := Nat.gcd_eq_left ⟨k, h2m_eq⟩
      have hdiv4 : 2 * m / 4 = k := by rw [h2m_eq]; exact Nat.mul_div_right k (by decide)
      have heig4 : eigenvalue (2 * m) 4 = 2 * ArithmeticFunction.moebius k := by
        rw [eigenvalue_eq_holder, hval4, hgcd4, hdiv4]
        have hcop4k : Nat.Coprime 4 k := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
        rw [h2m_eq, Nat.totient_mul hcop4k, show Nat.totient 4 = 2 by decide,
          Nat.mul_div_left 2 (Nat.totient_pos.mpr (by omega))]
        push_cast
        ring
      have h4 := hphase 4
      rw [hval4, hγ', show (-1 : ℂ) ^ 4 = 1 by norm_num, mul_one] at h4
      rw [hγ'] at h0
      have hexp0 : Complex.exp (Complex.I * ((t * ((2 * m).totient : ℝ) : ℝ) : ℂ)) = -1 := by
        have := congrArg Inv.inv h0
        rw [← Complex.exp_neg, inv_neg, inv_one] at this
        convert this using 2
        rw [heig0]
        push_cast
        ring
      have hexp4 : Complex.exp (Complex.I * ((t * (eigenvalue (2 * m) 4 : ℝ) : ℝ) : ℂ)) = -1 := by
        have := congrArg Inv.inv h4
        rw [← Complex.exp_neg, inv_neg, inv_one] at this
        convert this using 2
        push_cast
        ring
      obtain ⟨j0, hreal0⟩ := eq_odd_mul_pi_of_exp_I_mul_eq_neg_one hexp0
      obtain ⟨j4, hreal4⟩ := eq_odd_mul_pi_of_exp_I_mul_eq_neg_one hexp4
      have hcross : (2 * j0 - 1 : ℤ) * eigenvalue (2 * m) 4 =
          (2 * j4 - 1 : ℤ) * ((2 * m).totient : ℤ) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hR : ((2 * j0 - 1 : ℤ) : ℝ) * (eigenvalue (2 * m) 4 : ℝ) =
            ((2 * j4 - 1 : ℤ) : ℝ) * ((2 * m).totient : ℝ) := by
          have h1 : t * ((2 * m).totient : ℝ) * (eigenvalue (2 * m) 4 : ℝ) =
              t * (eigenvalue (2 * m) 4 : ℝ) * ((2 * m).totient : ℝ) := by ring
          rw [hreal0, hreal4] at h1
          exact mul_right_cancel₀ hpi (by linear_combination h1)
        exact_mod_cast hR
      have h4_tot : ∃ q : ℤ, 0 < q ∧ ((2 * m).totient : ℤ) = 4 * q := by
        have hcop4k : Nat.Coprime 4 k := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
        obtain ⟨u, hu⟩ := Nat.totient_even (by omega : 2 < k)
        have hu_pos : 0 < u := by
          have hpos := Nat.totient_pos.mpr (by omega : 0 < k)
          omega
        refine ⟨u, by exact_mod_cast hu_pos, ?_⟩
        have htot_eq : (2 * m).totient = 4 * u := by
          rw [h2m_eq, Nat.totient_mul hcop4k, show Nat.totient 4 = 2 by decide, hu]
          ring
        exact_mod_cast htot_eq
      rw [heig4] at hcross
      have hmu_vals := ArithmeticFunction.moebius_eq_or k
      obtain ⟨q, hq_pos, hq⟩ := h4_tot
      rw [hq] at hcross
      rcases hmu_vals with hmu | hmu | hmu
      · rw [hmu, mul_zero, mul_zero] at hcross
        have hne1 : (2 * j4 - 1 : ℤ) ≠ 0 := by omega
        have hne2 : (4 * q : ℤ) ≠ 0 := by omega
        exact mul_ne_zero hne1 hne2 hcross.symm
      · rw [hmu, mul_one] at hcross
        have hlin2 : (2 : ℤ) * (2 * j0 - 1) = 2 * (2 * ((2 * j4 - 1) * q)) := by
          linear_combination hcross
        have hlin := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hlin2
        omega
      · rw [hmu] at hcross
        have hlin2 : (2 : ℤ) * (2 * j0 - 1) = 2 * (-2 * ((2 * j4 - 1) * q)) := by
          linear_combination -hcross
        have hlin := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hlin2
        omega
  · have hm_pos : 0 < m := by omega
    have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      obtain ⟨s, hs⟩ := hm_odd; omega)
    have htot2m : (2 * m).totient = m.totient := by
      rw [Nat.totient_mul hcop2m, Nat.totient_two, one_mul]
    have hvalm : ((m : ZMod (2 * m))).val = m := ZMod.val_natCast_of_lt (by omega)
    have heig_m : eigenvalue (2 * m) (m : ZMod (2 * m)) = -((m.totient : ℕ) : ℤ) := by
      have hgcdm : Nat.gcd m (2 * m) = m := Nat.gcd_eq_left ⟨2, by ring⟩
      have hdivm : 2 * m / m = 2 := Nat.mul_div_left 2 hm_pos
      rw [eigenvalue_eq_holder, hvalm, hgcdm, hdivm,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_two, Nat.div_one,
        htot2m, neg_one_mul]
    have hm_phase := hphase (m : ZMod (2 * m))
    rw [hvalm, hm_odd.neg_one_pow] at hm_phase
    have hexp_twice : Complex.exp (Complex.I * ((t * ((2 * m.totient : ℕ) : ℝ) : ℝ) : ℂ)) = -1 := by
      have hprod := congrArg₂ (· * ·) h0 hm_phase
      rw [← Complex.exp_add] at hprod
      have harg : -Complex.I * (t : ℂ) * (eigenvalue (2 * m) 0 : ℂ) +
          -Complex.I * (t : ℂ) * (eigenvalue (2 * m) (m : ZMod (2 * m)) : ℂ) = 0 := by
        rw [heig0, heig_m, htot2m]
        push_cast
        ring
      rw [harg, Complex.exp_zero] at hprod
      have hγ_sq : star γ ^ 2 = -1 := by linear_combination hprod
      have h0_sq := congrArg (· ^ 2) h0
      rw [← Complex.exp_nat_mul, hγ_sq] at h0_sq
      have hexp_inv := congrArg Inv.inv h0_sq
      rw [← Complex.exp_neg, inv_neg, inv_one] at hexp_inv
      convert hexp_inv using 2
      rw [heig0, htot2m]
      push_cast
      ring
    let R : ℕ := ∏ q ∈ m.primeFactors, q
    have hR_dvd : R ∣ m := Nat.prod_primeFactors_dvd m
    have hR_pos : 0 < R := Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos
    have hR_sf : Squarefree R := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq ⟨u, hu⟩
      have hqR : q ∣ R := ⟨q * u, by rw [hu]; ring⟩
      have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqR.trans hR_dvd, by omega⟩
      have hcop_prod : Nat.Coprime q (∏ p ∈ m.primeFactors.erase q, p) :=
        Nat.Coprime.prod_right fun p hp_mem ↦
          (Nat.coprime_primes hq (Nat.prime_of_mem_primeFactors
            (Finset.mem_of_mem_erase hp_mem))).mpr (Finset.mem_erase.mp hp_mem).1.symm
      have hprod_split : R = q * ∏ p ∈ m.primeFactors.erase q, p :=
        (Finset.mul_prod_erase m.primeFactors id hqm).symm
      rw [hprod_split] at hu
      have hq_dvd_prod : q ∣ ∏ p ∈ m.primeFactors.erase q, p := ⟨u, by nlinarith [hq.pos]⟩
      have hgcd_dvd : q ∣ Nat.gcd q (∏ p ∈ m.primeFactors.erase q, p) :=
        Nat.dvd_gcd dvd_rfl hq_dvd_prod
      rw [hcop_prod] at hgcd_dvd
      exact hq.not_dvd_one hgcd_dvd
    let κ0 : ℕ := m / R
    have hm_eq_R : m = R * κ0 := (Nat.mul_div_cancel' hR_dvd).symm
    have hκ0_pos : 0 < κ0 := Nat.div_pos (Nat.le_of_dvd hm_pos hR_dvd) hR_pos
    have hκ0_odd : Odd κ0 := by
      obtain ⟨s, hs⟩ := hm_odd
      rw [hm_eq_R] at hs
      rcases Nat.even_or_odd κ0 with ⟨u, hu⟩ | hu
      · rw [hu] at hs
        have hmul_eq : R * (u + u) = 2 * (R * u) := by ring
        omega
      · exact hu
    have hcop_2R : Nat.Coprime 2 R := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      have hm2 : 2 ∣ m := h.trans hR_dvd
      obtain ⟨s, hs⟩ := hm_odd
      omega
    have h2R_sf : Squarefree (2 * R) :=
      (Nat.squarefree_mul hcop_2R).mpr ⟨Nat.prime_two.squarefree, hR_sf⟩
    have htot_R_dvd : m.totient / R.totient = κ0 := by
      have h1 : m.totient = R.totient * κ0 := by
        have hpf : R.primeFactors = m.primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors, ne_eq, hR_pos.ne', hm_pos.ne', not_false_eq_true,
            and_true]
          refine ⟨fun ⟨hq, hqR⟩ ↦ ⟨hq, hqR.trans hR_dvd⟩, fun ⟨hq, hqm⟩ ↦ ⟨hq, ?_⟩⟩
          exact Finset.dvd_prod_of_mem id
            (Nat.mem_primeFactors.mpr ⟨hq, hqm, hm_pos.ne'⟩)
        rw [Nat.totient_eq_div_primeFactors_mul m, Nat.totient_eq_div_primeFactors_mul R, hpf]
        have hmul_comm : R / (∏ p ∈ m.primeFactors, p) = 1 := Nat.div_self hR_pos
        rw [hmul_comm, one_mul, mul_comm]
      rw [h1, Nat.mul_div_right _ (Nat.totient_pos.mpr hR_pos)]
    have hκ0_lt : κ0 < 2 * m := by nlinarith
    have hvalκ0 : ((κ0 : ZMod (2 * m))).val = κ0 := ZMod.val_natCast_of_lt hκ0_lt
    have hgcd_κ0 : Nat.gcd κ0 (2 * m) = κ0 := by
      have hdvd : κ0 ∣ 2 * m := ⟨2 * R, by rw [hm_eq_R]; ring⟩
      exact Nat.gcd_eq_left hdvd
    have hdiv_κ0 : 2 * m / κ0 = 2 * R := by
      rw [hm_eq_R, show 2 * (R * κ0) = (2 * R) * κ0 by ring]
      exact Nat.mul_div_left (2 * R) hκ0_pos
    have heig_κ0 : eigenvalue (2 * m) (κ0 : ZMod (2 * m)) =
        ArithmeticFunction.moebius (2 * R) * (κ0 : ℤ) := by
      rw [eigenvalue_eq_holder, hvalκ0, hgcd_κ0, hdiv_κ0, Nat.totient_mul hcop_2R,
        Nat.totient_two, one_mul, htot2m, htot_R_dvd]
    have hκ0_phase := hphase (κ0 : ZMod (2 * m))
    rw [hvalκ0, hκ0_odd.neg_one_pow, mul_neg_one, ← h0] at hκ0_phase
    have hexp_diff : Complex.exp (Complex.I *
        ((t * (((2 * m).totient : ℤ) - eigenvalue (2 * m) (κ0 : ZMod (2 * m)) : ℝ) : ℝ) : ℂ)) =
        -1 := by
      have hdiv :
          Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue (2 * m) (κ0 : ZMod (2 * m)) : ℂ)) /
            Complex.exp (-Complex.I * (t : ℂ) * (eigenvalue (2 * m) 0 : ℂ)) = -1 := by
        rw [hκ0_phase, neg_div_self (Complex.exp_ne_zero _)]
      rw [← Complex.exp_sub] at hdiv
      convert hdiv using 2
      rw [heig0]
      push_cast
      ring
    obtain ⟨j1, hr1⟩ := eq_odd_mul_pi_of_exp_I_mul_eq_neg_one hexp_twice
    obtain ⟨j2, hr2⟩ := eq_odd_mul_pi_of_exp_I_mul_eq_neg_one hexp_diff
    have hcross : (2 * j1 - 1 : ℤ) *
        (((2 * m).totient : ℤ) - eigenvalue (2 * m) (κ0 : ZMod (2 * m))) =
        (2 * j2 - 1 : ℤ) * ((2 * m.totient : ℕ) : ℤ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hR : ((2 * j1 - 1 : ℤ) : ℝ) *
          (((2 * m).totient : ℤ) - eigenvalue (2 * m) (κ0 : ZMod (2 * m)) : ℝ) =
          ((2 * j2 - 1 : ℤ) : ℝ) * ((2 * m.totient : ℕ) : ℝ) := by
        have h1 : t * ((2 * m.totient : ℕ) : ℝ) *
            (((2 * m).totient : ℤ) - eigenvalue (2 * m) (κ0 : ZMod (2 * m)) : ℝ) =
            t * (((2 * m).totient : ℤ) - eigenvalue (2 * m) (κ0 : ZMod (2 * m)) : ℝ) *
              ((2 * m.totient : ℕ) : ℝ) := by ring
        rw [hr1, hr2] at h1
        exact mul_right_cancel₀ hpi (by linear_combination h1)
      exact_mod_cast hR
    obtain ⟨u, hu⟩ := Nat.totient_even (by omega : 2 < m)
    obtain ⟨v, hv⟩ := hκ0_odd
    have hmu_eq : ArithmeticFunction.moebius (2 * R) = 1 ∨
        ArithmeticFunction.moebius (2 * R) = -1 :=
      ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
        (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr h2R_sf)
    rw [htot2m, hu, heig_κ0, hv] at hcross
    push_cast at hcross
    have ha_odd : Odd (2 * j1 - 1 : ℤ) := ⟨j1 - 1, by ring⟩
    have hb_odd : Odd ((2 * u : ℤ) -
        ArithmeticFunction.moebius (2 * R) * (2 * (v : ℤ) + 1)) := by
      rcases hmu_eq with hmu | hmu <;> rw [hmu]
      · exact ⟨u - v - 1, by ring⟩
      · exact ⟨u + v, by ring⟩
    have hab_odd := ha_odd.mul hb_odd
    have hab_even : Even ((2 * j1 - 1 : ℤ) *
        ((2 * u : ℤ) - ArithmeticFunction.moebius (2 * R) * (2 * (v : ℤ) + 1))) :=
      ⟨(2 * j2 - 1) * (2 * u), by linear_combination hcross⟩
    exact (Int.not_even_iff_odd.mpr hab_odd) hab_even

/-- Antipodal perfect state transfer characterization: for even `n ≥ 2`,
`unitaryCayleyGraph n` admits PST between `(0, n / 2)` if and only if `n = 2` or `n = 4`. -/
theorem hasPerfectStateTransfer_antipodal_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) :
    (SimpleGraph.unitaryCayleyGraph n).HasPerfectStateTransfer 0 ((n / 2 : ℕ) : ZMod n) ↔
      n = 2 ∨ n = 4 := by
  obtain ⟨m, hm_eq⟩ := heven
  have hn_eq : n = 2 * m := by omega
  subst hn_eq
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv]
  constructor
  · intro hpst
    have hm1 : 1 ≤ m := by omega
    by_contra hne
    push Not at hne
    have hm3 : 3 ≤ m := by omega
    exact not_pst_antipodal_of_six_le hm3 hpst
  · rintro (h | h)
    · have hm1 : m = 1 := by omega
      subst hm1
      simpa using pst_antipodal_two
    · have hm2 : m = 2 := by omega
      subst hm2
      simpa using pst_antipodal_four

/-- Every vertex of `unitaryCayleyGraph n` (`2 ≤ n`) is periodic with period `2π`. -/
theorem isPeriodicAt_two_pi {n : ℕ} (hn : 2 ≤ n) [NeZero n] (u : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).IsPeriodicAt u (2 * Real.pi) := by
  rw [isPeriodicAt_iff_hamiltonianEvolution]
  refine ⟨by positivity, 1, norm_one, funext fun w ↦ ?_⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply,
    hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_apply hn (2 * Real.pi) w u]
  have hexp (κ : ZMod n) :
      Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (eigenvalue n κ : ℂ)) = 1 := by
    rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (eigenvalue n κ : ℂ) =
        ((-eigenvalue n κ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-eigenvalue n κ)
  have hsum_orth : ∑ κ : ZMod n, ZMod.stdAddChar (κ * (w - u)) =
      if w - u = 0 then (n : ℂ) else 0 := by
    simpa [ZMod.card] using AddChar.sum_mulShift (w - u) (ZMod.isPrimitive_stdAddChar n)
  simp_rw [hexp, one_mul, hsum_orth]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hwu : w = u
  · subst hwu
    simp [hn0]
  · have hsub : w - u ≠ 0 := sub_ne_zero.mpr hwu
    simp [hwu, hsub]

/-- Periodicity at any vertex `u` of `unitaryCayleyGraph n` (`2 ≤ n`) is equivalent to
periodicity at `0` by translation invariance. -/
theorem isPeriodicAt_iff_isPeriodicAt_zero {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    (u : ZMod n) (τ : ℝ) :
    (SimpleGraph.unitaryCayleyGraph n).IsPeriodicAt u τ ↔
      (SimpleGraph.unitaryCayleyGraph n).IsPeriodicAt 0 τ := by
  let G := SimpleGraph.unitaryCayleyGraph n
  rw [G.isPeriodicAt_iff_norm_eq_one, G.isPeriodicAt_iff_norm_eq_one]
  have heq : G.quantumWalk τ u u = G.quantumWalk τ 0 0 := by
    apply star_inj.mp
    rw [← hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk,
      ← hamiltonianEvolution_adjMatrix_apply_eq_star_quantumWalk]
    have ht := hamiltonianEvolution_adjMatrix_unitaryCayleyGraph_translate hn τ 0 0 u
    simpa using ht
  rw [heq]

/-- For `n = 2 * p` (`p` odd prime), `2π` is the minimal positive period of every vertex of
`unitaryCayleyGraph (2 * p)`. -/
theorem minimal_period_two_mul_prime {p : ℕ} [NeZero (2 * p)] (hp : p.Prime) (hp2 : 2 < p)
    (u : ZMod (2 * p)) {τ : ℝ} (hτ : (SimpleGraph.unitaryCayleyGraph (2 * p)).IsPeriodicAt u τ) :
    2 * Real.pi ≤ τ := by
  rw [isPeriodicAt_iff_isPeriodicAt_zero (by omega) u τ,
    isPeriodicAt_iff_hamiltonianEvolution] at hτ
  obtain ⟨hτ_pos, γ, hγ, hmul⟩ := hτ
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  have hphase (κ : ZMod (2 * p)) :
      Complex.exp (-Complex.I * (τ : ℂ) * (eigenvalue (2 * p) κ : ℂ)) = γ := by
    have hdot : (fun x : ZMod (2 * p) ↦ star (fourierVec (2 * p) κ x)) ⬝ᵥ
        (hamiltonianEvolution ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ) τ *ᵥ
          Pi.single 0 1) =
        (fun x : ZMod (2 * p) ↦ star (fourierVec (2 * p) κ x)) ⬝ᵥ (γ • Pi.single 0 1) := by
      rw [hmul]
    have hrhs : (fun x : ZMod (2 * p) ↦ star (fourierVec (2 * p) κ x)) ⬝ᵥ
        (γ • Pi.single 0 1) = γ := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, fourierVec_apply]
      rw [Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact absurd (Finset.mem_univ 0) hmem
    exact (dotProduct_star_fourierVec_hamiltonianEvolution (by omega) τ κ).symm.trans
      (hdot.trans hrhs)
  have hexp_diff (κ₁ κ₂ : ZMod (2 * p)) :
      ∃ m : ℤ, τ * ((eigenvalue (2 * p) κ₁ : ℤ) - (eigenvalue (2 * p) κ₂ : ℤ) : ℝ) =
        (m : ℝ) * (2 * Real.pi) := by
    have hdiv : Complex.exp (((-τ *
        ((eigenvalue (2 * p) κ₁ : ℤ) - (eigenvalue (2 * p) κ₂ : ℤ) : ℝ) : ℝ) : ℂ) *
        Complex.I) = 1 := by
      rw [show (((-τ *
          ((eigenvalue (2 * p) κ₁ : ℤ) - (eigenvalue (2 * p) κ₂ : ℤ) : ℝ) : ℝ) : ℂ) *
          Complex.I) =
          (-Complex.I * (τ : ℂ) * (eigenvalue (2 * p) κ₁ : ℂ)) -
            (-Complex.I * (τ : ℂ) * (eigenvalue (2 * p) κ₂ : ℂ)) by push_cast; ring,
        Complex.exp_sub, hphase κ₁, hphase κ₂, div_self hγ_ne]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
    rw [show (m : ℂ) * (2 * Real.pi * Complex.I) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hm
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero] at him
    refine ⟨-m, ?_⟩
    push_cast
    linarith
  have heig0 : eigenvalue (2 * p) 0 = ((p - 1 : ℕ) : ℤ) := eigenvalue_two_mul_prime_zero hp hp2
  have heig1 : eigenvalue (2 * p) 1 = 1 := by
    apply eigenvalue_two_mul_prime_odd hp hp2
    · rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]; decide
    · rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]; exact hp.not_dvd_one
  have heig2 : eigenvalue (2 * p) 2 = -1 := by
    have hval2 : (2 : ZMod (2 * p)).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (n := 2 * p) (a := 2) (by omega)
    apply eigenvalue_two_mul_prime_even hp hp2
    · rw [hval2]
    · rw [hval2]
      intro hdvd
      have hle := Nat.le_of_dvd two_pos hdvd
      omega
  obtain ⟨m₁, hm₁⟩ := hexp_diff 1 2
  obtain ⟨m₂, hm₂⟩ := hexp_diff 0 2
  rw [heig1, heig2] at hm₁
  rw [heig0, heig2] at hm₂
  obtain ⟨q, hq⟩ := hp.odd_of_ne_two (by omega)
  have hbez : ((-q : ℤ) * m₁ + m₂ : ℤ) * (2 * Real.pi) = τ := by
    have hpR : (p : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
    have hp1R : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.pos, Nat.cast_one]
    push_cast at hm₁ hm₂ ⊢
    rw [hp1R, hpR] at hm₂
    linear_combination (q : ℝ) * hm₁ - hm₂
  have hk_pos : 0 < (-q : ℤ) * m₁ + m₂ := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hkR : (0 : ℝ) < ((-q : ℤ) * m₁ + m₂ : ℤ) := by nlinarith
    exact Int.cast_pos.mp hkR
  have hk_ge : (1 : ℝ) ≤ ((-q : ℤ) * m₁ + m₂ : ℤ) := by
    exact_mod_cast (by omega : 1 ≤ -q * m₁ + m₂)
  have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  calc
    2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
    _ ≤ ((-q : ℤ) * m₁ + m₂ : ℤ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hk_ge h2pi_nonneg
    _ = τ := hbez

/-- At `t = 2π` (the end of one full period `p t^*`), QFR fails in `X_{2p}` (`p` odd prime)
since `β(2π) = 0`. -/
theorem not_hasFractionalRevivalAt_two_mul_prime_two_pi {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    ¬ HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
      0 (p : ZMod (2 * p)) (2 * Real.pi) := by
  rw [hasFractionalRevivalAt_two_mul_prime_iff hp hp2]
  rintro ⟨k, hk_pos, hpk, ht⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hkp : (k : ℝ) = p := by
    have h1 : (2 * Real.pi : ℝ) * ((k : ℝ) / p) = (2 * Real.pi : ℝ) * 1 := by
      linear_combination -ht
    have h2 : (k : ℝ) / p = 1 := mul_left_cancel₀ hpi h1
    exact (div_eq_one_iff_eq hpR).mp h2
  have hk_eq : k = p := Nat.cast_injective hkp
  exact hpk ⟨1, by omega⟩

/-- Within one full period `0 < t ≤ 2π`, QFR between `(0, p)` in `X_{2p}` (`p` odd prime) occurs
at `t` if and only if `t = k * (2π / p)` for some `k ∈ Finset.Icc 1 (p - 1)` (precisely `p - 1`
times per period). -/
theorem revival_times_in_period_two_mul_prime {p : ℕ} [NeZero (2 * p)] (hp : p.Prime) (hp2 : 2 < p)
    {t : ℝ} (ht_le : t ≤ 2 * Real.pi) :
    HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        0 (p : ZMod (2 * p)) t ↔
      ∃ k ∈ Finset.Icc 1 (p - 1), t = (k : ℝ) * (2 * Real.pi / p) := by
  rw [hasFractionalRevivalAt_two_mul_prime_iff hp hp2]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · rintro ⟨k, hk_pos, hpk, rfl⟩
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hk_le_p : k ≤ p := by
      have hdiv : (k : ℝ) / p ≤ 1 := by
        have h1 : (2 * Real.pi : ℝ) * ((k : ℝ) / p) ≤ (2 * Real.pi : ℝ) * 1 := by
          linear_combination ht_le
        exact le_of_mul_le_mul_left h1 h2pi
      have hkR : (k : ℝ) ≤ p := (div_le_one (by positivity)).mp hdiv
      exact Nat.cast_le.mp hkR
    have hne : k ≠ p := fun h ↦ hpk ⟨1, by omega⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩, rfl⟩
  · rintro ⟨k, hk_mem, rfl⟩
    rw [Finset.mem_Icc] at hk_mem
    refine ⟨k, hk_mem.1, ?_, rfl⟩
    intro hdvd
    have hle := Nat.le_of_dvd hk_mem.1 hdvd
    omega

/-- Exact set of QFR times in one full period `(0, 2π]` between `(0, p)` in `X_{2p}` (`p` odd
prime). -/
theorem setOf_revival_times_in_period_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    {t : ℝ | t ≤ 2 * Real.pi ∧
      HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        0 (p : ZMod (2 * p)) t} =
      ((Finset.Icc 1 (p - 1)).image (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi / p)) : Set ℝ) := by
  ext t
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨ht_le, hrev⟩
    obtain ⟨k, hk, htk⟩ := (revival_times_in_period_two_mul_prime hp hp2 ht_le).mp hrev
    exact ⟨k, hk, htk.symm⟩
  · rintro ⟨k, hk, rfl⟩
    have h2pi : 0 ≤ 2 * Real.pi / p := by positivity
    have hk_le : (k : ℝ) ≤ p := by
      have hk' : k ≤ p - 1 := (Finset.mem_Icc.mp hk).2
      exact_mod_cast (by omega : k ≤ p)
    have ht_le : (k : ℝ) * (2 * Real.pi / p) ≤ 2 * Real.pi := by
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      calc
        (k : ℝ) * (2 * Real.pi / p) ≤ (p : ℝ) * (2 * Real.pi / p) :=
          mul_le_mul_of_nonneg_right hk_le h2pi
        _ = 2 * Real.pi := by field_simp [hpR]
    exact ⟨ht_le, (revival_times_in_period_two_mul_prime hp hp2 ht_le).mpr ⟨k, hk, rfl⟩⟩

/-- In `(0, 2π]`, there are exactly `p - 1` QFR times `k * (2π / p)` (`1 ≤ k ≤ p - 1`) for
`n = 2p` (`p` odd prime). -/
theorem card_revival_times_in_period_two_mul_prime {p : ℕ} (hp2 : 2 < p) :
    ((Finset.Icc 1 (p - 1)).image (fun k : ℕ ↦ (k : ℝ) * (2 * Real.pi / p))).card =
      p - 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpi : (2 * Real.pi / p : ℝ) ≠ 0 := by positivity
  rw [Finset.card_image_of_injective _ (fun a b h ↦
    Nat.cast_injective (mul_right_cancel₀ hpi h))]
  simp only [Nat.card_Icc]
  omega

/-- Exact count (`Set.ncard`) of QFR times in `(0, 2π]` between `(0, p)` in `X_{2p}` (`p` odd
prime): `p - 1`. -/
theorem ncard_revival_times_in_period_two_mul_prime {p : ℕ} [NeZero (2 * p)]
    (hp : p.Prime) (hp2 : 2 < p) :
    ({t : ℝ | t ≤ 2 * Real.pi ∧
      HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph (2 * p)).adjMatrix ℂ)
        0 (p : ZMod (2 * p)) t}).ncard = p - 1 := by
  rw [setOf_revival_times_in_period_two_mul_prime hp hp2, Set.ncard_coe_finset,
    card_revival_times_in_period_two_mul_prime hp2]

/-- Counterexample at `p = 3` (`n = 6`) to the source claim of `p` revivals per period `[0, 2π]`:
QFR fails at `3 * (2π / 3) = 2π`, and the set of QFR times in `(0, 2π]` has cardinality
`2 = 3 - 1 ≠ 3`. -/
theorem erratum_prop002pst_counterexample_six :
    ¬ HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        0 3 (3 * (2 * Real.pi / 3)) ∧
    ({t : ℝ | t ≤ 2 * Real.pi ∧
      HasFractionalRevivalAt ((SimpleGraph.unitaryCayleyGraph 6).adjMatrix ℂ)
        0 3 t}).ncard = 2 := by
  have hp : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  refine ⟨?_, ?_⟩
  · simpa [show 3 * (2 * Real.pi / 3) = 2 * Real.pi by ring] using
      not_hasFractionalRevivalAt_two_mul_prime_two_pi hp hp2
  · simpa using ncard_revival_times_in_period_two_mul_prime hp hp2

end PSTAndPeriodicity

end Papers.arxiv_2605_13645
