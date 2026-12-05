module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alison Gray, Pransu Patel, and Isaiah Young,
"The cycle C_9 does not admit uniform mixing", arXiv:2607.28345 (v1),
https://arxiv.org/abs/2607.28345. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_28345.FourierSpectrum
public import Papers.arxiv_2607_28345.SabetiIdeals

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Papers.arxiv_2607_28345.CubicIrrationality

/-!
# Non-Existence of Uniform Mixing on the Cycle `C₉`

This module completes the proof under standard Lean axioms that the continuous-time quantum walk
on the `9`-cycle `cycleGraph 9` does not exhibit uniform mixing at any time `t : ℝ`.

Combining Mullin's complex-Hadamard / Type-II scaling reduction, the spectral flatness reduction
on `cycleGraph 9`, Sabeti's two-dimensional cyclic `9`-root ideal symmetry reduction, the Fourier
representer-polynomial evaluations at modes `k = 0, 3, 1, 2`, and the cubic irrationality of
`√3 sin(π / 9)`:

1. We link the primitive ninth root of unity `Complex.ninthRootUnity` (`ζ = exp(2πi / 9)`) to the
   primitive cube root of unity `Complex.cubeRootUnity` (`ω = exp(2πi / 3)`) via `ζ ^ 3 = ω` and
   `ζ ^ 6 = ω ^ 2`.
2. Assuming `(cycleGraph 9).HasUniformMixingAt t`, we show that
   `(3 : ℂ) • (cycleGraph 9).quantumWalk t` is both complex Hadamard and Type-II, and that the
   consecutive ratios of its normalized first row form a cyclic `9`-root lying in the affine zero
   locus of one of Sabeti's six two-dimensional cyclic `9`-root ideals (`idx = 5` for `C_2^{9,6}`
   or `idx = 2` for `C_2^{9,3}`).
3. Conversely, from `(cycleGraph 9).HasUniformMixingAt t` and membership of the normalized
   consecutive-ratio vector in any `MvPolynomial.InSabetiZeroLocus idx`, symmetry of
   `quantumWalk` reduces the normalized first row to the two conjugate Sabeti templates; matching
   Fourier eigenvalues at `k = 0` and `k = 3` forces `exp(3 i t) = 1`, while the ratio of modes
   `k = 1` and `k = 2` yields an integer linear relation for `2 √3 sin(π / 9)` contradicting its
   irrationality.
4. Chaining these two steps establishes `not_hasUniformMixingAt_cycleGraph_nine` and
   `not_hasUniformMixing_cycleGraph_nine`.

## Main declarations

- **Root-of-unity compatibility (`namespace Complex`)**:
  `Complex.ninthRootUnity_pow_three_eq_cubeRootUnity`,
  `Complex.ninthRootUnity_pow_six_eq_cubeRootUnity_sq`.
- **Hadamard / Type-II scaling & Sabeti zero-locus reduction (`namespace SimpleGraph`)**:
  `SimpleGraph.isHadamard_and_isTypeII_three_smul_quantumWalk_cycleGraph_nine`,
  `SimpleGraph.exists_inSabetiZeroLocus_of_hasUniformMixingAt_cycleGraph_nine`,
  `SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine_of_inSabetiZeroLocus`.
- **Non-existence of uniform mixing on `C₉` (`namespace SimpleGraph`)**:
  `SimpleGraph.not_hasUniformMixingAt_cycleGraph_nine`,
  `SimpleGraph.not_hasUniformMixing_cycleGraph_nine`.

## Source correspondence

Corresponds to the main theorem and proof in Section 2 (lines 190–326) of
`The_cycle_C9_does_not_admit_uniform_mixing.tex`
(`arXiv:2607.28345v1`).
-/

public section

namespace Papers.arxiv_2607_28345

/-! ### 1. Compatibility Between Ninth and Cube Roots of Unity -/

namespace Complex

/-- Raising the primitive ninth root of unity $\zeta = \exp(2\pi i / 9)$ to the third power recovers
the primitive third root of unity $\omega = \exp(2\pi i / 3)$. -/
theorem ninthRootUnity_pow_three_eq_cubeRootUnity :
    Complex.ninthRootUnity ^ 3 = Complex.cubeRootUnity :=
  ninthRootUnity_pow_three_eq_exp.trans cubeRootUnity_def.symm

/-- Raising the primitive ninth root of unity $\zeta = \exp(2\pi i / 9)$ to the sixth power yields
$\omega^2$, the square of `Complex.cubeRootUnity`. -/
theorem ninthRootUnity_pow_six_eq_cubeRootUnity_sq :
    Complex.ninthRootUnity ^ 6 = Complex.cubeRootUnity ^ 2 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, ninthRootUnity_pow_three_eq_cubeRootUnity]

end Complex

/-! ### 2. Sabeti Zero-Locus Reduction and Non-Existence of Uniform Mixing on `C₉` -/

namespace SimpleGraph

private lemma three_smul_quantumWalk_cycleGraph_nine_eq_rowCirculant (t : ℝ) :
    (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t =
      Matrix.rowCirculant
        (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j) := by
  conv_lhs => rw [quantumWalk_cycleGraph_nine_eq_rowCirculant t, ← Matrix.rowCirculant_smul]
  rfl

/-- If `cycleGraph 9` exhibits uniform mixing at time `t`, then
`(3 : ℂ) • (cycleGraph 9).quantumWalk t` is both a complex Hadamard matrix and a Type-II matrix. -/
theorem isHadamard_and_isTypeII_three_smul_quantumWalk_cycleGraph_nine {t : ℝ}
    (hmix : (_root_.SimpleGraph.cycleGraph 9).HasUniformMixingAt t) :
    ((3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t).IsHadamard ∧
      ((3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t).IsTypeII := by
  have hsqrt : (Real.sqrt (Fintype.card (Fin 9) : ℝ) : ℂ) = 3 := by
    rw [Fintype.card_fin, show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_cast
  have hHad : ((3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t).IsHadamard := by
    simpa only [hsqrt] using hmix.isHadamard_sqrt_smul
  exact ⟨hHad, hHad.isTypeII⟩

/-- If `cycleGraph 9` exhibits uniform mixing at time `t`, then the consecutive-ratio vector of the
normalized first row of `3 • (cycleGraph 9).quantumWalk t` is a cyclic `9`-root belonging to the
affine zero locus `MvPolynomial.InSabetiZeroLocus idx` of one of Sabeti's six two-dimensional
cyclic `9`-root ideals. -/
theorem exists_inSabetiZeroLocus_of_hasUniformMixingAt_cycleGraph_nine {t : ℝ}
    (hmix : (_root_.SimpleGraph.cycleGraph 9).HasUniformMixingAt t) :
    Matrix.IsCyclicRoot 9
        (Matrix.consecutiveRatio
          (Matrix.normalizedRow
            (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j))) ∧
      ∃ idx : Fin 6,
        MvPolynomial.InSabetiZeroLocus idx
          (Matrix.consecutiveRatio
            (Matrix.normalizedRow
              (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j))) := by
  have hHad_row :
      (Matrix.rowCirculant
        (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j)).IsHadamard := by
    rw [← three_smul_quantumWalk_cycleGraph_nine_eq_rowCirculant t]
    exact (isHadamard_and_isTypeII_three_smul_quantumWalk_cycleGraph_nine hmix).1
  refine ⟨Matrix.isCyclicRoot_of_isHadamard_rowCirculant hHad_row, ?_⟩
  obtain ⟨u, hu_norm, hrow | hrow⟩ := normalizedRow_quantumWalk_cycleGraph_nine_cases hmix
  · have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    rw [hrow, Complex.ninthRootUnity_pow_six_eq_cubeRootUnity_sq,
      Complex.ninthRootUnity_pow_three_eq_cubeRootUnity]
    exact ⟨5, Matrix.inSabetiZeroLocus_five_of_firstRow hu⟩
  · have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    rw [hrow, Complex.ninthRootUnity_pow_three_eq_cubeRootUnity,
      Complex.ninthRootUnity_pow_six_eq_cubeRootUnity_sq]
    exact ⟨2, Matrix.inSabetiZeroLocus_two_of_firstRow hu⟩

private lemma exp_three_mul_I_eq_one_of_eval_one_and_pow_three {t : ℝ} {α : ℂ}
    {a : Fin 9 → ℂ}
    (hsmul :
      (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t = α • Matrix.rowCirculant a)
    (h0_eval : (Matrix.circulantPoly a).eval 1 = 3)
    (h3_eval : (Matrix.circulantPoly a).eval (Complex.ninthRootUnity ^ 3) = 3) :
    Complex.exp (3 * Complex.I * (t : ℂ)) = 1 := by
  have h0 := three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly hsmul 0
  have h3 := three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly hsmul 3
  simp only [Fin.val_zero, pow_zero, cycleNineEigenvalue_zero, Complex.ofReal_ofNat,
    h0_eval] at h0
  rw [show ((3 : Fin 9) : ℕ) = 3 from rfl, cycleNineEigenvalue_three, Complex.ofReal_neg,
    Complex.ofReal_one, h3_eval] at h3
  have hexp_eq :
      Complex.exp (Complex.I * (t : ℂ) * 2) = Complex.exp (Complex.I * (t : ℂ) * (-1)) := by
    have hdiff :
        (3 : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * 2) -
            Complex.exp (Complex.I * (t : ℂ) * (-1))) = 0 := by
      linear_combination h0 - h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))
  calc
    Complex.exp (3 * Complex.I * (t : ℂ))
        = Complex.exp (Complex.I * (t : ℂ) * 2) * Complex.exp (Complex.I * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
    _ = Complex.exp (Complex.I * (t : ℂ) * (-1)) * Complex.exp (Complex.I * (t : ℂ)) := by
          rw [hexp_eq]
    _ = Complex.exp 0 := by rw [← Complex.exp_add]; congr 1; ring
    _ = 1 := Complex.exp_zero

private lemma exp_eigenvalue_one_sub_two_mul_eval_sq {t : ℝ} {α : ℂ} {a : Fin 9 → ℂ}
    (hsmul :
      (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t = α • Matrix.rowCirculant a) :
    Complex.exp
        (Complex.I * (t : ℂ) *
          ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ))) *
      (α * (Matrix.circulantPoly a).eval (Complex.ninthRootUnity ^ 2)) =
      α * (Matrix.circulantPoly a).eval Complex.ninthRootUnity := by
  have h1 := three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly hsmul 1
  have h2 := three_mul_exp_eigenvalue_eq_mul_eval_circulantPoly hsmul 2
  rw [show ((1 : Fin 9) : ℕ) = 1 from rfl, pow_one] at h1
  rw [show ((2 : Fin 9) : ℕ) = 2 from rfl] at h2
  rw [← h2, ← h1, mul_left_comm _ (3 : ℂ), ← Complex.exp_add]
  congr 2
  ring

private lemma phase_contradiction_of_exp_three_and_gap {t : ℝ} {r : ℤ}
    (hr : ¬ (3 : ℤ) ∣ r)
    (hexp3 : Complex.exp (3 * Complex.I * (t : ℂ)) = 1)
    (hgap :
      Complex.exp
          (Complex.I * (t : ℂ) *
            ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ))) =
        Complex.exp (2 * (r : ℂ) * Real.pi * Complex.I / 3)) :
    False := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp3
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hgap
  have hdiff :
      ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ)) =
        ((2 * Real.sqrt 3 * Real.sin (Real.pi / 9) : ℝ) : ℂ) := by
    exact_mod_cast cycleNineEigenvalue_one_sub_two
  rw [hdiff] at hm
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul :
      ((n : ℂ) * ((2 * Real.sqrt 3 * Real.sin (Real.pi / 9) : ℝ) : ℂ) -
          ((r : ℂ) + 3 * (m : ℂ))) *
        (2 * Real.pi * Complex.I) = 0 := by
    linear_combination
      3 * hm - ((2 * Real.sqrt 3 * Real.sin (Real.pi / 9) : ℝ) : ℂ) * hn
  have hzero :
      (n : ℂ) * ((2 * Real.sqrt 3 * Real.sin (Real.pi / 9) : ℝ) : ℂ) -
          ((r : ℂ) + 3 * (m : ℂ)) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right h2piI
  have hreal :
      (n : ℝ) * (2 * Real.sqrt 3 * Real.sin (Real.pi / 9)) = (r : ℝ) + 3 * (m : ℝ) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_ofNat] using sub_eq_zero.mp hzero
  exact Real.not_exists_int_mul_two_sqrt_three_sin_pi_div_nine_eq_of_not_dvd hr ⟨n, m, hreal⟩

/-- No time `t : ℝ` at which `cycleGraph 9` exhibits uniform mixing can have its normalized
consecutive-ratio vector lying in any of Sabeti's six two-dimensional cyclic `9`-root zero loci. -/
theorem not_hasUniformMixingAt_cycleGraph_nine_of_inSabetiZeroLocus {t : ℝ}
    (hmix : (_root_.SimpleGraph.cycleGraph 9).HasUniformMixingAt t) {idx : Fin 6}
    (hsab : MvPolynomial.InSabetiZeroLocus idx
      (Matrix.consecutiveRatio
        (Matrix.normalizedRow
          (fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j)))) :
    False := by
  let r : Fin 9 → ℂ :=
    fun j : Fin 9 ↦ 3 * (_root_.SimpleGraph.cycleGraph 9).quantumWalk t 0 j
  let a : Fin 9 → ℂ := Matrix.normalizedRow r
  let z : Fin 9 → ℂ := Matrix.consecutiveRatio a
  have hrc :
      (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t = Matrix.rowCirculant r :=
    three_smul_quantumWalk_cycleGraph_nine_eq_rowCirculant t
  have hHad : (Matrix.rowCirculant r).IsHadamard := by
    rw [← hrc]
    exact (isHadamard_and_isTypeII_three_smul_quantumWalk_cycleGraph_nine hmix).1
  have hr0 : r 0 ≠ 0 := Matrix.row_zero_ne_zero_of_isHadamard_rowCirculant hHad
  have hsmul :
      (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t = r 0 • Matrix.rowCirculant a :=
    hrc.trans (Matrix.rowCirculant_eq_smul_normalizedRow hr0)
  have hcf : Matrix.cyclicRootFirstRow z = a :=
    Matrix.cyclicRootFirstRow_consecutiveRatio_normalizedRow hHad
  have hsym_z : (Matrix.rowCirculant (Matrix.cyclicRootFirstRow z)).IsSymm := by
    have hsym_r : (Matrix.rowCirculant r).IsSymm := by
      rw [← hrc]
      change _root_.Matrix.transpose
          ((3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t) =
        (3 : ℂ) • (_root_.SimpleGraph.cycleGraph 9).quantumWalk t
      rw [Matrix.transpose_smul, (_root_.SimpleGraph.cycleGraph 9).quantumWalk_transpose]
    have ha_rc : Matrix.rowCirculant a = (r 0)⁻¹ • Matrix.rowCirculant r := by
      rw [Matrix.rowCirculant_eq_smul_normalizedRow hr0, inv_smul_smul₀ hr0]
    rw [hcf, ha_rc]
    change _root_.Matrix.transpose ((r 0)⁻¹ • Matrix.rowCirculant r) =
      (r 0)⁻¹ • Matrix.rowCirculant r
    rw [Matrix.transpose_smul, hsym_r.eq]
  obtain ⟨hu, hrow | hrow⟩ :=
    Matrix.cyclicRootFirstRow_eq_of_inSabetiZeroLocus_of_isSymm hsab hsym_z
  · rw [hcf, ← Complex.ninthRootUnity_pow_six_eq_cubeRootUnity_sq,
      ← Complex.ninthRootUnity_pow_three_eq_cubeRootUnity] at hrow
    have hexp3 : Complex.exp (3 * Complex.I * (t : ℂ)) = 1 :=
      exp_three_mul_I_eq_one_of_eval_one_and_pow_three hsmul
        (by rw [hrow]; exact eval_circulantPoly_cycleNineRow_six_three_one (z 0))
        (by rw [hrow]; exact eval_circulantPoly_cycleNineRow_six_three_pow_three (z 0))
    have h12 := exp_eigenvalue_one_sub_two_mul_eval_sq hsmul
    rw [hrow, eval_circulantPoly_cycleNineRow_six_three_sq,
      eval_circulantPoly_cycleNineRow_six_three_ninthRootUnity] at h12
    have hc_ne : 3 * r 0 * z 0 * Complex.ninthRootUnity ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr0) hu)
        (pow_ne_zero 2 Complex.ninthRootUnity_ne_zero)
    have hfac :
        (3 * r 0 * z 0 * Complex.ninthRootUnity ^ 2) *
          (Complex.exp
              (Complex.I * (t : ℂ) *
                ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ))) -
            Complex.ninthRootUnity ^ 6) = 0 := by
      linear_combination h12
    have hgap :
        Complex.exp
            (Complex.I * (t : ℂ) *
              ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ))) =
          Complex.exp (2 * ((2 : ℤ) : ℂ) * Real.pi * Complex.I / 3) := by
      calc
        Complex.exp
            (Complex.I * (t : ℂ) *
              ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ)))
            = Complex.ninthRootUnity ^ 6 :=
              sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc_ne)
        _ = Complex.exp (4 * Real.pi * Complex.I / 3) := Complex.ninthRootUnity_pow_six_eq_exp
        _ = Complex.exp (2 * ((2 : ℤ) : ℂ) * Real.pi * Complex.I / 3) := by
              congr 1; push_cast; ring
    exact phase_contradiction_of_exp_three_and_gap (by omega) hexp3 hgap
  · rw [hcf, ← Complex.ninthRootUnity_pow_six_eq_cubeRootUnity_sq,
      ← Complex.ninthRootUnity_pow_three_eq_cubeRootUnity] at hrow
    have hexp3 : Complex.exp (3 * Complex.I * (t : ℂ)) = 1 :=
      exp_three_mul_I_eq_one_of_eval_one_and_pow_three hsmul
        (by rw [hrow]; exact eval_circulantPoly_cycleNineRow_three_six_one (z 0))
        (by rw [hrow]; exact eval_circulantPoly_cycleNineRow_three_six_pow_three (z 0))
    have h12 := exp_eigenvalue_one_sub_two_mul_eval_sq hsmul
    rw [hrow, eval_circulantPoly_cycleNineRow_three_six_sq,
      eval_circulantPoly_cycleNineRow_three_six_ninthRootUnity] at h12
    have hc_ne : 3 * r 0 * z 0 * Complex.ninthRootUnity ^ 7 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr0) hu)
        (pow_ne_zero 7 Complex.ninthRootUnity_ne_zero)
    have hfac :
        (3 * r 0 * z 0 * Complex.ninthRootUnity ^ 7) *
          (Complex.exp
              (Complex.I * (t : ℂ) *
                ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ))) -
            Complex.ninthRootUnity ^ 3) = 0 := by
      linear_combination
        h12 - 3 * r 0 * z 0 * Complex.ninthRootUnity * Complex.ninthRootUnity_pow_nine
    have hgap :
        Complex.exp
            (Complex.I * (t : ℂ) *
              ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ))) =
          Complex.exp (2 * ((1 : ℤ) : ℂ) * Real.pi * Complex.I / 3) := by
      calc
        Complex.exp
            (Complex.I * (t : ℂ) *
              ((cycleNineEigenvalue 1 : ℂ) - (cycleNineEigenvalue 2 : ℂ)))
            = Complex.ninthRootUnity ^ 3 :=
              sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc_ne)
        _ = Complex.exp (2 * Real.pi * Complex.I / 3) := Complex.ninthRootUnity_pow_three_eq_exp
        _ = Complex.exp (2 * ((1 : ℤ) : ℂ) * Real.pi * Complex.I / 3) := by
              congr 1; push_cast; ring
    exact phase_contradiction_of_exp_three_and_gap (by omega) hexp3 hgap

/-- The `9`-cycle `cycleGraph 9` does not exhibit uniform mixing at any time `t : ℝ`. -/
theorem not_hasUniformMixingAt_cycleGraph_nine (t : ℝ) :
    ¬ (_root_.SimpleGraph.cycleGraph 9).HasUniformMixingAt t := by
  intro hmix
  obtain ⟨_, idx, hsab⟩ := exists_inSabetiZeroLocus_of_hasUniformMixingAt_cycleGraph_nine hmix
  exact not_hasUniformMixingAt_cycleGraph_nine_of_inSabetiZeroLocus hmix hsab

/-- The `9`-cycle `cycleGraph 9` does not admit uniform mixing. -/
theorem not_hasUniformMixing_cycleGraph_nine :
    ¬ (_root_.SimpleGraph.cycleGraph 9).HasUniformMixing := by
  rw [(_root_.SimpleGraph.cycleGraph 9).hasUniformMixing_iff]
  rintro ⟨t, ht⟩
  exact not_hasUniformMixingAt_cycleGraph_nine t ht

end SimpleGraph

end Papers.arxiv_2607_28345
