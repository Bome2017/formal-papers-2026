module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Dios Pont, Lukas Liehr,
   Mitchell A. Taylor, "Cantor measures with odd base do not admit Fourier frames",
   arXiv:2607.08656, https://arxiv.org/abs/2607.08656. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08656/README.md.
-/

public import Papers.arxiv_2607_08656.HaarSampling

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Nonexistence of Fourier Frames for Odd-Base Cantor Measures

Formalization of Section 4 (`\label{prop:test-polynomials}` eq. `\label{eq:F-product}`, the
contradiction argument in Proof of Theorem `\label{thm:no-frame}` eqs. `\label{eq:cos2-lower}`,
`\label{eq:pn-upper}`, `\label{eq:cos4-lower}`, `\label{eq:X-lower}`, `\label{eq:X-domination}`,
`\label{eq:F-summable}`, `\label{eq:X-vanishing}`), Section 1 Theorem `\label{thm:no-frame}`, and
Section 5 Theorem `NoFourierFrameExists` for `arXiv:2607.08656`.

## Main declarations

- **Product formula for `fourierCantorMeasureModSq`**:
  - `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasureModSq_eq_prod`:
    `F(λ) = F(t) * cos^2(2π t) * cos^2(π z) * ∏ r ∈ Icc 1 (n - 2), cos^2(π b^r z)` for `n ≥ 2`
    with `t = λ / b^n` and `z = cantorPhase b n λ`.
- **Sampling lower bounds & Cauchy–Schwarz (`samplingMeasure`)**:
  - `Papers.arxiv_2607_08656.CantorFourier.integral_cosSqPi_mul_norm_testPoly_sq_ge`:
    `A / 2 ≤ ∫ cos^2(π z) ‖p_n(z)‖^2 dσ_n`.
  - `Papers.arxiv_2607_08656.CantorFourier.integral_norm_testPoly_sq_le`:
    `∫ ‖p_n(z)‖^2 dσ_n ≤ B`.
  - `Papers.arxiv_2607_08656.CantorFourier.integral_cosSqPi_sq_mul_norm_testPoly_sq_ge`:
    `A^2 / (4 B) ≤ ∫ cos^4(π z) ‖p_n(z)‖^2 dσ_n`.
- **Contradiction summands & dominated convergence**:
  - `Papers.arxiv_2607_08656.CantorFourier.contradictionTerm` (`X_n(λ)`),
    `Papers.arxiv_2607_08656.CantorFourier.tsum_contradictionTerm_ge`,
    `Papers.arxiv_2607_08656.CantorFourier.contradictionTerm_nonneg`,
    `Papers.arxiv_2607_08656.CantorFourier.contradictionTerm_le_fourierCantorMeasureModSq`,
    `Papers.arxiv_2607_08656.CantorFourier.tendsto_contradictionTerm_zero`,
    `Papers.arxiv_2607_08656.CantorFourier.summable_fourierCantorMeasureModSq_of_isHilbertFrame`,
    `Papers.arxiv_2607_08656.CantorFourier.tendsto_tsum_contradictionTerm_zero`.
- **Main nonexistence theorems & $b = 3$ specialization**:
  - `Papers.arxiv_2607_08656.CantorFourier.not_isHilbertFrame_expWaveLp`,
    `Papers.arxiv_2607_08656.CantorFourier.not_isFrame_expWaveLp`,
    `Papers.arxiv_2607_08656.CantorFourier.not_isFrame_of_isExpFamily`,
    `Papers.arxiv_2607_08656.CantorFourier.noFourierFrameExists`,
    `Papers.arxiv_2607_08656.CantorFourier.not_isFourierFrame_cantorMeasure`,
    `Papers.arxiv_2607_08656.CantorFourier.not_isFourierFrame_cantorStieltjes`.

## Source correspondence

From `paper.tex`:
- Section 4, Proposition 4.1(3) (`\label{prop:test-polynomials}`, `\label{eq:F-product}`,
  lines 645–651, 690–699):
  `Papers.arxiv_2607_08656.CantorFourier.fourierCantorMeasureModSq_eq_prod`.
- Section 4, Proof of Theorem `\label{thm:no-frame}` (lines 703–823):
  - `\label{eq:cos2-lower}`:
    `Papers.arxiv_2607_08656.CantorFourier.integral_cosSqPi_mul_norm_testPoly_sq_ge`.
  - `\label{eq:pn-upper}`: `Papers.arxiv_2607_08656.CantorFourier.integral_norm_testPoly_sq_le`.
  - `\label{eq:cos4-lower}`:
    `Papers.arxiv_2607_08656.CantorFourier.integral_cosSqPi_sq_mul_norm_testPoly_sq_ge`.
  - `\label{eq:X-lower}`: `Papers.arxiv_2607_08656.CantorFourier.tsum_contradictionTerm_ge`.
  - `\label{eq:X-domination}`: `Papers.arxiv_2607_08656.CantorFourier.contradictionTerm_nonneg`,
    `Papers.arxiv_2607_08656.CantorFourier.contradictionTerm_le_fourierCantorMeasureModSq`.
  - `\label{eq:F-summable}`:
    `Papers.arxiv_2607_08656.CantorFourier.summable_fourierCantorMeasureModSq_of_isHilbertFrame`.
  - `\label{eq:X-vanishing}`:
    `Papers.arxiv_2607_08656.CantorFourier.tendsto_contradictionTerm_zero`,
    `Papers.arxiv_2607_08656.CantorFourier.tendsto_tsum_contradictionTerm_zero`.
- Section 1, Theorem 1.1 (`\label{thm:no-frame}`, lines 141–143):
  `Papers.arxiv_2607_08656.CantorFourier.not_isFourierFrame_cantorMeasure`,
  `Papers.arxiv_2607_08656.CantorFourier.not_isFourierFrame_cantorStieltjes`.
- Section 5, `NoFourierFrameExists` (lines 850–855):
  `Papers.arxiv_2607_08656.CantorFourier.noFourierFrameExists`,
  `Papers.arxiv_2607_08656.CantorFourier.not_isFrame_of_isExpFamily`,
  `Papers.arxiv_2607_08656.CantorFourier.not_isFrame_expWaveLp`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2607_08656.CantorFourier

section ProductFormula

private lemma fourierCantorMeasureModSq_iter {b : ℝ} (hb : 1 < b) (n : ℕ) (t : ℝ) :
    fourierCantorMeasureModSq b (b ^ n * t) =
      fourierCantorMeasureModSq b t *
        ∏ r ∈ Finset.range n, Real.cos (2 * Real.pi * b ^ r * t) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, fourierCantorMeasureModSq_mul hb, ih, Finset.prod_range_succ,
        ← mul_assoc (2 * Real.pi)]
      ring

private lemma cosSqPi_nsmul_cantorPhase {b : ℕ} (hb : 1 < b) (n : ℕ)
    (lam : ℝ) (k : ℕ) :
    cosSqPi ((b ^ k : ℕ) • cantorPhase (b : ℝ) n lam) =
      Real.cos (2 * Real.pi * (b : ℝ) ^ (k + 1) * (lam / (b : ℝ) ^ n)) ^ 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (zero_lt_one.trans hb)
  have hb0 : (b : ℝ) ≠ 0 := hbR.ne'
  have hpow0 : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb0
  rw [cantorPhase_def, ← AddCircle.coe_nsmul, cosSqPi_coe]
  congr 2
  rw [nsmul_eq_mul]
  push_cast
  field_simp [hpow0]
  ring

/-- Product formula for `fourierCantorMeasureModSq`: for `1 < b`, `2 ≤ n`, and `lam : ℝ`,
putting `t = lam / b ^ n` and `z = cantorPhase b n lam`, we have
`F(λ) = F(t) * cos^2(2π t) * cos^2(π z) * ∏ r ∈ Icc 1 (n - 2), cos^2(π b^r z)`. -/
theorem fourierCantorMeasureModSq_eq_prod {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) (lam : ℝ) :
    let t : ℝ := lam / (b : ℝ) ^ n
    let z : AddCircle (1 : ℝ) := cantorPhase (b : ℝ) n lam
    fourierCantorMeasureModSq (b : ℝ) lam =
      fourierCantorMeasureModSq (b : ℝ) t * Real.cos (2 * Real.pi * t) ^ 2 * cosSqPi z *
        ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) := by
  intro t z
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := (zero_lt_one.trans hbR).ne'
  have hpow0 : (b : ℝ) ^ n ≠ 0 := pow_ne_zero n hb0
  have hlam : lam = (b : ℝ) ^ n * t := by
    dsimp [t]
    field_simp [hpow0]
  have hiter : fourierCantorMeasureModSq (b : ℝ) lam =
      fourierCantorMeasureModSq (b : ℝ) t *
        ∏ r ∈ Finset.range n, Real.cos (2 * Real.pi * (b : ℝ) ^ r * t) ^ 2 := by
    conv_lhs => rw [hlam]
    exact fourierCantorMeasureModSq_iter hbR n t
  rw [hiter]
  have hsplit :
      ∏ r ∈ Finset.range n, Real.cos (2 * Real.pi * (b : ℝ) ^ r * t) ^ 2 =
        Real.cos (2 * Real.pi * t) ^ 2 * cosSqPi z *
          ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) := by
    have hr0 :
        ∏ r ∈ Finset.range n, Real.cos (2 * Real.pi * (b : ℝ) ^ r * t) ^ 2 =
          Real.cos (2 * Real.pi * t) ^ 2 *
            ∏ r ∈ Finset.range (n - 1),
              Real.cos (2 * Real.pi * (b : ℝ) ^ (r + 1) * t) ^ 2 := by
      have hne : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hne, Finset.prod_range_succ']
      simp [mul_comm]
    have hr1 :
        ∏ r ∈ Finset.range (n - 1),
          Real.cos (2 * Real.pi * (b : ℝ) ^ (r + 1) * t) ^ 2 =
          cosSqPi z *
            ∏ r ∈ Finset.range (n - 2),
              Real.cos (2 * Real.pi * (b : ℝ) ^ (r + 2) * t) ^ 2 := by
      have hne1 : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hne1, Finset.prod_range_succ']
      have h0 : Real.cos (2 * Real.pi * (b : ℝ) ^ (0 + 1) * t) ^ 2 = cosSqPi z := by
        simpa [z, t] using (cosSqPi_nsmul_cantorPhase hb n lam 0).symm
      rw [mul_comm, h0]
    have hrIcc :
        ∏ r ∈ Finset.range (n - 2),
          Real.cos (2 * Real.pi * (b : ℝ) ^ (r + 2) * t) ^ 2 =
          ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) := by
      have himg : Finset.Icc 1 (n - 2) = (Finset.range (n - 2)).image (fun r ↦ r + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hk1, hk2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨r, hr, rfl⟩; omega
      rw [himg, Finset.prod_image (fun x _ y _ h ↦ by omega)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simpa [z, t, add_assoc] using (cosSqPi_nsmul_cantorPhase hb n lam (r + 1)).symm
    rw [hr0, hr1, hrIcc]
    ring
  rw [hsplit]
  ring

end ProductFormula

section SamplingInequalities

private lemma odd_gt_one_imp_gt_two {b : ℕ} (hb : 1 < b) (hb_odd : Odd b) : 2 < b := by
  by_contra h
  have hb2 : b = 2 := by omega
  subst hb2
  exact Nat.not_odd_iff_even.mpr (by decide : Even 2) hb_odd

/-- Lower sampling bound: `A / 2 ≤ ∫ cosSqPi z * ‖testPoly b n z‖ ^ 2 ∂σ_n` for `2 < b`,
`2 ≤ n`, and any `(A, B)`-Hilbert frame of exponential waves. -/
theorem integral_cosSqPi_mul_norm_testPoly_sq_ge {b n : ℕ} (hb : 2 < b) (hn : 2 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    A / 2 ≤
      ∫ z, cosSqPi z * ‖testPoly b n z‖ ^ 2 ∂(samplingMeasure (b : ℝ) k n) := by
  have hb1 : 1 < b := by omega
  have hn1 : 1 ≤ n := by omega
  have hframe := sampling_frame_ineq hb hn1 hf (modulatedTestPolyCoeff b n)
  let P : C(AddCircle (1 : ℝ), ℂ) :=
    ∑ q ∈ digitSet b (n - 1), modulatedTestPolyCoeff b n q • fourier (-(q : ℤ))
  have hPeq : P = oneAddFourierNegMulTestPoly b n :=
    (oneAddFourierNegMulTestPoly_eq_sum_digitSet hb1 hn).symm
  have hnorm :
      ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ P‖ ^ 2 = 2 := by
    rw [hPeq, ← oneAddFourierNegMulTestPolyLp_def]
    exact norm_oneAddFourierNegMulTestPolyLp_sq hb1 hn
  have hint :
      (fun z : AddCircle (1 : ℝ) ↦ ‖P z‖ ^ 2) =
        fun z : AddCircle (1 : ℝ) ↦ 4 * (cosSqPi z * ‖testPoly b n z‖ ^ 2) := by
    ext z
    rw [hPeq, oneAddFourierNegMulTestPoly_apply, norm_mul, mul_pow,
      ← four_mul_cosSqPi_eq_norm_sq z]
    ring
  have hlow := hframe.1
  rw [hnorm, hint, integral_const_mul] at hlow
  linarith

/-- Upper sampling bound: `∫ ‖testPoly b n z‖ ^ 2 ∂σ_n ≤ B` for `2 < b`, `2 ≤ n`, and any
`(A, B)`-Hilbert frame of exponential waves. -/
theorem integral_norm_testPoly_sq_le {b n : ℕ} (hb : 2 < b) (hn : 2 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    ∫ z, ‖testPoly b n z‖ ^ 2 ∂(samplingMeasure (b : ℝ) k n) ≤ B := by
  have hb1 : 1 < b := by omega
  have hn1 : 1 ≤ n := by omega
  have hframe := sampling_frame_ineq hb hn1 hf (testPolyCoeff b n)
  let P : C(AddCircle (1 : ℝ), ℂ) :=
    ∑ q ∈ digitSet b (n - 1), testPolyCoeff b n q • fourier (-(q : ℤ))
  have hPeq : P = testPoly b n := (testPoly_eq_sum_digitSet hb1 hn).symm
  have hnorm :
      ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ P‖ ^ 2 = 1 := by
    rw [hPeq, ← testPolyLp_def]
    exact norm_testPolyLp_sq hb1 hn
  have hint : (fun z : AddCircle (1 : ℝ) ↦ ‖P z‖ ^ 2) =
      fun z : AddCircle (1 : ℝ) ↦ ‖testPoly b n z‖ ^ 2 := by
    ext z; rw [hPeq]
  have hupp := hframe.2
  rw [hnorm, mul_one, hint] at hupp
  exact hupp

/-- Cauchy–Schwarz sampling bound: `A ^ 2 / (4 * B) ≤ ∫ cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ_n`
for `2 < b`, `2 ≤ n`, and any `(A, B)`-Hilbert frame of exponential waves. -/
theorem integral_cosSqPi_sq_mul_norm_testPoly_sq_ge {b n : ℕ} (hb : 2 < b) (hn : 2 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    A ^ 2 / (4 * B) ≤
      ∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂(samplingMeasure (b : ℝ) k n) := by
  have hfg := hf
  rw [InnerProductSpace.isHilbertFrame_iff] at hfg
  have hA : 0 < A := hfg.1
  have hB : 0 < B := hfg.1.trans_le hfg.2.1
  have hn1 : 1 ≤ n := by omega
  have : IsFiniteMeasure (samplingMeasure (b : ℝ) k n) :=
    isFiniteMeasure_samplingMeasure hb hn1 hf
  set σ := samplingMeasure (b : ℝ) k n
  let f : AddCircle (1 : ℝ) → ℝ := fun z ↦ cosSqPi z * ‖testPoly b n z‖
  let g : AddCircle (1 : ℝ) → ℝ := fun z ↦ ‖testPoly b n z‖
  have hf_cont : Continuous f := continuous_cosSqPi.mul (Continuous.norm (testPoly b n).continuous)
  have hg_cont : Continuous g := Continuous.norm (testPoly b n).continuous
  have hf_mem : MemLp f 2 σ :=
    hf_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_mem : MemLp g 2 σ :=
    hg_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all σ fun z ↦ mul_nonneg (cosSqPi_nonneg z) (norm_nonneg _))
    (ae_of_all σ fun z ↦ norm_nonneg _)
    (by simpa using hf_mem) (by simpa using hg_mem)
  have hfg : (fun z : AddCircle (1 : ℝ) ↦ f z * g z) =
      fun z ↦ cosSqPi z * ‖testPoly b n z‖ ^ 2 := by
    ext z; dsimp [f, g]; ring
  have hf2 : (fun z : AddCircle (1 : ℝ) ↦ f z ^ (2 : ℝ)) =
      fun z ↦ cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 := by
    ext z; simp only [f, Real.rpow_two]; ring
  have hg2 : (fun z : AddCircle (1 : ℝ) ↦ g z ^ (2 : ℝ)) =
      fun z ↦ ‖testPoly b n z‖ ^ 2 := by
    ext z; simp only [g, Real.rpow_two]
  rw [hfg, hf2, hg2] at hcs
  have hlow := integral_cosSqPi_mul_norm_testPoly_sq_ge hb hn hf
  have hupp := integral_norm_testPoly_sq_le hb hn hf
  have h1_nn : 0 ≤ ∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ z, ‖testPoly b n z‖ ^ 2 ∂σ :=
    integral_nonneg fun z ↦ sq_nonneg _
  have hpow2 :
      ((∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ) ^ (1 / 2 : ℝ) *
        (∫ z, ‖testPoly b n z‖ ^ 2 ∂σ) ^ (1 / 2 : ℝ)) ^ 2 =
        (∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ) * (∫ z, ‖testPoly b n z‖ ^ 2 ∂σ) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul h1_nn, ← Real.rpow_mul h2_nn]
    norm_num
  have hsq :
      (A / 2) ^ 2 ≤
        (∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ) * (∫ z, ‖testPoly b n z‖ ^ 2 ∂σ) := by
    have hlow_nn : 0 ≤ A / 2 := by positivity
    calc
      (A / 2) ^ 2
        ≤ (∫ z, cosSqPi z * ‖testPoly b n z‖ ^ 2 ∂σ) ^ 2 :=
            pow_le_pow_left₀ hlow_nn hlow 2
      _ ≤ ((∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ) ^ (1 / 2 : ℝ) *
            (∫ z, ‖testPoly b n z‖ ^ 2 ∂σ) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun z ↦ mul_nonneg (cosSqPi_nonneg z) (sq_nonneg _))
              hcs 2
      _ = (∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ) * (∫ z, ‖testPoly b n z‖ ^ 2 ∂σ) :=
            hpow2
  have hmul_B :
      (A / 2) ^ 2 ≤ (∫ z, cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2 ∂σ) * B :=
    hsq.trans (mul_le_mul_of_nonneg_left hupp h1_nn)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end SamplingInequalities

section ContradictionArgument

/-- The contradiction summand
`X_n(λ) = b⁻² * 2⁻(n-2) * w_n(λ) * cos^4(π z_n(λ)) * |p_n(z_n(λ))|^2`. -/
noncomputable def contradictionTerm (b n : ℕ) (lam : ℝ) : ℝ :=
  ((b : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2))⁻¹ *
    cantorWeight (b : ℝ) n lam *
    cosSqPi (cantorPhase (b : ℝ) n lam) ^ 2 *
    ‖testPoly b n (cantorPhase (b : ℝ) n lam)‖ ^ 2

/-- Definitional unfolding of `contradictionTerm`. -/
theorem contradictionTerm_def (b n : ℕ) (lam : ℝ) :
    contradictionTerm b n lam =
      ((b : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2))⁻¹ *
        cantorWeight (b : ℝ) n lam *
        cosSqPi (cantorPhase (b : ℝ) n lam) ^ 2 *
        ‖testPoly b n (cantorPhase (b : ℝ) n lam)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `contradictionTerm`. -/
theorem contradictionTerm_nonneg (b n : ℕ) (lam : ℝ) : 0 ≤ contradictionTerm b n lam := by
  rw [contradictionTerm_def]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (by positivity)) (cantorWeight_nonneg _ _ _))
      (sq_nonneg _))
    (sq_nonneg _)

/-- Uniform lower bound: `A ^ 2 / (2 * b ^ 2 * B) ≤ ∑' j, contradictionTerm b n (k j)` for
`2 < b`, `2 ≤ n`, and any `(A, B)`-Hilbert frame of exponential waves. -/
theorem tsum_contradictionTerm_ge {b n : ℕ} (hb : 2 < b) (hn : 2 ≤ n)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    A ^ 2 / (2 * (b : ℝ) ^ 2 * B) ≤ ∑' j : ι, contradictionTerm b n (k j) := by
  have hn1 : 1 ≤ n := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  let g : AddCircle (1 : ℝ) → ℝ := fun z ↦ cosSqPi z ^ 2 * ‖testPoly b n z‖ ^ 2
  have hg : Continuous g :=
    (continuous_cosSqPi.pow 2).mul ((Continuous.norm (testPoly b n).continuous).pow 2)
  have hint := integral_samplingMeasure_eq_tsum hb hn1 hf g hg
  have htsum_eq :
      ∑' j : ι, contradictionTerm b n (k j) =
        (2 / (b : ℝ) ^ 2) * ∫ z, g z ∂(samplingMeasure (b : ℝ) k n) := by
    rw [hint]
    have hscale :
        (fun j : ι ↦ contradictionTerm b n (k j)) =
          fun j : ι ↦
            ((2 / (b : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ (n - 1)) *
              (cantorWeight (b : ℝ) n (k j) * g (cantorPhase (b : ℝ) n (k j))) := by
      ext j
      rw [contradictionTerm_def]
      dsimp only [g]
      have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      rw [inv_pow, hpow, mul_inv, mul_inv]
      ring
    rw [hscale, tsum_mul_left]
    ring
  have hlow := integral_cosSqPi_sq_mul_norm_testPoly_sq_ge hb hn hf
  rw [htsum_eq]
  have hmul :
      (2 / (b : ℝ) ^ 2) * (A ^ 2 / (4 * B)) ≤
        (2 / (b : ℝ) ^ 2) * ∫ z, g z ∂(samplingMeasure (b : ℝ) k n) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  have heq : (2 / (b : ℝ) ^ 2) * (A ^ 2 / (4 * B)) = A ^ 2 / (2 * (b : ℝ) ^ 2 * B) := by
    field_simp [hb_pos.ne']
    ring
  linarith [heq]

/-- Pointwise domination: for odd `b > 1` and `n ≥ 2`,
`contradictionTerm b n lam ≤ fourierCantorMeasureModSq b lam`. -/
theorem contradictionTerm_le_fourierCantorMeasureModSq {b n : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    (hn : 2 ≤ n) (lam : ℝ) :
    contradictionTerm b n lam ≤ fourierCantorMeasureModSq (b : ℝ) lam := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (zero_lt_one.trans hb)
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  set t : ℝ := lam / (b : ℝ) ^ n
  set z : AddCircle (1 : ℝ) := cantorPhase (b : ℝ) n lam
  have hF : fourierCantorMeasureModSq (b : ℝ) lam =
      fourierCantorMeasureModSq (b : ℝ) t * Real.cos (2 * Real.pi * t) ^ 2 * cosSqPi z *
        ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) :=
    fourierCantorMeasureModSq_eq_prod hb hn lam
  have hp : ‖testPoly b n z‖ ^ 2 =
      (2 : ℝ) ^ (n - 2) * ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) :=
    norm_testPoly_sq_eq_prod hb z
  have htrig := cos_sq_ge_inv_sq_mul_sin_sq_mul_cos_sq_mul hb_odd (2 * Real.pi * t)
  have hcos_bt : Real.cos ((b : ℝ) * (2 * Real.pi * t)) ^ 2 = cosSqPi z := by
    have hcoe : ((2 * (b : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) = z := by
      simp only [z, t, cantorPhase_def]
      congr 1
      ring
    rw [← hcoe, cosSqPi_coe]
    congr 2
    ring
  rw [hcos_bt] at htrig
  have hpow2_ne : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  have hX : contradictionTerm b n lam =
      fourierCantorMeasureModSq (b : ℝ) t *
        ((b : ℝ)⁻¹ ^ 2 * Real.sin (2 * Real.pi * t) ^ 2 * cosSqPi z) *
        cosSqPi z *
        ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) := by
    rw [contradictionTerm_def, cantorWeight_def, hp]
    rw [show 2 * Real.pi * lam / (b : ℝ) ^ n = 2 * Real.pi * t by dsimp [t]; ring,
      show lam / (b : ℝ) ^ n = t from rfl,
      show cantorPhase (b : ℝ) n lam = z from rfl]
    rw [mul_inv]
    field_simp [hb_ne, hpow2_ne]
  rw [hX, hF]
  have hF_nn : 0 ≤ fourierCantorMeasureModSq (b : ℝ) t := fourierCantorMeasureModSq_nonneg _ _
  have hcos_nn : 0 ≤ cosSqPi z := cosSqPi_nonneg z
  have hprod_nn : 0 ≤ ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) :=
    Finset.prod_nonneg fun r _ ↦ cosSqPi_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htrig hF_nn)
      hcos_nn)
    hprod_nn

/-- Pointwise bound `contradictionTerm b n lam ≤ cantorWeight (b : ℝ) n lam / (b : ℝ) ^ 2`
for `1 < b`. -/
theorem contradictionTerm_le_div {b n : ℕ} (hb : 1 < b) (lam : ℝ) :
    contradictionTerm b n lam ≤ cantorWeight (b : ℝ) n lam / (b : ℝ) ^ 2 := by
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h2_ne : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  rw [contradictionTerm_def]
  have hp : ‖testPoly b n (cantorPhase (b : ℝ) n lam)‖ ^ 2 ≤ (2 : ℝ) ^ (n - 2) :=
    norm_testPoly_sq_le hb _
  have hcos : cosSqPi (cantorPhase (b : ℝ) n lam) ^ 2 ≤ 1 := by
    have h0 := cosSqPi_nonneg (cantorPhase (b : ℝ) n lam)
    have h1 := cosSqPi_le_one (cantorPhase (b : ℝ) n lam)
    nlinarith
  have hstep :
      ((b : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2))⁻¹ * cantorWeight (b : ℝ) n lam *
          cosSqPi (cantorPhase (b : ℝ) n lam) ^ 2 *
          ‖testPoly b n (cantorPhase (b : ℝ) n lam)‖ ^ 2 ≤
        ((b : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2))⁻¹ * cantorWeight (b : ℝ) n lam * 1 *
          (2 : ℝ) ^ (n - 2) := by
    have ha_nn : 0 ≤ ((b : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2))⁻¹ * cantorWeight (b : ℝ) n lam :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (cantorWeight_nonneg _ _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcos ha_nn) hp (sq_nonneg _)
      (mul_nonneg ha_nn zero_le_one)
  refine hstep.trans_eq ?_
  field_simp [hb_ne, h2_ne]

/-- Pointwise convergence `contradictionTerm b n lam → 0` as `n → ∞` for `1 < b`. -/
theorem tendsto_contradictionTerm_zero {b : ℕ} (hb : 1 < b) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦ contradictionTerm b n lam) atTop (𝓝 0) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have harg : Tendsto (fun n : ℕ ↦ lam / (b : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((b : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)
    simpa [div_eq_mul_inv, inv_pow] using hpow.const_mul lam
  have hsin : Tendsto (fun n : ℕ ↦ Real.sin (2 * Real.pi * lam / (b : ℝ) ^ n) ^ 2)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ Real.sin (2 * Real.pi * (lam / (b : ℝ) ^ n)) ^ 2)
        atTop (𝓝 (Real.sin (2 * Real.pi * 0) ^ 2)) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).tendsto 0 |>.comp harg
    simpa [mul_div_assoc] using h2
  have hF : Tendsto (fun n : ℕ ↦ fourierCantorMeasureModSq (b : ℝ) (lam / (b : ℝ) ^ n))
      atTop (𝓝 1) := by
    have hc : Tendsto (fun n : ℕ ↦ fourierCantorMeasureModSq (b : ℝ) (lam / (b : ℝ) ^ n))
        atTop (𝓝 (fourierCantorMeasureModSq (b : ℝ) 0)) :=
      ((continuous_fourierCantorMeasureModSq (b : ℝ)).tendsto 0).comp harg
    rwa [fourierCantorMeasureModSq_zero (b : ℝ)] at hc
  have hw : Tendsto (fun n : ℕ ↦ cantorWeight (b : ℝ) n lam / (b : ℝ) ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦
        fourierCantorMeasureModSq (b : ℝ) (lam / (b : ℝ) ^ n) *
          Real.sin (2 * Real.pi * lam / (b : ℝ) ^ n) ^ 2 / (b : ℝ) ^ 2)
        atTop (𝓝 (1 * 0 / (b : ℝ) ^ 2)) :=
      ((hF.mul hsin).div_const _)
    simpa [cantorWeight_def, zero_div, mul_zero] using hmul
  exact squeeze_zero (fun n ↦ contradictionTerm_nonneg b n lam)
    (fun n ↦ contradictionTerm_le_div hb lam) hw

/-- Bessel summability: for any `(A, B)`-Hilbert frame of exponential waves
`{expWaveLp (cantorMeasure b) (k j)}`, `F(k j)` is summable with sum at most `B`. -/
theorem summable_fourierCantorMeasureModSq_of_isHilbertFrame {b : ℕ}
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    Summable (fun j : ι ↦ fourierCantorMeasureModSq (b : ℝ) (k j)) ∧
      (∑' j : ι, fourierCantorMeasureModSq (b : ℝ) (k j)) ≤ B := by
  let f1 := constOneLp (cantorMeasure (b : ℝ))
  have hcomm : (fun j : ι ↦ fourierCantorMeasureModSq (b : ℝ) (k j)) =
      fun j : ι ↦ ‖⟪expWaveLp (cantorMeasure (b : ℝ)) (k j), f1⟫_ℂ‖ ^ 2 := by
    ext j
    rw [norm_inner_symm, norm_inner_constOneLp_expWaveLp_sq (b : ℝ) (k j)]
  have hnorm1 : ‖f1‖ ^ 2 = 1 := by
    dsimp [f1]
    rw [norm_constOneLp_sq, measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [hcomm]
  have hsum := hf.isBesselFamily.summable f1
  have hle := hf.isBesselFamily.tsum_le f1
  rw [hnorm1, mul_one] at hle
  exact ⟨hsum, hle⟩

/-- Dominated convergence vanishing: for odd `b > 1` and an `(A, B)`-Hilbert frame of
exponential waves, `∑' j, contradictionTerm b n (k j) → 0` as `n → ∞`. -/
theorem tendsto_tsum_contradictionTerm_zero {b : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    {ι : Type*} {k : ι → ℝ} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B) :
    Tendsto (fun n : ℕ ↦ ∑' j : ι, contradictionTerm b n (k j)) atTop (𝓝 0) := by
  have hsum := (summable_fourierCantorMeasureModSq_of_isHilbertFrame hf).1
  have hdom := tendsto_tsum_of_dominated_convergence (α := ℕ) (β := ι) (G := ℝ)
    (𝓕 := atTop) (f := fun n j ↦ contradictionTerm b n (k j))
    (g := fun _ ↦ (0 : ℝ)) (bound := fun j ↦ fourierCantorMeasureModSq (b : ℝ) (k j))
    hsum (fun j ↦ tendsto_contradictionTerm_zero hb (k j))
    (eventually_atTop.mpr ⟨2, fun n hn j ↦ by
      rw [Real.norm_of_nonneg (contradictionTerm_nonneg b n (k j))]
      exact contradictionTerm_le_fourierCantorMeasureModSq hb hb_odd hn (k j)⟩)
  simpa using hdom

end ContradictionArgument

section MainTheorems

/-- No family `{expWaveLp (cantorMeasure b) (k j)}` indexed by `ι : Type*` is an `(A, B)`-Hilbert
frame when `b > 1` is odd. -/
theorem not_isHilbertFrame_expWaveLp {b : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    {ι : Type*} (k : ι → ℝ) (A B : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expWaveLp (cantorMeasure b) (k j)) A B := by
  intro hf
  have hfg := hf
  rw [InnerProductSpace.isHilbertFrame_iff] at hfg
  have hb2 : 2 < b := odd_gt_one_imp_gt_two hb hb_odd
  have hA : 0 < A := hfg.1
  have hB : 0 < B := hfg.1.trans_le hfg.2.1
  have hpos : 0 < A ^ 2 / (2 * (b : ℝ) ^ 2 * B) := by positivity
  have hge : ∀ᶠ n : ℕ in atTop,
      A ^ 2 / (2 * (b : ℝ) ^ 2 * B) ≤ ∑' j : ι, contradictionTerm b n (k j) :=
    eventually_atTop.mpr ⟨2, fun n hn ↦ tsum_contradictionTerm_ge hb2 hn hf⟩
  have hle : A ^ 2 / (2 * (b : ℝ) ^ 2 * B) ≤ 0 :=
    ge_of_tendsto (tendsto_tsum_contradictionTerm_zero hb hb_odd hf) hge
  linarith

/-- No family `{expWaveLp (cantorMeasure b) (k j)}` indexed by `ι : Type*` is a frame (`IsFrame`)
when `b > 1` is odd. -/
theorem not_isFrame_expWaveLp {b : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    {ι : Type*} (k : ι → ℝ) :
    ¬ IsFrame (fun j : ι ↦ expWaveLp (cantorMeasure b) (k j)) := by
  intro hf
  rw [isFrame_iff_exists_isHilbertFrame] at hf
  obtain ⟨A, B, hAB⟩ := hf
  exact not_isHilbertFrame_expWaveLp hb hb_odd k A B hAB

/-- No exponential family `F : ι → Lp ℂ 2 (cantorMeasure b)` (`IsExpFamily F`) is a frame when
`b > 1` is odd. -/
theorem not_isFrame_of_isExpFamily {b : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    {ι : Type*} (F : ι → Lp ℂ 2 (cantorMeasure b)) (hF : IsExpFamily F) :
    ¬ IsFrame F := by
  classical
  choose k hk using hF
  have hFeq : F = fun j : ι ↦ expWaveLp (cantorMeasure b) (k j) := by
    ext1 j
    apply Lp.ext
    exact (hk j).trans (expWaveLp_ae_eq (cantorMeasure b) (k j)).symm
  rw [hFeq]
  exact not_isFrame_expWaveLp hb hb_odd k

/-- No countable exponential system `F : ℕ → Lp ℂ 2 (cantorMeasure b)` (`IsExpSystem F`) is a
frame when `b > 1` is odd. -/
theorem noFourierFrameExists {b : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    (F : ℕ → Lp ℂ 2 (cantorMeasure b)) (hF : IsExpSystem F) :
    ¬ IsFrame F :=
  not_isFrame_of_isExpFamily hb hb_odd F hF.isExpFamily

/-- If `b > 1` is an odd integer, then the base-`b` Cantor measure `cantorMeasure b` does not
admit a Fourier frame `Λ : Set ℝ`. -/
theorem not_isFourierFrame_cantorMeasure {b : ℕ} (hb : 1 < b) (hb_odd : Odd b)
    (Λ : Set ℝ) :
    ¬ IsFourierFrame (cantorMeasure b) Λ := by
  intro ⟨_, hframe⟩
  exact not_isFrame_expWaveLp hb hb_odd (fun lam : Λ ↦ lam.1) hframe

/-- Specialization to the middle-third Cantor measure (`b = 3`):
`TauCeti.cantorStieltjesFunction.measure` does not admit a Fourier frame (answering Strichartz's
question). -/
theorem not_isFourierFrame_cantorStieltjes (Λ : Set ℝ) :
    ¬ IsFourierFrame TauCeti.cantorStieltjesFunction.measure Λ := by
  have h : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      μ = cantorMeasure 3 → ¬ IsFourierFrame μ Λ := by
    rintro μ _ rfl
    exact not_isFourierFrame_cantorMeasure (b := 3) (by norm_num) (by decide) Λ
  exact h TauCeti.cantorStieltjesFunction.measure cantorMeasure_three_eq.symm

/-- Non-vacuity witness: for `b = 3`, `cantorMeasure 3 = TauCeti.cantorStieltjesFunction.measure`
admits countable exponential systems (`IsExpSystem`), none of which is a frame. -/
theorem exists_isExpSystem_cantorMeasure_three :
    ∃ (b : ℕ), 1 < b ∧ Odd b ∧
      ∃ F : ℕ → Lp ℂ 2 (cantorMeasure b), IsExpSystem F ∧ ¬ IsFrame F := by
  refine ⟨3, by norm_num, by decide, fun j : ℕ ↦ expWaveLp (cantorMeasure 3) j, ?_, ?_⟩
  · intro j
    exact ⟨j, expWaveLp_ae_eq (cantorMeasure 3) j⟩
  · exact noFourierFrameExists (b := 3) (by norm_num) (by decide) _
      (fun j ↦ ⟨j, expWaveLp_ae_eq (cantorMeasure 3) j⟩)

end MainTheorems

end Papers.arxiv_2607_08656.CantorFourier
