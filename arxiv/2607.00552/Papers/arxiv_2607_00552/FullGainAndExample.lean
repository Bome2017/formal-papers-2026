module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Hillebrecht, "L2-L2-gain bounds for
   quadratic output systems", arXiv:2607.00552v2, https://arxiv.org/abs/2607.00552v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00552.BilinearAndThroughput
public import Papers.arxiv_2607_00552.QuadraticStateGain
public import Papers.arxiv_2607_00552.SylvesterInnerProduct

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Full LQO System Gain Bounds and Section 7 Numerical Example

This module formalizes Section 6 (Theorem 4, `thm:full`, `Hil26.tex:422-452`) and Section 7
(`\eqref{eq:example}`, `Hil26.tex:454-482`) of Birgit Hillebrecht,
*"$\mathcal{L}_2$-$\mathcal{L}_2$-gain bounds for quadratic output systems"*
(`arXiv:2607.00552v2`), using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_00552.lqoFullOutput_memTimeL2_of_P_zero`,
  `Papers.arxiv_2607_00552.timeL2Norm_lqoFullOutput_le`:
  $L_2$ regularity and full LQO $L_2$-$L_2$-gain bound with $\mathcal{P} = 0$
  (Theorem 4, `thm:full`).
* `Papers.arxiv_2607_00552.sec7A`, `Papers.arxiv_2607_00552.sec7B`,
  `Papers.arxiv_2607_00552.sec7Mvec`, `Papers.arxiv_2607_00552.vtf_sec7Mvec_zero`,
  `Papers.arxiv_2607_00552.sec7A_isHurwitzStable`:
  the 3-dimensional numerical example `\eqref{eq:example}` and its Hurwitz stability.
* `Papers.arxiv_2607_00552.sec7_antiDiagLFNormSq_eq`,
  `Papers.arxiv_2607_00552.sec7_gain_const_eq`,
  `Papers.arxiv_2607_00552.sec7_sSup_gain_const_eq`,
  `Papers.arxiv_2607_00552.sec7_exact_gain_bound`,
  `Papers.arxiv_2607_00552.sec7_exact_gain_const_lt_paper`,
  `Papers.arxiv_2607_00552.sec7_paper_gain_bound`:
  exact rational anti-diagonal Frobenius norm, exact gain constant $\sqrt{3598925 / 19808792}$,
  identification with the Theorem 1 supremum constant, and validation of the reported $0.43$
  bound (`Hil26.tex:469`).
-/

public section

open Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2607_00552

/-! ### 1. Full LQO System Gain Bounds (Section 6, Theorem 4) -/

private lemma lqoFullOutput_zero_P_eq {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Rvec : Matrix p (n × m) ℝ) (u : ℝ → m → ℝ) :
    lqoFullOutput A B C D Mvec Rvec 0 u =
      linOutput A B C D u + quadStateOutput A B Mvec u + bilinOutput A B Rvec u := by
  ext t i
  simp [lqoFullOutput_def, thruOutput_def]

/-- Square-integrability (`MemTimeL2`) of the full LQO output without quadratic throughput
($\mathcal{P} = 0$) for Hurwitz $A$ and $u \in L_2([0, \infty), \mathbb{R}^m)$. -/
theorem lqoFullOutput_memTimeL2_of_P_zero {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Rvec : Matrix p (n × m) ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    MemTimeL2 (lqoFullOutput A B C D Mvec Rvec 0 u) := by
  rw [lqoFullOutput_zero_P_eq]
  exact ((linOutput_memTimeL2 hA B C D hu).add (quadStateOutput_memTimeL2 hA B Mvec hu)).add
    (bilinOutput_memTimeL2 hA B Rvec hu)

/-- **Theorem 4 (`thm:full`, `Hil26.tex:426-434`): Full LQO $L_2$-$L_2$-gain bound**:
for Hurwitz $A$, $\mathcal{P} = 0$, and any $u \in L_2([0, \infty), \mathbb{R}^m)$, the output
satisfies
$$\|y\|_{L_2} \le \sup_{s \in i\mathbb{R}} \sigma_{\max}[C (sI - A)^{-1} B + D]\,\|u\|_{L_2} +
  \frac{1}{\sqrt{2\pi}} \left(\sqrt{\sum_{i=1}^p \|R_i (sI - A)^{-1} B\|_{L_F}^2} +
    \sqrt{\sum_{i=1}^p \sup_{s \in i\mathbb{R}}
      \|\widetilde{G}_{\mathcal{M}, i}(\cdot, s - \cdot)\|_{L_2}^2}\right) \|u\|_{L_2}^2.$$ -/
theorem timeL2Norm_lqoFullOutput_le {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (Mvec : Matrix p (n × n) ℝ) (Rvec : Matrix p (n × m) ℝ)
    {u : ℝ → m → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (lqoFullOutput A B C D Mvec Rvec 0 u) ≤
      ltiHinfNorm A B C D * timeL2Norm u +
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (∑ i : p, freqLFNormSq (fun s ↦
              (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) +
            Real.sqrt (∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
              vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
                (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)))) *
          timeL2Norm u ^ 2 := by
  have hlin := linOutput_memTimeL2 hA B C D hu
  have hquad := quadStateOutput_memTimeL2 hA B Mvec hu
  have hbilin := bilinOutput_memTimeL2 hA B Rvec hu
  rw [lqoFullOutput_zero_P_eq]
  calc timeL2Norm (linOutput A B C D u + quadStateOutput A B Mvec u + bilinOutput A B Rvec u)
      ≤ timeL2Norm (linOutput A B C D u + quadStateOutput A B Mvec u) +
          timeL2Norm (bilinOutput A B Rvec u) :=
        timeL2Norm_add_le (hlin.add hquad) hbilin
    _ ≤ timeL2Norm (linOutput A B C D u) + timeL2Norm (quadStateOutput A B Mvec u) +
          timeL2Norm (bilinOutput A B Rvec u) :=
        add_le_add (timeL2Norm_add_le hlin hquad) le_rfl
    _ ≤ ltiHinfNorm A B C D * timeL2Norm u +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.sqrt (∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
              vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
                (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))) *
            timeL2Norm u ^ 2 +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.sqrt (∑ i : p, freqLFNormSq (fun s ↦
              (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) *
            timeL2Norm u ^ 2 :=
        add_le_add (add_le_add (timeL2Norm_linOutput_le_ltiHinfNorm hA B C D hu)
          (timeL2Norm_quadStateOutput_le hA B Mvec hu))
          (timeL2Norm_bilinOutput_le hA B Rvec hu)
    _ = ltiHinfNorm A B C D * timeL2Norm u +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.sqrt (∑ i : p, freqLFNormSq (fun s ↦
                (vtf (Rvec i)).map Complex.ofReal * stateTransferMat A B s)) +
              Real.sqrt (∑ i : p, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
                vecNormSq (bivarTransferQuad A B Mvec (Complex.I * (ω : ℂ))
                  (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i)))) *
            timeL2Norm u ^ 2 := by ring

/-! ### 2. Section 7 Numerical Example (`\eqref{eq:example}`) -/

/-- State matrix $A \in \mathbb{R}^{3 \times 3}$ of the numerical example (`\eqref{eq:example}`,
`Hil26.tex:459-461`). -/
def sec7A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-1 : ℝ), 2, 0; -1, -2, 1; 0, -3, -4]

/-- Definitional expansion of `sec7A`. -/
theorem sec7A_def : sec7A = !![(-1 : ℝ), 2, 0; -1, -2, 1; 0, -3, -4] := by rfl

/-- Input matrix $B \in \mathbb{R}^{3 \times 1}$ of the numerical example (`\eqref{eq:example}`,
`Hil26.tex:461-463`). -/
def sec7B : Matrix (Fin 3) (Fin 1) ℝ :=
  !![(1 : ℝ); 0; 1]

/-- Definitional expansion of `sec7B`. -/
theorem sec7B_def : sec7B = !![(1 : ℝ); 0; 1] := by rfl

/-- Vectorized quadratic output matrix
$\mathcal{M} = \mathrm{vec}(I_3)^T \in \mathbb{R}^{1 \times 9}$ of the numerical example
(`\eqref{eq:example}`, `Hil26.tex:463-465`). -/
def sec7Mvec : Matrix (Fin 1) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun _ jk ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ).vec jk

/-- Definitional expansion of `sec7Mvec`. -/
theorem sec7Mvec_def :
    sec7Mvec = Matrix.of fun _ jk ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ).vec jk := by rfl

/-- Reconstructing the single row of `sec7Mvec` yields the $3 \times 3$ identity matrix. -/
@[simp]
theorem vtf_sec7Mvec_zero : vtf (sec7Mvec 0) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hrow : sec7Mvec 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ).vec := rfl
  rw [hrow, vtf_vec]

private lemma sec7A_charpoly :
    sec7A.charpoly = X ^ 3 + C 7 * X ^ 2 + C 19 * X + C 19 := by
  rw [sec7A_def, Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, RingHom.mapMatrix_apply, map_ofNat]
  ring

/-- The state matrix `sec7A` is Hurwitz-stable: its characteristic polynomial
$X^3 + 7 X^2 + 19 X + 19$ has all complex roots in the open left half-plane. -/
theorem sec7A_isHurwitzStable : sec7A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [sec7A_charpoly] at hz
  have hpoly : z ^ 3 + 7 * z ^ 2 + 19 * z + 19 = 0 := by
    simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using hz
  set a : ℝ := z.re
  set b : ℝ := z.im
  have hre : a ^ 3 - 3 * a * b ^ 2 + 7 * a ^ 2 - 7 * b ^ 2 + 19 * a + 19 = 0 := by
    have h := congr_arg Complex.re hpoly
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.zero_re, pow_succ, pow_zero,
      one_mul, zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have him : b * (3 * a ^ 2 - b ^ 2 + 14 * a + 19) = 0 := by
    have h := congr_arg Complex.im hpoly
    simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_im, pow_succ, pow_zero,
      one_mul, zero_mul, add_zero, Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  by_cases hb : b = 0
  · rw [hb] at hre
    by_contra ha
    push Not at ha
    nlinarith [sq_nonneg a]
  · have hb2 : b ^ 2 = 3 * a ^ 2 + 14 * a + 19 := by
      have hfac : 3 * a ^ 2 - b ^ 2 + 14 * a + 19 = 0 :=
        (mul_eq_zero.mp him).resolve_left hb
      linarith
    have hcubic : 8 * a ^ 3 + 56 * a ^ 2 + 136 * a + 114 = 0 := by
      rw [hb2] at hre
      linarith
    by_contra ha
    push Not at ha
    nlinarith [sq_nonneg a]

private noncomputable def sec7Y : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-139 / 361 : ℝ), -83 / 722, -8 / 361;
     -83 / 722, -259 / 722, -3 / 722;
     -8 / 361, -3 / 722, -91 / 722]

private noncomputable def sec7Qhat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-289 / 722 : ℝ), 18 / 361, -80 / 361;
     18 / 361, -21 / 1444, 15 / 722;
     -80 / 361, 15 / 722, -203 / 1444]

private lemma sec7Y_eq : sec7Aᵀ * sec7Y + sec7Y * sec7A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sec7A_def, sec7Y, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma sec7Qhat_eq : sec7A * sec7Qhat + sec7Qhat * sec7Aᵀ = sec7B * sec7Bᵀ := by
  ext i j
  simp_rw [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [sec7A_def, sec7B_def, sec7Qhat] <;>
    norm_num

private lemma sec7_trace_eq :
    (sec7Bᵀ * sec7Y * sec7Qhat * sec7Y * sec7B).trace = -(3598925 / 39617584 : ℝ) := by
  have hYB : sec7Y * sec7B = !![(-147 / 361 : ℝ); -43 / 361; -107 / 722] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sec7Y, sec7B_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hBY : sec7Bᵀ * sec7Y = !![(-147 / 361 : ℝ), -43 / 361, -107 / 722] := by
    ext i j
    fin_cases i; fin_cases j <;>
      simp [sec7Y, sec7B_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [Matrix.mul_assoc (sec7Bᵀ * sec7Y * sec7Qhat), Matrix.mul_assoc (sec7Bᵀ * sec7Y), hYB, hBY]
  simp [sec7Qhat, Matrix.trace, Matrix.diag_apply]
  norm_num

private lemma sec7Mvec_posSemidef (i : Fin 1) :
    (vtf (sec7Mvec i)).PosSemidef ∨ (-(vtf (sec7Mvec i))).PosSemidef := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x ↦ ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
  rw [Fin.eq_zero i, vtf_sec7Mvec_zero]
  exact Or.inl h1

/-- Exact anti-diagonal squared Frobenius norm of the bivariate transfer function for
`\eqref{eq:example}`:
$$\|\widetilde{G}(\cdot, -\cdot)\|_{L_F}^2 = 2\pi \cdot \frac{3598925}{19808792}.$$ -/
theorem sec7_antiDiagLFNormSq_eq :
    antiDiagLFNormSq (bivarTransferQuad sec7A sec7B sec7Mvec) =
      2 * Real.pi * (3598925 / 19808792) := by
  have hM : ∀ i : Fin 1, (vtf (sec7Mvec i)).IsSymm := fun i ↦ by
    rw [Fin.eq_zero i, vtf_sec7Mvec_zero]
    exact Matrix.isSymm_one
  have hY : ∀ i : Fin 1, sec7Aᵀ * sec7Y + sec7Y * sec7A = vtf (sec7Mvec i) := fun i ↦ by
    rw [Fin.eq_zero i, vtf_sec7Mvec_zero]
    exact sec7Y_eq
  apply Complex.ofReal_injective
  rw [← antiDiagInnerProd_self_zero_eq_antiDiagLFNormSq sec7A sec7B sec7Mvec,
    antiDiagInnerProd_zero_eq_sylvester_trace sec7A_isHurwitzStable sec7A_isHurwitzStable
      sec7B sec7Mvec sec7B sec7Mvec hM hM hY hY sec7Qhat_eq,
    Fin.sum_univ_one, sec7_trace_eq]
  congr 1
  ring

/-- Exact gain constant for `\eqref{eq:example}` at $\omega = 0$:
$$\frac{1}{\sqrt{2\pi}} \|\widetilde{G}(\cdot, -\cdot)\|_{L_F} =
  \sqrt{\frac{3598925}{19808792}}.$$ -/
theorem sec7_gain_const_eq :
    (Real.sqrt (2 * Real.pi))⁻¹ * antiDiagLFNorm (bivarTransferQuad sec7A sec7B sec7Mvec) =
      Real.sqrt (3598925 / 19808792) := by
  rw [antiDiagLFNorm_def, sec7_antiDiagLFNormSq_eq,
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 * Real.pi by positivity) (3598925 / 19808792),
    ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]

/-- Exact Theorem 1 / Theorem 4 supremum gain constant for `\eqref{eq:example}`:
$$\frac{1}{\sqrt{2\pi}} \sqrt{\sup_{s \in i\mathbb{R}}
    \|\widetilde{G}(\cdot, s - \cdot)\|_{L_2}^2} =
  \sqrt{\frac{3598925}{19808792}}.$$ -/
theorem sec7_sSup_gain_const_eq :
    (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.sqrt (∑ i : Fin 1, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
        vecNormSq (bivarTransferQuad sec7A sec7B sec7Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))) =
      Real.sqrt (3598925 / 19808792) := by
  have hsup :
      (∑ i : Fin 1, sSup (Set.range fun Ω : ℝ ↦ ∫ ω : ℝ,
        vecNormSq (bivarTransferQuad sec7A sec7B sec7Mvec (Complex.I * (ω : ℂ))
          (Complex.I * (Ω : ℂ) - Complex.I * (ω : ℂ)) i))) =
        antiDiagLFNormSq (bivarTransferQuad sec7A sec7B sec7Mvec) := by
    rw [Fin.sum_univ_one,
      sSup_integral_vecNormSq_bivarTransferQuad_eq_of_semidef sec7A_isHurwitzStable sec7B
        sec7Mvec (sec7Mvec_posSemidef 0),
      antiDiagLFNormSq_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [frobNormSq_eq_sum_vecNormSq_row, Fin.sum_univ_one]
  rw [hsup, ← antiDiagLFNorm_def]
  exact sec7_gain_const_eq

/-- Exact $L_2$-$L_2$ quadratic gain bound for `\eqref{eq:example}`:
$$\|y\|_{L_2} \le \sqrt{\frac{3598925}{19808792}} \, \|u\|_{L_2}^2.$$ -/
theorem sec7_exact_gain_bound {u : ℝ → Fin 1 → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (quadStateOutput sec7A sec7B sec7Mvec u) ≤
      Real.sqrt (3598925 / 19808792) * timeL2Norm u ^ 2 := by
  have hbound := timeL2Norm_quadStateOutput_le sec7A_isHurwitzStable sec7B sec7Mvec hu
  rwa [sec7_sSup_gain_const_eq] at hbound

/-- The exact gain constant $\sqrt{3598925 / 19808792} \approx 0.42624$ is strictly below the
reported constant $0.43$ in Section 7 (`Hil26.tex:469`). -/
theorem sec7_exact_gain_const_lt_paper :
    Real.sqrt (3598925 / 19808792) < 43 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Validation of the Section 7 reported $L_2$-$L_2$ gain bound (`Hil26.tex:469`):
$$\|y\|_{L_2} \le 0.43 \, \|u\|_{L_2}^2.$$ -/
theorem sec7_paper_gain_bound {u : ℝ → Fin 1 → ℝ} (hu : MemTimeL2 u) :
    timeL2Norm (quadStateOutput sec7A sec7B sec7Mvec u) ≤
      (43 / 100) * timeL2Norm u ^ 2 :=
  (sec7_exact_gain_bound hu).trans
    (mul_le_mul_of_nonneg_right sec7_exact_gain_const_lt_paper.le (sq_nonneg _))

end Papers.arxiv_2607_00552
