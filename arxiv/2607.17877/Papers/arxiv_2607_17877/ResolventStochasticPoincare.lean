module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventStochasticBound
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Stochastic Resolvent Bounds: Nash–Poincaré Inequalities and Covariance Estimate

Finite-dimensional Nash–Poincaré variance bounds for `stochG` and `stochH` and the Cauchy–Schwarz
stochastic error estimate `Tr(R * (𝔼[Q] - Ψ)) = O(N_r⁻¹ |z|⁻⁴)` for Theorem 1
(`appendix-de-proof.tex`, eqs. (53)–(60) of Hongru Li et al., *Task-Oriented Precoding for Edge
Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`), formalized with standard Lean
axioms.

## Main results

1. **Poincaré variance bounds** (`appendix-de-proof.tex` eq. (54)):
   `variance_stochG_le_integral_frobSq`, `variance_stochG_le`,
   `integral_norm_sub_stochH_sq_le_integral_frobSq`, `integral_norm_sub_stochH_sq_le`.
2. **Theorem 1 stochastic error bound** (`appendix-de-proof.tex` eq. (59)):
   `norm_trace_mul_expect_resolvent_sub_psi_le`,
   `norm_trace_mul_expect_resolvent_sub_psi_le_poly`.

## Source correspondence

* `rmt_mcr_appendices/appendix-de-proof.tex`: eqs. (53)–(60).
* `rmt_mcr_chapters/04-deterministic-equivalent.tex`:
  Theorem `\ref{thm: convergence resolvent}` (stochastic variance and trace step).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal

/-- Local real normed-algebra instance on square complex matrices under the `ℓ²` operator norm. -/
local instance instPoincareMatrixNormedAlgebraReal (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

private lemma l2_opNorm_sq_eq_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℂ) :
    ‖B‖ ^ 2 = ‖Bᴴ * B‖ := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose B, ← l2_opNorm_mul_conjTranspose_self_eq',
    Matrix.conjTranspose_conjTranspose]

private lemma integrable_frobSq_sumFactorMatrix {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [Fintype ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ) :
    Integrable (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) (stochGaussianMeasure L M) := by
  have hfun : (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) =
      fun X ↦ ∑ i : ιr, ∑ j : ιt, ‖sumFactorMatrix A X Atilde i j‖ ^ 2 := by
    funext X; exact frobSq_eq_sum _
  rw [hfun]
  exact integrable_finset_sum_fun Finset.univ fun i _ ↦
    integrable_finset_sum_fun Finset.univ fun j _ ↦
      (memLp_sumFactorMatrix_entry A Atilde i j 2 (by simp)).norm.integrable_sq

private lemma integral_mul_sq_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  let C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  let B : ℝ := ∫ x, |f x| * |g x| ∂μ
  have hf_int : Integrable (fun x ↦ (f x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.norm.integrable_sq
  have hg_int : Integrable (fun x ↦ (g x) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.norm.integrable_sq
  have hfg_int : Integrable (fun x ↦ |f x| * |g x|) μ :=
    (hf.norm.integrable_mul hg.norm).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hC_nn : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hpt : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ t ^ 2 * (f x) ^ 2 - (2 * t) * (|f x| * |g x|)) μ :=
      (hf_int.const_mul _).sub (hfg_int.const_mul _)
    have heq : ∫ x, (t * |f x| - |g x|) ^ 2 ∂μ = t ^ 2 * A - 2 * t * B + C := by
      calc ∫ x, (t * |f x| - |g x|) ^ 2 ∂μ
          = ∫ x, (t ^ 2 * (f x) ^ 2 - (2 * t) * (|f x| * |g x|)) + (g x) ^ 2 ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
              dsimp only
              rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring)
        _ = (∫ x, t ^ 2 * (f x) ^ 2 - (2 * t) * (|f x| * |g x|) ∂μ) + ∫ x, (g x) ^ 2 ∂μ :=
            integral_add h1 hg_int
        _ = (∫ x, t ^ 2 * (f x) ^ 2 ∂μ - ∫ x, (2 * t) * (|f x| * |g x|) ∂μ) + C := by
            rw [integral_sub (hf_int.const_mul _) (hfg_int.const_mul _)]
        _ = t ^ 2 * A - 2 * t * B + C := by
            rw [integral_const_mul, integral_const_mul]
    linarith
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · rw [show (∫ x, |f x| * |g x| ∂μ) = B from rfl, hB, zero_pow two_ne_zero]
      exact mul_nonneg hA_nn hC_nn
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB)
      have hbad := hquad ((C + 1) / (2 * B))
      rw [hA, mul_zero, zero_sub] at hbad
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB_pos.ne']
      linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have hmin := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos] at hmin
    linarith

private lemma norm_integral_ofReal_mul_le_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {g : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, (f x : ℂ) * g x ∂μ‖ ≤
      Real.sqrt ((∫ x, (f x) ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  have h1 : ‖∫ x, (f x : ℂ) * g x ∂μ‖ ≤ ∫ x, |f x| * ‖g x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∫ x, |f x| * ‖g x‖ ∂μ = ∫ x, |f x| * |‖g x‖| ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [abs_of_nonneg (norm_nonneg (g x))]
  have hcs := integral_mul_sq_le_integral_sq_mul_integral_sq hf hg.norm
  have hcs' : (∫ x, |f x| * ‖g x‖ ∂μ) ^ 2 ≤
      (∫ x, (f x) ^ 2 ∂μ) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    simpa [← h2] using hcs
  exact h1.trans (Real.le_sqrt_of_sq_le hcs')

/-- **Poincaré variance bound for `stochG` (`appendix-de-proof.tex` eq. (54))** in terms of
`𝔼[frobSq Z]`. -/
theorem variance_stochG_le_integral_frobSq {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) :
    variance (stochG A Atilde z k) (stochGaussianMeasure L M) ≤
      2 * (M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
        (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂stochGaussianMeasure L M := by
  let μ := stochGaussianMeasure L M
  let v : Fin K → ℝ≥0 := fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  have hpos : 0 < -z := neg_pos.mpr hz
  have hP := variance_le_complexGaussianMatrixPi L M v (contDiff_stochG A Atilde hz k)
    (by rw [← stochGaussianMeasure_def]; exact memLp_stochG A Atilde hz k 2)
    (fun l t m ↦ by
      rw [← stochGaussianMeasure_def]
      exact memLp_wirtingerDeriv_stochG_single A Atilde hz k l t m)
  rw [← stochGaussianMeasure_def] at hP
  have hpt : ∀ (l : Fin K) (X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ),
      ∑ t : Fin (L l), ∑ m : Fin (M l),
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2 ≤
        (M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          frobSq (sumFactorMatrix A X Atilde) := fun l X ↦ by
    let Z := sumFactorMatrix A X Atilde
    let Q := resolventMat Z z
    let Ωk := A k * (A k)ᴴ
    let B : Matrix (Fin (M l)) (Fin (L l)) ℂ := Atilde l * Zᴴ * Q * Ωk * Q * A l
    have hsum_eq : ∑ t : Fin (L l), ∑ m : Fin (M l),
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 =
        (M k : ℝ)⁻¹ ^ 2 * frobSq B := by
      have hterm : ∀ t m,
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 =
            (M k : ℝ)⁻¹ ^ 2 * ‖B m t‖ ^ 2 := fun t m ↦ by
        rw [wirtingerDeriv_stochG_single A Atilde hz k l t m X, norm_neg, norm_mul,
          ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm, ← frobSq_eq_sum]
    have hfac : B = Atilde l * Zᴴ * (Q * Ωk * Q * A l) := by
      simp only [B, Matrix.mul_assoc]
    rw [hsum_eq]
    have hfrob' := hfac ▸ frobSq_mul_mul_le (Atilde l) Zᴴ (Q * Ωk * Q * A l)
    rw [frobSq_conjTranspose] at hfrob'
    have hR : ‖Q * Ωk * Q * A l‖ ≤ (-z)⁻¹ ^ 2 * ‖Ωk‖ * ‖A l‖ := by
      calc ‖Q * Ωk * Q * A l‖ ≤ ‖Q‖ * ‖Ωk‖ * ‖Q‖ * ‖A l‖ := l2_opNorm_mul4 Q Ωk Q (A l)
        _ ≤ (-z)⁻¹ * ‖Ωk‖ * (-z)⁻¹ * ‖A l‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_right (l2_opNorm_resolventMat_le Z hz) (norm_nonneg _))
              (l2_opNorm_resolventMat_le Z hz) (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = (-z)⁻¹ ^ 2 * ‖Ωk‖ * ‖A l‖ := by ring
    have hRsq : ‖Q * Ωk * Q * A l‖ ^ 2 ≤ ((-z)⁻¹ ^ 2 * ‖Ωk‖ * ‖A l‖) ^ 2 := by
      nlinarith [norm_nonneg (Q * Ωk * Q * A l)]
    have hbd : frobSq B ≤ ((-z)⁻¹ ^ 4 * ‖Ωk‖ ^ 2 *
        (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖)) * frobSq Z := by
      calc frobSq B ≤ ‖Atilde l‖ ^ 2 * frobSq Z * ‖Q * Ωk * Q * A l‖ ^ 2 := hfrob'
        _ ≤ ‖Atilde l‖ ^ 2 * frobSq Z * ((-z)⁻¹ ^ 2 * ‖Ωk‖ * ‖A l‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hRsq (mul_nonneg (sq_nonneg _) (frobSq_nonneg Z))
        _ = ((-z)⁻¹ ^ 4 * ‖Ωk‖ ^ 2 * (‖Atilde l‖ ^ 2 * ‖A l‖ ^ 2)) * frobSq Z := by ring
        _ = ((-z)⁻¹ ^ 4 * ‖Ωk‖ ^ 2 * (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖)) *
              frobSq Z := by
            rw [l2_opNorm_sq_eq_conjTranspose_mul (Atilde l),
              l2_opNorm_mul_conjTranspose_self_eq' (A l)]
    exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)).trans_eq (by ring)
  have hfrob_int : Integrable (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) μ :=
    integrable_frobSq_sumFactorMatrix A Atilde
  have hsum_l : ∀ l : Fin K, ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ ≤
      (M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
        (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := fun l ↦ by
    have hsq_int : ∀ t m, Integrable (fun X ↦
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2) μ := fun t m ↦
      (memLp_wirtingerDeriv_stochG_single A Atilde hz k l t m).norm.integrable_sq
    have hinner : ∀ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ =
        ∫ X, ∑ m : Fin (M l),
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ := fun t ↦
      (integral_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m).symm
    have hsum_int : Integrable (fun X ↦ ∑ t : Fin (L l), ∑ m : Fin (M l),
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2) μ :=
      integrable_finset_sum_fun Finset.univ fun t _ ↦
        integrable_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m
    have houter : ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ =
        ∫ X, ∑ t : Fin (L l), ∑ m : Fin (M l),
          ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ := by
      calc ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
            ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ
          = ∑ t : Fin (L l), ∫ X, ∑ m : Fin (M l),
              ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
                (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ :=
            Finset.sum_congr rfl fun t _ ↦ hinner t
        _ = ∫ X, ∑ t : Fin (L l), ∑ m : Fin (M l),
              ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
                (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ :=
            (integral_finset_sum_fun Finset.univ fun t _ ↦
              integrable_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m).symm
    rw [houter, ← integral_const_mul]
    exact integral_mono hsum_int (hfrob_int.const_mul _) (hpt l)
  refine hP.trans ?_
  have hsum_all : 2 * ∑ l : Fin K, (v l : ℝ) * ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
        ‖TauCeti.wirtingerDeriv (fun Y ↦ (stochG A Atilde z k Y : ℂ)) X
          (Pi.single l (Matrix.single t m 1))‖ ^ 2 ∂μ ≤
      2 * ∑ l : Fin K, (M l : ℝ)⁻¹ * ((M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
        (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (hsum_l l) (inv_nonneg.mpr (Nat.cast_nonneg _))) (by norm_num)
  refine hsum_all.trans_eq ?_
  calc 2 * ∑ l : Fin K, (M l : ℝ)⁻¹ * ((M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ)
      = 2 * ∑ l : Fin K, ((M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) *
          ((M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) := by
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = 2 * (((M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) *
          ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) := by
        congr 1; exact (Finset.mul_sum _ _ _).symm
    _ = 2 * (M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
          (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := by ring

/-- **Poincaré variance bound for `stochG` (`appendix-de-proof.tex` eq. (54))**:
`Var(g_k) = O(N_r⁻² |z|⁻⁴)`. -/
theorem variance_stochG_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (k : Fin K) :
    variance (stochG A Atilde z k) (stochGaussianMeasure L M) ≤
      2 * (M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
        (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ((Fintype.card ιr : ℝ) * ∑ l : Fin K,
          ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖) := by
  have hpos : 0 < -z := neg_pos.mpr hz
  have hc_nn : 0 ≤ 2 * (M k : ℝ)⁻¹ ^ 2 * (-z)⁻¹ ^ 4 * ‖A k * (A k)ᴴ‖ ^ 2 *
      ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖ :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))
  exact (variance_stochG_le_integral_frobSq A Atilde hz k).trans
    (mul_le_mul_of_nonneg_left (integral_frobSq_sumFactorMatrix_le A Atilde) hc_nn)

/-- **Poincaré variance bound for `stochH` (`appendix-de-proof.tex` eq. (54))** in terms of
`𝔼[frobSq Z]`. -/
theorem integral_norm_sub_stochH_sq_le_integral_frobSq {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k : Fin K) :
    let μ := stochGaussianMeasure L M
    ∫ X, ‖stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ‖ ^ 2 ∂μ ≤
      (25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
        (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := by
  intro μ
  let v : Fin K → ℝ≥0 := fun k' ↦ ⟨(M k' : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _)⟩
  have hpos : 0 < -z := neg_pos.mpr hz
  have hP := integral_norm_sub_integral_sq_le_complexGaussianMatrixPi L M v
    (contDiff_stochH A Atilde hz R k)
    (by rw [← stochGaussianMeasure_def]; exact memLp_stochH A Atilde hz R k)
    (fun l t m ↦ by
      rw [← stochGaussianMeasure_def]
      exact memLp_wirtingerDeriv_stochH_single A Atilde hz R k l t m)
    (fun l t m ↦ by
      rw [← stochGaussianMeasure_def]
      exact memLp_conjWirtingerDeriv_stochH_single A Atilde hz R k l t m)
  rw [← stochGaussianMeasure_def] at hP
  let U : Matrix ιt ιt ℂ := (Atilde k)ᴴ * Atilde k * stochPsiTilde A Atilde z
  let V : Matrix ιr ιr ℂ := stochPsi A Atilde z * R
  have hU_norm : ‖U‖ ≤ ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (l2_opNorm_stochPsiTilde_le A Atilde hz) (norm_nonneg _))
  have hV_norm : ‖V‖ ≤ (-z)⁻¹ * ‖R‖ :=
    (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_stochPsi_le A Atilde hz) (norm_nonneg _))
  have hpt : ∀ (l : Fin K) (X : ∀ k', Matrix (Fin (L k')) (Fin (M k')) ℂ),
      ∑ t : Fin (L l), ∑ m : Fin (M l),
        (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2) ≤
        (25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          frobSq (sumFactorMatrix A X Atilde) := fun l X ↦ by
    let Z := sumFactorMatrix A X Atilde
    let Q := resolventMat Z z
    let D₁ : Matrix (Fin (M l)) (Fin (L l)) ℂ :=
      Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U * Zᴴ * V * Q * A l
    let D₂ : Matrix (Fin (L l)) (Fin (M l)) ℂ :=
      (A l)ᴴ * (V * Q * Z * U - Q * Z * U * Zᴴ * V * Q * Z) * (Atilde l)ᴴ
    have hsum_split : ∑ t : Fin (L l), ∑ m : Fin (M l),
          (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
            ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2) =
        frobSq D₁ + frobSq D₂ := by
      have hw : ∀ t m,
          ‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 = ‖D₁ m t‖ ^ 2 := fun t m ↦ by
        rw [wirtingerDeriv_stochH_single A Atilde hz R k l t m X]
      have hc : ∀ t m,
          ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 = ‖D₂ t m‖ ^ 2 := fun t m ↦ by
        rw [conjWirtingerDeriv_stochH_single A Atilde hz R k l t m X]
      simp only [Finset.sum_add_distrib, hw, hc]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t m ↦ ‖D₁ m t‖ ^ 2),
        ← frobSq_eq_sum D₁, ← frobSq_eq_sum D₂]
    have hD1 : frobSq D₁ ≤
        (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
      have hfac : D₁ = (Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U) * Zᴴ * (V * Q * A l) :=
        by simp only [D₁, Matrix.mul_assoc]
      have hfrob := hfac ▸ frobSq_mul_mul_le (Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U)
        Zᴴ (V * Q * A l)
      rw [frobSq_conjTranspose] at hfrob
      have hL : ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U‖ ≤
          ‖Atilde l‖ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹) := by
        calc ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U‖
            ≤ ‖Atilde l‖ * ‖(1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z‖ * ‖U‖ := l2_opNorm_mul3 _ _ _
          _ ≤ ‖Atilde l‖ * 1 * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (l2_opNorm_one_sub_conjTranspose_mul_resolventMat_mul_le Z hz) (norm_nonneg _))
                hU_norm (norm_nonneg _) (by positivity)
          _ = ‖Atilde l‖ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹) := by ring
      have hR : ‖V * Q * A l‖ ≤ (-z)⁻¹ ^ 2 * ‖R‖ * ‖A l‖ := by
        calc ‖V * Q * A l‖ ≤ ‖V‖ * ‖Q‖ * ‖A l‖ := l2_opNorm_mul3 _ _ _
          _ ≤ ((-z)⁻¹ * ‖R‖) * (-z)⁻¹ * ‖A l‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hV_norm (l2_opNorm_resolventMat_le Z hz)
                (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = (-z)⁻¹ ^ 2 * ‖R‖ * ‖A l‖ := by ring
      have hLsq : ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U‖ ^ 2 ≤
          (‖Atilde l‖ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹)) ^ 2 := by
        nlinarith [norm_nonneg (Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U)]
      have hRsq : ‖V * Q * A l‖ ^ 2 ≤ ((-z)⁻¹ ^ 2 * ‖R‖ * ‖A l‖) ^ 2 := by
        nlinarith [norm_nonneg (V * Q * A l)]
      calc frobSq D₁
          ≤ ‖Atilde l * ((1 : Matrix ιt ιt ℂ) - Zᴴ * Q * Z) * U‖ ^ 2 * frobSq Z *
              ‖V * Q * A l‖ ^ 2 := hfrob
        _ ≤ (‖Atilde l‖ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹)) ^ 2 * frobSq Z *
              ((-z)⁻¹ ^ 2 * ‖R‖ * ‖A l‖) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hLsq (frobSq_nonneg Z)) hRsq
              (sq_nonneg _) (mul_nonneg (sq_nonneg _) (frobSq_nonneg Z))
        _ = (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
              (‖Atilde l‖ ^ 2 * ‖A l‖ ^ 2) * frobSq Z := by ring
        _ = (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
              (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
            rw [l2_opNorm_sq_eq_conjTranspose_mul (Atilde l),
              l2_opNorm_mul_conjTranspose_self_eq' (A l)]
    have hD2 : frobSq D₂ ≤
        (17 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
          (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
      let P₁ : Matrix (Fin (L l)) (Fin (M l)) ℂ := ((A l)ᴴ * V * Q) * Z * (U * (Atilde l)ᴴ)
      let P₂ : Matrix (Fin (L l)) (Fin (M l)) ℂ :=
        ((A l)ᴴ * (Q * Z) * U) * Zᴴ * (V * (Q * Z) * (Atilde l)ᴴ)
      have hD2_eq : D₂ = P₁ - P₂ := by
        simp only [D₂, P₁, P₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hsub := hD2_eq ▸ frobSq_sub_le P₁ P₂
      have hP1 : frobSq P₁ ≤
          (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
            (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
        have hL : ‖(A l)ᴴ * V * Q‖ ≤ ‖A l‖ * ((-z)⁻¹ ^ 2 * ‖R‖) := by
          calc ‖(A l)ᴴ * V * Q‖ ≤ ‖(A l)ᴴ‖ * ‖V‖ * ‖Q‖ := l2_opNorm_mul3 _ _ _
            _ ≤ ‖A l‖ * ((-z)⁻¹ * ‖R‖) * (-z)⁻¹ := by
                rw [Matrix.l2_opNorm_conjTranspose]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _))
                  (l2_opNorm_resolventMat_le Z hz) (norm_nonneg _) (by positivity)
            _ = ‖A l‖ * ((-z)⁻¹ ^ 2 * ‖R‖) := by ring
        have hR : ‖U * (Atilde l)ᴴ‖ ≤ ‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * ‖Atilde l‖ := by
          calc ‖U * (Atilde l)ᴴ‖ ≤ ‖U‖ * ‖(Atilde l)ᴴ‖ := Matrix.l2_opNorm_mul _ _
            _ ≤ (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹) * ‖Atilde l‖ := by
                rw [Matrix.l2_opNorm_conjTranspose]
                exact mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)
        have hLsq : ‖(A l)ᴴ * V * Q‖ ^ 2 ≤ (‖A l‖ * ((-z)⁻¹ ^ 2 * ‖R‖)) ^ 2 := by
          nlinarith [norm_nonneg ((A l)ᴴ * V * Q)]
        have hRsq : ‖U * (Atilde l)ᴴ‖ ^ 2 ≤
            (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * ‖Atilde l‖) ^ 2 := by
          nlinarith [norm_nonneg (U * (Atilde l)ᴴ)]
        calc frobSq P₁ ≤ ‖(A l)ᴴ * V * Q‖ ^ 2 * frobSq Z * ‖U * (Atilde l)ᴴ‖ ^ 2 :=
              frobSq_mul_mul_le _ _ _
          _ ≤ (‖A l‖ * ((-z)⁻¹ ^ 2 * ‖R‖)) ^ 2 * frobSq Z *
                (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹ * ‖Atilde l‖) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hLsq (frobSq_nonneg Z)) hRsq
                (sq_nonneg _) (mul_nonneg (sq_nonneg _) (frobSq_nonneg Z))
          _ = (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
                (‖Atilde l‖ ^ 2 * ‖A l‖ ^ 2) * frobSq Z := by ring
          _ = (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
                (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
              rw [l2_opNorm_sq_eq_conjTranspose_mul (Atilde l),
                l2_opNorm_mul_conjTranspose_self_eq' (A l)]
      have hP2 : frobSq P₂ ≤
          (1 / 16 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
            (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
        have hqz := l2_opNorm_resolventMat_mul_le Z hz
        have hL : ‖(A l)ᴴ * (Q * Z) * U‖ ≤
            ‖A l‖ * (2 * Real.sqrt (-z))⁻¹ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹) := by
          calc ‖(A l)ᴴ * (Q * Z) * U‖ ≤ ‖(A l)ᴴ‖ * ‖Q * Z‖ * ‖U‖ := l2_opNorm_mul3 _ _ _
            _ ≤ ‖A l‖ * (2 * Real.sqrt (-z))⁻¹ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹) := by
                rw [Matrix.l2_opNorm_conjTranspose]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hqz (norm_nonneg _)) hU_norm
                  (norm_nonneg _) (by positivity)
        have hR : ‖V * (Q * Z) * (Atilde l)ᴴ‖ ≤
            (-z)⁻¹ * ‖R‖ * (2 * Real.sqrt (-z))⁻¹ * ‖Atilde l‖ := by
          calc ‖V * (Q * Z) * (Atilde l)ᴴ‖ ≤ ‖V‖ * ‖Q * Z‖ * ‖(Atilde l)ᴴ‖ :=
                l2_opNorm_mul3 _ _ _
            _ ≤ ((-z)⁻¹ * ‖R‖) * (2 * Real.sqrt (-z))⁻¹ * ‖Atilde l‖ := by
                rw [Matrix.l2_opNorm_conjTranspose]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hV_norm hqz (norm_nonneg _) (by positivity)) (norm_nonneg _)
        have hLsq : ‖(A l)ᴴ * (Q * Z) * U‖ ^ 2 ≤
            (‖A l‖ * (2 * Real.sqrt (-z))⁻¹ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹)) ^ 2 := by
          nlinarith [norm_nonneg ((A l)ᴴ * (Q * Z) * U)]
        have hRsq : ‖V * (Q * Z) * (Atilde l)ᴴ‖ ^ 2 ≤
            ((-z)⁻¹ * ‖R‖ * (2 * Real.sqrt (-z))⁻¹ * ‖Atilde l‖) ^ 2 := by
          nlinarith [norm_nonneg (V * (Q * Z) * (Atilde l)ᴴ)]
        have hsq_rt : ((2 * Real.sqrt (-z))⁻¹) ^ 2 = (1 / 4 : ℝ) * (-z)⁻¹ := by
          rw [inv_pow, mul_pow, Real.sq_sqrt hpos.le]; ring
        calc frobSq P₂ ≤ ‖(A l)ᴴ * (Q * Z) * U‖ ^ 2 * frobSq Zᴴ *
              ‖V * (Q * Z) * (Atilde l)ᴴ‖ ^ 2 := frobSq_mul_mul_le _ _ _
          _ = ‖(A l)ᴴ * (Q * Z) * U‖ ^ 2 * frobSq Z * ‖V * (Q * Z) * (Atilde l)ᴴ‖ ^ 2 := by
              rw [frobSq_conjTranspose]
          _ ≤ (‖A l‖ * (2 * Real.sqrt (-z))⁻¹ * (‖(Atilde k)ᴴ * Atilde k‖ * (-z)⁻¹)) ^ 2 *
                frobSq Z * ((-z)⁻¹ * ‖R‖ * (2 * Real.sqrt (-z))⁻¹ * ‖Atilde l‖) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hLsq (frobSq_nonneg Z)) hRsq
                (sq_nonneg _) (mul_nonneg (sq_nonneg _) (frobSq_nonneg Z))
          _ = ((((2 * Real.sqrt (-z))⁻¹) ^ 2) * (((2 * Real.sqrt (-z))⁻¹) ^ 2)) *
                (-z)⁻¹ ^ 4 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
                (‖Atilde l‖ ^ 2 * ‖A l‖ ^ 2) * frobSq Z := by ring
          _ = (1 / 16 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
                (‖Atilde l‖ ^ 2 * ‖A l‖ ^ 2) * frobSq Z := by rw [hsq_rt]; ring
          _ = (1 / 16 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
                (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) * frobSq Z := by
              rw [l2_opNorm_sq_eq_conjTranspose_mul (Atilde l),
                l2_opNorm_mul_conjTranspose_self_eq' (A l)]
      linarith
    rw [hsum_split]
    linarith
  have hfrob_int : Integrable (fun X ↦ frobSq (sumFactorMatrix A X Atilde)) μ :=
    integrable_frobSq_sumFactorMatrix A Atilde
  have hsum_l : ∀ l : Fin K, ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
        (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ ≤
      (25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
        (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := fun l ↦ by
    have hsq_int : ∀ t m, Integrable (fun X ↦
        ‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2) μ := fun t m ↦
      (memLp_wirtingerDeriv_stochH_single A Atilde hz R k l t m).norm.integrable_sq.add
        (memLp_conjWirtingerDeriv_stochH_single A Atilde hz R k l t m).norm.integrable_sq
    have hinner : ∀ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
          (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
            ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ =
        ∫ X, ∑ m : Fin (M l),
          (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
            ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ := fun t ↦
      (integral_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m).symm
    have hsum_int : Integrable (fun X ↦ ∑ t : Fin (L l), ∑ m : Fin (M l),
        (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2)) μ :=
      integrable_finset_sum_fun Finset.univ fun t _ ↦
        integrable_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m
    have houter : ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
          (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
            ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ =
        ∫ X, ∑ t : Fin (L l), ∑ m : Fin (M l),
          (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
            ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
              (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ := by
      calc ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
            (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
                (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
              ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
                (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ
          = ∑ t : Fin (L l), ∫ X, ∑ m : Fin (M l),
              (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
                  (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
                ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
                  (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ :=
            Finset.sum_congr rfl fun t _ ↦ hinner t
        _ = ∫ X, ∑ t : Fin (L l), ∑ m : Fin (M l),
              (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
                  (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
                ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
                  (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ :=
            (integral_finset_sum_fun Finset.univ fun t _ ↦
              integrable_finset_sum_fun Finset.univ fun m _ ↦ hsq_int t m).symm
    rw [houter, ← integral_const_mul]
    exact integral_mono hsum_int (hfrob_int.const_mul _) (hpt l)
  refine hP.trans ?_
  have hsum_all : ∑ l : Fin K, (v l : ℝ) * ∑ t : Fin (L l), ∑ m : Fin (M l), ∫ X,
        (‖TauCeti.wirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2 +
          ‖TauCeti.conjWirtingerDeriv (stochH A Atilde z R k) X
            (Pi.single l (Matrix.single t m 1))‖ ^ 2) ∂μ ≤
      ∑ l : Fin K, (M l : ℝ)⁻¹ * ((25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 *
        ‖R‖ ^ 2 * (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) :=
    Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (hsum_l l) (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine hsum_all.trans_eq ?_
  calc ∑ l : Fin K, (M l : ℝ)⁻¹ * ((25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 *
          ‖R‖ ^ 2 * (‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ)
      = ∑ l : Fin K, ((25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) *
          ((M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) :=
        Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ((25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ) *
          ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖ :=
        (Finset.mul_sum _ _ _).symm
    _ = (25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
          (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
          ∫ X, frobSq (sumFactorMatrix A X Atilde) ∂μ := by ring

/-- **Poincaré variance bound for `stochH` (`appendix-de-proof.tex` eq. (54))**:
`Var(h_k) = O(|z|⁻⁶)` (hence `O(|z|⁻⁶ + |z|⁻⁸)`). -/
theorem integral_norm_sub_stochH_sq_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) (k : Fin K) :
    let μ := stochGaussianMeasure L M
    ∫ X, ‖stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ‖ ^ 2 ∂μ ≤
      (25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
        (∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖) *
        ((Fintype.card ιr : ℝ) * ∑ l : Fin K,
          ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖) := by
  have hpos : 0 < -z := neg_pos.mpr hz
  have hc_nn : 0 ≤ (25 / 8 : ℝ) * (-z)⁻¹ ^ 6 * ‖(Atilde k)ᴴ * Atilde k‖ ^ 2 * ‖R‖ ^ 2 *
      ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖ :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (norm_nonneg _)) (norm_nonneg _))
  exact (integral_norm_sub_stochH_sq_le_integral_frobSq A Atilde hz R k).trans
    (mul_le_mul_of_nonneg_left (integral_frobSq_sumFactorMatrix_le A Atilde) hc_nn)

/-- **Stochastic step for Theorem 1 (`appendix-de-proof.tex` eq. (59))**:
non-asymptotic `O(N_r⁻¹ |z|⁻⁴)` bound on `‖Tr(R * (𝔼[Q] - Ψ))‖`. -/
theorem norm_trace_mul_expect_resolvent_sub_psi_le {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) :
    let μ := stochGaussianMeasure L M
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖
    let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
      ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖
    ‖(R * ((∫ X, resolventMat (sumFactorMatrix A X Atilde) z ∂μ) -
        stochPsi A Atilde z)).trace‖ ≤
      (5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ * S ^ 2 * E := by
  intro μ S E
  have hpos : 0 < -z := neg_pos.mpr hz
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hE_nn : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
      (norm_nonneg _))
  rw [stoch_trace_sub_psi_eq_sum_cov A Atilde hz R]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Fin K,
      ‖(-z : ℂ) * ∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
          (stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ) ∂μ‖ ≤
        (5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ *
          ((M k : ℝ)⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖) * S * E := fun k ↦ by
    have hg_mem : MemLp (fun X ↦ stochG A Atilde z k X - stochGBar A Atilde z k) 2 μ :=
      (memLp_stochG A Atilde hz k 2).sub (memLp_const _)
    have hh_mem : MemLp (fun X ↦ stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ) 2 μ :=
      (memLp_stochH A Atilde hz R k).sub (memLp_const _)
    have hcs := norm_integral_ofReal_mul_le_sqrt hg_mem hh_mem
    have hvar_eq : ∫ X, (stochG A Atilde z k X - stochGBar A Atilde z k) ^ 2 ∂μ =
        variance (stochG A Atilde z k) μ := by
      rw [variance_eq_integral (memLp_stochG A Atilde hz k 2).aemeasurable, ← stochGBar_def]
    rw [hvar_eq] at hcs
    have hvg := variance_stochG_le A Atilde hz k
    have hvh := integral_norm_sub_stochH_sq_le A Atilde hz R k
    have hvg_nn : 0 ≤ variance (stochG A Atilde z k) μ := variance_nonneg _ _
    have hvh_nn : 0 ≤ ∫ X, ‖stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hprod_le : variance (stochG A Atilde z k) μ *
          ∫ X, ‖stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ‖ ^ 2 ∂μ ≤
        ((5 / 2 : ℝ) * (M k : ℝ)⁻¹ * (-z)⁻¹ ^ 5 *
          ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖ * ‖R‖ * S * E) ^ 2 := by
      have hmul := mul_le_mul hvg hvh hvh_nn (by positivity)
      exact hmul.trans_eq (by ring)
    have hsqrt : Real.sqrt (variance (stochG A Atilde z k) μ *
          ∫ X, ‖stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ‖ ^ 2 ∂μ) ≤
        (5 / 2 : ℝ) * (M k : ℝ)⁻¹ * (-z)⁻¹ ^ 5 *
          ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖ * ‖R‖ * S * E :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩
    have hnorm_z : ‖(-z : ℂ)‖ = -z := by
      rw [← Complex.ofReal_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [norm_mul, hnorm_z]
    calc (-z) * ‖∫ X, ((stochG A Atilde z k X - stochGBar A Atilde z k : ℝ) : ℂ) *
            (stochH A Atilde z R k X - ∫ Y, stochH A Atilde z R k Y ∂μ) ∂μ‖
        ≤ (-z) * ((5 / 2 : ℝ) * (M k : ℝ)⁻¹ * (-z)⁻¹ ^ 5 *
            ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖ * ‖R‖ * S * E) :=
          mul_le_mul_of_nonneg_left (hcs.trans hsqrt) hpos.le
      _ = (5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ *
            ((M k : ℝ)⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖) * S * E := by
          have hzne : (-z) ≠ 0 := hpos.ne'
          field_simp [hzne]
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
  calc ∑ k : Fin K, (5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ *
          ((M k : ℝ)⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖) * S * E
      = ∑ k : Fin K, ((5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ * S * E) *
          ((M k : ℝ)⁻¹ * ‖(Atilde k)ᴴ * Atilde k‖ * ‖A k * (A k)ᴴ‖) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ((5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ * S * E) * S := (Finset.mul_sum _ _ _).symm
    _ = (5 / 2 : ℝ) * (-z)⁻¹ ^ 4 * ‖R‖ * S ^ 2 * E := by ring

/-- Polynomial-form stochastic bound matching `appendix-de-proof.tex` eq. (59):
`‖Tr(R * (𝔼[Q] - Ψ))‖ ≤ (5 / 2) * (|z|⁻⁴ + |z|⁻⁵) * ‖R‖ * S² * E`. -/
theorem norm_trace_mul_expect_resolvent_sub_psi_le_poly {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt] {L M : Fin K → ℕ}
    (A : ∀ k, Matrix ιr (Fin (L k)) ℂ) (Atilde : ∀ k, Matrix (Fin (M k)) ιt ℂ)
    {z : ℝ} (hz : z < 0) (R : Matrix ιr ιr ℂ) :
    let μ := stochGaussianMeasure L M
    let S := ∑ l : Fin K, (M l : ℝ)⁻¹ * ‖(Atilde l)ᴴ * Atilde l‖ * ‖A l * (A l)ᴴ‖
    let E := (Fintype.card ιr : ℝ) * ∑ l : Fin K,
      ((Fintype.card ιt : ℝ) / (M l : ℝ)) * ‖A l * (A l)ᴴ‖ * ‖(Atilde l)ᴴ * Atilde l‖
    ‖(R * ((∫ X, resolventMat (sumFactorMatrix A X Atilde) z ∂μ) -
        stochPsi A Atilde z)).trace‖ ≤
      (5 / 2 : ℝ) * ((-z)⁻¹ ^ 4 + (-z)⁻¹ ^ 5) * ‖R‖ * S ^ 2 * E := by
  intro μ S E
  have hpos : 0 < -z := neg_pos.mpr hz
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hE_nn : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
      (norm_nonneg _))
  refine (norm_trace_mul_expect_resolvent_sub_psi_le A Atilde hz R).trans ?_
  have hpow : (-z)⁻¹ ^ 4 ≤ (-z)⁻¹ ^ 4 + (-z)⁻¹ ^ 5 := le_add_of_nonneg_right (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (norm_nonneg _))
      (sq_nonneg _)) hE_nn

end

end Papers.arxiv_2607_17877

end
