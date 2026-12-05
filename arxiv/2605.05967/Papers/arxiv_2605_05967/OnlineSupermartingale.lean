module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.OnlineConfidence

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2605_05967.OfflineEstimation
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Online Kernelized Bandits: Adaptive Self-Normalized Supermartingale Confidence

Formalizes the deterministic Gram Cauchy-Schwarz bound, Schur-complement quadratic-form
telescoping, stepwise 1D Gaussian-mixture supermartingale
(`measureReal_exists_krrQuadForm_gt_le`), single-region misspecified confidence
(`measureReal_online_confidence_bound`), and the Gaussian counterexample to the undoubled
exploration bonus `\eqref{eq:betachoice}`.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_05967
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
private lemma posSemidef_submatrix_castSucc {X : Type*} (k : X → X → ℝ) {N : ℕ}
    (xs : Fin N → X) (x : X) (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) :
    Matrix.PosSemidef (kernelGramMatrix k xs) := by
  convert hK.submatrix Fin.castSucc; ext i j; simp [Fin.snoc_castSucc]
private lemma le_add_mul_log_var {σ_sq lam κ : ℝ} (hlam : 0 < lam) (hnn : 0 ≤ σ_sq)
    (hle : σ_sq ≤ κ) : σ_sq ≤ (lam + κ) * Real.log (1 + lam⁻¹ * σ_sq) := by
  set u := lam⁻¹ * σ_sq; have hu : 0 ≤ u := mul_nonneg (inv_nonneg.mpr hlam.le) hnn
  have h1u : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at hinv
  have hdiv : u / (1 + u) ≤ Real.log (1 + u) := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
    linarith
  have huc : u ≤ κ / lam :=
    (div_eq_inv_mul κ lam).symm ▸ mul_le_mul_of_nonneg_left hle (by positivity)
  have hu_log : u ≤ (1 + κ / lam) * Real.log (1 + u) :=
    (show u = (1 + u) * (u / (1 + u)) by field_simp [h1u.ne']).trans_le
      ((mul_le_mul_of_nonneg_left hdiv h1u.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))))
  nlinarith [mul_le_mul_of_nonneg_left hu_log hlam.le,
    show lam * u = σ_sq by dsimp [u]; field_simp [hlam.ne'],
    show lam * (1 + κ / lam) = lam + κ by field_simp [hlam.ne']]
/-! ### Self-Normalized Adaptive RKHS Confidence Bounds -/
section AdaptiveConfidence
/-- Regularized empirical quadratic form `e ⬝ᵥ (K_zs *ᵥ ((K_zs + lam • I)⁻¹ *ᵥ e))`. -/
def krrQuadForm {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X) (e : Fin m → ℝ)
    (lam : ℝ) : ℝ :=
  e ⬝ᵥ (kernelGramMatrix k zs *ᵥ
    ((kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ e))
/-- Definitional equality for `krrQuadForm`. -/
lemma krrQuadForm_def {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X) (e : Fin m → ℝ)
    (lam : ℝ) : krrQuadForm k zs e lam = e ⬝ᵥ (kernelGramMatrix k zs *ᵥ
      ((kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ e)) := by rfl
/-- On zero sample points, `krrQuadForm` vanishes. -/
@[simp, grind =] lemma krrQuadForm_zero {X : Type*} (k : X → X → ℝ) (zs : Fin 0 → X)
    (e : Fin 0 → ℝ) (lam : ℝ) : krrQuadForm k zs e lam = 0 := by simp [krrQuadForm]
/-- On zero observation noise, `krrQuadForm` vanishes. -/
@[simp, grind =] lemma krrQuadForm_zero_obs {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X)
    (lam : ℝ) : krrQuadForm k zs 0 lam = 0 := by simp [krrQuadForm]
private lemma gram_add_smul_inv_mulVec {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k zs)) (hlam : 0 < lam)
    (v : Fin m → ℝ) : kernelGramMatrix k zs *ᵥ
      ((kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ v) +
    lam • ((kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ v) = v := by
  set A := kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ)
  have h : A *ᵥ (A⁻¹ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp (isUnit_kernelGramMatrix_add_smul k zs hK hlam)),
    Matrix.one_mulVec]
  conv_rhs => rw [← h]
  dsimp [A]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
/-- Resolvent identity `krrQuadForm k zs e lam = e ⬝ᵥ e - lam * (e ⬝ᵥ ((K + lam • I)⁻¹ *ᵥ e))`.
-/
theorem krrQuadForm_eq_sub {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X) (e : Fin m → ℝ)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k zs)) (hlam : 0 < lam) :
    krrQuadForm k zs e lam = e ⬝ᵥ e - lam * (e ⬝ᵥ
      ((kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ e)) := by
  rw [krrQuadForm_def, eq_sub_of_add_eq (gram_add_smul_inv_mulVec k zs hK hlam e),
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
/-- Nonnegativity of `krrQuadForm` when `K` is positive semidefinite and `lam > 0`. -/
theorem krrQuadForm_nonneg {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X) (e : Fin m → ℝ)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k zs)) (hlam : 0 < lam) :
    0 ≤ krrQuadForm k zs e lam := by
  set u := (kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ e
  rw [krrQuadForm_def]; change 0 ≤ e ⬝ᵥ (kernelGramMatrix k zs *ᵥ u)
  rw [← gram_add_smul_inv_mulVec k zs hK hlam e, add_dotProduct, smul_dotProduct, smul_eq_mul]
  nlinarith [show 0 ≤ u ⬝ᵥ (kernelGramMatrix k zs *ᵥ u) by
      simpa using hK.dotProduct_mulVec_nonneg u,
    show 0 ≤ (kernelGramMatrix k zs *ᵥ u) ⬝ᵥ (kernelGramMatrix k zs *ᵥ u) from
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _]
private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) : x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
/-- Exact Schur-complement quadratic-form update upon appending `(z, ξ)` to `(zs, e)`. -/
theorem krrQuadForm_snoc {X : Type*} (k : X → X → ℝ) {m : ℕ} (zs : Fin m → X) (z : X)
    (e : Fin m → ℝ) (ξ : ℝ) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc zs z))) (hlam : 0 < lam) :
    krrQuadForm k (Fin.snoc zs z) (Fin.snoc e ξ) lam = krrQuadForm k zs e lam + ξ ^ 2 -
      lam * (ξ - unnormKRR k zs e lam z) ^ 2 / (lam + unnormPosteriorVar k zs lam z) := by
  have hKs := posSemidef_submatrix_castSucc k zs z hK
  set A := kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ)
  set A' := kernelGramMatrix k (Fin.snoc zs z) + lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
  set v := kernelEvalVec k zs z; set u := A⁻¹ *ᵥ e; set w := A⁻¹ *ᵥ v
  set μ := unnormKRR k zs e lam z; set σ_sq := unnormPosteriorVar k zs lam z
  have hden : 0 < lam + σ_sq := by linarith [unnormPosteriorVar_nonneg k zs z hK hlam]
  set c : ℝ := (ξ - μ) / (lam + σ_sq)
  have hAu : A *ᵥ u = e := by simpa only [A, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] using gram_add_smul_inv_mulVec k zs hKs hlam e
  have hAw : A *ᵥ w = v := by simpa only [A, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] using gram_add_smul_inv_mulVec k zs hKs hlam v
  have hsy : ∀ j : Fin m, k z (zs j) = k (zs j) z := fun j ↦ by
    simpa [star_trivial] using (hK.isHermitian.apply (Fin.last m) j.castSucc).symm
  have hnl : ∀ j : Fin m, Fin.last m ≠ j.castSucc := fun j ↦ (Fin.castSucc_ne_last j).symm
  have hsol : A' *ᵥ Fin.snoc (u - c • w) c = Fin.snoc e ξ := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [A', Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hnl, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero, kernelGramMatrix_apply, hsy, Pi.sub_apply, Pi.smul_apply]
      have hvs : ∑ j : Fin m, k (zs j) z * (u j - c * w j) = μ - c * (v ⬝ᵥ w) := by
        simp only [μ, unnormKRR_apply, u, dotProduct, v, kernelEvalVec_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvs, show μ - c * (v ⬝ᵥ w) + (k z z + lam * 1) * c = μ + c * (lam + σ_sq) by
        change _ = μ + c * (lam + (k z z - v ⬝ᵥ w)); ring, div_mul_cancel₀ _ hden.ne']; ring
    · simp only [A', Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Fin.castSucc_inj,
        Fin.castSucc_ne_last j, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
        kernelGramMatrix_apply, Pi.sub_apply, Pi.smul_apply]
      have hAj := congrArg (· j) (show A *ᵥ (u - c • w) = e - c • v by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAu, hAw])
      simp only [Matrix.mulVec, dotProduct, A, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, kernelGramMatrix_apply, Pi.sub_apply, Pi.smul_apply] at hAj
      rw [hAj, show v j = k (zs j) z from kernelEvalVec_apply k zs z j]; ring
  have hiv : A'⁻¹ *ᵥ Fin.snoc e ξ = Fin.snoc (u - c • w) c := by
    rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A'
      ((Matrix.isUnit_iff_isUnit_det A').mp (isUnit_kernelGramMatrix_add_smul k _ hK hlam)),
      Matrix.one_mulVec]
  have hAs : A⁻¹ᵀ = A⁻¹ := by simpa [Matrix.IsHermitian] using
    (posDef_kernelGramMatrix_add_smul k zs hKs hlam).inv.posSemidef.isHermitian
  have hew : e ⬝ᵥ w = μ := by
    dsimp [w, μ]; rw [unnormKRR_apply, dotProduct_comm e (A⁻¹ *ᵥ v), dotProduct_mulVec_eq, hAs]
  rw [krrQuadForm_eq_sub k (Fin.snoc zs z) (Fin.snoc e ξ) hK hlam,
    krrQuadForm_eq_sub k zs e hKs hlam, hiv]
  have hd2 : Fin.snoc e ξ ⬝ᵥ Fin.snoc (u - c • w) c = e ⬝ᵥ u + (ξ - μ) ^ 2 / (lam + σ_sq) := by
    simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [show ∑ i : Fin m, e i * (u - c • w) i = (∑ i : Fin m, e i * u i) - c * μ by
      rw [← hew]; simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    dsimp [c]; field_simp [hden.ne']; ring
  change Fin.snoc e ξ ⬝ᵥ Fin.snoc e ξ - lam * (Fin.snoc e ξ ⬝ᵥ Fin.snoc (u - c • w) c) =
    (e ⬝ᵥ e - lam * (e ⬝ᵥ u)) + ξ ^ 2 - lam * (ξ - μ) ^ 2 / (lam + σ_sq)
  rw [show Fin.snoc e ξ ⬝ᵥ Fin.snoc e ξ = e ⬝ᵥ e + ξ ^ 2 by
    simp [dotProduct, Fin.sum_univ_castSucc, sq], hd2]; ring
/-- **Deterministic `m × m` Gram Cauchy–Schwarz bound**: `|unnormKRR k zs e lam x| ≤
(unnormPosteriorStd k zs lam x / √lam) * √(krrQuadForm k zs e lam)`. -/
theorem abs_unnormKRR_le_posteriorStd_mul_quadForm {X : Type*} (k : X → X → ℝ) {m : ℕ}
    (zs : Fin m → X) (e : Fin m → ℝ) (x : X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc zs x))) (hlam : 0 < lam) :
    |unnormKRR k zs e lam x| ≤
      (unnormPosteriorStd k zs lam x / Real.sqrt lam) * Real.sqrt (krrQuadForm k zs e lam) := by
  set Q := krrQuadForm k zs e lam; set μ := unnormKRR k zs e lam x
  set σ_sq := unnormPosteriorVar k zs lam x
  have hσ : 0 ≤ σ_sq := unnormPosteriorVar_nonneg k zs x hK hlam
  have hd : 0 < lam + σ_sq := by linarith
  have hqn : ∀ ξ : ℝ, 0 ≤ (lam + σ_sq) * Q + σ_sq * ξ ^ 2 + 2 * lam * μ * ξ - lam * μ ^ 2 := by
    intro ξ; have h0 := krrQuadForm_nonneg k (Fin.snoc zs x) (Fin.snoc e ξ) hK hlam
    rw [krrQuadForm_snoc k zs x e ξ hK hlam] at h0; have h1 := mul_nonneg hd.le h0
    have : (lam + σ_sq) * (Q + ξ ^ 2 - lam * (ξ - μ) ^ 2 / (lam + σ_sq)) =
        (lam + σ_sq) * Q + σ_sq * ξ ^ 2 + 2 * lam * μ * ξ - lam * μ ^ 2 := by
      field_simp [hd.ne']; ring
    linarith
  have hcs : μ ^ 2 ≤ (σ_sq / lam) * Q := by
    rcases eq_or_lt_of_le hσ with hσ0 | hσp
    · rcases eq_or_ne μ 0 with hμ | hμ
      · rw [hμ, ← hσ0]; norm_num
      · have hq := hqn (-Q / (2 * μ)); rw [← hσ0] at hq
        have hs : (lam + 0) * Q + 0 * (-Q / (2 * μ)) ^ 2 + 2 * lam * μ * (-Q / (2 * μ)) -
            lam * μ ^ 2 = -(lam * μ ^ 2) := by field_simp [hμ]; ring
        rw [hs] at hq; linarith [mul_pos hlam (sq_pos_of_ne_zero hμ)]
    · have hq := hqn (-(lam * μ / σ_sq))
      have hs : (lam + σ_sq) * Q + σ_sq * (-(lam * μ / σ_sq)) ^ 2 + 2 * lam * μ *
          (-(lam * μ / σ_sq)) - lam * μ ^ 2 = (lam + σ_sq) * (Q - lam * μ ^ 2 / σ_sq) := by
        field_simp [hσp.ne']; ring
      rw [hs] at hq
      nlinarith [mul_le_mul_of_nonneg_left (show lam * μ ^ 2 / σ_sq ≤ Q by nlinarith)
        (div_nonneg hσ hlam.le),
        show (σ_sq / lam) * (lam * μ ^ 2 / σ_sq) = μ ^ 2 by field_simp [hlam.ne', hσp.ne']]
  rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt hcs).trans_eq (by
    rw [Real.sqrt_mul (div_nonneg hσ hlam.le), Real.sqrt_div hσ, unnormPosteriorStd_def])
private lemma rkhs_ker_inner {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ} (hk : RKHS.IsScalarIdKernel H k)
    (a b : X) : ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b := by
  rw [RKHS.inner_kerFun, RKHS.kerFun_apply, (RKHS.isScalarIdKernel_iff H k).mp hk b a]
  simp [hk.symm b a]
private lemma rkhs_sum_ker_inner {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ} (hk : RKHS.IsScalarIdKernel H k)
    {m : ℕ} (zs : Fin m → X) (w : Fin m → ℝ) :
    ⟪∑ i : Fin m, w i • RKHS.kerFun H (zs i) 1, ∑ j : Fin m, w j • RKHS.kerFun H (zs j) 1⟫_ℝ =
      w ⬝ᵥ (kernelGramMatrix k zs *ᵥ w) := by
  rw [sum_inner]; simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
    rkhs_ker_inner hk, dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- **Deterministic RKHS KRR bias bound**: for `fStar : H` and `lam > 0`,
`|unnormKRR k zs (fStar ∘ zs) lam x - fStar x| ≤ ‖fStar‖ * unnormPosteriorStd k zs lam x`. -/
theorem abs_unnormKRR_sub_le_norm_mul_posteriorStd {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) (fStar : H) {m : ℕ} (zs : Fin m → X) (x : X)
    {lam : ℝ} (hlam : 0 < lam) :
    |unnormKRR k zs (fun i ↦ fStar (zs i)) lam x - fStar x| ≤
      ‖fStar‖ * unnormPosteriorStd k zs lam x := by
  have hfi : ∀ a : X, ⟪fStar, RKHS.kerFun H a 1⟫_ℝ = fStar a := fun a ↦ by
    rw [RKHS.inner_kerFun]; simp
  have hK := posSemidef_kernelGramMatrix_of_isScalarIdKernel hk zs
  set A := kernelGramMatrix k zs + lam • (1 : Matrix (Fin m) (Fin m) ℝ)
  set v := kernelEvalVec k zs x; set w := A⁻¹ *ᵥ v
  have hAs : A⁻¹ᵀ = A⁻¹ := by simpa [Matrix.IsHermitian] using
    (posDef_kernelGramMatrix_add_smul k zs hK hlam).inv.posSemidef.isHermitian
  have hKw : kernelGramMatrix k zs *ᵥ w = v - lam • w :=
    eq_sub_of_add_eq (gram_add_smul_inv_mulVec k zs hK hlam v)
  set g : H := (∑ i : Fin m, w i • RKHS.kerFun H (zs i) 1) - RKHS.kerFun H x 1
  have hfg : ⟪fStar, g⟫_ℝ = unnormKRR k zs (fun i ↦ fStar (zs i)) lam x - fStar x := by
    have hkw : unnormKRR k zs (fun i ↦ fStar (zs i)) lam x = ∑ i : Fin m, w i * fStar (zs i) := by
      rw [unnormKRR_apply]; change v ⬝ᵥ (A⁻¹ *ᵥ fun i ↦ fStar (zs i)) = w ⬝ᵥ _
      rw [dotProduct_mulVec_eq, hAs]
    simp only [g, inner_sub_right, inner_sum, real_inner_smul_right, hfi, hkw]
  have hgg : ‖g‖ ^ 2 ≤ unnormPosteriorVar k zs lam x := by
    rw [← real_inner_self_eq_norm_sq]
    have hsx : ⟪∑ i : Fin m, w i • RKHS.kerFun H (zs i) 1, RKHS.kerFun H x 1⟫_ℝ = v ⬝ᵥ w := by
      rw [sum_inner]; simp only [real_inner_smul_left, rkhs_ker_inner hk, dotProduct, v,
        kernelEvalVec_apply, mul_comm]
    have hge : ⟪g, g⟫_ℝ = ⟪∑ i : Fin m, w i • RKHS.kerFun H (zs i) 1,
          ∑ j : Fin m, w j • RKHS.kerFun H (zs j) 1⟫_ℝ -
        2 * ⟪∑ i : Fin m, w i • RKHS.kerFun H (zs i) 1, RKHS.kerFun H x 1⟫_ℝ +
        ⟪RKHS.kerFun H x 1, RKHS.kerFun H x 1⟫_ℝ := by
      simp only [g, inner_sub_left, inner_sub_right]
      rw [real_inner_comm (RKHS.kerFun H x 1)]; ring
    rw [hge, rkhs_sum_ker_inner hk, hsx, rkhs_ker_inner hk x x, hKw, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_comm w v, unnormPosteriorVar_apply]
    have hww : 0 ≤ lam * (w ⬝ᵥ w) :=
      mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    change (v ⬝ᵥ w - lam * (w ⬝ᵥ w)) - 2 * (v ⬝ᵥ w) + k x x ≤ k x x - v ⬝ᵥ w; linarith
  rw [← hfg]; exact (abs_real_inner_le_norm fStar g).trans (mul_le_mul_of_nonneg_left
    (by rw [unnormPosteriorStd_def, ← Real.sqrt_sq (norm_nonneg g)]; exact Real.sqrt_le_sqrt hgg)
    (norm_nonneg fStar))
/-- Ordered list of active round indices in `{0, ..., t - 1}` at outcome `ω`. -/
def activeIdxList {Ω : Type*} (active : ℕ → Ω → Bool) : ℕ → Ω → List ℕ
  | 0, _ => []
  | t + 1, ω => if active t ω then activeIdxList active t ω ++ [t] else activeIdxList active t ω
/-- At round `0`, `activeIdxList` is empty. -/
@[simp, grind =] lemma activeIdxList_zero {Ω : Type*} (active : ℕ → Ω → Bool) (ω : Ω) :
    activeIdxList active 0 ω = [] := by rfl
/-- Step recursion for `activeIdxList`. -/
@[simp, grind =] lemma activeIdxList_succ {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeIdxList active (t + 1) ω =
      if active t ω then activeIdxList active t ω ++ [t] else activeIdxList active t ω := by rfl
private lemma mem_activeIdxList {Ω : Type*} {active : ℕ → Ω → Bool} {t s : ℕ} {ω : Ω}
    (hs : s ∈ activeIdxList active t ω) : s < t ∧ active s ω = true := by
  induction t with | zero => simp at hs | succ t ih =>
    rw [activeIdxList_succ] at hs; split_ifs at hs with ha
    · rcases List.mem_append.mp hs with h | h
      · exact ⟨(ih h).1.trans (Nat.lt_succ_self t), (ih h).2⟩
      · rw [List.mem_singleton.mp h]; exact ⟨Nat.lt_succ_self t, ha⟩
    · exact ⟨(ih hs).1.trans (Nat.lt_succ_self t), (ih hs).2⟩
/-- Number of active pulls strictly before round `t` at outcome `ω`. -/
def activeCount {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) : ℕ :=
  (activeIdxList active t ω).length
/-- Definitional equality for `activeCount`. -/
lemma activeCount_def {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeCount active t ω = (activeIdxList active t ω).length := by rfl
/-- At `t = 0`, `activeCount` is `0`. -/
@[simp, grind =] lemma activeCount_zero {Ω : Type*} (active : ℕ → Ω → Bool) (ω : Ω) :
    activeCount active 0 ω = 0 := by rfl
/-- Step recursion for `activeCount`. -/
@[simp, grind =] lemma activeCount_succ {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeCount active (t + 1) ω =
      if active t ω then activeCount active t ω + 1 else activeCount active t ω := by
  rw [activeCount_def, activeIdxList_succ]; split_ifs <;> simp [activeCount_def]
/-- Upper bound `activeCount active t ω ≤ t`. -/
theorem activeCount_le {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeCount active t ω ≤ t := by
  induction t with | zero => simp | succ t ih => rw [activeCount_succ]; split_ifs <;> omega
/-- Monotonicity of `activeCount` in the round index `t`. -/
theorem activeCount_mono {Ω : Type*} (active : ℕ → Ω → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ω : Ω) :
    activeCount active t₁ ω ≤ activeCount active t₂ ω :=
  Nat.le_induction le_rfl
    (fun t _ ih ↦ ih.trans (by rw [activeCount_succ]; split_ifs <;> omega)) t₂ h
/-- The `i`-th active round index prior to `t` at outcome `ω`. -/
def activeIdx {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω)
    (i : Fin (activeCount active t ω)) : ℕ :=
  (activeIdxList active t ω)[i.1]'(by simpa [activeCount_def] using i.2)
/-- Definitional equality for `activeIdx`. -/
lemma activeIdx_def {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω)
    (i : Fin (activeCount active t ω)) : activeIdx active t ω i =
      (activeIdxList active t ω)[i.1]'(by simpa [activeCount_def] using i.2) := by rfl
/-- Every active index prior to `t` satisfies `activeIdx < t` and `active (activeIdx ...) ω`. -/
theorem activeIdx_lt_and_active {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω)
    (i : Fin (activeCount active t ω)) :
    activeIdx active t ω i < t ∧ active (activeIdx active t ω i) ω = true :=
  mem_activeIdxList (List.getElem_mem _)
/-- Tuple of active query points prior to round `t` at outcome `ω`. -/
def activeQueries {X Ω : Type*} (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    Fin (activeCount active t ω) → X := fun i ↦ xs (activeIdx active t ω i) ω
/-- Definitional equality for `activeQueries`. -/
lemma activeQueries_def {X Ω : Type*} (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeQueries xs active t ω = fun i ↦ xs (activeIdx active t ω i) ω := by rfl
/-- Entrywise evaluation of `activeQueries`. -/
@[simp, grind =] lemma activeQueries_apply {X Ω : Type*} (xs : ℕ → Ω → X)
    (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) (i : Fin (activeCount active t ω)) :
    activeQueries xs active t ω i = xs (activeIdx active t ω i) ω := by rfl
/-- Tuple of active scalar observations prior to round `t` at outcome `ω`. -/
def activeObs {Ω : Type*} (ys : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    Fin (activeCount active t ω) → ℝ := fun i ↦ ys (activeIdx active t ω i) ω
/-- Definitional equality for `activeObs`. -/
lemma activeObs_def {Ω : Type*} (ys : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeObs ys active t ω = fun i ↦ ys (activeIdx active t ω i) ω := by rfl
/-- Entrywise evaluation of `activeObs`. -/
@[simp, grind =] lemma activeObs_apply {Ω : Type*} (ys : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool)
    (t : ℕ) (ω : Ω) (i : Fin (activeCount active t ω)) :
    activeObs ys active t ω i = ys (activeIdx active t ω i) ω := by rfl
/-- Pointwise additivity of `activeObs`. -/
theorem activeObs_add {Ω : Type*} (ys₁ ys₂ : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeObs (fun s ω' ↦ ys₁ s ω' + ys₂ s ω') active t ω =
      activeObs ys₁ active t ω + activeObs ys₂ active t ω := by rfl
/-- Pointwise subtractivity of `activeObs`. -/
theorem activeObs_sub {Ω : Type*} (ys₁ ys₂ : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeObs (fun s ω' ↦ ys₁ s ω' - ys₂ s ω') active t ω =
      activeObs ys₁ active t ω - activeObs ys₂ active t ω := by rfl
/-- If active rounds prior to `t` query inside `A`, every entry of `activeQueries` lies in `A`. -/
theorem activeQueries_mem {X Ω : Type*} {xs : ℕ → Ω → X} {active : ℕ → Ω → Bool} {A : Set X}
    {t : ℕ} {ω : Ω} (hA : ∀ s < t, active s ω = true → xs s ω ∈ A)
    (i : Fin (activeCount active t ω)) : activeQueries xs active t ω i ∈ A :=
  let hi := activeIdx_lt_and_active active t ω i; hA _ hi.1 hi.2
private lemma sampleInfoGain_congr {X : Type*} (k : X → X → ℝ) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (zs₁ : Fin n₁ → X) (zs₂ : Fin n₂ → X) (hzs : ∀ i, zs₁ i = zs₂ (Fin.cast hn i)) (lam : ℝ) :
    sampleInfoGain k zs₁ lam = sampleInfoGain k zs₂ lam := by
  subst hn; congr 1; funext i; exact hzs i
private lemma krrQuadForm_congr {X : Type*} (k : X → X → ℝ) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (zs₁ : Fin n₁ → X) (zs₂ : Fin n₂ → X) (hzs : ∀ i, zs₁ i = zs₂ (Fin.cast hn i))
    (e₁ : Fin n₁ → ℝ) (e₂ : Fin n₂ → ℝ) (he : ∀ i, e₁ i = e₂ (Fin.cast hn i)) (lam : ℝ) :
    krrQuadForm k zs₁ e₁ lam = krrQuadForm k zs₂ e₂ lam := by
  subst hn; congr 1 <;> (funext i; solve_by_elim)
/-- At `t = 0`, `sampleInfoGain` on `activeQueries` vanishes. -/
@[simp, grind =] lemma sampleInfoGain_activeQueries_zero {X Ω : Type*} (k : X → X → ℝ)
    (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (ω : Ω) (lam : ℝ) :
    sampleInfoGain k (activeQueries xs active 0 ω) lam = 0 := by
  rw [sampleInfoGain_congr k (activeCount_zero active ω) _ Fin.elim0
    (fun i ↦ Fin.elim0 (Fin.cast (activeCount_zero active ω) i)) lam, sampleInfoGain_zero]
/-- At `t = 0`, `krrQuadForm` on `activeQueries` vanishes. -/
@[simp, grind =] lemma krrQuadForm_activeQueries_zero {X Ω : Type*} (k : X → X → ℝ)
    (xs : ℕ → Ω → X) (ys : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) (ω : Ω) (lam : ℝ) :
    krrQuadForm k (activeQueries xs active 0 ω) (activeObs ys active 0 ω) lam = 0 := by
  rw [krrQuadForm_congr k (activeCount_zero active ω) _ Fin.elim0
    (fun i ↦ Fin.elim0 (Fin.cast (activeCount_zero active ω) i)) _ Fin.elim0
    (fun i ↦ Fin.elim0 (Fin.cast (activeCount_zero active ω) i)) lam, krrQuadForm_zero]
private lemma activeQueries_succ_false {X Ω : Type*} (k : X → X → ℝ) (xs : ℕ → Ω → X)
    (ys : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) {t : ℕ} {ω : Ω} (hf : active t ω = false)
    (lam : ℝ) : sampleInfoGain k (activeQueries xs active (t + 1) ω) lam =
      sampleInfoGain k (activeQueries xs active t ω) lam ∧
    krrQuadForm k (activeQueries xs active (t + 1) ω) (activeObs ys active (t + 1) ω) lam =
      krrQuadForm k (activeQueries xs active t ω) (activeObs ys active t ω) lam := by
  have hn : activeCount active (t + 1) ω = activeCount active t ω := congrArg List.length
    (by simp [hf] : activeIdxList active (t + 1) ω = activeIdxList active t ω)
  refine ⟨sampleInfoGain_congr k hn _ _ (fun i ↦ ?_) lam,
    krrQuadForm_congr k hn _ _ (fun i ↦ ?_) _ _ (fun i ↦ ?_) lam⟩ <;>
    simp [activeQueries, activeObs, activeIdx, hf]
private lemma active_snoc_congr {α Ω : Type*} (g : ℕ → Ω → α) (active : ℕ → Ω → Bool)
    {t : ℕ} {ω : Ω} (ht : active t ω = true)
    (hn : activeCount active (t + 1) ω = activeCount active t ω + 1)
    (i : Fin (activeCount active (t + 1) ω)) : g (activeIdx active (t + 1) ω i) ω =
      Fin.snoc (α := fun _ ↦ α) (fun j ↦ g (activeIdx active t ω j) ω)
        (g t ω) (Fin.cast hn i) := by
  by_cases hi : i.1 < activeCount active t ω
  · have hc : Fin.cast hn i = (⟨i.1, hi⟩ : Fin (activeCount active t ω)).castSucc := rfl
    have hi' : i.1 < (activeIdxList active t ω).length := hi
    rw [hc, Fin.snoc_castSucc]; simp [activeIdx, ht, List.getElem_append_left hi']
  · have he : i.1 = activeCount active t ω := by omega
    have he' : i.1 = (activeIdxList active t ω).length := he
    rw [show Fin.cast hn i = Fin.last (activeCount active t ω) from Fin.ext he, Fin.snoc_last]
    simp [activeIdx, ht, he']
private lemma activeQueries_succ_true {X Ω : Type*} (k : X → X → ℝ) (xs : ℕ → Ω → X)
    (ys : ℕ → Ω → ℝ) (active : ℕ → Ω → Bool) {t : ℕ} {ω : Ω} (ht : active t ω = true)
    (lam : ℝ) : sampleInfoGain k (activeQueries xs active (t + 1) ω) lam =
      sampleInfoGain k (Fin.snoc (activeQueries xs active t ω) (xs t ω)) lam ∧
    krrQuadForm k (activeQueries xs active (t + 1) ω) (activeObs ys active (t + 1) ω) lam =
      krrQuadForm k (Fin.snoc (activeQueries xs active t ω) (xs t ω))
        (Fin.snoc (activeObs ys active t ω) (ys t ω)) lam := by
  have hn : activeCount active (t + 1) ω = activeCount active t ω + 1 := by simp [ht]
  exact ⟨sampleInfoGain_congr k hn _ _ (active_snoc_congr xs active ht hn) lam,
    krrQuadForm_congr k hn _ _ (active_snoc_congr xs active ht hn) _ _
      (active_snoc_congr ys active ht hn) lam⟩
/-- **Active-subset posterior variance sum bound (Janz et al. 2020, Lemma 7)**. -/
theorem sum_active_unnormPosteriorVar_le_sampleInfoGain {X Ω : Type*} (k : X → X → ℝ)
    (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) {lam κ : ℝ}
    (hpsd : ∀ m (zs : Fin m → X), Matrix.PosSemidef (kernelGramMatrix k zs))
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (n : ℕ) (ω : Ω)
    (hdiag : ∀ t < n, active t ω = true → k (xs t ω) (xs t ω) ≤ κ) :
    ∑ t ∈ Finset.range n,
        (if active t ω then unnormPosteriorVar k (activeQueries xs active t ω) lam (xs t ω)
         else 0) ≤
      2 * (lam + κ) * sampleInfoGain k (activeQueries xs active n ω) lam := by
  let _ := hκ; induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ]; have ih' := ih fun t ht ↦ hdiag t (ht.trans (Nat.lt_succ_self n))
    cases hact : active n ω
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rwa [(activeQueries_succ_false k xs (fun _ _ ↦ 0) active hact lam).1]
    · simp only [↓reduceIte]; set qn := activeQueries xs active n ω
      rw [(activeQueries_succ_true k xs (fun _ _ ↦ 0) active hact lam).1,
        sampleInfoGain_snoc k qn (xs n ω) (hpsd _ _) hlam]
      have hle := le_add_mul_log_var hlam
        (unnormPosteriorVar_nonneg k qn (xs n ω) (hpsd _ _) hlam)
        ((unnormPosteriorVar_le_diag k qn (xs n ω) (hpsd _ _) hlam).trans
          (hdiag n (Nat.lt_succ_self n) hact))
      linarith
/-- Specialization of `sum_active_unnormPosteriorVar_le_sampleInfoGain` inside `A` for
`κ ≤ lam`. -/
theorem sum_active_unnormPosteriorVar_le_four_mul_maxInfoGain {X Ω : Type*} (k : X → X → ℝ)
    (A : Set X) (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) {lam κ : ℝ}
    (hpsd : ∀ m (zs : Fin m → X), Matrix.PosSemidef (kernelGramMatrix k zs))
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hκ_le : κ ≤ lam) (hdiag : ∀ x ∈ A, k x x ≤ κ)
    (n : ℕ) (ω : Ω) (hmem : ∀ t < n, active t ω = true → xs t ω ∈ A) :
    ∑ t ∈ Finset.range n,
        (if active t ω then unnormPosteriorVar k (activeQueries xs active t ω) lam (xs t ω)
         else 0) ≤
      4 * lam * maxInfoGain k A lam (activeCount active n ω) := by
  have h1 := sum_active_unnormPosteriorVar_le_sampleInfoGain k xs active hpsd hlam hκ n ω
    fun t ht hact ↦ hdiag (xs t ω) (hmem t ht hact)
  have h2 := sampleInfoGain_le_maxInfoGain_of_mem k A (activeQueries_mem hmem)
    (fun zs ↦ hpsd _ fun i ↦ (zs i).1) hlam hdiag
  nlinarith [sampleInfoGain_nonneg k (activeQueries xs active n ω) (hpsd _ _) hlam]
/-- Joint Borel measurability of `k` restricted to any subcube `A` under
`HasSubdomainSpectralDecay`. -/
theorem HasSubdomainSpectralDecay.measurable_subcube {m : ℕ} {k : unitCube m → unitCube m → ℝ}
    {N0 : ℕ} {alpha s C3 C4 : ℝ} (hspec : HasSubdomainSpectralDecay k N0 alpha s C3 C4)
    {A : Set (unitCube m)} {rho : ℝ} (hA : IsSubcube A rho) :
    Measurable (fun p : A × A ↦ k p.1.1 p.2.1) := by
  rw [hasSubdomainSpectralDecay_def] at hspec
  obtain ⟨_, _, _, _, hmercer⟩ := hspec
  obtain ⟨D_A, _, M_A, _, _⟩ := hmercer A rho hA
  exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N) fun i _ ↦
    (measurable_const.mul ((M_A.measurable_eigenfun i).comp measurable_fst)).mul
      ((M_A.measurable_eigenfun i).comp measurable_snd))
    (tendsto_pi_nhds.mpr fun p ↦ (M_A.hasSum_kernel p.1 p.2).tendsto_sum_nat)
private lemma measurable_matrix_det {Ω : Type*} {m₁ : MeasurableSpace Ω} {m : ℕ}
    {M : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, Measurable[m₁] (fun ω ↦ M ω i j)) :
    Measurable[m₁] (fun ω ↦ (M ω).det) := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hM (σ i) i)
private lemma measurable_matrix_inv_apply {Ω : Type*} {m₁ : MeasurableSpace Ω} {m : ℕ}
    {M : Ω → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, Measurable[m₁] (fun ω ↦ M ω i j))
    (i j : Fin m) : Measurable[m₁] (fun ω ↦ (M ω)⁻¹ i j) := by
  have hadj : Measurable[m₁] (fun ω ↦ (M ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]; refine measurable_matrix_det fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hr]; exact hM r c
  simp_rw [fun ω ↦ show (M ω)⁻¹ i j = ((M ω).det)⁻¹ * (M ω).adjugate i j by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact (measurable_matrix_det hM).inv.mul hadj
private def activeMaskList : ∀ t : ℕ, (Fin t → Bool) → List ℕ
  | 0, _ => []
  | t + 1, b => if b (Fin.last t) then activeMaskList t (b ∘ Fin.castSucc) ++ [t]
                else activeMaskList t (b ∘ Fin.castSucc)
private lemma activeIdxList_eq_mask {Ω : Type*} (active : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) :
    activeIdxList active t ω = activeMaskList t (fun i ↦ active i.1 ω) := by
  induction t with | zero => rfl | succ t ih =>
    change (if active t ω then activeIdxList active t ω ++ [t] else activeIdxList active t ω) =
      if active t ω then activeMaskList t (fun i ↦ active i.1 ω) ++ [t]
      else activeMaskList t (fun i ↦ active i.1 ω)
    rw [ih]
private lemma lt_of_mem_activeMaskList {t : ℕ} {b : Fin t → Bool} {s : ℕ}
    (hs : s ∈ activeMaskList t b) : s < t := by
  induction t with | zero => simp [activeMaskList] at hs | succ t ih =>
    dsimp [activeMaskList] at hs; split_ifs at hs
    · rcases List.mem_append.mp hs with h | h
      · exact (ih h).trans (Nat.lt_succ_self t)
      · rw [List.mem_singleton.mp h]; exact Nat.lt_succ_self t
    · exact (ih hs).trans (Nat.lt_succ_self t)
private lemma measurable_of_activeMask {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {active : ℕ → Ω → Bool} (hact : ∀ t, Measurable[ℱ t] (active t))
    (t : ℕ) (F : Ω → ℝ) (G : (b : Fin t → Bool) → Ω → ℝ)
    (hG_eq : ∀ ω, F ω = G (fun i ↦ active i.1 ω) ω)
    (hG_meas : ∀ b : Fin t → Bool, Measurable[ℱ t] (G b)) : Measurable[ℱ t] F := by
  have hsum : F = fun ω ↦ ∑ b : Fin t → Bool,
      Set.indicator {ω' | (fun i : Fin t ↦ active i.1 ω') = b} (G b) ω := by
    ext ω; rw [Finset.sum_eq_single (fun i : Fin t ↦ active i.1 ω)]
    · rw [Set.indicator_of_mem rfl, hG_eq]
    · intro b _ hb; exact Set.indicator_of_notMem (fun (h : (fun i : Fin t ↦ active i.1 ω) = b) ↦
        hb h.symm) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]; refine Finset.measurable_sum Finset.univ fun b _ ↦ (hG_meas b).indicator ?_
  rw [show {ω | (fun i : Fin t ↦ active i.1 ω) = b} = ⋂ i : Fin t, {ω | active i.1 ω = b i} by
    ext; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ ℱ.mono i.2.le _
    ((hact i.1) (MeasurableSingletonClass.measurableSet_singleton _))
private lemma measurable_active_all {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (k : X → X → ℝ) {xs : ℕ → Ω → X} {active : ℕ → Ω → Bool}
    {η : ℕ → Ω → ℝ} (hact : ∀ t, Measurable[ℱ t] (active t))
    (hk_meas : ∀ s₁ s₂, Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)))
    (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s)) (lam : ℝ) (t : ℕ) :
    Measurable[ℱ t] (fun ω ↦ sampleInfoGain k (activeQueries xs active t ω) lam) ∧
    Measurable[ℱ t] (fun ω ↦
      krrQuadForm k (activeQueries xs active t ω) (activeObs η active t ω) lam) ∧
    Measurable[ℱ t] (fun ω ↦ unnormPosteriorVar k (activeQueries xs active t ω) lam (xs t ω)) ∧
    Measurable[ℱ t] (fun ω ↦
      unnormKRR k (activeQueries xs active t ω) (activeObs η active t ω) lam (xs t ω)) := by
  let qm := fun (b : Fin t → Bool) (i : Fin (activeMaskList t b).length) (ω : Ω) ↦
    xs ((activeMaskList t b)[i.1]'i.2) ω
  let em := fun (b : Fin t → Bool) (i : Fin (activeMaskList t b).length) (ω : Ω) ↦
    η ((activeMaskList t b)[i.1]'i.2) ω
  have hk_lt : ∀ {s₁ s₂}, s₁ ≤ t → s₂ ≤ t → Measurable[ℱ t] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)) :=
    fun h₁ h₂ ↦ (hk_meas _ _).mono (ℱ.mono (max_le h₁ h₂)) le_rfl
  have hqm : ∀ b i j, Measurable[ℱ t] (fun ω ↦ k (qm b i ω) (qm b j ω)) := fun b i j ↦
    hk_lt (lt_of_mem_activeMaskList (List.getElem_mem i.2)).le
      (lt_of_mem_activeMaskList (List.getElem_mem j.2)).le
  have hqmt : ∀ b i, Measurable[ℱ t] (fun ω ↦ k (qm b i ω) (xs t ω)) := fun b i ↦
    hk_lt (lt_of_mem_activeMaskList (List.getElem_mem i.2)).le le_rfl
  have hemm : ∀ b i, Measurable[ℱ t] (em b i) := fun b i ↦
    (hη_meas _).mono (ℱ.mono (Nat.succ_le_of_lt
      (lt_of_mem_activeMaskList (List.getElem_mem i.2)))) le_rfl
  have hinv : ∀ b i j, Measurable[ℱ t] (fun ω ↦ (kernelGramMatrix k (fun r ↦ qm b r ω) +
      lam • (1 : Matrix (Fin (activeMaskList t b).length)
        (Fin (activeMaskList t b).length) ℝ))⁻¹ i j) := fun b ↦ measurable_matrix_inv_apply
    (fun r c ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, kernelGramMatrix_apply,
      smul_eq_mul]; exact (hqm b r c).add measurable_const)
  have hlen : ∀ ω, activeCount active t ω = (activeMaskList t fun i ↦ active i.1 ω).length :=
    fun ω ↦ congrArg List.length (activeIdxList_eq_mask active t ω)
  have hq_eq : ∀ ω i, activeQueries xs active t ω i = qm (fun j ↦ active j.1 ω) ⟨i.1,
    hlen ω ▸ i.2⟩ ω := fun ω i ↦ by
    simp [qm, activeQueries, activeIdx, activeIdxList_eq_mask]
  have ho_eq : ∀ ω i, activeObs η active t ω i = em (fun j ↦ active j.1 ω) ⟨i.1,
    hlen ω ▸ i.2⟩ ω := fun ω i ↦ by
    simp [em, activeObs, activeIdx, activeIdxList_eq_mask]
  have hvar_eq : ∀ {n₁ n₂} (hn : n₁ = n₂) (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X),
      (∀ i, z₁ i = z₂ (Fin.cast hn i)) → ∀ x, unnormPosteriorVar k z₁ lam x =
      unnormPosteriorVar k z₂ lam x := fun hn _ _ hz _ ↦ by
    subst hn; congr 1; funext i; exact hz i
  have hkrr_eq : ∀ {n₁ n₂} (hn : n₁ = n₂) (z₁ : Fin n₁ → X) (z₂ : Fin n₂ → X),
      (∀ i, z₁ i = z₂ (Fin.cast hn i)) → ∀ (e₁ : Fin n₁ → ℝ) (e₂ : Fin n₂ → ℝ),
      (∀ i, e₁ i = e₂ (Fin.cast hn i)) → ∀ x, unnormKRR k z₁ e₁ lam x =
      unnormKRR k z₂ e₂ lam x := fun hn _ _ _ _ _ _ _ ↦ by
    subst hn; congr 1 <;> (funext i; solve_by_elim)
  refine ⟨measurable_of_activeMask hact t _ (fun b ω ↦ sampleInfoGain k (fun i ↦ qm b i ω) lam)
      (fun ω ↦ sampleInfoGain_congr k (hlen ω) _ _ (hq_eq ω) lam) (fun b ↦ by
        simp only [sampleInfoGain_def]
        exact measurable_const.mul
          (Real.measurable_log.comp (measurable_matrix_det fun i j ↦ by
            simp only [Matrix.add_apply, Matrix.smul_apply, kernelGramMatrix_apply, smul_eq_mul]
            exact measurable_const.add (measurable_const.mul (hqm b i j))))),
    measurable_of_activeMask hact t _
      (fun b ω ↦ krrQuadForm k (fun i ↦ qm b i ω) (fun i ↦ em b i ω) lam)
      (fun ω ↦ krrQuadForm_congr k (hlen ω) _ _ (hq_eq ω) _ _ (ho_eq ω) lam) (fun b ↦ by
        simp only [krrQuadForm_def, dotProduct, Matrix.mulVec, kernelGramMatrix_apply]
        exact Finset.measurable_sum _ fun i _ ↦ (hemm b i).mul (Finset.measurable_sum _ fun j _ ↦
          (hqm b i j).mul (Finset.measurable_sum _ fun r _ ↦ (hinv b j r).mul (hemm b r)))),
    measurable_of_activeMask hact t _
      (fun b ω ↦ unnormPosteriorVar k (fun i ↦ qm b i ω) lam (xs t ω))
      (fun ω ↦ hvar_eq (hlen ω) _ _ (hq_eq ω) (xs t ω)) (fun b ↦ by
        simp only [unnormPosteriorVar_apply, dotProduct, Matrix.mulVec, kernelEvalVec_apply]
        exact (hk_lt le_rfl le_rfl).sub (Finset.measurable_sum _ fun i _ ↦
          (hqmt b i).mul (Finset.measurable_sum _ fun j _ ↦ (hinv b i j).mul (hqmt b j)))),
    measurable_of_activeMask hact t _
      (fun b ω ↦ unnormKRR k (fun i ↦ qm b i ω) (fun i ↦ em b i ω) lam (xs t ω))
      (fun ω ↦ hkrr_eq (hlen ω) _ _ (hq_eq ω) _ _ (ho_eq ω) (xs t ω)) (fun b ↦ by
        simp only [unnormKRR_apply, dotProduct, Matrix.mulVec, kernelEvalVec_apply]
        exact Finset.measurable_sum _ fun i _ ↦ (hqmt b i).mul
          (Finset.measurable_sum _ fun j _ ↦ (hinv b i j).mul (hemm b j)))⟩
private lemma lintegral_gaussianReal_exp_quad {R lam σ_sq μ ξ : ℝ}
    (hR : 0 < R) (hlam : 0 < lam) (hσ : 0 ≤ σ_sq) :
    let θ : ℝ → ℝ := fun z ↦ (Real.sqrt σ_sq / (R * Real.sqrt lam)) * z + μ / R ^ 2
    ∫⁻ z, ENNReal.ofReal (Real.exp (θ z * ξ - R ^ 2 * θ z ^ 2 / 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((Real.sqrt (1 + lam⁻¹ * σ_sq))⁻¹ *
        Real.exp ((ξ ^ 2 - lam * (ξ - μ) ^ 2 / (lam + σ_sq)) / (2 * R ^ 2))) := by
  intro θ; have hθm : Measurable θ := by fun_prop
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1) (by fun_prop)]
  set a : ℝ := 1 + lam⁻¹ * σ_sq; have hap : 0 < a := by dsimp [a]; positivity
  set s := Real.sqrt σ_sq; set rl := Real.sqrt lam; have hrlp : 0 < rl := Real.sqrt_pos.mpr hlam
  set z₀ := s * (ξ - μ) / (R * rl * a)
  set q := (ξ ^ 2 - lam * (ξ - μ) ^ 2 / (lam + σ_sq)) / (2 * R ^ 2)
  have hexp : ∀ z : ℝ, -(z - 0) ^ 2 / 2 + (θ z * ξ - R ^ 2 * θ z ^ 2 / 2) =
      -(a / 2) * (z - z₀) ^ 2 + q := fun z ↦ by
    change -(z - 0) ^ 2 / 2 + (((s / (R * rl)) * z + μ / R ^ 2) * ξ -
      R ^ 2 * ((s / (R * rl)) * z + μ / R ^ 2) ^ 2 / 2) = _
    dsimp [z₀, q, a]; rw [← Real.sq_sqrt hσ, ← Real.sq_sqrt hlam.le]
    have : rl ^ 2 + s ^ 2 ≠ 0 := by positivity
    have : 1 + (rl ^ 2)⁻¹ * s ^ 2 ≠ 0 := by positivity
    field_simp [hR.ne', hrlp.ne']; ring
  rw [show (gaussianPDF 0 1 * fun z ↦ ENNReal.ofReal (Real.exp (θ z * ξ - R ^ 2 * θ z ^ 2 / 2))) =
      fun z ↦ ENNReal.ofReal
        (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp q) * Real.exp (-(a / 2) * (z - z₀) ^ 2)) by
    ext z; simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z)]; congr 1
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add, hexp z, add_comm _ q, Real.exp_add]; ring]
  have hint : Integrable (fun z ↦
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp q) * Real.exp (-(a / 2) * (z - z₀) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (half_pos hap)).comp_sub_right z₀).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun x ↦ Real.exp (-(a / 2) * x ^ 2)) z₀,
    integral_gaussian (a / 2)]; congr 1
  have h2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show Real.pi / (a / 2) = (2 * Real.pi) / a by field_simp, Real.sqrt_div (by positivity),
    show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp q * (Real.sqrt (2 * Real.pi) / Real.sqrt a) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi)) *
        ((Real.sqrt a)⁻¹ * Real.exp q) by ring, inv_mul_cancel₀ h2p, one_mul]
private lemma ville_maximal_fin {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {F : ℕ → Ω → ℝ≥0∞} {n : ℕ}
    (hFm : ∀ t ≤ n, Measurable[ℱ t] (F t)) (hF0 : ∀ ω, F 0 ω ≤ 1)
    (hstep : ∀ t < n, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      ∫⁻ ω in s, F (t + 1) ω ∂P ≤ ∫⁻ ω in s, F t ω ∂P) (c : ℝ≥0∞) :
    c * P {ω | ∃ t ≤ n, c < F t ω} ≤ 1 := by
  let Bad : ℕ → Set Ω := fun t ↦ {ω | ∃ s ≤ t, c < F s ω}
  have hBm : ∀ t ≤ n, MeasurableSet[ℱ t] (Bad t) := fun t ht ↦ by
    rw [show Bad t = ⋃ i : Fin (t + 1), {ω | c < F i.1 ω} by
      ext ω; simp only [Set.mem_iUnion, Fin.exists_iff, Nat.lt_succ_iff, exists_prop]; rfl]
    exact MeasurableSet.iUnion fun i ↦ ((hFm i.1 ((Nat.lt_succ_iff.mp i.2).trans ht)).mono
      (ℱ.mono (Nat.lt_succ_iff.mp i.2)) le_rfl) measurableSet_Ioi
  have hind : ∀ t ≤ n, c * P (Bad t) + ∫⁻ ω in (Bad t)ᶜ, F t ω ∂P ≤ 1 := fun t ↦ by
    induction t with
    | zero =>
      intro _; have hB0 := ℱ.le 0 _ (hBm 0 (Nat.zero_le n))
      have hm : c * P (Bad 0) ≤ ∫⁻ ω in Bad 0, F 0 ω ∂P := by
        rw [← setLIntegral_const (Bad 0) c]
        exact setLIntegral_mono' hB0 fun _ ⟨s, hs0, hlt⟩ ↦ Nat.eq_zero_of_le_zero hs0 ▸ hlt.le
      exact (add_le_add hm le_rfl).trans ((lintegral_add_compl (F 0) hB0).trans_le
        ((lintegral_mono hF0).trans_eq (by simp)))
    | succ t ih =>
      intro ht1; have ht := Nat.lt_of_succ_le ht1; have hBt := ℱ.le t _ (hBm t ht.le)
      set Sh : Set Ω := {ω | c < F (t + 1) ω}; set H : Set Ω := Sh ∩ (Bad t)ᶜ
      have hSh := ℱ.le (t + 1) _ ((hFm (t + 1) ht1) (measurableSet_Ioi : MeasurableSet
        (Set.Ioi c)))
      have hBs : Bad (t + 1) = Bad t ∪ H := by
        ext ω; change (∃ s ≤ t + 1, c < F s ω) ↔ _
        exact ⟨fun ⟨s, hs, hlt⟩ ↦ (lt_or_eq_of_le hs).elim
            (fun hl ↦ Or.inl ⟨s, Nat.lt_succ_iff.mp hl, hlt⟩)
            (fun he ↦ by_cases Or.inl fun h ↦ Or.inr ⟨show c < F (t + 1) ω from he ▸ hlt, h⟩),
          Or.rec (fun ⟨s, hs, hlt⟩ ↦ ⟨s, hs.trans (Nat.le_succ t), hlt⟩)
            fun ⟨hlt, _⟩ ↦ ⟨t + 1, le_rfl, hlt⟩⟩
      have hcs : (Bad (t + 1))ᶜ = Shᶜ ∩ (Bad t)ᶜ := by
        rw [hBs, Set.compl_union, Set.inter_comm]
        ext; simp only [H, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      have hPu : c * P (Bad (t + 1)) = c * P (Bad t) + c * P H := by
        rw [hBs, measure_union (Set.disjoint_left.mpr fun _ h1 (h2 : _ ∈ Sh ∩ (Bad t)ᶜ) ↦ h2.2 h1)
          (hSh.inter hBt.compl), mul_add]
      have hsp : (∫⁻ ω in H, F (t + 1) ω ∂P) + ∫⁻ ω in (Bad (t + 1))ᶜ, F (t + 1) ω ∂P =
          ∫⁻ ω in (Bad t)ᶜ, F (t + 1) ω ∂P := by
        have hH_eq : H = F (t + 1) ⁻¹' Set.Ioi c ∩ (Bad t)ᶜ := rfl
        have hcs' : (Bad (t + 1))ᶜ = (F (t + 1) ⁻¹' Set.Ioi c)ᶜ ∩ (Bad t)ᶜ := hcs
        rw [hH_eq, hcs', ← Measure.restrict_restrict hSh, ← Measure.restrict_restrict hSh.compl]
        exact lintegral_add_compl (μ := P.restrict (Bad t)ᶜ) (F (t + 1)) hSh
      calc c * P (Bad (t + 1)) + ∫⁻ ω in (Bad (t + 1))ᶜ, F (t + 1) ω ∂P
          = c * P (Bad t) + (c * P H + ∫⁻ ω in (Bad (t + 1))ᶜ, F (t + 1) ω ∂P) := by
            rw [hPu, add_assoc]
        _ ≤ c * P (Bad t) + ∫⁻ ω in (Bad t)ᶜ, F (t + 1) ω ∂P := by
            rw [← hsp]; refine add_le_add le_rfl (add_le_add ?_ le_rfl)
            rw [← setLIntegral_const H c]
            exact setLIntegral_mono' (hSh.inter hBt.compl) fun _ h ↦ h.1.le
        _ ≤ c * P (Bad t) + ∫⁻ ω in (Bad t)ᶜ, F t ω ∂P :=
            add_le_add le_rfl (hstep t ht (Bad t)ᶜ (hBm t ht.le).compl)
        _ ≤ 1 := ih ht.le
  exact le_self_add.trans (hind n le_rfl)
private lemma measurable_prod_factor {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {s : Set Ω₁} (hs : MeasurableSet s) {e : Ω₁ → ℝ} (he : Measurable e)
    {b : Ω₁ → Bool} (hb : Measurable b) {σ μ : Ω₁ → ℝ} (hσ : Measurable σ)
    (hμ : Measurable μ) {η : Ω₂ → ℝ} (hη : Measurable η) (lam R : ℝ) :
    Measurable (fun p : Ω₁ × Ω₂ ↦ s.indicator (fun ω ↦ ENNReal.ofReal (e ω)) p.1 *
      if b p.1 then ENNReal.ofReal ((Real.sqrt (1 + lam⁻¹ * σ p.1))⁻¹ *
        Real.exp (((η p.2) ^ 2 - lam * (η p.2 - μ p.1) ^ 2 / (lam + σ p.1)) / (2 * R ^ 2)))
      else 1) := by
  have _ : Measurable (fun p : Ω₁ × Ω₂ ↦ σ p.1) := hσ.comp measurable_fst
  have _ : Measurable (fun p : Ω₁ × Ω₂ ↦ μ p.1) := hμ.comp measurable_fst
  have _ : Measurable (fun p : Ω₁ × Ω₂ ↦ η p.2) := hη.comp measurable_snd
  exact ((he.ennreal_ofReal.indicator hs).comp measurable_fst).mul (Measurable.ite
    ((hb.comp measurable_fst) (MeasurableSingletonClass.measurableSet_singleton true))
    (by fun_prop) measurable_const)
private lemma lintegral_diag_eq_trim_condExpKernel {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {G : Ω × Ω → ℝ≥0∞} (hG : @Measurable (Ω × Ω) ℝ≥0∞ (m.prod mΩ) _ G) :
    ∫⁻ ω, G (ω, ω) ∂P = ∫⁻ ω₁, (∫⁻ ω₂, G (ω₁, ω₂) ∂condExpKernel P m ω₁) ∂P.trim hm := by
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have _ : @IsFiniteMeasure Ω m (P.trim hm) := isFiniteMeasure_trim hm
  calc ∫⁻ ω, G (ω, ω) ∂P
      = ∫⁻ p, G p ∂@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag P :=
        (@lintegral_map Ω (Ω × Ω) mΩ (m.prod mΩ) _ G Function.diag hG hdiag).symm
    _ = ∫⁻ p, G p ∂(P.trim hm ⊗ₘ condExpKernel P m) := by rw [compProd_trim_condExpKernel hm]
    _ = ∫⁻ ω₁, (∫⁻ ω₂, G (ω₁, ω₂) ∂condExpKernel P m ω₁) ∂P.trim hm :=
        @Measure.lintegral_compProd Ω Ω m mΩ (P.trim hm) (condExpKernel P m)
          inferInstance inferInstance G hG
/-- **Self-normalized adaptive RKHS quadratic-form concentration (Chowdhury & Gopalan 2017,
Theorem 2; Janz et al. 2020, Lemma 5)**. -/
theorem measureReal_exists_krrQuadForm_gt_le {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (k : X → X → ℝ) (hpsd : ∀ m (zs : Fin m → X), Matrix.PosSemidef (kernelGramMatrix k zs))
    (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (η : ℕ → Ω → ℝ)
    (hact_meas : ∀ t, Measurable[ℱ t] (active t))
    (hk_meas : ∀ s₁ s₂, Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)))
    (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s)) {R lam delta' : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hdelta : delta' ∈ Set.Ioo 0 1) (n : ℕ)
    (hsubG : ∀ t < n, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) ⟨R ^ 2, sq_nonneg R⟩ P) :
    P.real {ω | ∃ t ≤ n, 2 * R ^ 2 * (Real.log (1 / delta') +
        sampleInfoGain k (activeQueries xs active t ω) lam) <
      krrQuadForm k (activeQueries xs active t ω) (activeObs η active t ω) lam} ≤ delta' := by
  let qs := activeQueries xs active; let os := activeObs η active
  rcases eq_or_lt_of_le hR with rfl | hRp
  · have hae : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range n, η s ω = 0 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun s hs ↦
        let hc : HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) 0 P :=
          (Subtype.ext (by simp) : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0) ▸
            hsubG s (Finset.mem_range.mp hs)
        HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero ⟨hc.integrable_exp_mul, fun θ ↦ by
          rw [mgf, ← integral_condExp (ℱ.le s)]
          exact (integral_mono_ae integrable_condExp (integrable_const _)
            (hc.ae_condExp_le θ)).trans_eq (by simp)⟩
    rw [measureReal_def]; refine le_trans (le_of_eq ?_) hdelta.1.le
    rw [← ENNReal.toReal_zero]; congr 1
    refine measure_mono_null (t := {ω | ¬ ∀ s ∈ Finset.range n, η s ω = 0}) ?_ (ae_iff.mp hae)
    rintro ω ⟨t, ht, hb⟩ hall
    have hos0 : activeObs η active t ω = 0 := by
      ext i; exact hall _ (Finset.mem_range.mpr
        ((activeIdx_lt_and_active active t ω i).1.trans_le ht))
    rw [hos0, krrQuadForm_zero_obs] at hb
    norm_num at hb
  · let E : ℕ → Ω → ℝ := fun t ω ↦
      Real.exp (-sampleInfoGain k (qs t ω) lam + krrQuadForm k (qs t ω) (os t ω) lam / (2 * R ^ 2))
    let F : ℕ → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (E t ω)
    have hEm : ∀ t, Measurable[ℱ t] (E t) := fun t ↦
      let hm := measurable_active_all k hact_meas hk_meas hη_meas lam t
      Real.measurable_exp.comp (hm.1.neg.add (hm.2.1.div_const _))
    have hstep : ∀ t < n, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
        ∫⁻ ω in s, F (t + 1) ω ∂P ≤ ∫⁻ ω in s, F t ω ∂P := fun t ht s hs ↦ by
      let hm := measurable_active_all k hact_meas hk_meas hη_meas lam t
      let σ_sq := fun ω ↦ unnormPosteriorVar k (qs t ω) lam (xs t ω)
      let μ_t := fun ω ↦ unnormKRR k (qs t ω) (os t ω) lam (xs t ω)
      have hσn : ∀ ω, 0 ≤ σ_sq ω := fun ω ↦ unnormPosteriorVar_nonneg k (qs t ω) (xs t ω)
        (hpsd _ _) hlam
      let G : Ω × Ω → ℝ≥0∞ := fun p ↦ s.indicator (F t) p.1 * if active t p.1 then ENNReal.ofReal
        ((Real.sqrt (1 + lam⁻¹ * σ_sq p.1))⁻¹ * Real.exp (((η t p.2) ^ 2 -
          lam * (η t p.2 - μ_t p.1) ^ 2 / (lam + σ_sq p.1)) / (2 * R ^ 2))) else 1
      have hGd : ∀ ω, G (ω, ω) = s.indicator (F (t + 1)) ω := fun ω ↦ by
        by_cases hω : ω ∈ s; swap; · simp [G, hω]
        simp only [G, F, Set.indicator_of_mem hω]; cases hact : active t ω
        · obtain ⟨h1, h2⟩ := activeQueries_succ_false k xs η active hact lam
          simp [E, qs, os, h1, h2]
        · obtain ⟨h1, h2⟩ := activeQueries_succ_true k xs η active hact lam
          simp only [↓reduceIte]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; congr 1
          have hup : 0 < 1 + lam⁻¹ * σ_sq ω := by have := hσn ω; positivity
          have hsqi : Real.exp (-(1 / 2 : ℝ) * Real.log (1 + lam⁻¹ * σ_sq ω)) =
              (Real.sqrt (1 + lam⁻¹ * σ_sq ω))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hup.le, Real.rpow_def_of_pos hup, mul_comm]
          dsimp [E, qs, os]; rw [h1, h2, sampleInfoGain_snoc k _ _ (hpsd _ _) hlam,
            krrQuadForm_snoc k _ _ _ _ (hpsd _ _) hlam]
          change Real.exp _ * ((Real.sqrt (1 + lam⁻¹ * σ_sq ω))⁻¹ * Real.exp _) = Real.exp _
          rw [← hsqi, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [σ_sq, μ_t, qs, os]; ring
      have hηm : Measurable (η t) := (hη_meas t).mono (ℱ.le (t + 1)) le_rfl
      have hGm : @Measurable (Ω × Ω) ℝ≥0∞ ((ℱ t).prod mΩ) _ G := @measurable_prod_factor Ω Ω (ℱ t)
        mΩ s hs (E t) (hEm t) (active t) (hact_meas t) σ_sq μ_t hm.2.2.1 hm.2.2.2 (η t) hηm lam R
      rw [← lintegral_indicator (ℱ.le t s hs) (F (t + 1)),
        show s.indicator (F (t + 1)) = fun ω ↦ G (ω, ω) from funext fun ω ↦ (hGd ω).symm,
        lintegral_diag_eq_trim_condExpKernel (ℱ.le t) hGm]
      have hcond := hsubG t ht
      have haeb : ∀ᵐ ω₁ ∂P.trim (ℱ.le t),
          (∫⁻ ω₂, G (ω₁, ω₂) ∂condExpKernel P (ℱ t) ω₁) ≤ s.indicator (F t) ω₁ := by
        filter_upwards [hcond.mgf_le, Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul hcond]
          with ω₁ hmgf hint
        by_cases hω₁ : ω₁ ∈ s; swap; · simp [G, hω₁]
        simp only [G, Set.indicator_of_mem hω₁]; cases hact : active t ω₁; · simp
        simp only [↓reduceIte]; rw [lintegral_const_mul _ (by fun_prop)]
        refine (mul_le_mul_of_nonneg_left ?_ bot_le).trans_eq (mul_one _)
        let θ := fun z ↦ (Real.sqrt (σ_sq ω₁) / (R * Real.sqrt lam)) * z + μ_t ω₁ / R ^ 2
        simp_rw [fun ω₂ ↦ (lintegral_gaussianReal_exp_quad hRp hlam (hσn ω₁)
          (μ := μ_t ω₁) (ξ := η t ω₂)).symm]
        have hθm : Measurable θ := by fun_prop
        rw [lintegral_lintegral_swap ((Real.measurable_exp.comp (((hθm.comp measurable_snd).mul
          (hηm.comp measurable_fst)).sub ((measurable_const.mul ((hθm.comp
            measurable_snd).pow_const
            2)).div_const 2))).ennreal_ofReal.aemeasurable)]
        refine (lintegral_mono (g := fun _ ↦ 1) fun z ↦ ?_).trans_eq (by simp)
        have hiz := (hint (θ z)).const_mul (Real.exp (-(R ^ 2 * θ z ^ 2 / 2)))
        rw [lintegral_congr fun ω₂ ↦ congrArg ENNReal.ofReal (by
              rw [← Real.exp_add]; congr 1; ring : Real.exp (θ z * η t ω₂ - R ^ 2 * θ z ^ 2 / 2) =
                Real.exp (-(R ^ 2 * θ z ^ 2 / 2)) * Real.exp (θ z * η t ω₂)),
          ← ofReal_integral_eq_lintegral_ofReal hiz (ae_of_all _ fun _ ↦ by positivity),
          integral_const_mul]
        have hml : ∫ ω₂, Real.exp (θ z * η t ω₂) ∂condExpKernel P (ℱ t) ω₁ ≤
            Real.exp (R ^ 2 * θ z ^ 2 / 2) :=
          (hmgf (θ z) : mgf (η t) (condExpKernel P (ℱ t) ω₁) (θ z) ≤
            Real.exp ((⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0) * θ z ^ 2 / 2))
        exact ENNReal.ofReal_le_one.mpr ((mul_le_mul_of_nonneg_left hml
          (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]))
      exact (lintegral_mono_ae haeb).trans_eq ((lintegral_trim (ℱ.le t)
        ((hEm t).ennreal_ofReal.indicator hs)).trans (lintegral_indicator (ℱ.le t s hs) (F t)))
    set c : ℝ≥0∞ := ENNReal.ofReal (1 / delta')
    have hville :=
      ville_maximal_fin (fun t _ ↦ (hEm t).ennreal_ofReal) (fun ω ↦ by
        dsimp [E, qs, os]
        rw [sampleInfoGain_activeQueries_zero, krrQuadForm_activeQueries_zero]; simp) hstep c
    have hseq : ∀ t ω, (2 * R ^ 2 * (Real.log (1 / delta') + sampleInfoGain k (qs t ω) lam) <
        krrQuadForm k (qs t ω) (os t ω) lam) ↔ c < F t ω := fun t ω ↦ by
      rw [show (c < F t ω) ↔ 1 / delta' < E t ω from ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
      dsimp [E]; rw [← Real.log_lt_iff_lt_exp (one_div_pos.mpr hdelta.1), lt_neg_add_iff_add_lt,
        lt_div_iff₀ (by positivity : 0 < 2 * R ^ 2), mul_comm _ (2 * R ^ 2),
          add_comm (sampleInfoGain _ _ _)]
    have hmo : ENNReal.ofReal delta' * c = 1 := by
      rw [← ENNReal.ofReal_mul hdelta.1.le, mul_one_div_cancel hdelta.1.ne', ENNReal.ofReal_one]
    rw [show {ω | ∃ t ≤ n, 2 * R ^ 2 * (Real.log (1 / delta') +
        sampleInfoGain k (activeQueries xs active t ω) lam) <
        krrQuadForm k (activeQueries xs active t ω) (activeObs η active t ω) lam} =
        {ω | ∃ t ≤ n, c < F t ω} from by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact exists_congr fun t ↦ and_congr_right fun _ ↦ hseq t ω]
    rw [measureReal_def]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr (by
      rw [← one_mul (P _), ← hmo, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hville bot_le).trans_eq (mul_one _))).trans_eq
      (ENNReal.toReal_ofReal hdelta.1.le)
private lemma abs_unnormKRR_sub_fStar_le_of_quadForm_le {Ω X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : RKHS.IsScalarIdKernel H k) {A : Set X} {κ : ℝ} (hdiag : ∀ x ∈ A, k x x ≤ κ) {fStar : H}
    {B : ℝ} (hB : ‖fStar‖ ≤ B) {f : X → ℝ} {eps : ℝ} (hmisspec : ∀ x ∈ A, |f x - fStar x| ≤ eps)
    (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (ys η : ℕ → Ω → ℝ)
    (hmem : ∀ t ω, active t ω = true → xs t ω ∈ A)
    (hys : ∀ t ω, active t ω = true → ys t ω = f (xs t ω) + η t ω)
    {R lam delta' : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam) {t : ℕ} {ω : Ω} {x : X}
    (hq_le : krrQuadForm k (activeQueries xs active t ω) (activeObs η active t ω) lam ≤
      2 * R ^ 2 * (Real.log (1 / delta') + sampleInfoGain k (activeQueries xs active t ω) lam)) :
    |unnormKRR k (activeQueries xs active t ω) (activeObs ys active t ω) lam x - fStar x| ≤
      ((R / Real.sqrt lam) * Real.sqrt (2 * (Real.log (1 / delta') +
          maxInfoGain k A lam (activeCount active t ω))) +
        B + eps * Real.sqrt ((activeCount active t ω : ℝ) / lam)) *
        unnormPosteriorStd k (activeQueries xs active t ω) lam x := by
  have hpsd := fun m (zs : Fin m → X) ↦ posSemidef_kernelGramMatrix_of_isScalarIdKernel hk zs
  let N_t := activeCount active t ω; let zs := activeQueries xs active t ω
  have hkd : unnormKRR k zs (activeObs ys active t ω) lam x - fStar x =
      (unnormKRR k zs (fun i ↦ fStar (zs i)) lam x - fStar x) +
        unnormKRR k zs (fun i ↦ f (zs i) - fStar (zs i)) lam x +
        unnormKRR k zs (activeObs η active t ω) lam x := by
    have hod : activeObs ys active t ω =
        (fun i ↦ fStar (zs i)) + (fun i ↦ f (zs i) - fStar (zs i)) + activeObs η active t ω := by
      ext i; simp only [activeObs_apply, Pi.add_apply,
        hys _ ω (activeIdx_lt_and_active active t ω i).2]; dsimp [zs, activeQueries]; ring
    rw [hod, unnormKRR_add, unnormKRR_add]; ring
  have hsn := unnormPosteriorStd_nonneg k zs lam x
  have hbi := (abs_unnormKRR_sub_le_norm_mul_posteriorStd hk fStar zs x hlam).trans
    (mul_le_mul_of_nonneg_right hB hsn)
  have hzm : ∀ i : Fin N_t, zs i ∈ A := activeQueries_mem fun s _ hact ↦ hmem s ω hact
  have hmi := abs_unnormKRR_le_of_abs_le k zs (fun i ↦ f (zs i) - fStar (zs i)) x (hpsd _ _) hlam
    fun i ↦ hmisspec (zs i) (hzm i)
  have hig := sampleInfoGain_le_maxInfoGain_of_mem k A hzm (fun xs' ↦ hpsd _ fun i ↦ (xs'
    i).1) hlam hdiag
  have hq_le' : krrQuadForm k zs (activeObs η active t ω) lam ≤
      R ^ 2 * (2 * (Real.log (1 / delta') + maxInfoGain k A lam N_t)) := by
    have h1 : krrQuadForm k zs (activeObs η active t ω) lam ≤
        2 * R ^ 2 * (Real.log (1 / delta') + sampleInfoGain k zs lam) := hq_le
    have h2 : 2 * R ^ 2 * (Real.log (1 / delta') + sampleInfoGain k zs lam) ≤
        2 * R ^ 2 * (Real.log (1 / delta') + maxInfoGain k A lam N_t) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hig) (by positivity)
    linarith
  have hsq : Real.sqrt (krrQuadForm k zs (activeObs η active t ω) lam) ≤
      R * Real.sqrt (2 * (Real.log (1 / delta') + maxInfoGain k A lam N_t)) :=
    (Real.sqrt_le_sqrt hq_le').trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR])
  have hno : |unnormKRR k zs (activeObs η active t ω) lam x| ≤
      (R / Real.sqrt lam) * Real.sqrt (2 * (Real.log (1 / delta') + maxInfoGain k A lam N_t)) *
        unnormPosteriorStd k zs lam x :=
    (abs_unnormKRR_le_posteriorStd_mul_quadForm k zs (activeObs η active t ω) x
      (hpsd _ _) hlam).trans ((mul_le_mul_of_nonneg_left hsq
        (div_nonneg hsn (Real.sqrt_nonneg _))).trans_eq (by ring))
  rw [hkd]; refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by
    linarith)
/-- **Single-region misspecified online RKHS confidence bound (failure probability form)**. -/
theorem measureReal_online_confidence_bound {Ω X H : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hk : RKHS.IsScalarIdKernel H k) {A : Set X} {κ : ℝ}
    (hdiag : ∀ x ∈ A, k x x ≤ κ) {fStar : H} {B : ℝ} (hB : ‖fStar‖ ≤ B)
    {f : X → ℝ} {eps : ℝ} (hmisspec : ∀ x ∈ A, |f x - fStar x| ≤ eps)
    (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (ys η : ℕ → Ω → ℝ)
    (hmem : ∀ t ω, active t ω = true → xs t ω ∈ A)
    (hys : ∀ t ω, active t ω = true → ys t ω = f (xs t ω) + η t ω)
    (hact_meas : ∀ t, Measurable[ℱ t] (active t))
    (hk_meas : ∀ s₁ s₂, Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)))
    (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s)) {R lam delta' : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hdelta : delta' ∈ Set.Ioo 0 1) (n : ℕ)
    (hsubG : ∀ t < n, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) ⟨R ^ 2, sq_nonneg R⟩ P) :
    P.real {ω | ∃ t ≤ n, ∃ x ∈ A,
      ((R / Real.sqrt lam) * Real.sqrt (2 * (Real.log (1 / delta') +
          maxInfoGain k A lam (activeCount active t ω))) +
        B + eps * Real.sqrt ((activeCount active t ω : ℝ) / lam)) *
        unnormPosteriorStd k (activeQueries xs active t ω) lam x <
        |unnormKRR k (activeQueries xs active t ω) (activeObs ys active t ω) lam x -
          fStar x|} ≤ delta' := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (measureReal_exists_krrQuadForm_gt_le k
    (fun _ zs ↦ posSemidef_kernelGramMatrix_of_isScalarIdKernel hk zs) xs active η hact_meas
    hk_meas hη_meas hR hlam hdelta n hsubG)
  rintro ω ⟨t, ht, _, _, hbad⟩; by_contra hnot; exact not_le_of_gt hbad
    (abs_unnormKRR_sub_fStar_le_of_quadForm_le hk hdiag hB hmisspec xs active ys η hmem hys
      hR hlam (not_lt.mp fun hgt ↦ hnot ⟨t, ht, hgt⟩))
/-- **High-probability form (`1 - delta' ≤ P.real {...}`) of the single-region misspecified online
RKHS confidence bound**. -/
theorem one_sub_le_measureReal_online_confidence_bound {Ω X H : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hk : RKHS.IsScalarIdKernel H k) {A : Set X} {κ : ℝ}
    (hdiag : ∀ x ∈ A, k x x ≤ κ) {fStar : H} {B : ℝ} (hB : ‖fStar‖ ≤ B)
    {f : X → ℝ} {eps : ℝ} (hmisspec : ∀ x ∈ A, |f x - fStar x| ≤ eps)
    (xs : ℕ → Ω → X) (active : ℕ → Ω → Bool) (ys η : ℕ → Ω → ℝ)
    (hmem : ∀ t ω, active t ω = true → xs t ω ∈ A)
    (hys : ∀ t ω, active t ω = true → ys t ω = f (xs t ω) + η t ω)
    (hact_meas : ∀ t, Measurable[ℱ t] (active t))
    (hk_meas : ∀ s₁ s₂, Measurable[ℱ (max s₁ s₂)] (fun ω ↦ k (xs s₁ ω) (xs s₂ ω)))
    (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s)) {R lam delta' : ℝ} (hR : 0 ≤ R) (hlam : 0 < lam)
    (hdelta : delta' ∈ Set.Ioo 0 1) (n : ℕ)
    (hsubG : ∀ t < n, HasCondSubgaussianMGF (ℱ t) (ℱ.le t) (η t) ⟨R ^ 2, sq_nonneg R⟩ P) :
    1 - delta' ≤ P.real {ω | ∀ t ≤ n, ∀ x ∈ A,
      |unnormKRR k (activeQueries xs active t ω) (activeObs ys active t ω) lam x - fStar x| ≤
        ((R / Real.sqrt lam) * Real.sqrt (2 * (Real.log (1 / delta') +
            maxInfoGain k A lam (activeCount active t ω))) +
          B + eps * Real.sqrt ((activeCount active t ω : ℝ) / lam)) *
          unnormPosteriorStd k (activeQueries xs active t ω) lam x} := by
  set Sq : Set Ω := {ω | ∃ t ≤ n, 2 * R ^ 2 * (Real.log (1 / delta') +
    sampleInfoGain k (activeQueries xs active t ω) lam) <
      krrQuadForm k (activeQueries xs active t ω) (activeObs η active t ω) lam}
  have hSqm : MeasurableSet Sq := by
    rw [show Sq = ⋃ i : Fin (n + 1), {ω | 2 * R ^ 2 * (Real.log (1 / delta') +
        sampleInfoGain k (activeQueries xs active i.1 ω) lam) <
          krrQuadForm k (activeQueries xs active i.1 ω) (activeObs η active i.1 ω) lam} by
      ext ω; simp only [Set.mem_iUnion, Fin.exists_iff, Nat.lt_succ_iff, exists_prop]; rfl]
    exact MeasurableSet.iUnion fun i ↦ ℱ.le i.1 _ (measurableSet_lt (measurable_const.mul
      (measurable_const.add (measurable_active_all k hact_meas hk_meas hη_meas lam i.1).1))
      (measurable_active_all k hact_meas hk_meas hη_meas lam i.1).2.1)
  have hqp := measureReal_exists_krrQuadForm_gt_le k
    (fun _ zs ↦ posSemidef_kernelGramMatrix_of_isScalarIdKernel hk zs)
    xs active η hact_meas hk_meas hη_meas hR hlam hdelta n hsubG
  have hc : P.real Sqᶜ = 1 - P.real Sq := by
    rw [measureReal_def, measure_compl hSqm (measure_ne_top P _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def]
  exact (by linarith : 1 - delta' ≤ 1 - P.real Sq).trans (hc.symm.trans_le (measureReal_mono
    (fun ω hω t ht x _ ↦ abs_unnormKRR_sub_fStar_le_of_quadForm_le hk hdiag hB hmisspec xs
      active ys η hmem hys hR hlam (not_lt.mp fun hgt ↦ hω ⟨t, ht, hgt⟩)) (measure_ne_top P _)))
/-- **Gaussian counterexample to the undoubled exploration bonus `\eqref{eq:betachoice}`**. -/
theorem not_confidence_bound_undoubled_beta {alpha s : ℝ} (halpha : 0 < alpha) (hs : 1 < s)
    {A : Set (unitCube 1)} {rho : ℝ} (hA : IsSubcube A rho) {t : ℕ} (ht : 1 ≤ t) :
    let k : unitCube 1 → unitCube 1 → ℝ := fun _ _ ↦ 1
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    IsStationaryBoundedKernel k 1 ∧ HasSubdomainSpectralDecay k 1 alpha s 1 (Real.sqrt 2) ∧
      HasSubgaussianMGF Prod.fst 1 P ∧ HasSubgaussianMGF Prod.snd 1 P ∧
      IndepFun Prod.fst Prod.snd P ∧ ∃ x₀ ∈ A, ∃ delta ∈ Set.Ioo (0 : ℝ) 1,
        delta < P.real {ω : ℝ × ℝ |
          Real.sqrt (Real.log (4 * (t : ℝ) / delta) + 1 + maxInfoGain k A 1 2) *
            unnormPosteriorStd k ![x₀, x₀] 1 x₀ <
            |unnormKRR k ![x₀, x₀] ![ω.1, ω.2] 1 x₀|} := by
  intro k P; obtain ⟨x₀, hx₀⟩ := hA.nonempty; set zs : Fin 2 → unitCube 1 := ![x₀, x₀]
  obtain ⟨hk_stat, _, hk_spec⟩ := exists_nonzero_hasSubdomainSpectralDecay halpha hs
  have hsid : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun r ↦ by simp [mgf_id_gaussianReal]⟩
  have hlf : HasLaw Prod.fst (gaussianReal 0 1) P := ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hls : HasLaw Prod.snd (gaussianReal 0 1) P := ⟨measurable_snd.aemeasurable, by simp [P]⟩
  refine ⟨hk_stat, hk_spec, (HasSubgaussianMGF.id_map_iff hlf.aemeasurable).mp (hlf.map_eq ▸ hsid),
    (HasSubgaussianMGF.id_map_iff hls.aemeasurable).mp (hls.map_eq ▸ hsid),
    ProbabilityTheory.indepFun_prod measurable_id measurable_id, x₀, hx₀, ?_⟩
  have hig : maxInfoGain k A 1 2 = (1 / 2 : ℝ) * Real.log 3 := by
    have : Nonempty (Fin 2 → A) := ⟨fun _ ↦ ⟨x₀, hx₀⟩⟩
    have hc : ∀ xs : Fin 2 → A,
      sampleInfoGain (fun x y : A ↦ k x y) xs 1 = (1 / 2 : ℝ) * Real.log 3 :=
      fun xs ↦ by
        rw [sampleInfoGain_def]; congr 2; rw [Matrix.det_fin_two]
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          kernelGramMatrix_apply, k]; norm_num
    rw [maxInfoGain_def,
      show (Set.range fun xs : Fin 2 → A ↦ sampleInfoGain (fun x y : A ↦ k x y) xs 1) =
      {(1 / 2 : ℝ) * Real.log 3} by ext r; simp [hc], csSup_singleton]
  set A₂ : Matrix (Fin 2) (Fin 2) ℝ := kernelGramMatrix k zs + (1 : ℝ) • 1
  have hAi : A₂⁻¹ *ᵥ (kernelEvalVec k zs x₀) = ![(1 / 3 : ℝ), 1 / 3] := by
    have hAw : A₂ *ᵥ ![(1 / 3 : ℝ), 1 / 3] = ![1, 1] := by
      ext i; fin_cases i <;>
      · simp only [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, kernelGramMatrix_apply, smul_eq_mul, k]
        norm_num
    rw [show kernelEvalVec k zs x₀ = ![1, 1] by ext i; fin_cases i <;> simp [k], ← hAw,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₂ ((Matrix.isUnit_iff_isUnit_det A₂).mp
        (isUnit_kernelGramMatrix_add_smul k zs (hk_stat.posSemidef 2 zs) zero_lt_one)),
          Matrix.one_mulVec]
  have hstd : unnormPosteriorStd k zs 1 x₀ = (Real.sqrt 3)⁻¹ := by
    have hv : unnormPosteriorVar k zs 1 x₀ = 1 / 3 := by
      rw [unnormPosteriorVar_apply, hAi]
      simp only [dotProduct, Fin.sum_univ_two, kernelEvalVec_apply, k]; norm_num
    rw [unnormPosteriorStd_def, hv, one_div, Real.sqrt_inv]
  have hkrr : ∀ ω : ℝ × ℝ, unnormKRR k zs ![ω.1, ω.2] 1 x₀ = (ω.1 + ω.2) / 3 := fun ω ↦ by
    have hAs : A₂⁻¹ᵀ = A₂⁻¹ := by dsimp [A₂]; simpa [Matrix.IsHermitian] using
      (posDef_kernelGramMatrix_add_smul k zs (hk_stat.posSemidef 2 zs)
        zero_lt_one).inv.posSemidef.isHermitian
    rw [unnormKRR_apply, dotProduct_mulVec_eq, hAs]; change (A₂⁻¹ *ᵥ _) ⬝ᵥ _ = _
    rw [hAi]; simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  let Z : ℝ × ℝ → ℝ := fun ω ↦ (ω.1 + ω.2) / Real.sqrt 2
  have hZm : Measurable Z := (measurable_fst.add measurable_snd).div_const _
  have hZl : P.map Z = gaussianReal 0 1 := by
    have hs2 : P.map (Prod.fst + Prod.snd) = gaussianReal 0 2 := by
      simpa [one_add_one_eq_two] using gaussianReal_add_gaussianReal_of_indepFun
        (ProbabilityTheory.indepFun_prod measurable_id measurable_id) hlf hls
    rw [show Z = (· / Real.sqrt 2) ∘ (Prod.fst + Prod.snd) from rfl,
      ← Measure.map_map (measurable_id'.div_const _) (measurable_fst.add measurable_snd),
      hs2, gaussianReal_map_div_const]
    congr 1; · norm_num
    · ext; simp [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  have htp : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h4t : 0 < 4 * (t : ℝ) := by linarith
  have hl4 : 0 ≤ Real.log (4 * (t : ℝ)) := Real.log_nonneg (by linarith)
  set M : ℝ := 10 * Real.log (4 * (t : ℝ)) + 200; set delta : ℝ := Real.exp (-M)
  refine ⟨delta, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by dsimp [M]; linarith)⟩, ?_⟩
  set β : ℝ := Real.sqrt (Real.log (4 * (t : ℝ) / delta) + 1 + maxInfoGain k A 1 2)
  set u : ℝ := (Real.sqrt 3 / Real.sqrt 2) * β; have hun : 0 ≤ u := by dsimp [u, β]; positivity
  have hev : {ω : ℝ × ℝ | β * unnormPosteriorStd k zs 1 x₀ <
      |unnormKRR k zs ![ω.1, ω.2] 1 x₀|} = (abs ∘ Z) ⁻¹' Set.Ioi u := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Set.mem_Ioi]
    have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hstd, hkrr, show |(ω.1 + ω.2) / 3| = (Real.sqrt 2 / 3) * |Z ω| by
        dsimp [Z]; rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos h2p]; field_simp,
      show β * (Real.sqrt 3)⁻¹ = (Real.sqrt 2 / 3) * u by
        dsimp [u]; field_simp [h2p.ne', h3]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
    exact mul_lt_mul_iff_right₀ (by positivity)
  have hpe : P.real ((abs ∘ Z) ⁻¹' Set.Ioi u) =
    ((gaussianReal 0 1).map fun x : ℝ ↦ |x|).real (Set.Ioi u) := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply (continuous_abs.measurable.comp hZm)
      measurableSet_Ioi, ← Measure.map_map continuous_abs.measurable hZm, hZl]
  have hβ2 : β ^ 2 ≤ Real.log (4 * (t : ℝ)) + M + 2 := by
    have hld : Real.log (4 * (t : ℝ) / delta) = Real.log (4 * (t : ℝ)) + M := by
      dsimp [delta]; rw [Real.log_div h4t.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hl3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 :
      ℝ) < 3)]
    have ha : 0 ≤ Real.log (4 * (t : ℝ) / delta) + 1 + maxInfoGain k A 1 2 := by
      rw [hld, hig]; dsimp [M]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    dsimp [β]; rw [Real.sq_sqrt ha, hld, hig]; linarith
  have hu2 : u ^ 2 ≤ (3 / 2 : ℝ) * (Real.log (4 * (t : ℝ)) + M + 2) := by
    have : u ^ 2 = (3 / 2 : ℝ) * β ^ 2 := by
      dsimp [u]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt zero_le_two]
    nlinarith
  have hqu : (u + 1) ^ 2 / 2 ≤ (3 / 5 : ℝ) * u ^ 2 + 4 := by nlinarith [sq_nonneg (u - 5)]
  have hig2 : Real.exp (-2) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.exp_neg]; refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    linarith [Real.add_one_le_exp (2 : ℝ),
      (Real.sqrt_le_iff.mpr ⟨by norm_num,
        by linarith [Real.pi_le_four]⟩ : Real.sqrt (2 * Real.pi) ≤ 3)]
  have hpg : delta < gaussianPDFReal 0 1 (u + 1) := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    refine (?_ : delta < Real.exp (-2) * Real.exp (-(u + 1) ^ 2 / 2)).trans_le
      (mul_le_mul_of_nonneg_right hig2 (Real.exp_nonneg _))
    rw [← Real.exp_add]; dsimp [delta]; refine Real.exp_lt_exp.mpr ?_; dsimp [M] at hu2 ⊢; linarith
  rw [hev, hpe]; exact hpg.trans_le
    (TauCeti.Probability.gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi hun)
end AdaptiveConfidence
end Papers.arxiv_2605_05967
end
