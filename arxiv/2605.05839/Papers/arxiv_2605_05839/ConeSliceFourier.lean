module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.GeneralizedFourierCone

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Characteristic Slice Fourier Inversion Identity

This module establishes the first half of the Section 3 representation formula for
`charSolTemperedDist` from `arXiv:2605.05839`: for
Schwartz initial data $v_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$ and test functions
$\varphi \in \mathcal{S}(\mathbb{R}^{N+2}, \mathbb{C})$,
$\langle \widehat{U_{v_0}}, \varphi \rangle = \pi \int_{\mathbb{R}^{N+1}} \widetilde{v}_0(q)\,
\varphi(\mathrm{coneSliceEquiv}(\mu_*(q), q))\,dq$, where
$\mu_*(q) = (|\overline{\eta}|^2 - |\overline{\xi}|^2)/\lambda$.

## Main declarations

- `Papers.arxiv_2605_05839.muStar`: slice point $\mu_*(q) =
  (|\overline{\eta}|^2 - |\overline{\xi}|^2)/\lambda$.
- `Papers.arxiv_2605_05839.generalizedFourier_charSolTemperedDist_eq_pi_mul_muStar`:
  evaluation of `generalizedFourier (charSolTemperedDist (v₀.toLp 2)) φ` as the $\mu_*(q)$
  slice integral over `InitSpace d n`.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 3 (`\label{uhat}`, lines 268–326): slice Fourier inversion step.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-- Critical null-slice coordinate $\mu_*(q) = (|\overline{\eta}|^2 - |\overline{\xi}|^2) /
\lambda$ for $q = (\lambda, \overline{\xi}, \overline{\eta}) \in \mathbb{R}^{N+1}$. -/
def muStar {d n : ℕ} (q : InitSpace d n) : ℝ :=
  (‖initBarY q‖ ^ 2 - ‖initBarX q‖ ^ 2) / initS q

@[simp]
theorem muStar_def {d n : ℕ} (q : InitSpace d n) :
    muStar q = (‖initBarY q‖ ^ 2 - ‖initBarX q‖ ^ 2) / initS q := by rfl

private theorem coneSlice_schwartz_prod_bound {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ))
    (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (μ : ℝ) (q : InitSpace d n),
        ‖φ (coneSliceEquiv d n (μ, q))‖ ≤
          C * ((1 + μ ^ 2)⁻¹ * (1 + ‖q‖ ^ 2) ^ (-(K : ℝ))) := by
  let Φ : 𝓢(ℝ × InitSpace d n, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (coneSliceEquiv d n) φ
  let C : ℝ := ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) *
    SchwartzMap.seminorm ℂ (2 * j) 0 Φ
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨C, hC_nn, fun μ q ↦ ?_⟩
  have hμ_pos : 0 < 1 + μ ^ 2 := by positivity
  have hq_pos : 0 < 1 + ‖q‖ ^ 2 := by positivity
  have hμ_le : μ ^ 2 ≤ ‖(μ, q)‖ ^ 2 := by
    have h1 : |μ| ≤ ‖(μ, q)‖ := by
      simp only [← Real.norm_eq_abs]
      exact le_max_left ‖μ‖ ‖q‖
    nlinarith [abs_nonneg μ, sq_abs μ]
  have hq_le : ‖q‖ ^ 2 ≤ ‖(μ, q)‖ ^ 2 := by
    have h1 : ‖q‖ ≤ ‖(μ, q)‖ := le_max_right ‖μ‖ ‖q‖
    nlinarith [norm_nonneg q, norm_nonneg (μ, q)]
  have h1 : (1 + μ ^ 2) * (1 + ‖q‖ ^ 2) ^ K ≤ (1 + ‖(μ, q)‖ ^ 2) ^ (K + 1) := by
    calc (1 + μ ^ 2) * (1 + ‖q‖ ^ 2) ^ K
        ≤ (1 + ‖(μ, q)‖ ^ 2) * (1 + ‖(μ, q)‖ ^ 2) ^ K :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ hq_pos.le (by linarith) K)
            (by positivity) (by positivity)
      _ = (1 + ‖(μ, q)‖ ^ 2) ^ (K + 1) := by ring
  have h2 : (1 + ‖(μ, q)‖ ^ 2) ^ (K + 1) * ‖Φ (μ, q)‖ ≤ C := by
    calc (1 + ‖(μ, q)‖ ^ 2) ^ (K + 1) * ‖Φ (μ, q)‖
        = (‖(μ, q)‖ ^ 2 + 1) ^ (K + 1) * ‖Φ (μ, q)‖ := by ring_nf
      _ = ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) *
            (‖(μ, q)‖ ^ (2 * j) * ‖Φ (μ, q)‖) := by
          rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← pow_mul]; simp [one_pow]; ring
      _ ≤ C := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (SchwartzMap.norm_pow_mul_le_seminorm ℂ Φ (2 * j) (μ, q))
            (Nat.cast_nonneg _)
  have h3 : (1 + μ ^ 2) * (1 + ‖q‖ ^ 2) ^ K * ‖Φ (μ, q)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2
  have hΦ : Φ (μ, q) = φ (coneSliceEquiv d n (μ, q)) := rfl
  rw [← hΦ]
  have hinv : (1 + μ ^ 2)⁻¹ * (1 + ‖q‖ ^ 2) ^ (-(K : ℝ)) =
      ((1 + μ ^ 2) * (1 + ‖q‖ ^ 2) ^ K)⁻¹ := by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, mul_inv]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖Φ (μ, q)‖ * ((1 + μ ^ 2) * (1 + ‖q‖ ^ 2) ^ K)
      = (1 + μ ^ 2) * (1 + ‖q‖ ^ 2) ^ K * ‖Φ (μ, q)‖ := by ring
    _ ≤ C := h3

private theorem coneSliceEquiv_aff {d n : ℕ} (μ : ℝ) (q : InitSpace d n) :
    coneSliceEquiv d n (μ, q) =
      coneSliceEquiv d n (0, q) + μ • coneSliceEquiv d n (1, 0) := by
  have hsum : (μ, q) = (0, q) + μ • (1, (0 : InitSpace d n)) :=
    Prod.ext (by simp) (by simp)
  conv_lhs => rw [hsum, map_add, map_smul]

private theorem norm_mu_le_coneSliceEquiv {d n : ℕ} (μ : ℝ) (q : InitSpace d n) :
    ‖μ‖ ≤ ‖((coneSliceEquiv d n).symm : Spacetime d n →L[ℝ] ℝ × InitSpace d n)‖ *
      ‖coneSliceEquiv d n (μ, q)‖ := by
  have h1 : ‖μ‖ ≤ ‖(coneSliceEquiv d n).symm (coneSliceEquiv d n (μ, q))‖ := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact le_max_left _ _
  exact h1.trans (ContinuousLinearMap.le_opNorm
    ((coneSliceEquiv d n).symm : Spacetime d n →L[ℝ] ℝ × InitSpace d n) _)

private theorem norm_iteratedFDeriv_coneSlice_le {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ))
    (q : InitSpace d n) (k m : ℕ) (μ : ℝ) :
    ‖μ‖ ^ k * ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ φ (coneSliceEquiv d n (s, q))) μ‖ ≤
      ‖((coneSliceEquiv d n).symm : Spacetime d n →L[ℝ] ℝ × InitSpace d n)‖ ^ k *
        ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coneSliceEquiv d n (1, 0))‖ ^ m *
        SchwartzMap.seminorm ℂ k m φ := by
  let L₁ : ℝ →L[ℝ] Spacetime d n :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coneSliceEquiv d n (1, 0))
  let L_inv : Spacetime d n →L[ℝ] ℝ × InitSpace d n := (coneSliceEquiv d n).symm
  let z₀ : Spacetime d n := coneSliceEquiv d n (0, q)
  have hcomp : (fun s : ℝ ↦ φ (coneSliceEquiv d n (s, q))) =
      (fun z : Spacetime d n ↦ φ (z₀ + z)) ∘ L₁ := by
    ext s
    rw [coneSliceEquiv_aff s q]
    rfl
  have hs : ContDiff ℝ m (fun z : Spacetime d n ↦ φ (z₀ + z)) :=
    (φ.smooth'.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hnorm_iter : ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ φ (coneSliceEquiv d n (s, q))) μ‖ ≤
      ‖iteratedFDeriv ℝ m φ (coneSliceEquiv d n (μ, q))‖ * ‖L₁‖ ^ m := by
    rw [hcomp, L₁.iteratedFDeriv_comp_right hs μ le_rfl,
      iteratedFDeriv_comp_add_left (n := m) (f := (φ : Spacetime d n → ℂ))]
    have hadd : z₀ + L₁ μ = coneSliceEquiv d n (μ, q) := by
      rw [coneSliceEquiv_aff μ q]; rfl
    rw [hadd]
    have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ m (φ : Spacetime d n → ℂ) (coneSliceEquiv d n (μ, q)))
      (fun _ : Fin m ↦ L₁)
    simpa only [Finset.prod_const, Finset.card_fin] using hle
  calc ‖μ‖ ^ k * ‖iteratedFDeriv ℝ m (fun s : ℝ ↦ φ (coneSliceEquiv d n (s, q))) μ‖
      ≤ (‖L_inv‖ * ‖coneSliceEquiv d n (μ, q)‖) ^ k *
          (‖iteratedFDeriv ℝ m φ (coneSliceEquiv d n (μ, q))‖ * ‖L₁‖ ^ m) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_mu_le_coneSliceEquiv μ q) k)
          hnorm_iter (norm_nonneg _) (by positivity)
    _ = ‖L_inv‖ ^ k * ‖L₁‖ ^ m *
          (‖coneSliceEquiv d n (μ, q)‖ ^ k *
            ‖iteratedFDeriv ℝ m φ (coneSliceEquiv d n (μ, q))‖) := by
        rw [mul_pow]; ring
    _ ≤ ‖L_inv‖ ^ k * ‖L₁‖ ^ m * SchwartzMap.seminorm ℂ k m φ :=
        mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k m φ _) (by positivity)

private def sliceMuSchwartz {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ))
    (q : InitSpace d n) : 𝓢(ℝ, ℂ) where
  toFun μ := φ (coneSliceEquiv d n (μ, q))
  smooth' := by
    let v₁ : Spacetime d n := coneSliceEquiv d n (1, 0)
    let z₀ : Spacetime d n := coneSliceEquiv d n (0, q)
    have heq : (fun μ : ℝ ↦ φ (coneSliceEquiv d n (μ, q))) =
        fun μ : ℝ ↦ φ (z₀ + μ • v₁) := funext fun μ ↦ congrArg φ (coneSliceEquiv_aff μ q)
    rw [heq]
    exact φ.smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  decay' k m := ⟨_, fun μ ↦ norm_iteratedFDeriv_coneSlice_le φ q k m μ⟩

@[simp]
private theorem sliceMuSchwartz_apply {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ))
    (q : InitSpace d n) (μ : ℝ) :
    sliceMuSchwartz φ q μ = φ (coneSliceEquiv d n (μ, q)) := rfl

private theorem sliceMuSchwartz_uniform_decay {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ))
    (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : InitSpace d n) (μ : ℝ),
      ‖μ‖ ^ k * ‖iteratedFDeriv ℝ m (sliceMuSchwartz φ q) μ‖ ≤ C :=
  ⟨_, by positivity, fun q μ ↦ norm_iteratedFDeriv_coneSlice_le φ q k m μ⟩

private theorem fourier_sliceMuSchwartz_eq {d n : ℕ} (φ : 𝓢(Spacetime d n, ℂ))
    (q : InitSpace d n) (t : ℝ) :
    𝓕 (sliceMuSchwartz φ q : ℝ → ℂ) (t / (2 * Real.pi)) =
      ∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) * φ (coneSliceEquiv d n (μ, q)) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, sliceMuSchwartz_apply, RCLike.inner_apply, conj_trivial]
  congr 1; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

private theorem norm_fourier_sliceMuSchwartz_uniform_bound {d n : ℕ}
    (φ : 𝓢(Spacetime d n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (q : InitSpace d n),
      ‖𝓕 (sliceMuSchwartz φ q : ℝ → ℂ) (t / (2 * Real.pi))‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C00, hC00_nn, hC00⟩ := sliceMuSchwartz_uniform_decay φ 0 0
  obtain ⟨C20, hC20_nn, hC20⟩ := sliceMuSchwartz_uniform_decay φ 2 0
  obtain ⟨C02, hC02_nn, hC02⟩ := sliceMuSchwartz_uniform_decay φ 0 2
  obtain ⟨C22, hC22_nn, hC22⟩ := sliceMuSchwartz_uniform_decay φ 2 2
  let M0 : ℝ := C00 + C20
  let M2 : ℝ := C02 + C22
  have hM0_nn : 0 ≤ M0 := add_nonneg hC00_nn hC20_nn
  have hM2_nn : 0 ≤ M2 := add_nonneg hC02_nn hC22_nn
  refine ⟨Real.pi * (M0 + M2), by positivity, fun t q ↦ ?_⟩
  let g := sliceMuSchwartz φ q
  have hg_le (μ : ℝ) : ‖g μ‖ ≤ M0 * (1 + μ ^ 2)⁻¹ := by
    have h1 : (1 + μ ^ 2) * ‖g μ‖ ≤ M0 := by
      have a0 := hC00 q μ
      have a2 := hC20 q μ
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at a0 a2
      dsimp [M0]; linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans h1
  have h0_bound : ‖𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))‖ ≤ Real.pi * M0 := by
    calc ‖𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))‖
        ≤ ∫ μ : ℝ, ‖g μ‖ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      _ ≤ ∫ μ : ℝ, M0 * (1 + μ ^ 2)⁻¹ :=
          integral_mono g.integrable.norm (integrable_inv_one_add_sq.const_mul M0) hg_le
      _ = Real.pi * M0 := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  let g1 : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} g
  let g2 : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} g1
  have hg2_pt (μ : ℝ) : ‖g2 μ‖ = ‖iteratedFDeriv ℝ 2 g μ‖ := by
    have hd1 : ⇑g1 = deriv (g : ℝ → ℂ) := funext fun x ↦ by
      dsimp [g1]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_eq_smul_deriv, one_smul]
    have heq : g2 μ = deriv (deriv (g : ℝ → ℂ)) μ := by
      dsimp [g2]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_eq_smul_deriv, one_smul, hd1]
    have h2 : deriv (deriv (g : ℝ → ℂ)) μ = iteratedDeriv 2 (g : ℝ → ℂ) μ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq, h2, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hg2_le (μ : ℝ) : ‖g2 μ‖ ≤ M2 * (1 + μ ^ 2)⁻¹ := by
    have h1 : (1 + μ ^ 2) * ‖g2 μ‖ ≤ M2 := by
      rw [hg2_pt]
      have a0 := hC02 q μ
      have a2 := hC22 q μ
      simp only [pow_zero, one_mul, Real.norm_eq_abs, sq_abs] at a0 a2
      dsimp [M2]; linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans h1
  have h2_bound : t ^ 2 * ‖𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))‖ ≤ Real.pi * M2 := by
    have hfour : (𝓕 g2) (t / (2 * Real.pi)) =
        -(t : ℂ) ^ 2 * (𝓕 g) (t / (2 * Real.pi)) := by
      dsimp [g2, g1]
      rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
      have htg : (fun x : ℝ ↦ x).HasTemperateGrowth := by fun_prop
      simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply htg, Complex.real_smul, smul_eq_mul]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      have hexp : (2 * (Real.pi : ℂ) * Complex.I) * ((t / (2 * Real.pi) : ℝ) : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I) * ((t / (2 * Real.pi) : ℝ) : ℂ)) = -(t : ℂ) ^ 2 := by
        push_cast
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) / (2 * (Real.pi : ℂ))) *
              ((2 * (Real.pi : ℂ) * Complex.I) * ((t : ℂ) / (2 * (Real.pi : ℂ))))
            = ((Complex.I * Complex.I) * (t : ℂ) ^ 2) *
                ((2 * (Real.pi : ℂ) / (2 * (Real.pi : ℂ))) ^ 2) := by ring
          _ = (-(t : ℂ) ^ 2) * 1 := by rw [div_self hpi, Complex.I_mul_I]; ring
          _ = -(t : ℂ) ^ 2 := mul_one _
      calc (2 * (Real.pi : ℂ) * Complex.I) * (((t / (2 * Real.pi) : ℝ) : ℂ) *
              ((2 * (Real.pi : ℂ) * Complex.I) * (((t / (2 * Real.pi) : ℝ) : ℂ) *
                (𝓕 g) (t / (2 * Real.pi)))))
          = ((2 * (Real.pi : ℂ) * Complex.I) * ((t / (2 * Real.pi) : ℝ) : ℂ) *
              ((2 * (Real.pi : ℂ) * Complex.I) * ((t / (2 * Real.pi) : ℝ) : ℂ))) *
              (𝓕 g) (t / (2 * Real.pi)) := by ring
        _ = -(t : ℂ) ^ 2 * (𝓕 g) (t / (2 * Real.pi)) := by rw [hexp]
    simp only [SchwartzMap.fourier_coe] at hfour
    have hnorm_eq : ‖𝓕 (g2 : ℝ → ℂ) (t / (2 * Real.pi))‖ =
        t ^ 2 * ‖𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))‖ := by
      rw [hfour, norm_mul, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [← hnorm_eq]
    calc ‖𝓕 (g2 : ℝ → ℂ) (t / (2 * Real.pi))‖
        ≤ ∫ μ : ℝ, ‖g2 μ‖ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      _ ≤ ∫ μ : ℝ, M2 * (1 + μ ^ 2)⁻¹ :=
          integral_mono g2.integrable.norm (integrable_inv_one_add_sq.const_mul M2) hg2_le
      _ = Real.pi * M2 := by
          rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have hsum : (1 + t ^ 2) * ‖𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))‖ ≤ Real.pi * (M0 + M2) := by
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact (mul_comm _ _).le.trans hsum

private theorem fourierInv_sliceSpacetime_lorentz_eq {d n : ℕ}
    (φ : 𝓢(Spacetime d n, ℂ)) (t : ℝ) :
    ⇑(𝓕⁻ (sliceSpacetimeCLM d n t (lorentzFourierSchwartzCLM d n φ))) =
      fun q' : InitSpace d n ↦
        ((2⁻¹ * (2 * Real.pi) ^ (1 + (d + n)) : ℝ) : ℂ) *
          ∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) *
            φ (coneSliceEquiv d n (μ, (initFreqEquiv d n).symm q')) := by
  let K : ℕ := d + n + 2
  obtain ⟨C, hC_nn, hC⟩ := coneSlice_schwartz_prod_bound φ K
  let b : InitSpace d n → ℝ := fun q ↦ (1 + ‖q‖ ^ 2) ^ (-(K : ℝ))
  have hb_int : Integrable b volume := by
    have hb_eq : b = fun q : InitSpace d n ↦ (1 + ‖q‖ ^ 2) ^ (-(2 * (K : ℝ)) / 2) := by
      ext q; dsimp [b]; congr 1; ring
    rw [hb_eq]
    refine integrable_rpow_neg_one_add_norm_sq ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    push_cast [K]; linarith
  let h_inner : ℝ → InitSpace d n → ℂ := fun μ q ↦
    Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) * φ (coneSliceEquiv d n (μ, q))
  have hh_bound : ∀ (μ : ℝ) (q : InitSpace d n), ‖h_inner μ q‖ ≤ C * ((1 + μ ^ 2)⁻¹ * b q) := by
    intro μ q
    dsimp [h_inner, b]
    have hexp : ‖Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ))‖ = 1 := by
      have heq : -Complex.I * ((t * μ : ℝ) : ℂ) = (((-(t * μ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, one_mul]
    exact hC μ q
  let f : InitSpace d n → ℂ := fun q ↦ ∫ μ : ℝ, h_inner μ q
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    refine continuousAt_of_dominated (bound := fun μ ↦ C * (1 + μ ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.const_mul C) ?_
    · refine Eventually.of_forall fun q ↦ Continuous.aestronglyMeasurable ?_
      have hcont_c : Continuous (fun μ : ℝ ↦ coneSliceEquiv d n (μ, q)) :=
        (coneSliceEquiv d n).continuous.comp (continuous_id.prodMk continuous_const)
      exact (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).mul
        (φ.continuous.comp hcont_c)
    · refine Eventually.of_forall fun q ↦ Eventually.of_forall fun μ ↦ ?_
      have hb_le : b q ≤ 1 := by
        dsimp [b]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖q‖])
          (neg_nonpos.mpr (Nat.cast_nonneg K))
      calc ‖h_inner μ q‖ ≤ C * ((1 + μ ^ 2)⁻¹ * b q) := hh_bound μ q
        _ ≤ C * ((1 + μ ^ 2)⁻¹ * 1) := by gcongr
        _ = C * (1 + μ ^ 2)⁻¹ := by ring
    · refine Eventually.of_forall fun μ ↦ ?_
      have hcont_q : Continuous (fun q : InitSpace d n ↦ h_inner μ q) := by
        have hcont_c : Continuous (fun q : InitSpace d n ↦ coneSliceEquiv d n (μ, q)) :=
          (coneSliceEquiv d n).continuous.comp (continuous_const.prodMk continuous_id)
        exact continuous_const.mul (φ.continuous.comp hcont_c)
      exact hcont_q.continuousAt
  have hf_bound (q : InitSpace d n) : ‖f q‖ ≤ C * Real.pi * b q := by
    have hint_μ : Integrable (fun μ : ℝ ↦ h_inner μ q) volume := by
      refine ((integrable_inv_one_add_sq.const_mul (C * b q))).mono' ?_ ?_
      · exact Continuous.aestronglyMeasurable <|
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).mul
            (φ.continuous.comp ((coneSliceEquiv d n).continuous.comp
              (continuous_id.prodMk continuous_const)))
      · exact Eventually.of_forall fun μ ↦ (hh_bound μ q).trans_eq (by ring)
    have hle := (norm_integral_le_integral_norm (f := fun μ ↦ h_inner μ q)).trans
      (integral_mono hint_μ.norm ((integrable_inv_one_add_sq.const_mul (C * b q)))
        fun μ ↦ (hh_bound μ q).trans_eq (by ring))
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at hle
    exact hle.trans_eq (by ring)
  let c : ℂ := ((2⁻¹ * (2 * Real.pi) ^ (1 + (d + n)) : ℝ) : ℂ)
  let g : InitSpace d n → ℂ := fun q' ↦ c * f ((initFreqEquiv d n).symm q')
  have hg_cont : Continuous g :=
    continuous_const.mul (hf_cont.comp (initFreqEquiv d n).symm.continuous)
  have hg_int : Integrable g volume := by
    refine (hb_int.const_mul (‖c‖ * (C * Real.pi))).mono' hg_cont.aestronglyMeasurable
      (Eventually.of_forall fun q' ↦ ?_)
    have hnorm_symm : ‖q'‖ ≤ ‖(initFreqEquiv d n).symm q'‖ := by
      have hsq_symm : ‖(initFreqEquiv d n).symm q'‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖q'‖ ^ 2 := by
        rw [initFreqEquiv_symm_apply, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
          mul_pow, norm_sq_initSpace_eq, norm_sq_initSpace_eq, initS_mkInit, initBarX_mkInit,
          initBarY_mkInit, norm_neg]
      have hpi2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
      have hsq_le : ‖q'‖ ^ 2 ≤ ‖(initFreqEquiv d n).symm q'‖ ^ 2 := by
        rw [hsq_symm]
        exact le_mul_of_one_le_left (sq_nonneg _) hpi2
      nlinarith [norm_nonneg q', norm_nonneg ((initFreqEquiv d n).symm q')]
    have hb_le : b ((initFreqEquiv d n).symm q') ≤ b q' := by
      dsimp [b]
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
        Real.rpow_natCast]
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ K)
      nlinarith [norm_nonneg q', norm_nonneg ((initFreqEquiv d n).symm q')]
    calc ‖g q'‖ = ‖c‖ * ‖f ((initFreqEquiv d n).symm q')‖ := norm_mul _ _
      _ ≤ ‖c‖ * (C * Real.pi * b ((initFreqEquiv d n).symm q')) :=
          mul_le_mul_of_nonneg_left (hf_bound _) (norm_nonneg c)
      _ ≤ ‖c‖ * (C * Real.pi * b q') := by gcongr
      _ = ‖c‖ * (C * Real.pi) * b q' := by ring
  have hfour_g : 𝓕 g = (sliceSpacetimeCLM d n t (lorentzFourierSchwartzCLM d n φ) :
      InitSpace d n → ℂ) := by
    ext u
    have hstep1 : sliceSpacetimeCLM d n t (lorentzFourierSchwartzCLM d n φ) u =
        (2⁻¹ : ℝ) • ∫ p : ℝ × InitSpace d n,
          Complex.exp (-2 * Real.pi * Complex.I *
            ((⟪coneSliceEquiv d n p,
              lorentzFreqEquiv d n (charToSpacetime (mkChar t u))⟫_ℝ : ℝ) : ℂ)) *
            φ (coneSliceEquiv d n p) := by
      rw [sliceSpacetimeCLM_apply, lorentzFourierSchwartzCLM_apply, SchwartzMap.fourier_coe,
        Real.fourier_eq']
      let e : ℝ × InitSpace d n ≃ᵐ Spacetime d n :=
        (coneSliceEquiv d n).toHomeomorph.toMeasurableEquiv
      have hmp : MeasurePreserving e ((2⁻¹ : ℝ≥0∞) • volume) volume :=
        measurePreserving_coneSliceEquiv d n
      rw [← hmp.integral_comp e.measurableEmbedding, integral_smul_measure]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, e,
        ContinuousLinearEquiv.coe_toHomeomorph, Homeomorph.toMeasurableEquiv_coe, smul_eq_mul]
      refine congrArg (fun x ↦ (2⁻¹ : ℝ) • x) (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
      dsimp only
      congr 1; congr 1
      push_cast; ring
    have hstep2 : ∀ p : ℝ × InitSpace d n,
        Complex.exp (-2 * Real.pi * Complex.I *
          ((⟪coneSliceEquiv d n p,
            lorentzFreqEquiv d n (charToSpacetime (mkChar t u))⟫_ℝ : ℝ) : ℂ)) *
          φ (coneSliceEquiv d n p) =
        Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n p.2⟫_ℝ : ℝ) : ℂ)) *
          h_inner p.1 p.2 := by
      intro ⟨μ, q⟩
      rw [inner_coneSliceEquiv_lorentz μ q t u]
      dsimp [h_inner]
      have hexp_eq : -2 * Real.pi * Complex.I *
            (((2 * Real.pi)⁻¹ * (t * μ + 2 * Real.pi * ⟪u, initFreqEquiv d n q⟫_ℝ) : ℝ) : ℂ) =
          (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n q⟫_ℝ : ℝ) : ℂ)) +
            (-Complex.I * ((t * μ : ℝ) : ℂ)) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast
        field_simp [hpi]
        ring
      rw [hexp_eq, Complex.exp_add]
      ring
    have hFub_int : Integrable (fun p : ℝ × InitSpace d n ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n p.2⟫_ℝ : ℝ) : ℂ)) *
          h_inner p.1 p.2) (volume.prod volume) := by
      have hm_meas : Measurable (fun p : ℝ × InitSpace d n ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n p.2⟫_ℝ : ℝ) : ℂ)) *
            h_inner p.1 p.2) := by
        have hc1 : Continuous (fun p : ℝ × InitSpace d n ↦
            Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n p.2⟫_ℝ : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner ((initFreqEquiv d n).continuous.comp continuous_snd))))
        have hc2 : Continuous (fun p : ℝ × InitSpace d n ↦ h_inner p.1 p.2) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_fst)))).mul
            (φ.continuous.comp (coneSliceEquiv d n).continuous)
        exact (hc1.mul hc2).measurable
      have hdom : Integrable (fun p : ℝ × InitSpace d n ↦ (C * (1 + p.1 ^ 2)⁻¹) * b p.2)
          (volume.prod volume) :=
        (integrable_inv_one_add_sq.const_mul C).mul_prod hb_int
      refine hdom.mono' hm_meas.aestronglyMeasurable (Eventually.of_forall fun ⟨μ, q⟩ ↦ ?_)
      have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
          ((⟪u, initFreqEquiv d n q⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
        have heq : -2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n q⟫_ℝ : ℝ) : ℂ) =
            (((-(2 * Real.pi * ⟪u, initFreqEquiv d n q⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, one_mul]
      exact (hh_bound μ q).trans_eq (by ring)
    rw [hstep1]
    simp_rw [hstep2]
    have hvol_eq : (volume : Measure (ℝ × InitSpace d n)) = volume.prod volume :=
      Measure.volume_eq_prod ℝ (InitSpace d n)
    rw [hvol_eq, integral_prod_symm _ hFub_int]
    have hpull : (fun q : InitSpace d n ↦ ∫ μ : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n q⟫_ℝ : ℝ) : ℂ)) *
          h_inner μ q) =
        fun q ↦ Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, initFreqEquiv d n q⟫_ℝ : ℝ) : ℂ)) *
          f q := by
      ext q; exact integral_const_mul _ _
    rw [hpull, integral_initSpace_comp_initFreqEquiv_symm, Real.fourier_eq']
    have hcomp_eq : (fun q' : InitSpace d n ↦
          Complex.exp (((-2 * Real.pi * ⟪q', u⟫_ℝ : ℝ) : ℂ) * Complex.I) • g q') =
        fun q' ↦ c * (Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, q'⟫_ℝ : ℝ) : ℂ)) *
          f ((initFreqEquiv d n).symm q')) := by
      ext q'
      simp only [g, smul_eq_mul]
      have hexp : Complex.exp (((-2 * Real.pi * ⟪q', u⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-2 * Real.pi * Complex.I * ((⟪u, q'⟫_ℝ : ℝ) : ℂ)) := by
        congr 1; rw [real_inner_comm q' u]; push_cast; ring
      rw [hexp]
      ring
    rw [hcomp_eq, integral_const_mul, Complex.real_smul, Complex.real_smul]
    simp only [ContinuousLinearEquiv.apply_symm_apply, c]
    push_cast; ring
  have hinv := congrArg (𝓕⁻ : (InitSpace d n → ℂ) → (InitSpace d n → ℂ)) hfour_g
  rw [hg_cont.fourierInv_fourier_eq hg_int (hfour_g ▸
    (sliceSpacetimeCLM d n t (lorentzFourierSchwartzCLM d n φ)).integrable)] at hinv
  rw [SchwartzMap.fourierInv_coe]
  exact hinv.symm

/-- **Section 3 slice Fourier representation** (`\label{uhat}`, `\label{uhat-C}` intermediate form):
evaluates the generalized Fourier transform of `charSolTemperedDist (v₀.toLp 2)` against
$\varphi \in \mathcal{S}(\mathbb{R}^{N+2}, \mathbb{C})$ as the $\mu_*(q)$ critical-slice integral
$\pi \int_{\mathbb{R}^{N+1}} \widetilde{v}_0(q)\,
\varphi(\mathrm{coneSliceEquiv}(\mu_*(q), q))\,dq$. -/
theorem generalizedFourier_charSolTemperedDist_eq_pi_mul_muStar {d n : ℕ}
    (v₀ : 𝓢(InitSpace d n, ℂ)) (φ : 𝓢(Spacetime d n, ℂ)) :
    generalizedFourier (charSolTemperedDist (v₀.toLp 2)) φ =
      (Real.pi : ℂ) * ∫ q : InitSpace d n,
        initFourierSchwartz v₀ q * φ (coneSliceEquiv d n (muStar q, q)) := by
  let Ψ : 𝓢(Spacetime d n, ℂ) := lorentzFourierSchwartzCLM d n φ
  have hL : generalizedFourier (charSolTemperedDist (v₀.toLp 2)) φ =
      2 * ∫ t : ℝ, ∫ w : InitSpace d n,
        charMultiplier t w * 𝓕⁻ (sliceSpacetimeCLM d n t Ψ) w *
          (𝓕 (v₀ : InitSpace d n → ℂ)) w := by
    rw [generalizedFourier_apply, charSolTemperedDist_apply]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hs : ∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) *
        charProblemSol (v₀.toLp 2) t w =
        ∫ w : InitSpace d n, sliceSpacetimeCLM d n t Ψ w *
          charProblemSol (v₀.toLp 2) t w := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp [sliceSpacetimeCLM_apply]
    dsimp only [Ψ]
    rw [hs, integral_schwartz_mul_charProblemSol]
    refine integral_congr_ae ?_
    have hfl : (𝓕 (v₀.toLp 2 : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
        Lp ℂ 2 (volume : Measure (InitSpace d n))) = (𝓕 v₀).toLp 2 volume :=
      SchwartzMap.toLp_fourier_eq v₀
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 v₀) 2 (μ := volume)] with w hw
    have hw' : (𝓕 (v₀.toLp 2 : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
        Lp ℂ 2 (volume : Measure (InitSpace d n))) w = (𝓕 v₀) w := by
      rw [hfl]; exact hw
    rw [hw', SchwartzMap.fourier_coe]
  have h_w (t : ℝ) :
      ∫ w : InitSpace d n,
        charMultiplier t w * 𝓕⁻ (sliceSpacetimeCLM d n t Ψ) w *
          (𝓕 (v₀ : InitSpace d n → ℂ)) w =
      (2⁻¹ : ℂ) * ∫ q : InitSpace d n,
        (if initS q = 0 then (0 : ℂ) else
          Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ))) *
          (∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) *
            φ (coneSliceEquiv d n (μ, q))) *
          ((2⁻¹ : ℂ) * initFourierSchwartz v₀ q) := by
    rw [integral_initSpace_comp_initFreqEquiv (d := d) (n := n), Complex.real_smul]
    have hsub : ∀ᵐ q : InitSpace d n ∂volume,
        charMultiplier t (initFreqEquiv d n q) *
            𝓕⁻ (sliceSpacetimeCLM d n t Ψ) (initFreqEquiv d n q) *
            (𝓕 (v₀ : InitSpace d n → ℂ)) (initFreqEquiv d n q) =
          (((2 * Real.pi) ^ (1 + (d + n)) : ℝ) : ℂ) * (2⁻¹ : ℂ) *
            ((if initS q = 0 then (0 : ℂ) else
              Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ))) *
              (∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) *
                φ (coneSliceEquiv d n (μ, q))) *
              ((2⁻¹ : ℂ) * initFourierSchwartz v₀ q)) := by
      filter_upwards [ae_initS_ne_zero d n] with q hq
      have hinv_pt := congrFun (fourierInv_sliceSpacetime_lorentz_eq φ t) (initFreqEquiv d n q)
      dsimp only [Ψ] at *
      rw [hinv_pt, ContinuousLinearEquiv.symm_apply_apply, charMultiplier_initFreqEquiv t hq,
        initFourierSchwartz_eq_two_mul_fourier v₀ q]
      simp only [hq, ↓reduceIte]
      have hmul_eq : (𝓕 (v₀ : InitSpace d n → ℂ)) (initFreqEquiv d n q) =
          (2⁻¹ : ℂ) * (2 * (𝓕 (v₀ : InitSpace d n → ℂ)) (initFreqEquiv d n q)) := by ring
      rw [← hmul_eq]
      dsimp [muStar]
      rw [show t * ((‖initBarY q‖ ^ 2 - ‖initBarX q‖ ^ 2) / initS q) =
          t * (‖initBarY q‖ ^ 2 - ‖initBarX q‖ ^ 2) / initS q from by ring]
      push_cast
      ring
    rw [integral_congr_ae hsub, integral_const_mul]
    have hpi : ((2 * Real.pi : ℝ) ^ (1 + (d + n)) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ Real.two_pi_pos.ne'
    push_cast
    rw [inv_pow]
    field_simp [hpi]
  obtain ⟨CF, hCF_nn, hCF⟩ := norm_fourier_sliceMuSchwartz_uniform_bound φ
  let F_int : ℝ → InitSpace d n → ℂ := fun t q ↦
    (if initS q = 0 then (0 : ℂ) else Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ))) *
      (∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) * φ (coneSliceEquiv d n (μ, q))) *
      ((2⁻¹ : ℂ) * initFourierSchwartz v₀ q)
  have hFub_prod : Integrable (Function.uncurry F_int) (volume.prod volume) := by
    have hm_char : Measurable (fun p : ℝ × InitSpace d n ↦
        if initS p.2 = 0 then (0 : ℂ) else
          Complex.exp (Complex.I * ((p.1 * muStar p.2 : ℝ) : ℂ))) := by
      have hm1 : Measurable (fun p : ℝ × InitSpace d n ↦ initS p.2) :=
        continuous_initS.measurable.comp measurable_snd
      have hm2 : Measurable (fun p : ℝ × InitSpace d n ↦
          p.1 * ((‖initBarY p.2‖ ^ 2 - ‖initBarX p.2‖ ^ 2) / initS p.2)) :=
        measurable_fst.mul
          ((((continuous_initBarY.norm.pow 2).sub
            (continuous_initBarX.norm.pow 2)).measurable.comp measurable_snd).div hm1)
      refine Measurable.ite ((measurableSet_singleton 0).preimage hm1) measurable_const ?_
      exact Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm2))
    have hm_int : Measurable (fun p : ℝ × InitSpace d n ↦
        ∫ μ : ℝ, Complex.exp (-Complex.I * ((p.1 * μ : ℝ) : ℂ)) *
          φ (coneSliceEquiv d n (μ, p.2))) := by
      have hcont : Continuous (fun p : ℝ × InitSpace d n ↦
          ∫ μ : ℝ, Complex.exp (-Complex.I * ((p.1 * μ : ℝ) : ℂ)) *
            φ (coneSliceEquiv d n (μ, p.2))) := by
        obtain ⟨C1, hC1_nn, hC1⟩ := coneSlice_schwartz_prod_bound φ 0
        refine continuous_iff_continuousAt.mpr fun ⟨t₀, q₀⟩ ↦ ?_
        refine continuousAt_of_dominated (bound := fun μ ↦ C1 * (1 + μ ^ 2)⁻¹) ?_ ?_
          (integrable_inv_one_add_sq.const_mul C1) ?_
        · refine Eventually.of_forall fun ⟨t, q⟩ ↦ Continuous.aestronglyMeasurable ?_
          exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).mul
            (φ.continuous.comp ((coneSliceEquiv d n).continuous.comp
              (continuous_id.prodMk continuous_const)))
        · refine Eventually.of_forall fun ⟨t, q⟩ ↦ Eventually.of_forall fun μ ↦ ?_
          have hexp : ‖Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ))‖ = 1 := by
            have heq : -Complex.I * ((t * μ : ℝ) : ℂ) =
                (((-(t * μ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, one_mul]
          simpa using hC1 μ q
        · refine Eventually.of_forall fun μ ↦ ?_
          have hcont_p : Continuous (fun p : ℝ × InitSpace d n ↦
              Complex.exp (-Complex.I * ((p.1 * μ : ℝ) : ℂ)) *
                φ (coneSliceEquiv d n (μ, p.2))) :=
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_fst.mul continuous_const)))).mul
              (φ.continuous.comp ((coneSliceEquiv d n).continuous.comp
                (continuous_const.prodMk continuous_snd)))
          exact hcont_p.continuousAt
      exact hcont.measurable
    have hm_all : Measurable (Function.uncurry F_int) :=
      ((hm_char.mul hm_int).mul (measurable_const.mul
        ((initFourierSchwartz v₀).continuous.measurable.comp measurable_snd)))
    have hdom : Integrable (fun p : ℝ × InitSpace d n ↦
        (CF * (1 + p.1 ^ 2)⁻¹) * (2⁻¹ * ‖initFourierSchwartz v₀ p.2‖)) (volume.prod volume) :=
      (integrable_inv_one_add_sq.const_mul CF).mul_prod
        ((initFourierSchwartz v₀).integrable.norm.const_mul (2⁻¹ : ℝ))
    refine hdom.mono' hm_all.aestronglyMeasurable (Eventually.of_forall fun ⟨t, q⟩ ↦ ?_)
    dsimp [F_int]
    rw [norm_mul, norm_mul]
    have h1 : ‖if initS q = 0 then (0 : ℂ) else
        Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ))‖ ≤ 1 := by
      split_ifs
      · simp
      · have heq : Complex.I * ((t * muStar q : ℝ) : ℂ) = (((t * muStar q : ℝ) : ℂ) * Complex.I) :=
          mul_comm _ _
        rw [heq, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) *
        φ (coneSliceEquiv d n (μ, q))‖ ≤ CF * (1 + t ^ 2)⁻¹ := by
      rw [← fourier_sliceMuSchwartz_eq]
      exact hCF t q
    have h3 : ‖(2⁻¹ : ℂ) * initFourierSchwartz v₀ q‖ = 2⁻¹ * ‖initFourierSchwartz v₀ q‖ := by
      rw [norm_mul, norm_inv, Complex.norm_ofNat]
    rw [h3]
    calc ‖if initS q = 0 then (0 : ℂ) else Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ))‖ *
            ‖∫ μ : ℝ, Complex.exp (-Complex.I * ((t * μ : ℝ) : ℂ)) *
              φ (coneSliceEquiv d n (μ, q))‖ *
            (2⁻¹ * ‖initFourierSchwartz v₀ q‖)
        ≤ (1 * (CF * (1 + t ^ 2)⁻¹)) * (2⁻¹ * ‖initFourierSchwartz v₀ q‖) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) le_rfl
            (by positivity) (by positivity)
      _ = CF * (1 + t ^ 2)⁻¹ * (2⁻¹ * ‖initFourierSchwartz v₀ q‖) := by ring
  rw [hL]
  simp_rw [h_w]
  rw [integral_const_mul, ← mul_assoc, show (2 : ℂ) * (2⁻¹ : ℂ) = 1 from by norm_num, one_mul]
  change ∫ t : ℝ, ∫ q : InitSpace d n, F_int t q = _
  rw [integral_integral_swap hFub_prod]
  have hinner_q : ∀ᵐ q : InitSpace d n ∂volume,
      (∫ t : ℝ, F_int t q) =
        (Real.pi : ℂ) * (initFourierSchwartz v₀ q * φ (coneSliceEquiv d n (muStar q, q))) := by
    filter_upwards [ae_initS_ne_zero d n] with q hq
    let g := sliceMuSchwartz φ q
    have hfun : (fun t : ℝ ↦ F_int t q) = fun t ↦
        ((2⁻¹ : ℂ) * initFourierSchwartz v₀ q) *
          (Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ)) *
            𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))) := by
      ext t
      dsimp [F_int]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq, fourier_sliceMuSchwartz_eq φ q t]
      ring
    rw [hfun, integral_const_mul]
    have hcomp_t : ∫ t : ℝ, Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ)) *
          𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi)) =
        (2 * Real.pi : ℝ) • ∫ ξ : ℝ,
          Complex.exp (Complex.I * (((2 * Real.pi * ξ) * muStar q : ℝ) : ℂ)) *
            𝓕 (g : ℝ → ℂ) ξ := by
      have hsub : (fun t : ℝ ↦ Complex.exp (Complex.I * ((t * muStar q : ℝ) : ℂ)) *
            𝓕 (g : ℝ → ℂ) (t / (2 * Real.pi))) =
          fun t ↦ (fun ξ : ℝ ↦
            Complex.exp (Complex.I * (((2 * Real.pi * ξ) * muStar q : ℝ) : ℂ)) *
              𝓕 (g : ℝ → ℂ) ξ) ((2 * Real.pi)⁻¹ * t) := by
        ext t
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        congr 2
        · field_simp [hpi]
        · rw [div_eq_inv_mul]
      rw [hsub, Measure.integral_comp_mul_left (g := fun ξ : ℝ ↦
          Complex.exp (Complex.I * (((2 * Real.pi * ξ) * muStar q : ℝ) : ℂ)) *
            𝓕 (g : ℝ → ℂ) ξ) (a := (2 * Real.pi)⁻¹)]
      rw [inv_inv, abs_of_pos Real.two_pi_pos]
    have hinv_g : ∫ ξ : ℝ,
        Complex.exp (Complex.I * (((2 * Real.pi * ξ) * muStar q : ℝ) : ℂ)) *
          𝓕 (g : ℝ → ℂ) ξ = g (muStar q) := by
      have heq_f : (fun ξ : ℝ ↦
          Complex.exp (Complex.I * (((2 * Real.pi * ξ) * muStar q : ℝ) : ℂ)) *
            𝓕 (g : ℝ → ℂ) ξ) =
          fun ξ ↦ Complex.exp (((2 * Real.pi * ⟪ξ, muStar q⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            𝓕 (g : ℝ → ℂ) ξ := by
        ext ξ
        rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
        congr 1; congr 1; push_cast; ring
      rw [heq_f, ← Real.fourierInv_eq']
      have hfour_int : Integrable (𝓕 (g : ℝ → ℂ)) volume := by
        rw [← SchwartzMap.fourier_coe]
        exact (𝓕 g).integrable
      rw [g.continuous.fourierInv_fourier_eq g.integrable hfour_int]
    rw [hcomp_t, hinv_g, sliceMuSchwartz_apply, Complex.real_smul]
    push_cast
    ring
  rw [integral_congr_ae hinner_q, integral_const_mul]

end Papers.arxiv_2605_05839

end
