module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21004.LMAsymptoticsBase

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Strong-Instrument Local and Fixed-Alternative Asymptotics for $LM_1$

This module formalizes Proposition 2 and Theorem 2
from Section 4 of Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`)
under standard Lean axioms:

1. **Local-alternative asymptotics**:
   `tendstoInDistribution_lm1Stat_sivLA` proves that under Assumptions SIV LA and NA,
   $$LM_1 \to_d \mathcal{N}\!\left(h_\Delta (\pi' D^{1/2}\Sigma_{11}^{-1}D^{1/2}\pi)^{1/2},\;
     1\right).$$
2. **Fixed-alternative asymptotics**:
   `tendstoInDistribution_lm1Stat_sub_drift_sivFA` proves that under Assumptions SIV FA and NA,
   $$LM_1 - c(\Delta, \mu_n) \to_d \mathcal{N}(0, \sigma^2_{\mathrm{FA}}).$$

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 4
(`\label{sec:LMbounds}`, lines 622–716): Proposition 2 and
Theorem 2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section ApproxMapsNoDecEq

variable {ι : Type*} [Fintype ι]

private def sivLAApproxMap (AT : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (b : ℝ)
    (p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ)) : ℝ :=
  let v := p.2.2.1 + p.2.2.2 • AT p.1.2
  ⟪p.2.1 + p.1.1, (max ‖v‖ b)⁻¹ • v⟫

private lemma continuous_sivLAApproxMap
    (AT : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) {b : ℝ} (hb : 0 < b) :
    Continuous (sivLAApproxMap AT b) := by
  have hAT : Continuous AT := LinearMap.continuous_of_finiteDimensional AT
  let v : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ) → EuclideanSpace ℝ ι :=
    fun p ↦ p.2.2.1 + p.2.2.2 • AT p.1.2
  have hv : Continuous v :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).add
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
        (hAT.comp (continuous_snd.comp continuous_fst)))
  have hmax : Continuous fun p ↦ max ‖v p‖ b := hv.norm.max continuous_const
  have hne : ∀ p, max ‖v p‖ b ≠ 0 := fun p ↦ (lt_of_lt_of_le hb (le_max_right _ _)).ne'
  exact ((continuous_fst.comp continuous_snd).add (continuous_fst.comp continuous_fst)).inner
    ((hmax.inv₀ hne).smul hv)

private def sivFAApproxMap (AT : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (b : ℝ)
    (p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ)) : ℝ :=
  let uS := p.1.1; let uT := p.1.2; let gv := p.2.1; let ev := p.2.2.1; let r := p.2.2.2
  let atu := AT uT; let ng := max ‖gv‖ b; let ngd := max ‖gv + r • atu‖ b
  ⟪uS, ngd⁻¹ • (gv + r • atu)⟫ +
    ⟪ev, ngd⁻¹ • atu - ((2 * ⟪gv, atu⟫ + r * ‖atu‖ ^ 2) / (ng * ngd * (ng + ngd))) • gv⟫

private lemma continuous_sivFAApproxMap
    (AT : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) {b : ℝ} (hb : 0 < b) :
    Continuous (sivFAApproxMap AT b) := by
  have hAT : Continuous AT := LinearMap.continuous_of_finiteDimensional AT
  let P := (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ)
  let huS : Continuous (fun p : P ↦ p.1.1) := continuous_fst.comp continuous_fst
  let hatu : Continuous (fun p : P ↦ AT p.1.2) :=
    hAT.comp (continuous_snd.comp continuous_fst)
  let hgv : Continuous (fun p : P ↦ p.2.1) := continuous_fst.comp continuous_snd
  let hev : Continuous (fun p : P ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  let hr : Continuous (fun p : P ↦ p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  let hsum : Continuous (fun p : P ↦ p.2.1 + p.2.2.2 • AT p.1.2) := hgv.add (hr.smul hatu)
  let hng : Continuous (fun p : P ↦ max ‖p.2.1‖ b) := hgv.norm.max continuous_const
  let hngd : Continuous (fun p : P ↦ max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b) :=
    hsum.norm.max continuous_const
  have hng_pos : ∀ p : P, 0 < max ‖p.2.1‖ b := fun p ↦ lt_of_lt_of_le hb (le_max_right _ _)
  have hngd_pos : ∀ p : P, 0 < max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b :=
    fun p ↦ lt_of_lt_of_le hb (le_max_right _ _)
  have hden_ne : ∀ p : P,
      max ‖p.2.1‖ b * max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b *
        (max ‖p.2.1‖ b + max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b) ≠ 0 :=
    fun p ↦ mul_ne_zero (mul_ne_zero (hng_pos p).ne' (hngd_pos p).ne')
      (add_pos (hng_pos p) (hngd_pos p)).ne'
  have hngd_inv : Continuous (fun p : P ↦ (max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b)⁻¹) :=
    hngd.inv₀ fun p ↦ (hngd_pos p).ne'
  have hcoeff : Continuous (fun p : P ↦
      (2 * ⟪p.2.1, AT p.1.2⟫ + p.2.2.2 * ‖AT p.1.2‖ ^ 2) /
        (max ‖p.2.1‖ b * max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b *
          (max ‖p.2.1‖ b + max ‖p.2.1 + p.2.2.2 • AT p.1.2‖ b))) :=
    ((continuous_const.mul (hgv.inner hatu)).add (hr.mul ((hatu.norm).pow 2))).div
      ((hng.mul hngd).mul (hng.add hngd)) hden_ne
  exact (huS.inner (hngd_inv.smul hsum)).add
    (hev.inner ((hngd_inv.smul hatu).sub (hcoeff.smul hgv)))

private lemma sivFA_diff_vec_eq {x d : EuclideanSpace ℝ ι} {s : ℝ}
    (hs : 0 < s) (hx : 0 < ‖x‖) (hy : 0 < ‖x + s⁻¹ • d‖) :
    let y := x + s⁻¹ • d
    s • ((‖y‖)⁻¹ • y - (‖x‖)⁻¹ • x) =
      (‖y‖)⁻¹ • d - ((2 * ⟪x, d⟫ + s⁻¹ * ‖d‖ ^ 2) / (‖x‖ * ‖y‖ * (‖x‖ + ‖y‖))) • x := by
  intro y
  have hsq_diff : ‖x‖ ^ 2 - ‖y‖ ^ 2 = -(s⁻¹ * (2 * ⟪x, d⟫ + s⁻¹ * ‖d‖ ^ 2)) := by
    dsimp [y]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), inner_smul_right]
    have hsqs : s⁻¹ ^ 2 * s = s⁻¹ := by field_simp [hs.ne']
    ring
  have hscalar :
      s * ((‖y‖)⁻¹ - (‖x‖)⁻¹) =
        -(2 * ⟪x, d⟫ + s⁻¹ * ‖d‖ ^ 2) / (‖x‖ * ‖y‖ * (‖x‖ + ‖y‖)) := by
    have h1 : (‖y‖)⁻¹ - (‖x‖)⁻¹ = (‖x‖ ^ 2 - ‖y‖ ^ 2) / (‖x‖ * ‖y‖ * (‖x‖ + ‖y‖)) := by
      have hxy : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
      rw [hxy]; field_simp [hx.ne', hy.ne', (add_pos hx hy).ne']
      rw [sub_div, div_self hy.ne']
    rw [h1, hsq_diff]; field_simp [hs.ne', hx.ne', hy.ne', (add_pos hx hy).ne']
  have hdecomp :
      (‖y‖)⁻¹ • y - (‖x‖)⁻¹ • x = ((‖y‖)⁻¹ * s⁻¹) • d + ((‖y‖)⁻¹ - (‖x‖)⁻¹) • x := by
    dsimp [y]; rw [smul_add, smul_smul, sub_smul]; abel
  rw [hdecomp, smul_add, smul_smul, smul_smul, hscalar]
  have hcancel : s * ((‖y‖)⁻¹ * s⁻¹) = (‖y‖)⁻¹ := by field_simp [hs.ne']
  rw [hcancel, neg_div, neg_smul, ← sub_eq_add_neg]

end ApproxMapsNoDecEq

section StrongInstrumentAsymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mulVec_dotProduct_mulVec_local {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    (A : Matrix m n ℝ) (B : Matrix m o ℝ) (x : n → ℝ) (y : o → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [← Matrix.vecMul_transpose A x, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma sivLA_algebra_eq
    (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ Δₙ s : ℝ)
    (hs : 0 < s) (μₙ uS uT : EuclideanSpace ℝ ι) (b : ℝ)
    (hb : b ≤ ‖((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
      (s⁻¹ • μₙ - Δₙ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin (s⁻¹ • μₙ)) +
      s⁻¹ • ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT‖) :
    let R11 := ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
    let AT := ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
    let C21 := (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
    let c₁ := (s * Δₙ) • R11 (s⁻¹ • μₙ)
    let c₂ := R11 (s⁻¹ • μₙ - Δₙ • C21 (s⁻¹ • μₙ))
    ⟪Δₙ • R11 μₙ + uS,
      R11 ((μₙ - Δₙ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT)⟫ /
      ‖R11 ((μₙ - Δₙ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT)‖ =
      sivLAApproxMap AT b ((uS, uT), (c₁, c₂, s⁻¹)) := by
  intro R11 AT C21 c₁ c₂
  have hnum : Δₙ • R11 μₙ + uS = c₁ + uS := by
    congr 1; dsimp [c₁]; rw [map_smul, smul_smul]; congr 1
    rw [mul_right_comm, mul_inv_cancel₀ hs.ne', one_mul]
  have hden : R11 ((μₙ - Δₙ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT) =
      s • (c₂ + s⁻¹ • AT uT) := by
    dsimp [c₂, AT, R11, C21]
    rw [map_add, smul_add]
    congr 1
    · rw [← map_smul _ s]; congr 1
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
        smul_comm s Δₙ, ← map_smul _ s, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change ⟪Δₙ • R11 μₙ + uS,
    R11 ((μₙ - Δₙ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT)⟫ /
    ‖R11 ((μₙ - Δₙ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT)‖ =
    ⟪c₁ + uS, (max ‖c₂ + s⁻¹ • AT uT‖ b)⁻¹ • (c₂ + s⁻¹ • AT uT)⟫
  rw [hnum, hden, max_eq_left hb, norm_smul, Real.norm_of_nonneg hs.le,
    inner_smul_right, inner_smul_right, mul_div_mul_left _ _ hs.ne', div_eq_inv_mul, mul_comm]

/-- **Proposition 2**:
Under Assumption NA ($n^{-1} Z_n' Z_n \to D$ with $D \succ 0$ and $(U_{S,n}, U_{T,n}) \to_d
\mathcal{N}(0, I_{2k})$) and Assumption SIV LA ($\Delta_n = h_\Delta / \sqrt{n}$, $\pi \neq 0$,
$\mu_n = (Z_n' Z_n)^{1/2} \pi$),
$$LM_1 \to_d \mathcal{N}\!\left(h_\Delta (\pi' D^{1/2} \Sigma_{11}^{-1} D^{1/2} \pi)^{1/2},\;
  1\right).$$ -/
theorem tendstoInDistribution_lm1Stat_sivLA
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {D : Matrix ι ι ℝ} (hD : D.PosDef) {π : EuclideanSpace ℝ ι} (hπ : π ≠ 0)
    (h_Δ : ℝ) {Δₙ : ℕ → ℝ} (hΔₙ : ∀ n, Δₙ n = h_Δ / Real.sqrt n)
    {ZtZ : ℕ → Matrix ι ι ℝ} (hZtZ_psd : ∀ n, (ZtZ n).PosSemidef)
    (hZtZ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop (𝓝 D))
    {vecR : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hvecR_meas : ∀ n, AEMeasurable (vecR n) P)
    {Z_S Z_T : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp))
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P')
    (hU : TendstoInDistribution
      (fun n ω ↦ (centeredPivotalStat S β₀ (Δₙ n) ((CFC.sqrt (ZtZ n)).toEuclideanLin π) (vecR n ω),
        centeredSufficientStat S β₀ (Δₙ n) ((CFC.sqrt (ZtZ n)).toEuclideanLin π) (vecR n ω)))
      atTop (fun ω' ↦ (Z_S ω', Z_T ω')) (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ω ↦ lm1Stat S β₀ (vecR n ω)) atTop id (fun _ ↦ P)
      (gaussianReal
        (h_Δ * Real.sqrt
          (ProbabilityTheory.mahalanobisForm (sigma11 S β₀) ((CFC.sqrt D).toEuclideanLin π)))
        1) := by
  let μₙ : ℕ → EuclideanSpace ℝ ι := fun n ↦ (CFC.sqrt (ZtZ n)).toEuclideanLin π
  let R11 := ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
  let AT := ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
  let C21 := (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
  let d₀ := (CFC.sqrt D).toEuclideanLin π
  let c₁ := h_Δ • R11 d₀; let c₂ := R11 d₀
  have hc₂_ne : c₂ ≠ 0 :=
    inv_cfcSqrt_toEuclideanLin_ne_zero (posDef_sigma11 hS β₀) (cfcSqrt_toEuclideanLin_ne_zero hD hπ)
  have hc₂_norm_pos : 0 < ‖c₂‖ := norm_pos_iff.mpr hc₂_ne
  have hμ_tendsto := tendsto_inv_sqrt_cfcSqrt_apply hD hZtZ_psd hZtZ π
  have hsqrt_Δ : Tendsto (fun n : ℕ ↦ Real.sqrt n * Δₙ n) atTop (𝓝 h_Δ) := by
    refine (tendsto_const_nhds (x := h_Δ)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [hΔₙ n]; field_simp [hn_pos.ne']
  have hΔ_tendsto : Tendsto Δₙ atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := h_Δ)).mul tendsto_inv_sqrt_nat
    rw [mul_zero] at hmul; exact hmul.congr fun n ↦ by rw [hΔₙ n, div_eq_mul_inv]
  let c₁ₙ : ℕ → EuclideanSpace ℝ ι := fun n ↦ (Real.sqrt n * Δₙ n) • R11 ((Real.sqrt n)⁻¹ • μₙ n)
  let c₂ₙ : ℕ → EuclideanSpace ℝ ι := fun n ↦
    R11 ((Real.sqrt n)⁻¹ • μₙ n - Δₙ n • C21 ((Real.sqrt n)⁻¹ • μₙ n))
  let rₙ : ℕ → ℝ := fun n ↦ (Real.sqrt n)⁻¹
  have hc₁ₙ : Tendsto c₁ₙ atTop (𝓝 c₁) :=
    hsqrt_Δ.smul ((LinearMap.continuous_of_finiteDimensional R11).tendsto d₀ |>.comp hμ_tendsto)
  have hc₂ₙ : Tendsto c₂ₙ atTop (𝓝 c₂) := by
    have hsub : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • μₙ n - Δₙ n • C21 ((Real.sqrt n)⁻¹ • μₙ n))
        atTop (𝓝 (d₀ - (0 : ℝ) • C21 d₀)) :=
      hμ_tendsto.sub (hΔ_tendsto.smul
        ((LinearMap.continuous_of_finiteDimensional C21).tendsto d₀ |>.comp hμ_tendsto))
    rw [zero_smul, sub_zero] at hsub
    exact (LinearMap.continuous_of_finiteDimensional R11).tendsto d₀ |>.comp hsub
  let U_S : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    centeredPivotalStat S β₀ (Δₙ n) (μₙ n) (vecR n ω)
  let U_T : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    centeredSufficientStat S β₀ (Δₙ n) (μₙ n) (vecR n ω)
  let Vₙ : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ c₂ₙ n + rₙ n • AT (U_T n ω)
  let b := ‖c₂‖ / 2
  have hdet_tendsto : Tendsto (fun n ↦ (c₁ₙ n, c₂ₙ n, rₙ n)) atTop (𝓝 (c₁, c₂, 0)) := by
    have h2 : Tendsto (fun n ↦ (c₂ₙ n, rₙ n)) atTop (𝓝 (c₂, 0)) := by
      rw [nhds_prod_eq]; exact hc₂ₙ.prodMk tendsto_inv_sqrt_nat
    rw [nhds_prod_eq]; exact hc₁ₙ.prodMk h2
  have happrox_dist := hU.continuous_comp_prodMk_of_tendstoInMeasure_const
    (continuous_sivLAApproxMap AT (half_pos hc₂_norm_pos))
    (tendstoInMeasure_const_of_tendsto hdet_tendsto) (fun _ ↦ aemeasurable_const)
  have hV_diff_dist : TendstoInDistribution (fun n ω ↦ Vₙ n ω - c₂)
      atTop (fun _ : Ω' ↦ (0 : EuclideanSpace ℝ ι)) (fun _ ↦ P) P' := by
    let gV : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι × ℝ) →
        EuclideanSpace ℝ ι := fun p ↦ p.2.1 + p.2.2 • AT p.1.2
    have hgV : Continuous gV :=
      (continuous_fst.comp continuous_snd).add
        ((continuous_snd.comp continuous_snd).smul
          ((LinearMap.continuous_of_finiteDimensional AT).comp
            (continuous_snd.comp continuous_fst)))
    have hdV : Tendsto (fun n ↦ (c₂ₙ n - c₂, rₙ n)) atTop (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact (sub_self c₂ ▸ hc₂ₙ.sub tendsto_const_nhds).prodMk tendsto_inv_sqrt_nat
    have h := hU.continuous_comp_prodMk_of_tendstoInMeasure_const hgV
      (tendstoInMeasure_const_of_tendsto hdV) (fun _ ↦ aemeasurable_const)
    convert h using 2
    · funext ω; simp only [gV, Vₙ]; abel
    · simp [gV]
  have hV_diff_meas := tendstoInMeasure_zero_of_tendstoInDistribution_zero hV_diff_dist
  have hsub_meas : TendstoInMeasure P
      (fun n ω ↦ lm1Stat S β₀ (vecR n ω) -
        sivLAApproxMap AT b ((U_S n ω, U_T n ω), (c₁ₙ n, c₂ₙ n, rₙ n))) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    rw [tendstoInMeasure_iff_measureReal_norm] at hV_diff_meas
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hV_diff_meas b (half_pos hc₂_norm_pos))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have htri := norm_le_add_norm_sub (Vₙ n ω) c₂
    have hb_le : b ≤ ‖((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
        ((Real.sqrt n)⁻¹ • μₙ n -
          Δₙ n • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin ((Real.sqrt n)⁻¹ • μₙ n)) +
        (Real.sqrt n)⁻¹ •
          ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
            (U_T n ω)‖ := by
      change b ≤ ‖Vₙ n ω‖
      dsimp [b] at hlt ⊢; linarith
    have heq : lm1Stat S β₀ (vecR n ω) =
        sivLAApproxMap AT b ((U_S n ω, U_T n ω), (c₁ₙ n, c₂ₙ n, rₙ n)) := by
      rw [lm1Stat_eq_rep hS β₀ (Δₙ n) (μₙ n) (vecR n ω)]
      exact sivLA_algebra_eq S β₀ (Δₙ n) (Real.sqrt n) hn_pos (μₙ n) (U_S n ω) (U_T n ω) b hb_le
    rw [heq, sub_self, norm_zero] at hω; exact not_le.mpr hε hω
  have hmain_dist := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω ↦ lm1Stat S β₀ (vecR n ω))
    (fun ω' ↦ sivLAApproxMap AT b ((Z_S ω', Z_T ω'), (c₁, c₂, 0)))
    happrox_dist hsub_meas (fun n ↦ (measurable_lm1Stat S β₀).comp_aemeasurable (hvecR_meas n))
  refine tendstoInDistribution_id_of_map_eq hmain_dist ?_
  have hinner_law := map_inner_standard_joint hZ ((‖c₂‖)⁻¹ • c₂) 0
  have hunit_c2 : ‖(‖c₂‖)⁻¹ • c₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg c₂)),
      inv_mul_cancel₀ hc₂_norm_pos.ne']
  have hvar1 :
      (⟨‖(‖c₂‖)⁻¹ • c₂‖ ^ 2 + ‖(0 : EuclideanSpace ℝ ι)‖ ^ 2, by positivity⟩ : ℝ≥0) =
        (1 : ℝ≥0) := by
    ext; simp [hunit_c2]
  simp only [inner_zero_left, add_zero] at hinner_law
  have hZS_meas : AEMeasurable Z_S P' :=
    (show Continuous (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦
      (WithLp.toLp 2 fun i : ι ↦ z (Sum.inl i) : EuclideanSpace ℝ ι)) by
      fun_prop).measurable.comp_aemeasurable hZ.aemeasurable
  have hinner_meas : AEMeasurable (fun ω' ↦ ⟪(‖c₂‖)⁻¹ • c₂, Z_S ω'⟫) P' :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable hZS_meas
  have hshift_law := congrArg (Measure.map (fun x : ℝ ↦ h_Δ * ‖c₂‖ + 1 * x)) hinner_law
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hinner_meas, hvar1,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul] at hshift_law
  have hcomp : ((fun x : ℝ ↦ h_Δ * ‖c₂‖ + 1 * x) ∘ fun ω' ↦ ⟪(‖c₂‖)⁻¹ • c₂, Z_S ω'⟫) =
      fun ω' ↦ sivLAApproxMap AT b ((Z_S ω', Z_T ω'), (c₁, c₂, 0)) := by
    ext ω'; have hb_le : b ≤ ‖c₂‖ := half_le_self (norm_nonneg _)
    have hc1_eq : c₁ = h_Δ • c₂ := rfl
    simp only [Function.comp_apply, sivLAApproxMap, zero_smul, add_zero, max_eq_left hb_le,
      hc1_eq, inner_add_left, inner_smul_left, inner_smul_right, conj_trivial, one_mul,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (Z_S ω') c₂]
    field_simp [hc₂_norm_pos.ne']
  have hmaha : ‖c₂‖ = Real.sqrt
      (ProbabilityTheory.mahalanobisForm (sigma11 S β₀) ((CFC.sqrt D).toEuclideanLin π)) := by
    rw [ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt (posDef_sigma11 hS β₀),
      Real.sqrt_sq (norm_nonneg _)]
  rw [hcomp, hmaha, mul_zero, add_zero] at hshift_law
  rw [hshift_law]; congr 1; ext; simp

private lemma sivFA_algebra_eq
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ s b : ℝ)
    (hs : 0 < s) (μₙ uS uT : EuclideanSpace ℝ ι)
    (hx_ge : b ≤ ‖((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
      (s⁻¹ • μₙ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin (s⁻¹ • μₙ))‖)
    (hy_ge : b ≤ ‖((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
      (s⁻¹ • μₙ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin (s⁻¹ • μₙ)) +
      s⁻¹ • ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT‖)
    (hb : 0 < b) :
    let R11 := ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
    let AT := ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
    let C21 := (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
    let gv := R11 (s⁻¹ • μₙ - Δ • C21 (s⁻¹ • μₙ))
    let ev := Δ • R11 (s⁻¹ • μₙ)
    lm1Stat S β₀ (reconstructVecR S β₀
      (Δ • R11 μₙ + uS)
      ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin (μₙ - Δ • C21 μₙ) + uT)) -
      lmDrift S β₀ Δ μₙ =
      sivFAApproxMap AT b ((uS, uT), (gv, ev, s⁻¹)) := by
  intro R11 AT C21 gv ev
  let vecR := reconstructVecR S β₀
    (Δ • R11 μₙ + uS)
    ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin (μₙ - Δ • C21 μₙ) + uT)
  have hcp : centeredPivotalStat S β₀ Δ μₙ vecR = uS := by
    rw [centeredPivotalStat_def, pivotalStat_reconstructVecR hS]; exact add_sub_cancel_left _ _
  have hcs : centeredSufficientStat S β₀ Δ μₙ vecR = uT := by
    rw [centeredSufficientStat_def, sufficientStat_reconstructVecR hS]
    exact add_sub_cancel_left _ _
  rw [lm1Stat_eq_rep hS β₀ Δ μₙ vecR, hcp, hcs, lmDrift_eq_inner_div_norm hS β₀ Δ μₙ]
  have hu_eq : Δ • R11 μₙ = s • ev := by
    dsimp [ev]; rw [map_smul, smul_smul, mul_comm s Δ, smul_smul, mul_assoc,
      mul_inv_cancel₀ hs.ne', mul_one]
  have hv_eq : R11 (μₙ - Δ • C21 μₙ) = s • gv := by
    dsimp [gv]
    rw [map_sub, map_sub, smul_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
      smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      smul_smul, smul_smul, mul_comm s Δ, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  have hden_eq :
      R11 ((μₙ - Δ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT) =
        s • (gv + s⁻¹ • AT uT) := by
    rw [map_add, hv_eq, smul_add]
    congr 1; dsimp [AT, R11]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  let y := gv + s⁻¹ • AT uT
  have hx_pos : 0 < ‖gv‖ := hb.trans_le hx_ge
  have hy_pos : 0 < ‖y‖ := hb.trans_le hy_ge
  change ⟪Δ • R11 μₙ + uS,
    R11 ((μₙ - Δ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT)⟫ /
    ‖R11 ((μₙ - Δ • C21 μₙ) + ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin uT)‖ -
    ⟪Δ • R11 μₙ, R11 (μₙ - Δ • C21 μₙ)⟫ / ‖R11 (μₙ - Δ • C21 μₙ)‖ =
    sivFAApproxMap AT b ((uS, uT), (gv, ev, s⁻¹))
  rw [hu_eq, hv_eq, hden_eq]
  change ⟪s • ev + uS, s • y⟫ / ‖s • y‖ - ⟪s • ev, s • gv⟫ / ‖s • gv‖ =
    sivFAApproxMap AT b ((uS, uT), (gv, ev, s⁻¹))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, inner_smul_right, inner_smul_right]
  have hterm_a : s * ⟪s • ev + uS, y⟫ / (s * ‖y‖) =
      ⟪s • ev, (‖y‖)⁻¹ • y⟫ + ⟪uS, (‖y‖)⁻¹ • y⟫ := by
    rw [mul_div_mul_left _ _ hs.ne', inner_add_left, add_div, div_eq_inv_mul, div_eq_inv_mul,
      ← inner_smul_right, ← inner_smul_right]
  have hterm_b : s * ⟪s • ev, gv⟫ / (s * ‖gv‖) = ⟪s • ev, (‖gv‖)⁻¹ • gv⟫ := by
    rw [mul_div_mul_left _ _ hs.ne', div_eq_inv_mul, ← inner_smul_right]
  rw [hterm_a, hterm_b]
  have hcomb :
      ⟪s • ev, (‖y‖)⁻¹ • y⟫ + ⟪uS, (‖y‖)⁻¹ • y⟫ - ⟪s • ev, (‖gv‖)⁻¹ • gv⟫ =
        ⟪uS, (‖y‖)⁻¹ • y⟫ + ⟪ev, s • ((‖y‖)⁻¹ • y - (‖gv‖)⁻¹ • gv)⟫ := by
    have h1 : ⟪s • ev, (‖y‖)⁻¹ • y⟫ = ⟪ev, s • ((‖y‖)⁻¹ • y)⟫ := by
      rw [inner_smul_left, ← inner_smul_right]; simp [conj_trivial]
    have h2 : ⟪s • ev, (‖gv‖)⁻¹ • gv⟫ = ⟪ev, s • ((‖gv‖)⁻¹ • gv)⟫ := by
      rw [inner_smul_left, ← inner_smul_right]; simp [conj_trivial]
    rw [h1, h2, add_sub_right_comm, ← inner_sub_right, ← smul_sub, add_comm]
  rw [hcomb, sivFA_diff_vec_eq hs hx_pos hy_pos]
  dsimp only [sivFAApproxMap, y]; rw [max_eq_left hx_ge, max_eq_left hy_ge]

/-- **Theorem 2**:
Under Assumption NA ($n^{-1} Z_n' Z_n \to D$ with $D \succ 0$ and $(U_{S,n}, U_{T,n}) \to_d
\mathcal{N}(0, I_{2k})$) and Assumption SIV FA ($\Delta$ fixed, $\pi \neq 0$, $\gamma \neq 0$,
$\mu_n = (Z_n' Z_n)^{1/2}\pi$),
$$LM_1 - c(\Delta, \mu_n) \to_d \mathcal{N}(0, \sigma^2_{\mathrm{FA}}).$$ -/
theorem tendstoInDistribution_lm1Stat_sub_drift_sivFA
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (Δ : ℝ) (π : EuclideanSpace ℝ ι)
    (hγ : sivFAGamma S β₀ D Δ π ≠ 0)
    {ZtZ : ℕ → Matrix ι ι ℝ} (hZtZ_psd : ∀ n, (ZtZ n).PosSemidef)
    (hZtZ : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ZtZ n) atTop (𝓝 D))
    {vecR : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hvecR_meas : ∀ n, AEMeasurable (vecR n) P)
    {Z_S Z_T : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw (fun ω' ↦ WithLp.toLp 2 (Sum.elim (Z_S ω').ofLp (Z_T ω').ofLp))
      (multivariateGaussian 0 (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P')
    (hU : TendstoInDistribution
      (fun n ω ↦ (centeredPivotalStat S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π) (vecR n ω),
        centeredSufficientStat S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π) (vecR n ω)))
      atTop (fun ω' ↦ (Z_S ω', Z_T ω')) (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun n ω ↦ lm1Stat S β₀ (vecR n ω) -
        lmDrift S β₀ Δ ((CFC.sqrt (ZtZ n)).toEuclideanLin π))
      atTop id (fun _ ↦ P) (gaussianReal 0 (Real.toNNReal (sivFAAsympVar S β₀ D Δ π))) := by
  let μₙ : ℕ → EuclideanSpace ℝ ι := fun n ↦ (CFC.sqrt (ZtZ n)).toEuclideanLin π
  let R11 := ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
  let AT := ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin
  let C21 := (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
  let d₀ := (CFC.sqrt D).toEuclideanLin π
  let γ := sivFAGamma S β₀ D Δ π; let η₀ := Δ • R11 d₀
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hμ_tendsto := tendsto_inv_sqrt_cfcSqrt_apply hD hZtZ_psd hZtZ π
  let γₙ : ℕ → EuclideanSpace ℝ ι := fun n ↦
    R11 ((Real.sqrt n)⁻¹ • μₙ n - Δ • C21 ((Real.sqrt n)⁻¹ • μₙ n))
  let ηₙ : ℕ → EuclideanSpace ℝ ι := fun n ↦ Δ • R11 ((Real.sqrt n)⁻¹ • μₙ n)
  let rₙ : ℕ → ℝ := fun n ↦ (Real.sqrt n)⁻¹
  have hγₙ : Tendsto γₙ atTop (𝓝 γ) := by
    have hsub := hμ_tendsto.sub ((tendsto_const_nhds (x := Δ)).smul
      ((LinearMap.continuous_of_finiteDimensional C21).tendsto d₀ |>.comp hμ_tendsto))
    have hlim := (LinearMap.continuous_of_finiteDimensional R11).tendsto _ |>.comp hsub
    dsimp only [γ, γₙ]; rw [sivFAGamma_def]
    simpa only [Function.comp_def, R11, C21, d₀] using hlim
  have hηₙ : Tendsto ηₙ atTop (𝓝 η₀) :=
    Tendsto.const_smul
      ((LinearMap.continuous_of_finiteDimensional R11).tendsto d₀ |>.comp hμ_tendsto) Δ
  let U_S : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    centeredPivotalStat S β₀ Δ (μₙ n) (vecR n ω)
  let U_T : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    centeredSufficientStat S β₀ Δ (μₙ n) (vecR n ω)
  let b := ‖γ‖ / 4
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hdet_tendsto : Tendsto (fun n ↦ (γₙ n, ηₙ n, rₙ n)) atTop (𝓝 (γ, η₀, 0)) := by
    have h2 : Tendsto (fun n ↦ (ηₙ n, rₙ n)) atTop (𝓝 (η₀, 0)) := by
      rw [nhds_prod_eq]; exact hηₙ.prodMk tendsto_inv_sqrt_nat
    rw [nhds_prod_eq]; exact hγₙ.prodMk h2
  have happrox_dist := hU.continuous_comp_prodMk_of_tendstoInMeasure_const
    (continuous_sivFAApproxMap AT hb_pos)
    (tendstoInMeasure_const_of_tendsto hdet_tendsto) (fun _ ↦ aemeasurable_const)
  have hδ_dist : TendstoInDistribution (fun n ω ↦ rₙ n • AT (U_T n ω))
      atTop (fun _ : Ω' ↦ (0 : EuclideanSpace ℝ ι)) (fun _ ↦ P) P' := by
    let gδ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × ℝ → EuclideanSpace ℝ ι :=
      fun p ↦ p.2 • AT p.1.2
    have hgδ : Continuous gδ :=
      continuous_snd.smul ((LinearMap.continuous_of_finiteDimensional AT).comp
        (continuous_snd.comp continuous_fst))
    have h := hU.continuous_comp_prodMk_of_tendstoInMeasure_const hgδ
      (tendstoInMeasure_const_of_tendsto tendsto_inv_sqrt_nat) (fun _ ↦ aemeasurable_const)
    convert h using 2; simp [gδ]
  have hδ_meas := tendstoInMeasure_zero_of_tendstoInDistribution_zero hδ_dist
  have hsub_meas : TendstoInMeasure P
      (fun n ω ↦ (lm1Stat S β₀ (vecR n ω) - lmDrift S β₀ Δ (μₙ n)) -
        sivFAApproxMap AT b ((U_S n ω, U_T n ω), (γₙ n, ηₙ n, rₙ n))) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
    rw [tendstoInMeasure_iff_measureReal_norm] at hδ_meas
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hδ_meas b hb_pos)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp hγₙ b hb_pos] with n hn hγn_c
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt; push Not at hlt
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    rw [dist_eq_norm] at hγn_c
    have htri1 := norm_le_add_norm_sub (γₙ n) γ
    have hγn_norm : ‖γ‖ / 2 < ‖γₙ n‖ := by dsimp [b] at hγn_c; linarith
    have htri2 := norm_le_add_norm_sub (γₙ n + rₙ n • AT (U_T n ω)) (γₙ n)
    have hsub_eq : (γₙ n + rₙ n • AT (U_T n ω)) - γₙ n = rₙ n • AT (U_T n ω) :=
      add_sub_cancel_left _ _
    have hγnd_norm : b < ‖γₙ n + rₙ n • AT (U_T n ω)‖ := by
      rw [hsub_eq] at htri2; dsimp [b] at hlt ⊢; linarith
    have hrec : reconstructVecR S β₀
        (Δ • R11 (μₙ n) + U_S n ω)
        ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin (μₙ n - Δ • C21 (μₙ n)) + U_T n ω) =
        vecR n ω := by
      have hs1 : Δ • R11 (μₙ n) + U_S n ω = pivotalStat S β₀ (vecR n ω) := by
        dsimp [U_S, R11]; rw [centeredPivotalStat_def, add_sub_cancel]
      have hs2 : (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin (μₙ n - Δ • C21 (μₙ n)) + U_T n ω =
          sufficientStat S β₀ (vecR n ω) := by
        dsimp [U_T, C21]; rw [centeredSufficientStat_def, add_sub_cancel]
      rw [hs1, hs2, reconstructVecR_pivotalStat_sufficientStat hS]
    have heq : lm1Stat S β₀ (vecR n ω) - lmDrift S β₀ Δ (μₙ n) =
        sivFAApproxMap AT b ((U_S n ω, U_T n ω), (γₙ n, ηₙ n, rₙ n)) := by
      have halg := sivFA_algebra_eq hS β₀ Δ (Real.sqrt n) b hn_pos (μₙ n) (U_S n ω) (U_T n ω)
        (by dsimp [b] at *; linarith) hγnd_norm.le hb_pos
      dsimp only at halg; rwa [hrec] at halg
    rw [heq, sub_self, norm_zero] at hω; exact not_le.mpr hε hω
  have hmain_dist := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω ↦ lm1Stat S β₀ (vecR n ω) - lmDrift S β₀ Δ (μₙ n))
    (fun ω' ↦ sivFAApproxMap AT b ((Z_S ω', Z_T ω'), (γ, η₀, 0)))
    happrox_dist hsub_meas
    (fun n ↦ ((measurable_lm1Stat S β₀).comp_aemeasurable (hvecR_meas n)).sub aemeasurable_const)
  refine tendstoInDistribution_id_of_map_eq hmain_dist ?_
  let R11_mat := (CFC.sqrt (sigma11 S β₀))⁻¹; let R22_mat := (CFC.sqrt (sigmaInv22 S β₀))⁻¹
  let Mγ := orthProjCompl γ; let w_S : EuclideanSpace ℝ ι := (‖γ‖)⁻¹ • γ
  let w_T : EuclideanSpace ℝ ι :=
    (‖γ‖⁻¹ * Δ) • (R22_mat * R11_mat * Mγ * R11_mat).toEuclideanLin d₀
  have hR11T := transpose_inv_cfcSqrt (posDef_sigma11 hS β₀)
  have hR22T := transpose_inv_cfcSqrt (posDef_sigmaInv22 hS β₀)
  have hMγT := transpose_orthProjCompl γ
  have hR22_sq := inv_cfcSqrt_mul_self_eq_inv (posDef_sigmaInv22 hS β₀)
  have hlim_eq : (fun ω' ↦ sivFAApproxMap AT b ((Z_S ω', Z_T ω'), (γ, η₀, 0))) =
      fun ω' ↦ ⟪w_S, Z_S ω'⟫ + ⟪w_T, Z_T ω'⟫ := by
    ext ω'; have hb_le : b ≤ ‖γ‖ := by dsimp [b]; linarith
    have hcoeff0 : (2 * ⟪γ, AT (Z_T ω')⟫ + 0 * ‖AT (Z_T ω')‖ ^ 2) /
        (‖γ‖ * ‖γ‖ * (‖γ‖ + ‖γ‖)) = ⟪γ, AT (Z_T ω')⟫ / ‖γ‖ ^ 3 := by
      field_simp [hγ_pos.ne']; ring
    have hMγ_apply : (‖γ‖)⁻¹ • AT (Z_T ω') - (⟪γ, AT (Z_T ω')⟫ / ‖γ‖ ^ 3) • γ =
        (‖γ‖)⁻¹ • Mγ.toEuclideanLin (AT (Z_T ω')) := by
      ext i
      simp only [Mγ, orthProjCompl_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        PiLp.smul_apply, PiLp.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      field_simp [hγ_pos.ne']
      simp_rw [mul_comm (γ.ofLp _) ((AT (Z_T ω')).ofLp _)]; ring
    have hadj : ⟪η₀, (‖γ‖)⁻¹ • Mγ.toEuclideanLin (AT (Z_T ω'))⟫ = ⟪w_T, Z_T ω'⟫ := by
      rw [inner_smul_right]; dsimp [η₀, w_T, AT, R11, R11_mat, R22_mat]
      rw [inner_smul_left, inner_smul_left]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have htr : (Mγ * ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹))ᵀ *
          (CFC.sqrt (sigma11 S β₀))⁻¹ =
          (CFC.sqrt (sigmaInv22 S β₀))⁻¹ * (CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ *
            (CFC.sqrt (sigma11 S β₀))⁻¹ := by
        dsimp [Mγ]; simp only [Matrix.transpose_mul, hMγT, hR11T, hR22T, Matrix.mul_assoc]
      change (‖γ‖)⁻¹ * (Δ * ((Mγ *ᵥ ((CFC.sqrt (sigma11 S β₀))⁻¹ *
        (CFC.sqrt (sigmaInv22 S β₀))⁻¹) *ᵥ (Z_T ω').ofLp) ⬝ᵥ
        ((CFC.sqrt (sigma11 S β₀))⁻¹ *ᵥ d₀.ofLp))) =
        (‖γ‖)⁻¹ * Δ * ((Z_T ω').ofLp ⬝ᵥ (((CFC.sqrt (sigmaInv22 S β₀))⁻¹ *
          (CFC.sqrt (sigma11 S β₀))⁻¹ * Mγ * (CFC.sqrt (sigma11 S β₀))⁻¹) *ᵥ d₀.ofLp))
      rw [Matrix.mulVec_mulVec,
        mulVec_dotProduct_mulVec_local
          (Mγ * ((CFC.sqrt (sigma11 S β₀))⁻¹ * (CFC.sqrt (sigmaInv22 S β₀))⁻¹))
          (CFC.sqrt (sigma11 S β₀))⁻¹ (Z_T ω').ofLp d₀.ofLp,
        htr]
      ring
    simp only [sivFAApproxMap, zero_smul, add_zero, max_eq_left hb_le, hcoeff0, hMγ_apply,
      hadj, w_S]
    rw [real_inner_comm]
  have hvar_eq : (⟨‖w_S‖ ^ 2 + ‖w_T‖ ^ 2, by positivity⟩ : ℝ≥0) =
      Real.toNNReal (sivFAAsympVar S β₀ D Δ π) := by
    ext
    change ‖w_S‖ ^ 2 + ‖w_T‖ ^ 2 = (sivFAAsympVar S β₀ D Δ π).toNNReal
    rw [Real.coe_toNNReal _ (zero_le_one.trans (one_le_sivFAAsympVar hS β₀ D Δ π)),
      sivFAAsympVar_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp only
    have hwS : ⟪w_S, w_S⟫ = 1 := by
      dsimp [w_S]; rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
      field_simp [hγ_pos.ne']
    have htr : (R22_mat * R11_mat * Mγ * R11_mat)ᵀ * (R22_mat * R11_mat * Mγ * R11_mat) =
        R11_mat * Mγ * R11_mat * (sigmaInv22 S β₀)⁻¹ * R11_mat * Mγ * R11_mat := by
      have htr1 : (R22_mat * R11_mat * Mγ * R11_mat)ᵀ =
          R11_mat * Mγ * R11_mat * R22_mat := by
        dsimp [R11_mat, R22_mat, Mγ]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          hR11T, hMγT, hR22T]; simp only [Matrix.mul_assoc]
      calc (R22_mat * R11_mat * Mγ * R11_mat)ᵀ * (R22_mat * R11_mat * Mγ * R11_mat)
            = (R11_mat * Mγ * R11_mat * R22_mat) * (R22_mat * R11_mat * Mγ * R11_mat) := by
              rw [htr1]
        _ = R11_mat * Mγ * R11_mat * (R22_mat * R22_mat) * R11_mat * Mγ * R11_mat := by
              simp only [Matrix.mul_assoc]
        _ = R11_mat * Mγ * R11_mat * (sigmaInv22 S β₀)⁻¹ * R11_mat * Mγ * R11_mat := by rw [hR22_sq]
    have hwT : ⟪w_T, w_T⟫ = ‖γ‖ ^ (-2 : ℤ) * Δ ^ 2 *
        ⟪d₀, (R11_mat * Mγ * R11_mat * (sigmaInv22 S β₀)⁻¹ * R11_mat * Mγ * R11_mat).toEuclideanLin
          d₀⟫ := by
      dsimp [w_T]
      rw [inner_smul_left, inner_smul_right, conj_trivial, inner_toEuclideanLin_eq_dotProduct]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      change ‖γ‖⁻¹ * Δ * (‖γ‖⁻¹ * Δ *
        (((R22_mat * R11_mat * Mγ * R11_mat) *ᵥ d₀.ofLp) ⬝ᵥ
          ((R22_mat * R11_mat * Mγ * R11_mat) *ᵥ d₀.ofLp))) = _
      have hz : ‖γ‖ ^ (-2 : ℤ) = (‖γ‖⁻¹) ^ 2 := by simp [inv_pow]
      rw [mulVec_dotProduct_mulVec_local (R22_mat * R11_mat * Mγ * R11_mat)
        (R22_mat * R11_mat * Mγ * R11_mat) d₀.ofLp d₀.ofLp, htr, hz]; ring
    rw [hwS, hwT]
  rw [hlim_eq, ← hvar_eq]
  exact map_inner_standard_joint hZ w_S w_T

end StrongInstrumentAsymptotics

end Papers.arxiv_2603_21004

end
