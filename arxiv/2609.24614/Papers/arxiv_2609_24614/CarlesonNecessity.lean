module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.AutomorphismWeakStar

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Necessity of the Carleson Box Condition in Theorem 1.2 (Section 4.1)

Formalizes Section 4.1 (`Necessity in Theorem 1.2`) of Guangfu Cao, Li He, and Shuqing Zhang,
*Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`): rotation-conjugated
pullback symbols $\Phi_{\theta, h}(w) = \varphi(e^{i\theta}\sigma_{1-h}(w))$, weak-$*$ null
convergence (`\label{eq:boxnecess-weakstar}`), pullback Carleson boxes $\Lambda_h$ and weights
$H_h$ (`\label{eq:boxnecess-weight}`, `\label{eq:boxnecess-pairing}`,
`\label{eq:boxnecess-domination}`), Cayley-transform $L^1$ limit $H$
(`\label{eq:boxnecess-cayley}`, `\label{eq:boxnecess-L1}`), and necessity in Theorem 1.2.

## Source correspondence

* `arXiv:2609.24614`, Section 4.1 (`Necessity in Theorem 1.2`):
  - `\label{eq:boxnecess-weakstar}`: `carlesonPullbackSymbol`,
    `norm_carlesonPullbackSymbol_le`, `weakStarTendsto_carlesonPullbackSymbol_zero`.
  - `\label{eq:boxnecess-weight}`, `\label{eq:boxnecess-pairing}`,
    `\label{eq:boxnecess-domination}`: `carlesonPullbackBox`, `carlesonWeightFun`,
    `carlesonBoxAvg_eq_integral_carlesonPullbackSymbol`, `carlesonWeightFun_bounds`.
  - `\label{eq:boxnecess-cayley}`, `\label{eq:boxnecess-L1}`: `carlesonLimitSet`,
    `carlesonLimitWeightFun`, `tendsto_carlesonWeightFun_ae`, `carlesonLimitWeightFun_bounds`,
    `integrable_carlesonLimitWeightFun`, `tendsto_integral_norm_carlesonWeightFun_sub`.
  - Main necessity result: `tendsto_ciSup_norm_carlesonBoxAvg_zero_of_isCompactOperator`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_24614

/-! ### 1. Rotation-Conjugated Pullback Symbols and Weak-$*$ Null Convergence -/

section CarlesonPullback

private def diskRotate (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (θ * Complex.I) * z
  invFun z := Complex.exp (-(θ * Complex.I)) * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by
    dsimp only; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp only; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  norm_map' z := by
    change ‖Complex.exp (θ * Complex.I) * z‖ = ‖z‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma measurePreserving_diskRotate_diskAreaMeasure (θ : ℝ) :
    MeasurePreserving (diskRotate θ) Complex.diskAreaMeasure Complex.diskAreaMeasure := by
  have hmp := (diskRotate θ).measurePreserving.restrict_preimage
    (s := ball (0 : ℂ) 1) measurableSet_ball
  rw [show (diskRotate θ) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 by
    ext z; simp only [mem_preimage, mem_ball_zero_iff, (diskRotate θ).norm_map]] at hmp
  rw [Complex.diskAreaMeasure_def]; exact hmp.smul_measure _

private lemma one_sub_real_mem_ball {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    ((1 - h : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by linarith)]; linarith

private lemma one_sub_one_sub_mul_ne_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : 1 - ((1 - h : ℝ) : ℂ) * w ≠ 0 := by
  simpa [Complex.star_def] using Complex.one_sub_star_mul_ne_zero
    (mem_ball_zero_iff.mp (one_sub_real_mem_ball hh0 hh1)) (mem_ball_zero_iff.mp hw).le

private lemma quasiMeasurePreserving_carlesonMap {θ h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    QuasiMeasurePreserving
      (fun w : ℂ ↦ Complex.exp (θ * Complex.I) * Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w)
      Complex.diskAreaMeasure Complex.diskAreaMeasure :=
  (measurePreserving_diskRotate_diskAreaMeasure θ).quasiMeasurePreserving.comp
    (quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure (one_sub_real_mem_ball hh0 hh1))

/-- `MemLp` of `w ↦ φ (e^{iθ} σ_{1-h}(w))` in `L^∞(diskAreaMeasure)`. -/
theorem memLp_carlesonPullbackSymbol (θ h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    MemLp
      (fun w : ℂ ↦ φ (Complex.exp (θ * Complex.I) * Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w))
      ∞ Complex.diskAreaMeasure :=
  MemLp.of_bound ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_carlesonMap hh0 hh1)) ‖φ‖
    ((quasiMeasurePreserving_carlesonMap hh0 hh1).tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top φ))

/-- Rotation-conjugated pullback symbol $\Phi_{\theta, h}(w) = \varphi(e^{i\theta}\sigma_{1-h}(w))$
in $L^\infty(\mathbb{D}, \mathrm{d}A)$ for `0 < h < 1`. -/
def carlesonPullbackSymbol (θ h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) : Lp ℂ ∞ Complex.diskAreaMeasure :=
  (memLp_carlesonPullbackSymbol θ h hh0 hh1 φ).toLp
    (fun w : ℂ ↦ φ (Complex.exp (θ * Complex.I) * Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w))

theorem carlesonPullbackSymbol_def (θ h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    carlesonPullbackSymbol θ h hh0 hh1 φ =
      (memLp_carlesonPullbackSymbol θ h hh0 hh1 φ).toLp
        (fun w : ℂ ↦
          φ (Complex.exp (θ * Complex.I) * Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w)) := rfl

theorem carlesonPullbackSymbol_coeFn_ae (θ h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    (carlesonPullbackSymbol θ h hh0 hh1 φ : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure]
      fun w : ℂ ↦ φ (Complex.exp (θ * Complex.I) * Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w) :=
  (memLp_carlesonPullbackSymbol θ h hh0 hh1 φ).coeFn_toLp

/-- Uniform $L^\infty$ bound `‖carlesonPullbackSymbol θ h hh0 hh1 φ‖ ≤ ‖φ‖`. -/
theorem norm_carlesonPullbackSymbol_le (θ h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ‖carlesonPullbackSymbol θ h hh0 hh1 φ‖ ≤ ‖φ‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg φ) ?_
  filter_upwards [carlesonPullbackSymbol_coeFn_ae θ h hh0 hh1 φ,
    (quasiMeasurePreserving_carlesonMap hh0 hh1).tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top φ)] with w hw hφw; rw [hw]; exact hφw

private lemma exp_mul_mobiusInvolution_real (θ b : ℝ) (w : ℂ) :
    Complex.exp (θ * Complex.I) * Complex.mobiusInvolution (b : ℂ) w =
      Complex.mobiusInvolution (Complex.exp (θ * Complex.I) * (b : ℂ))
        (Complex.exp (θ * Complex.I) * w) := by
  rw [Complex.mobiusInvolution_def, Complex.mobiusInvolution_def, mul_div_assoc',
    show star (Complex.exp (θ * Complex.I) * (b : ℂ)) * (Complex.exp (θ * Complex.I) * w) =
      (b : ℂ) * w by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, mul_neg,
        show Complex.exp (-(θ * Complex.I)) * (b : ℂ) * (Complex.exp (θ * Complex.I) * w) =
          (b : ℂ) * (Complex.exp (-(θ * Complex.I)) * Complex.exp (θ * Complex.I)) * w by ring,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one],
    Complex.star_def, Complex.conj_ofReal]; congr 1; ring

private lemma integrable_lp_mul_carleson (ψ : Lp ℂ ∞ Complex.diskAreaMeasure)
    (g : Lp ℂ 1 Complex.diskAreaMeasure) :
    Integrable (fun w ↦ ψ w * g w) Complex.diskAreaMeasure :=
  (memLp_one_iff_integrable.mp (Lp.memLp (ψ • g))).congr (by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) ψ g] with w hw
    rw [hw]; change ψ w • g w = ψ w * g w; rw [smul_eq_mul])

private lemma integral_lpZero_mul (g : Lp ℂ 1 Complex.diskAreaMeasure) :
    ∫ w, (0 : Lp ℂ ∞ Complex.diskAreaMeasure) w * g w ∂Complex.diskAreaMeasure = 0 :=
  integral_eq_zero_of_ae (by
    filter_upwards [Lp.coeFn_zero ℂ ∞ Complex.diskAreaMeasure] with w hw
    rw [hw, Pi.zero_apply, zero_mul])

/-- **Weak-$*$ vanishing of pullback symbols** (`\label{eq:boxnecess-weakstar}`):
if `bergmanToeplitz φ` is compact and `h n → 0` with `0 < h n < 1`, then
`carlesonPullbackSymbol (θ n) (h n) ... φ` converges weak-$*$ to `0` in `L^∞(diskAreaMeasure)`. -/
theorem weakStarTendsto_carlesonPullbackSymbol_zero
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ))
    {θ h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh1 : ∀ n, h n < 1)
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    MeasureTheory.Lp.WeakStarTendsto
      (fun n ↦ carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ) atTop 0 := by
  let a : ℕ → ball (0 : ℂ) 1 := fun n ↦
    ⟨Complex.exp ((θ n : ℂ) * Complex.I) * ((1 - h n : ℝ) : ℂ), by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_of_nonneg (by linarith [hh1 n])]; linarith [hh0 n]⟩
  have ha_norm : Tendsto (fun n : ℕ ↦ ‖(a n : ℂ)‖) atTop (𝓝 1) := by
    rw [show (fun n : ℕ ↦ ‖(a n : ℂ)‖) = fun n ↦ 1 - h n from funext fun n ↦ by
      dsimp only [a]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_of_nonneg (by linarith [hh1 n])]]
    simpa using tendsto_const_nhds.sub hh_lim
  have ha_filter : Tendsto a atTop diskUnitBoundaryFilter := by
    rw [diskUnitBoundaryFilter_def, tendsto_comap_iff]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_norm
      (Eventually.of_forall fun n ↦ mem_Iio.mpr (mem_ball_zero_iff.mp (a n).2))
  have hmon : ∀ m k : ℕ, Tendsto
      (fun n : ℕ ↦ ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w *
        mixedMonomialLp m k w ∂Complex.diskAreaMeasure) atTop (𝓝 0) := fun m k ↦ by
    let pm := Complex.DiskBergmanSpace.monomial 2 m
    let qk := Complex.DiskBergmanSpace.monomial 2 k
    have hTpm := Complex.DiskBergmanSpace.tendsto_zero_of_isCompactOperator_of_tendsto_inner
      (E := Complex.DiskBergmanSpace 2) hT
      (Eventually.of_forall fun n ↦ by rw [(bergmanUnitary (a n).1 (a n).2).norm_map])
      (fun g ↦ (tendsto_inner_bergmanUnitary_monomial m g).comp ha_filter)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hTpm.norm.const_mul ‖qk‖))
    let c : ℂ := Complex.exp ((θ n : ℂ) * Complex.I) ^ m *
      star (Complex.exp ((θ n : ℂ) * Complex.I)) ^ k
    have hrot_int :
        ⟪bergmanUnitary (a n).1 (a n).2 qk,
          Complex.DiskBergmanSpace.bergmanToeplitz φ (bergmanUnitary (a n).1 (a n).2 pm)⟫_ℂ =
        c * ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w *
          mixedMonomialLp m k w ∂Complex.diskAreaMeasure := by
      rw [inner_bergmanToeplitz_bergmanUnitary (a n).2 φ pm qk,
        ← (measurePreserving_diskRotate_diskAreaMeasure (θ n)).integral_comp
          (diskRotate (θ n)).toHomeomorph.isClosedEmbedding.measurableEmbedding
          (fun u ↦ φ (Complex.mobiusInvolution (a n).1 u) * pm u * star (qk u)),
        ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [carlesonPullbackSymbol_coeFn_ae (θ n) (h n) (hh0 n) (hh1 n) φ,
        mixedMonomialLp_coeFn_ae m k, Complex.ae_mem_ball_diskAreaMeasure] with w hφw hmkw hw
      have hrot_w : diskRotate (θ n) w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, (diskRotate (θ n)).norm_map]; exact mem_ball_zero_iff.mp hw
      have hrot_apply : diskRotate (θ n) w = Complex.exp ((θ n : ℂ) * Complex.I) * w := rfl
      rw [hφw, hmkw, Complex.DiskBergmanSpace.monomial_apply_of_mem 2 m hrot_w,
        Complex.DiskBergmanSpace.monomial_apply_of_mem 2 k hrot_w, hrot_apply,
        exp_mul_mobiusInvolution_real]
      dsimp only [a, c]; simp only [mul_pow, star_mul', star_pow]; ring
    rw [show ‖∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w *
          mixedMonomialLp m k w ∂Complex.diskAreaMeasure‖ =
        ‖⟪bergmanUnitary (a n).1 (a n).2 qk,
          Complex.DiskBergmanSpace.bergmanToeplitz φ (bergmanUnitary (a n).1 (a n).2 pm)⟫_ℂ‖ by
      rw [hrot_int, norm_mul, show ‖c‖ = 1 by simp [c, norm_pow, Complex.norm_exp_ofReal_mul_I],
        one_mul]]; exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq
      (by rw [(bergmanUnitary (a n).1 (a n).2).norm_map])
  refine MeasureTheory.Lp.weakStarTendsto_of_bdd_of_dense
    ⟨‖φ‖, Eventually.of_forall fun n ↦ norm_carlesonPullbackSymbol_le (θ n) (h n) (hh0 n) (hh1 n) φ⟩
    dense_span_mixedMonomialLp fun g hg ↦ ?_; rw [integral_lpZero_mul g]
  refine Submodule.span_induction (p := fun x _ ↦
    Tendsto (fun n : ℕ ↦ ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w * x w
      ∂Complex.diskAreaMeasure) atTop (𝓝 0)) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨m, k, rfl⟩; exact hmon m k
  · have hz : ∀ n : ℕ, ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w *
        (0 : Lp ℂ 1 Complex.diskAreaMeasure) w ∂Complex.diskAreaMeasure = 0 := fun n ↦
      integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℂ 1 Complex.diskAreaMeasure] with w hw
        rw [hw, Pi.zero_apply, mul_zero]); simp_rw [hz]; exact tendsto_const_nhds
  · intro x y _ _ hx hy
    have hadd : ∀ n : ℕ, ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w * (x + y) w
        ∂Complex.diskAreaMeasure =
      (∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w * x w ∂Complex.diskAreaMeasure) +
      (∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w * y w
        ∂Complex.diskAreaMeasure) := fun n ↦ by
      rw [← integral_add (integrable_lp_mul_carleson _ x) (integrable_lp_mul_carleson _ y)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add x y] with w hw; rw [hw, Pi.add_apply, mul_add]
    simp_rw [hadd]; simpa only [add_zero] using hx.add hy
  · intro c x _ hx
    have hsmul : ∀ n : ℕ, ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w * (c • x) w
        ∂Complex.diskAreaMeasure =
      c * ∫ w, carlesonPullbackSymbol (θ n) (h n) (hh0 n) (hh1 n) φ w * x w
        ∂Complex.diskAreaMeasure := fun n ↦ by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c x] with w hw; rw [hw, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hsmul]; simpa only [mul_zero] using hx.const_mul c

end CarlesonPullback

/-! ### 2. Pullback Carleson Boxes, Weights, Domination, and $L^1$ Convergence -/

section CarlesonWeights

/-- Pullback Carleson box $\Lambda_h = \{w \in \mathbb{D} : \sigma_{1-h}(w) \in S(0, h)\}$. -/
def carlesonPullbackBox (h : ℝ) : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 | Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w ∈ carlesonBox 0 h}

theorem carlesonPullbackBox_def (h : ℝ) :
    carlesonPullbackBox h =
      {w ∈ ball (0 : ℂ) 1 | Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w ∈ carlesonBox 0 h} := rfl

@[simp, grind =]
theorem mem_carlesonPullbackBox_iff {h : ℝ} {w : ℂ} :
    w ∈ carlesonPullbackBox h ↔
      w ∈ ball (0 : ℂ) 1 ∧ Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w ∈ carlesonBox 0 h := Iff.rfl

theorem carlesonPullbackBox_subset_ball (h : ℝ) : carlesonPullbackBox h ⊆ ball (0 : ℂ) 1 :=
  fun _ hw ↦ hw.1

theorem isOpen_carlesonPullbackBox {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    IsOpen (carlesonPullbackBox h) :=
  (Complex.differentiableOn_mobiusInvolution
    (mem_ball_zero_iff.mp (one_sub_real_mem_ball hh0 hh1))).continuousOn.isOpen_inter_preimage
    isOpen_ball (isOpen_carlesonBox 0 hh0 hh1)

theorem measurableSet_carlesonPullbackBox {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    MeasurableSet (carlesonPullbackBox h) := (isOpen_carlesonPullbackBox hh0 hh1).measurableSet

private lemma image_mobiusInvolution_carlesonPullbackBox {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) '' carlesonPullbackBox h = carlesonBox 0 h := by
  have hb := one_sub_real_mem_ball hh0 hh1
  have hb1 : ‖((1 - h : ℝ) : ℂ)‖ < 1 := mem_ball_zero_iff.mp hb
  ext z; refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw.2, fun hz ↦ ?_⟩
  have hzb : z ∈ ball (0 : ℂ) 1 := carlesonBox_subset_ball 0 hh1 hz
  refine ⟨Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) z,
    ⟨Complex.mapsTo_mobiusInvolution_ball hb hzb, ?_⟩,
    Complex.mobiusInvolution_involutive hb1 (mem_ball_zero_iff.mp hzb).le⟩
  rwa [Complex.mobiusInvolution_involutive hb1 (mem_ball_zero_iff.mp hzb).le]

/-- Carleson change-of-variables weight
$H_h(w) = \pi(2 - h) \mathbf{1}_{\Lambda_h}(w) / |1 - (1 - h)w|^4$ (`\label{eq:boxnecess-weight}`).
-/
def carlesonWeightFun (h : ℝ) (w : ℂ) : ℝ :=
  (carlesonPullbackBox h).indicator
    (fun z ↦ Real.pi * (2 - h) / ‖1 - ((1 - h : ℝ) : ℂ) * z‖ ^ 4) w

theorem carlesonWeightFun_def (h : ℝ) (w : ℂ) :
    carlesonWeightFun h w = (carlesonPullbackBox h).indicator
      (fun z ↦ Real.pi * (2 - h) / ‖1 - ((1 - h : ℝ) : ℂ) * z‖ ^ 4) w := rfl

/-- Change-of-variables pairing identity (`\label{eq:boxnecess-pairing}`):
`carlesonBoxAvg h φ θ = ∫ w, carlesonPullbackSymbol θ h hh0 hh1 φ w * carlesonWeightFun h w dA`. -/
theorem carlesonBoxAvg_eq_integral_carlesonPullbackSymbol {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (θ : ℝ) :
    carlesonBoxAvg h φ θ =
      ∫ w, carlesonPullbackSymbol θ h hh0 hh1 φ w * (carlesonWeightFun h w : ℂ)
        ∂Complex.diskAreaMeasure := by
  have hb := one_sub_real_mem_ball hh0 hh1
  have h2mh_ne : (2 : ℂ) - (h : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 - h ≠ 0)
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have hrot_int :
      ∫ z in carlesonBox θ h, φ z ∂Complex.diskAreaMeasure =
        ∫ z in carlesonBox 0 h, φ (Complex.exp (θ * Complex.I) * z) ∂Complex.diskAreaMeasure := by
    rw [← show (diskRotate θ) ⁻¹' carlesonBox θ h = carlesonBox 0 h by
      rw [carlesonBox_eq_image_zero θ h]; exact Set.preimage_image_eq _ (diskRotate θ).injective]
    exact ((measurePreserving_diskRotate_diskAreaMeasure θ).setIntegral_preimage_emb
      (diskRotate θ).toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun z ↦ φ z) (carlesonBox θ h)).symm
  rw [carlesonBoxAvg_def, diskAreaMeasure_real_carlesonBox θ hh0 hh1, hrot_int,
    ← image_mobiusInvolution_carlesonPullbackBox hh0 hh1,
    setIntegral_image_mobiusInvolution_diskAreaMeasure hb
      (measurableSet_carlesonPullbackBox hh0 hh1) (carlesonPullbackBox_subset_ball h)
      (fun z ↦ φ (Complex.exp (θ * Complex.I) * z)),
    ← integral_const_mul, ← integral_indicator (measurableSet_carlesonPullbackBox hh0 hh1)]
  refine integral_congr_ae ?_
  filter_upwards [carlesonPullbackSymbol_coeFn_ae θ h hh0 hh1 φ] with w hφw
  rw [carlesonWeightFun_def]; by_cases hw : w ∈ carlesonPullbackBox h
  · rw [indicator_of_mem hw, indicator_of_mem hw, hφw,
      norm_deriv_mobiusInvolution_sq hb (ball_subset_closedBall hw.1), Complex.real_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.norm_of_nonneg (by linarith)]
    push_cast; field_simp [Real.pi_pos.ne', hh_ne, h2mh_ne]; ring
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, Complex.ofReal_zero, mul_zero]

private lemma norm_one_sub_exp_mul_I_le (t : ℝ) :
    ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |t| := by
  have hf : ∀ u ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
        (Complex.exp ((u : ℂ) * Complex.I) * Complex.I) univ u := fun u _ ↦
    ((Complex.hasDerivAt_exp ((u : ℂ) * Complex.I)).comp u
      (by simpa using (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I)).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun u _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    convex_univ (mem_univ (0 : ℝ)) (mem_univ t)
  rw [norm_sub_rev]; simpa [Real.norm_eq_abs] using hmv

/-- Uniform domination bound (`\label{eq:boxnecess-domination}`):
`0 ≤ carlesonWeightFun h w ∧ carlesonWeightFun h w ≤ 162 * Real.pi` for `0 < h < 1`. -/
theorem carlesonWeightFun_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (w : ℂ) :
    0 ≤ carlesonWeightFun h w ∧ carlesonWeightFun h w ≤ 162 * Real.pi := by
  rw [carlesonWeightFun_def]; by_cases hw : w ∈ carlesonPullbackBox h
  · rw [indicator_of_mem hw]
    refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (pow_nonneg (norm_nonneg _) 4), ?_⟩
    let b : ℝ := 1 - h
    let z : ℂ := Complex.mobiusInvolution (b : ℂ) w
    obtain ⟨s, hs, t, ht, hzeq⟩ := mem_carlesonBox_iff.mp hw.2
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [show z = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) from hzeq, norm_mul,
        Complex.norm_of_nonneg (by linarith [hs.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hs.2.le
    have habs_t : |t| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1z : ‖1 - z‖ ≤ 2 * h := by
      calc ‖1 - z‖ = ‖((1 - s : ℝ) : ℂ) + (s : ℂ) * (1 - Complex.exp ((t : ℂ) * Complex.I))‖ := by
            congr 1; rw [show z = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) from hzeq]
            push_cast; ring
        _ ≤ ‖((1 - s : ℝ) : ℂ)‖ + ‖(s : ℂ) * (1 - Complex.exp ((t : ℂ) * Complex.I))‖ :=
            norm_add_le _ _
        _ = (1 - s) + s * ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ := by
            rw [norm_mul, Complex.norm_of_nonneg (by linarith [hs.2]),
              Complex.norm_of_nonneg (by linarith [hs.1])]
        _ ≤ h + 1 * |t| := add_le_add (by linarith [hs.1])
            ((mul_le_mul_of_nonneg_left (norm_one_sub_exp_mul_I_le t)
              (by linarith [hs.1, hh1])).trans (mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg t)))
        _ ≤ 2 * h := by linarith
    have h1bz : ‖1 - (b : ℂ) * z‖ ≤ 3 * h := by
      calc ‖1 - (b : ℂ) * z‖ = ‖(1 - z) + (h : ℂ) * z‖ := by
            congr 1; dsimp only [b]; push_cast; ring
        _ ≤ ‖1 - z‖ + ‖(h : ℂ) * z‖ := norm_add_le _ _
        _ = ‖1 - z‖ + h * ‖z‖ := by rw [norm_mul, Complex.norm_of_nonneg hh0.le]
        _ ≤ 2 * h + h * 1 := by gcongr
        _ = 3 * h := by ring
    have hprod_norm : ‖1 - (b : ℂ) * w‖ * ‖1 - (b : ℂ) * z‖ = h * (2 - h) := by
      have hmob_id : (1 - (b : ℂ) * w) * (1 - (b : ℂ) * z) = ((h * (2 - h) : ℝ) : ℂ) := by
        rw [show z = ((b : ℂ) - w) / (1 - (b : ℂ) * w) by
          simpa [z, Complex.star_def] using Complex.mobiusInvolution_def (b : ℂ) w,
          mul_sub, mul_one, mul_left_comm,
          mul_div_cancel₀ _ (one_sub_one_sub_mul_ne_zero hh0 hh1 hw.1),
          show (b : ℂ) = 1 - (h : ℂ) by dsimp only [b]; push_cast; ring]
        push_cast; ring
      rw [← norm_mul, hmob_id, Complex.norm_of_nonneg (by nlinarith)]
    have h1bw_ge : 1 / 3 ≤ ‖1 - (b : ℂ) * w‖ := by
      have h1bz_pos : 0 < ‖1 - (b : ℂ) * z‖ := by
        by_contra h0
        rw [le_antisymm (not_lt.mp h0) (norm_nonneg _), mul_zero] at hprod_norm; nlinarith
      exact le_of_mul_le_mul_right (by
        calc (1 / 3) * ‖1 - (b : ℂ) * z‖ ≤ (1 / 3) * (3 * h) := by gcongr
          _ ≤ h * (2 - h) := by nlinarith
          _ = ‖1 - (b : ℂ) * w‖ * ‖1 - (b : ℂ) * z‖ := hprod_norm.symm) h1bz_pos
    calc Real.pi * (2 - h) / ‖1 - ((1 - h : ℝ) : ℂ) * w‖ ^ 4
        ≤ Real.pi * 2 / (1 / 3 : ℝ) ^ 4 := by gcongr; linarith
      _ = 162 * Real.pi := by ring
  · rw [indicator_of_notMem hw]; exact ⟨le_rfl, by positivity⟩

/-- Limit Cayley-transform rectangle $\Lambda = \{w \in \mathbb{D} : 0 < \mathrm{Re}\, Q(w) < 1,
|\mathrm{Im}\, Q(w)| < 1\}$ where $Q(w) = (1 + w)/(1 - w)$. -/
def carlesonLimitSet : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 |
    0 < ((1 + w) / (1 - w)).re ∧ ((1 + w) / (1 - w)).re < 1 ∧ |((1 + w) / (1 - w)).im| < 1}

theorem carlesonLimitSet_def :
    carlesonLimitSet =
      {w ∈ ball (0 : ℂ) 1 |
        0 < ((1 + w) / (1 - w)).re ∧ ((1 + w) / (1 - w)).re < 1 ∧
          |((1 + w) / (1 - w)).im| < 1} := rfl

/-- Limit Carleson weight $H(w) = 2\pi \mathbf{1}_\Lambda(w) / |1 - w|^4$. -/
def carlesonLimitWeightFun (w : ℂ) : ℝ :=
  carlesonLimitSet.indicator (fun z ↦ 2 * Real.pi / ‖1 - z‖ ^ 4) w

theorem carlesonLimitWeightFun_def (w : ℂ) :
    carlesonLimitWeightFun w =
      carlesonLimitSet.indicator (fun z ↦ 2 * Real.pi / ‖1 - z‖ ^ 4) w := rfl

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 := fun h0 ↦
  lt_irrefl (1 : ℝ) (by simp [← sub_eq_zero.mp h0] at hw)

private lemma cayley_re_im {w : ℂ} (hw : w ≠ 1) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 ∧
      ((1 + w) / (1 - w)).im = 2 * w.im / ‖1 - w‖ ^ 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [show (1 + w) / (1 - w) = ((1 + w) * star (1 - w)) / ((‖1 - w‖ ^ 2 : ℝ) : ℂ) by
    rw [div_eq_div_iff h1w (Complex.ofReal_ne_zero.mpr
      (sq_pos_of_pos (norm_pos_iff.mpr h1w)).ne'), mul_assoc, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_pow], Complex.div_ofReal_re, Complex.div_ofReal_im]
  refine ⟨?_, ?_⟩ <;> congr 1
  · simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring

private lemma ae_notMem_of_subset_sphere {S : Set ℂ} {c : ℂ} {r : ℝ}
    (hsub : S ⊆ Metric.sphere c r) : ∀ᵐ w ∂Complex.diskAreaMeasure, w ∉ S := by
  rw [ae_iff]; simp only [not_not, Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    mul_eq_zero]; right; exact measure_mono_null hsub (by
    rw [Measure.restrict_apply Metric.isClosed_sphere.measurableSet]
    exact measure_mono_null Set.inter_subset_left (Measure.addHaar_sphere volume c r))

private lemma ae_cayley_not_boundary :
    ∀ᵐ w ∂Complex.diskAreaMeasure,
      w ∈ ball (0 : ℂ) 1 ∧ ((1 + w) / (1 - w)).re ≠ 1 ∧
        ((1 + w) / (1 - w)).im ≠ 1 ∧ ((1 + w) / (1 - w)).im ≠ -1 := by
  have hne1 : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w ≠ 1 := fun hw h0 ↦
    one_sub_ne_zero_of_mem_ball hw (sub_eq_zero.mpr h0.symm)
  have hden1 : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ‖1 - w‖ ^ 2 ≠ 0 := fun hw ↦
    (sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hw))).ne'
  have hsub1 : {w ∈ ball (0 : ℂ) 1 | ((1 + w) / (1 - w)).re = 1} ⊆
      Metric.sphere (((1 / 2 : ℝ) : ℂ)) (1 / 2) := fun w ⟨hw, hre⟩ ↦ by
    rw [(cayley_re_im (hne1 hw)).1, div_eq_one_iff_eq (hden1 hw)] at hre
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsq : ‖w - ((1 / 2 : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im] at hre ⊢; linarith
    nlinarith [norm_nonneg (w - ((1 / 2 : ℝ) : ℂ))]
  have hsub2 : {w ∈ ball (0 : ℂ) 1 | ((1 + w) / (1 - w)).im = 1} ⊆
      Metric.sphere (1 + Complex.I) 1 := fun w ⟨hw, him⟩ ↦ by
    rw [(cayley_re_im (hne1 hw)).2, div_eq_one_iff_eq (hden1 hw)] at him
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsq : ‖w - (1 + Complex.I)‖ ^ 2 = 1 ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im] at him ⊢; linarith
    nlinarith [norm_nonneg (w - (1 + Complex.I))]
  have hsub3 : {w ∈ ball (0 : ℂ) 1 | ((1 + w) / (1 - w)).im = -1} ⊆
      Metric.sphere (1 - Complex.I) 1 := fun w ⟨hw, him⟩ ↦ by
    rw [(cayley_re_im (hne1 hw)).2, div_eq_iff (hden1 hw)] at him
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsq : ‖w - (1 - Complex.I)‖ ^ 2 = 1 ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at him ⊢
      linarith
    nlinarith [norm_nonneg (w - (1 - Complex.I))]
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure, ae_notMem_of_subset_sphere hsub1,
    ae_notMem_of_subset_sphere hsub2, ae_notMem_of_subset_sphere hsub3] with w hw h1 h2 h3
  exact ⟨hw, fun hre ↦ h1 ⟨hw, hre⟩, fun him ↦ h2 ⟨hw, him⟩, fun him ↦ h3 ⟨hw, him⟩⟩

private lemma tendsto_arcsin_div_id :
    Tendsto (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else Real.arcsin u / u) (𝓝 0) (𝓝 1) := by
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (by norm_num : (0 : ℝ) ≠ -1) (by norm_num : (0 : ℝ) ≠ 1)
  have hlim := hd.tendsto_slope_zero
  simp only [smul_eq_mul, Real.arcsin_zero, sub_zero] at hlim
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim; rw [Metric.tendsto_nhds_nhds]
  intro ε hε; obtain ⟨δ, hδ, hδ_spec⟩ := hlim ε hε; refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · simp [hu0, hε]
  · simp only [hu0, ↓reduceIte]; simpa [div_eq_inv_mul] using hδ_spec hu0 hu

private lemma norm_and_arg_of_mem_carlesonBox_zero {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {z : ℂ}
    (hz : z ∈ carlesonBox 0 h) :
    1 - h < ‖z‖ ∧ ‖z‖ < 1 ∧ -h < Complex.arg z ∧ Complex.arg z < h := by
  obtain ⟨s, hs, t, ht, hzeq⟩ := mem_carlesonBox_iff.mp hz
  have hs0 : 0 < s := by linarith [hs.1, hh1]
  have hsn : ‖z‖ = s := by
    rw [hzeq, norm_mul, Complex.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have harg : Complex.arg z = t := by
    rw [hzeq, Complex.arg_real_mul _ hs0, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    simp only [mem_Ioc]
    exact ⟨by linarith [ht.1, Real.two_le_pi], by linarith [ht.2, Real.two_le_pi]⟩
  exact ⟨hsn ▸ hs.1, hsn ▸ hs.2, harg ▸ by linarith [ht.1], harg ▸ by linarith [ht.2]⟩

private lemma tendsto_carlesonWeightFun_of_generic {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hre_ne : ((1 + w) / (1 - w)).re ≠ 1) (him_pos_ne : ((1 + w) / (1 - w)).im ≠ 1)
    (him_neg_ne : ((1 + w) / (1 - w)).im ≠ -1) :
    Tendsto (fun h : ℝ ↦ carlesonWeightFun h w) (𝓝[>] 0) (𝓝 (carlesonLimitWeightFun w)) := by
  have hw1 : w ≠ 1 := fun h0 ↦ one_sub_ne_zero_of_mem_ball hw (sub_eq_zero.mpr h0.symm)
  have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  let Q : ℂ := (1 + w) / (1 - w)
  have hQ_re_pos : 0 < Q.re := by
    rw [(cayley_re_im hw1).1]
    exact div_pos (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw])
      (sq_pos_of_pos (norm_pos_iff.mpr h1w))
  let g : ℝ → ℂ := fun h ↦ (1 + w) / (1 - ((1 - h : ℝ) : ℂ) * w)
  have hg_cont : ContinuousAt g 0 := ContinuousAt.div continuousAt_const
    (continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).mul continuousAt_const)) (by simpa using h1w)
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 Q) :=
    (show g 0 = Q by simp [g, Q]) ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  let z : ℝ → ℂ := fun h ↦ Complex.mobiusInvolution ((1 - h : ℝ) : ℂ) w
  have hz_eq : ∀ᶠ h : ℝ in 𝓝[>] 0, z h = 1 - (h : ℂ) * g h := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
    have hden : (1 : ℂ) - (1 - (h : ℂ)) * w ≠ 0 := by
      exact_mod_cast one_sub_one_sub_mul_ne_zero hh.1 hh.2 hw
    dsimp only [z, g]
    rw [Complex.mobiusInvolution_def, Complex.star_def, Complex.conj_ofReal, eq_sub_iff_add_eq]
    push_cast; field_simp [hden]; ring
  have hz_lim1 : Tendsto (fun h : ℝ ↦ (1 : ℂ) - (h : ℂ) * g h) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul hg_lim)
  have hz_lim : Tendsto z (𝓝[>] 0) (𝓝 1) := hz_lim1.congr' (hz_eq.mono fun _ h ↦ h.symm)
  have hznorm_lim : Tendsto (fun h : ℝ ↦ ‖z h‖) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (continuous_norm.tendsto (1 : ℂ)).comp hz_lim; rwa [norm_one] at h1
  have hid_lim : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto (fun h : ℝ ↦ h) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hrad_lim : Tendsto (fun h : ℝ ↦ (1 - ‖z h‖) / h) (𝓝[>] 0) (𝓝 Q.re) := by
    have hquot : Tendsto (fun h : ℝ ↦ (2 * (g h).re - h * ‖g h‖ ^ 2) / (1 + ‖z h‖))
        (𝓝[>] 0) (𝓝 ((2 * Q.re - 0 * ‖Q‖ ^ 2) / (1 + 1))) :=
      Tendsto.div (((Complex.continuous_re.tendsto Q).comp hg_lim).const_mul 2 |>.sub
        (hid_lim.mul (((continuous_norm.tendsto Q).comp hg_lim).pow 2)))
        (tendsto_const_nhds.add hznorm_lim) (by norm_num)
    rw [show (2 * Q.re - 0 * ‖Q‖ ^ 2) / (1 + 1) = Q.re by ring] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hz_eq] with h hh hzh
    have hsq : 1 - ‖z h‖ ^ 2 = h * (2 * (g h).re - h * ‖g h‖ ^ 2) := by
      rw [hzh]; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [div_eq_div_iff (by linarith [norm_nonneg (z h)]) hh.1.ne']
    nlinarith [show (1 - ‖z h‖) * (1 + ‖z h‖) = 1 - ‖z h‖ ^ 2 by ring]
  have harg_lim : Tendsto (fun h : ℝ ↦ Complex.arg (z h) / h) (𝓝[>] 0) (𝓝 (-Q.im)) := by
    let u : ℝ → ℝ := fun h ↦ -((g h).im / ‖z h‖) * h
    have hdiv_lim : Tendsto (fun h : ℝ ↦ -((g h).im / ‖z h‖)) (𝓝[>] 0) (𝓝 (-(Q.im / 1))) :=
      (((Complex.continuous_im.tendsto Q).comp hg_lim).div hznorm_lim one_ne_zero).neg
    have hprod := hdiv_lim.mul
      (tendsto_arcsin_div_id.comp (by simpa [u] using hdiv_lim.mul hid_lim))
    rw [show -(Q.im / 1) * 1 = -Q.im by ring] at hprod
    refine hprod.congr' ?_
    have hzre_lim : Tendsto (fun h : ℝ ↦ (z h).re) (𝓝[>] 0) (𝓝 1) := by
      have h1 := (Complex.continuous_re.tendsto (1 : ℂ)).comp hz_lim; rwa [Complex.one_re] at h1
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hz_eq,
      hzre_lim.eventually (Ioi_mem_nhds zero_lt_one)] with h hh hzh hz_re_pos
    have habs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re_pos))
    have him_eq : (z h).im = -h * (g h).im := by
      rw [hzh, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [show Complex.arg (z h) = Real.arcsin (u h) by
      rw [← show Real.sin (Complex.arg (z h)) = u h by
        rw [Complex.sin_arg, him_eq]; dsimp only [u]; ring,
        Real.arcsin_sin habs.1.le habs.2.le]]
    by_cases hu0 : u h = 0
    · have hgim0 : (g h).im = 0 := by
        dsimp only [u] at hu0; rcases mul_eq_zero.mp hu0 with hdiv0 | hh0'
        · rcases div_eq_zero_iff.mp (neg_eq_zero.mp hdiv0) with hg0' | hn0
          · exact hg0'
          · exfalso; rw [norm_eq_zero] at hn0; rw [hn0] at hz_re_pos; simp at hz_re_pos
        · exact absurd hh0' hh.1.ne'
      simp [hu0, hgim0]
    · have hgim_ne : (g h).im ≠ 0 := fun h0 ↦ hu0 (by simp [u, h0])
      have hzn_ne : ‖z h‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
        rw [h0] at hz_re_pos; simp at hz_re_pos
      simp only [Function.comp_apply]
      split_ifs with hif
      · exact absurd (by simpa [u] using hif) hu0
      · dsimp only [u]; field_simp [hh.1.ne', hgim_ne, hzn_ne]
  have hmem_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, w ∈ carlesonPullbackBox h ↔ w ∈ carlesonLimitSet := by
    by_cases hwΛ : w ∈ carlesonLimitSet
    · have him_abs := abs_lt.mp hwΛ.2.2.2
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hrad_lim.eventually (Iio_mem_nhds hwΛ.2.2.1),
        harg_lim.eventually (Ioi_mem_nhds (by linarith : (-1 : ℝ) < -Q.im)),
        harg_lim.eventually (Iio_mem_nhds (by linarith : -Q.im < 1))] with h hh hr1 ha2 ha3
      rw [div_lt_one hh.1] at hr1 ha3; rw [lt_div_iff₀ hh.1] at ha2
      exact iff_of_true ⟨hw, mem_carlesonBox_iff.mpr ⟨‖z h‖,
        ⟨by linarith, mem_ball_zero_iff.mp
          (Complex.mapsTo_mobiusInvolution_ball (one_sub_real_mem_ball hh.1 hh.2) hw)⟩,
        Complex.arg (z h), ⟨by linarith, by linarith⟩,
        (Complex.norm_mul_exp_arg_mul_I (z h)).symm⟩⟩ hwΛ
    · have hnot : 1 < Q.re ∨ 1 < Q.im ∨ Q.im < -1 := by
        have h1 : ¬ (Q.re < 1 ∧ |Q.im| < 1) := fun h ↦ hwΛ ⟨hw, hQ_re_pos, h.1, h.2⟩
        rw [not_and_or, not_lt, not_lt, le_abs] at h1; rcases h1 with hle | (hle | hle)
        · exact Or.inl (lt_of_le_of_ne hle hre_ne.symm)
        · exact Or.inr (Or.inl (lt_of_le_of_ne hle him_pos_ne.symm))
        · exact Or.inr (Or.inr (lt_of_le_of_ne (by linarith) him_neg_ne))
      rcases hnot with hre_gt | him_gt | him_lt
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
          hrad_lim.eventually (Ioi_mem_nhds hre_gt)] with h hh hr1
        refine iff_of_false (fun hmem ↦ ?_) hwΛ
        obtain ⟨hsn, _, _, _⟩ := norm_and_arg_of_mem_carlesonBox_zero hh.1 hh.2 hmem.2
        rw [one_lt_div hh.1] at hr1; linarith
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
          harg_lim.eventually (Iio_mem_nhds (by linarith : -Q.im < -1))] with h hh ha2
        refine iff_of_false (fun hmem ↦ ?_) hwΛ
        obtain ⟨_, _, harg, _⟩ := norm_and_arg_of_mem_carlesonBox_zero hh.1 hh.2 hmem.2
        rw [div_lt_iff₀ hh.1] at ha2; linarith
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
          harg_lim.eventually (Ioi_mem_nhds (by linarith : (1 : ℝ) < -Q.im))] with h hh ha3
        refine iff_of_false (fun hmem ↦ ?_) hwΛ
        obtain ⟨_, _, _, harg⟩ := norm_and_arg_of_mem_carlesonBox_zero hh.1 hh.2 hmem.2
        rw [one_lt_div hh.1] at ha3; linarith
  by_cases hwΛ : w ∈ carlesonLimitSet
  · rw [carlesonLimitWeightFun_def, indicator_of_mem hwΛ]
    have hcont : ContinuousAt (fun h : ℝ ↦ Real.pi * (2 - h) / ‖1 - ((1 - h : ℝ) : ℂ) * w‖ ^ 4) 0 :=
      ContinuousAt.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
        (((continuous_norm.continuousAt.comp (continuousAt_const.sub
          ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.sub continuousAt_id)).mul continuousAt_const)))).pow 4)
        (by simpa using pow_ne_zero 4 (norm_pos_iff.mpr h1w).ne')
    have hlim : Tendsto (fun h : ℝ ↦ Real.pi * (2 - h) / ‖1 - ((1 - h : ℝ) : ℂ) * w‖ ^ 4)
        (𝓝[>] 0) (𝓝 (2 * Real.pi / ‖1 - w‖ ^ 4)) := by
      rw [← show Real.pi * (2 - (0 : ℝ)) / ‖1 - ((1 - (0 : ℝ) : ℝ) : ℂ) * w‖ ^ 4 =
        2 * Real.pi / ‖1 - w‖ ^ 4 by simp [mul_comm]]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hmem_ev] with h hh
    rw [carlesonWeightFun_def, indicator_of_mem (hh.mpr hwΛ)]
  · rw [carlesonLimitWeightFun_def, indicator_of_notMem hwΛ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem_ev] with h hh
    rw [carlesonWeightFun_def, indicator_of_notMem (fun hm ↦ hwΛ (hh.mp hm))]

/-- Almost-everywhere convergence $H_h(w) \to H(w)$ as $h \to 0^+$ on `Complex.diskAreaMeasure`. -/
theorem tendsto_carlesonWeightFun_ae :
    ∀ᵐ w ∂Complex.diskAreaMeasure,
      Tendsto (fun h : ℝ ↦ carlesonWeightFun h w) (𝓝[>] 0) (𝓝 (carlesonLimitWeightFun w)) :=
  ae_cayley_not_boundary.mono fun _ ⟨hw, h1, h2, h3⟩ ↦
    tendsto_carlesonWeightFun_of_generic hw h1 h2 h3

/-- Pointwise bound `0 ≤ carlesonLimitWeightFun w ∧ carlesonLimitWeightFun w ≤ 162 * Real.pi`. -/
theorem carlesonLimitWeightFun_bounds (w : ℂ) :
    0 ≤ carlesonLimitWeightFun w ∧ carlesonLimitWeightFun w ≤ 162 * Real.pi := by
  rw [carlesonLimitWeightFun_def]; by_cases hwΛ : w ∈ carlesonLimitSet
  · rw [indicator_of_mem hwΛ]; refine ⟨by positivity, ?_⟩
    have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hwΛ.1
    have h2div : ‖(2 : ℂ) / (1 - w)‖ ≤ 3 := by
      rw [show (2 : ℂ) / (1 - w) = 1 + (1 + w) / (1 - w) by field_simp [h1w]; ring]
      have hQnorm : ‖(1 + w) / (1 - w)‖ ≤ 2 := by
        have hsq : ‖(1 + w) / (1 - w)‖ ^ 2 ≤ 2 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hre0 := hwΛ.2.1; have hre1 := hwΛ.2.2.1; have him := abs_lt.mp hwΛ.2.2.2
          nlinarith
        nlinarith [norm_nonneg ((1 + w) / (1 - w))]
      calc ‖1 + (1 + w) / (1 - w)‖ ≤ ‖(1 : ℂ)‖ + ‖(1 + w) / (1 - w)‖ := norm_add_le _ _
        _ ≤ 1 + 2 := by rw [norm_one]; gcongr
        _ = 3 := by norm_num
    rw [norm_div, Complex.norm_two] at h2div
    have h1w_ge : 2 / 3 ≤ ‖1 - w‖ := by
      rw [div_le_iff₀ (norm_pos_iff.mpr h1w)] at h2div; linarith
    calc 2 * Real.pi / ‖1 - w‖ ^ 4 ≤ 2 * Real.pi / (2 / 3 : ℝ) ^ 4 := by gcongr
      _ = (81 / 8) * Real.pi := by ring
      _ ≤ 162 * Real.pi := by nlinarith [Real.pi_pos]
  · rw [indicator_of_notMem hwΛ]; exact ⟨le_rfl, by positivity⟩

private lemma aestronglyMeasurable_carlesonWeightFun {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    AEStronglyMeasurable (carlesonWeightFun h) Complex.diskAreaMeasure := by
  have hcont : ContinuousOn (fun z : ℂ ↦
      Real.pi * (2 - h) / ‖1 - ((1 - h : ℝ) : ℂ) * z‖ ^ 4) (carlesonPullbackBox h) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun z hz ↦
      pow_ne_zero 4 (norm_pos_iff.mpr (one_sub_one_sub_mul_ne_zero hh0 hh1 hz.1)).ne'
  rw [funext (carlesonWeightFun_def h)]
  exact (aestronglyMeasurable_indicator_iff (measurableSet_carlesonPullbackBox hh0 hh1)).mpr
    (hcont.aestronglyMeasurable (measurableSet_carlesonPullbackBox hh0 hh1))

private lemma norm_carlesonWeightFun_sub_le {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (w : ℂ) :
    ‖carlesonWeightFun h w - carlesonLimitWeightFun w‖ ≤ 2 * (162 * Real.pi) := by
  have hbd := carlesonWeightFun_bounds hh0 hh1 w; have hbd_lim := carlesonLimitWeightFun_bounds w
  calc ‖carlesonWeightFun h w - carlesonLimitWeightFun w‖
      ≤ ‖carlesonWeightFun h w‖ + ‖carlesonLimitWeightFun w‖ := norm_sub_le _ _
    _ ≤ 162 * Real.pi + 162 * Real.pi := by
        rw [Real.norm_of_nonneg hbd.1, Real.norm_of_nonneg hbd_lim.1]
        exact add_le_add hbd.2 hbd_lim.2
    _ = 2 * (162 * Real.pi) := by ring

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  rw [show (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
      (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) from funext fun n ↦ by
    change (1 : ℝ) / ((n : ℝ) + 2) = 1 / (((n + 1 : ℕ) : ℝ) + 1); push_cast; ring]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

/-- Integrability of the limit weight `carlesonLimitWeightFun` on `Complex.diskAreaMeasure`. -/
theorem integrable_carlesonLimitWeightFun :
    Integrable carlesonLimitWeightFun Complex.diskAreaMeasure := by
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_two
      (Eventually.of_forall fun n ↦ mem_Ioi.mpr (by positivity))
  refine (integrable_const (162 * Real.pi)).mono'
    (aestronglyMeasurable_of_tendsto_ae _
      (fun n ↦ aestronglyMeasurable_carlesonWeightFun (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith))
      (tendsto_carlesonWeightFun_ae.mono fun _ hw ↦ hw.comp hseq))
    (Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (carlesonLimitWeightFun_bounds w).1]
      exact (carlesonLimitWeightFun_bounds w).2)

private lemma tendsto_integral_norm_carlesonWeightFun_sub_seq {h : ℕ → ℝ}
    (hh0 : ∀ n, 0 < h n) (hh1 : ∀ n, h n < 1) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦ ∫ w, ‖carlesonWeightFun (h n) w - carlesonLimitWeightFun w‖
        ∂Complex.diskAreaMeasure) atTop (𝓝 0) := by
  have hh_gt : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_lim
      (Eventually.of_forall fun n ↦ mem_Ioi.mpr (hh0 n))
  have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℂ ↦ 2 * (162 * Real.pi))
    (fun n ↦ ((aestronglyMeasurable_carlesonWeightFun (hh0 n) (hh1 n)).sub
      integrable_carlesonLimitWeightFun.aestronglyMeasurable).norm)
    (integrable_const _)
    (fun n ↦ Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_carlesonWeightFun_sub_le (hh0 n) (hh1 n) w)
    (tendsto_carlesonWeightFun_ae.mono fun _ hw ↦ by
      simpa using (tendsto_sub_nhds_zero_iff.mpr (hw.comp hh_gt)).norm)
  rwa [integral_zero] at hdom

private lemma tendsto_zero_of_seq_nhdsGT {f : ℝ → ℝ}
    (hseq : ∀ h : ℕ → ℝ, (∀ n, 0 < h n) → (∀ n, h n < 1) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n ↦ f (h n)) atTop (𝓝 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  by_contra hnot; rw [Metric.tendsto_nhdsWithin_nhds] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot
  choose h hh_mem hh_dist hh_ge using fun n : ℕ ↦
    hbad (min ((1 : ℝ) / 2) ((1 : ℝ) / ((n : ℝ) + 2))) (by positivity)
  have hh0 : ∀ n, 0 < h n := fun n ↦ mem_Ioi.mp (hh_mem n)
  have hh1 : ∀ n, h n < 1 := fun n ↦ by
    have hd := hh_dist n; rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 n)] at hd
    exact hd.trans_le ((min_le_left _ _).trans (by norm_num))
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hh0 n).le) (fun n ↦ ?_) tendsto_one_div_add_two
    have hd := hh_dist n; rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 n)] at hd
    exact hd.le.trans (min_le_right _ _)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hseq h hh0 hh1 hh_lim) ε₀ hε₀).exists
  exact not_lt_of_ge (hh_ge n) hn

/-- $L^1$ convergence `∫ w, ‖carlesonWeightFun h w - carlesonLimitWeightFun w‖ dA → 0` as `h → 0⁺`.
-/
theorem tendsto_integral_norm_carlesonWeightFun_sub :
    Tendsto
      (fun h : ℝ ↦ ∫ w, ‖carlesonWeightFun h w - carlesonLimitWeightFun w‖ ∂Complex.diskAreaMeasure)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_zero_of_seq_nhdsGT fun _ hh0 hh1 hh_lim ↦
    tendsto_integral_norm_carlesonWeightFun_sub_seq hh0 hh1 hh_lim

end CarlesonWeights

/-! ### 3. Necessity in Theorem 1.2 -/

section NecessityCarleson

/-- **Necessity in Theorem 1.2** (`\label{eq:boxcondition}`): if `bergmanToeplitz φ` is compact
on $A^2(\mathbb{D})$, then $\lim_{h \downarrow 0} \sup_{\theta \in \mathbb{R}} |C_h\varphi(\theta)|
= 0$. -/
theorem tendsto_ciSup_norm_carlesonBoxAvg_zero_of_isCompactOperator
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ)) :
    Tendsto (fun h : ℝ ↦ ⨆ θ : ℝ, ‖carlesonBoxAvg h φ θ‖) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_of_seq_nhdsGT fun h hh0 hh1 hh_lim ↦ ?_
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  obtain ⟨φ_sub, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
  have hsub0 : ∀ n, 0 < h (φ_sub n) := fun n ↦ hh0 (φ_sub n)
  have hsub1 : ∀ n, h (φ_sub n) < 1 := fun n ↦ hh1 (φ_sub n)
  have hsub_lim : Tendsto (h ∘ φ_sub) atTop (𝓝 0) := hh_lim.comp hφ_mono.tendsto_atTop
  have hsup_ge : ∀ n : ℕ, ε₀ ≤ ⨆ θ : ℝ, ‖carlesonBoxAvg (h (φ_sub n)) φ θ‖ := fun n ↦ by
    have hnonneg : 0 ≤ ⨆ θ : ℝ, ‖carlesonBoxAvg (h (φ_sub n)) φ θ‖ := (norm_nonneg _).trans
      (le_ciSup (bddAbove_range_norm_carlesonBoxAvg (hsub0 n) (hsub1 n) φ) 0)
    have hd := hφ_ge n; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd
  choose θ hθ_gt using fun n : ℕ ↦
    (lt_ciSup_iff (bddAbove_range_norm_carlesonBoxAvg (hsub0 n) (hsub1 n) φ)).mp
      (lt_of_lt_of_le (half_lt_self hε₀) (hsup_ge n))
  have hwstar := weakStarTendsto_carlesonPullbackSymbol_zero hT (θ := θ) hsub0 hsub1 hsub_lim
  let H_lp : Lp ℂ 1 Complex.diskAreaMeasure :=
    (memLp_one_iff_integrable.mpr integrable_carlesonLimitWeightFun.ofReal).toLp
      (fun w : ℂ ↦ (carlesonLimitWeightFun w : ℂ))
  have hH_ae : (H_lp : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure]
      fun w : ℂ ↦ (carlesonLimitWeightFun w : ℂ) :=
    (memLp_one_iff_integrable.mpr integrable_carlesonLimitWeightFun.ofReal).coeFn_toLp
  have hterm1 : Tendsto (fun n : ℕ ↦
      ∫ w, carlesonPullbackSymbol (θ n) (h (φ_sub n)) (hsub0 n) (hsub1 n) φ w * H_lp w
        ∂Complex.diskAreaMeasure) atTop (𝓝 0) := by
    have hw := hwstar H_lp; rwa [integral_lpZero_mul H_lp] at hw
  have hL1_seq := tendsto_integral_norm_carlesonWeightFun_sub_seq hsub0 hsub1 hsub_lim
  have havg_lim : Tendsto (fun n : ℕ ↦ carlesonBoxAvg (h (φ_sub n)) φ (θ n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using hterm1.norm.add (hL1_seq.const_mul ‖φ‖)))
    rw [carlesonBoxAvg_eq_integral_carlesonPullbackSymbol (hsub0 n) (hsub1 n) φ (θ n)]
    let Φn := carlesonPullbackSymbol (θ n) (h (φ_sub n)) (hsub0 n) (hsub1 n) φ
    have hmeas_w := aestronglyMeasurable_carlesonWeightFun (hsub0 n) (hsub1 n)
    have hdiff_int : Integrable
        (fun w ↦ ‖carlesonWeightFun (h (φ_sub n)) w - carlesonLimitWeightFun w‖)
        Complex.diskAreaMeasure :=
      (integrable_const (2 * (162 * Real.pi))).mono'
        (hmeas_w.sub integrable_carlesonLimitWeightFun.aestronglyMeasurable).norm
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_carlesonWeightFun_sub_le (hsub0 n) (hsub1 n) w)
    have hae_bd : ∀ᵐ w ∂Complex.diskAreaMeasure,
        ‖Φn w * ((carlesonWeightFun (h (φ_sub n)) w : ℂ) - H_lp w)‖ ≤
          ‖φ‖ * ‖carlesonWeightFun (h (φ_sub n)) w - carlesonLimitWeightFun w‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top Φn, hH_ae] with w hΦw hHw
      rw [norm_mul, hHw, ← Complex.ofReal_sub, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right
        (hΦw.trans (norm_carlesonPullbackSymbol_le (θ n) (h (φ_sub n)) (hsub0 n) (hsub1 n) φ))
        (norm_nonneg _)
    have hint2 : Integrable (fun w ↦ Φn w * ((carlesonWeightFun (h (φ_sub n)) w : ℂ) - H_lp w))
        Complex.diskAreaMeasure :=
      (hdiff_int.const_mul ‖φ‖).mono' ((Lp.aestronglyMeasurable Φn).mul
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_w).sub
          (Lp.aestronglyMeasurable H_lp))) hae_bd
    have hsplit : ∫ w, Φn w * (carlesonWeightFun (h (φ_sub n)) w : ℂ) ∂Complex.diskAreaMeasure =
        (∫ w, Φn w * H_lp w ∂Complex.diskAreaMeasure) +
        (∫ w, Φn w * ((carlesonWeightFun (h (φ_sub n)) w : ℂ) - H_lp w)
          ∂Complex.diskAreaMeasure) := by
      rw [← integral_add (integrable_lp_mul_carleson Φn H_lp) hint2]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint2.norm (hdiff_int.const_mul ‖φ‖) hae_bd).trans_eq
        (integral_const_mul _ _))))
  have hnorm0 : Tendsto (fun n : ℕ ↦ ‖carlesonBoxAvg (h (φ_sub n)) φ (θ n)‖) atTop (𝓝 0) := by
    have h1 := (continuous_norm.tendsto (0 : ℂ)).comp havg_lim
    rwa [Function.comp_def, norm_zero] at h1
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hnorm0 (ε₀ / 2) (half_pos hε₀)).mono fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn).exists
  exact not_lt_of_ge (hθ_gt n).le hn

end NecessityCarleson

end Papers.arxiv_2609_24614

end
