module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.ProlateEigenbound.Operator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2606_28454.Model

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Continuous and Discrete Rank-One Eigenbounds for Near-Field LoS MIMO

Formalization under standard Lean axioms of Lemma 1(ii) (`lem:delta`(ii)) and Theorem 4(ii)
(`thm:confocus`(ii)) of Marouan Mizmizi and Sanzhar Yergaliev, *From Focusing to Con-Focusing:
Optimal Power Transfer in Line-of-Sight Near-Field MIMO* (`arXiv:2606.28454v1`), together with
the discrete SVD eigenbound, unitary diagonal factorization, and discretization error bound from
Appendix D of `supplementary.tex`.

## Source correspondence

- `main.tex`, Section III.A, Lemma 1(ii): `eigenboundCont`,
  `fieldIntegral_eq_inner_finiteFourierKernelOp`, `continuousGain_le_eigenboundCont`,
  `eigenboundCont_le_inv`, `continuousGain_le_inv_fresnelNumber`.
- `main.tex`, Section IV.B, Theorem 4(ii): `continuousRankOneGain`,
  `phaseMulEquiv`, `fresnelChannelOp`, `norm_fresnelChannelOp`,
  `continuousRankOneGain_le_eigenboundCont`, `fresnelRankOneGain_le_eigenboundCont`,
  `exists_eigenboundCont_ge`, `eigenboundCont_asymptotic`.
- `supplementary.tex`, Appendix D, Proof of Theorem 4(ii): `discreteSpectralNorm`,
  `discreteEigenbound`, `arrayGain_le_discreteEigenbound`, `exists_arrayGain_eq_discreteEigenbound`,
  `discreteSpectralNorm_diagonal_mul_mul_diagonal`, `fresnelChannelMatrix`, `bilinearKernelMatrix`,
  `fresnelChannelMatrix_eq_diagonal_mul_bilinear_mul_diagonal`,
  `discreteEigenbound_fresnel_eq_bilinear`, `discreteEigenbound_le_one`, `gridBin`, `stepEmbed`,
  `stepKernelOp`, `norm_stepKernelOp_eq`, `norm_stepKernelOp_sq_eq`,
  `abs_discreteEigenbound_bilinear_sub_eigenboundCont_le`,
  `abs_discreteEigenbound_bilinear_uniformGrid_sub_eigenboundCont_le`,
  `abs_discreteEigenbound_fresnel_uniformGrid_sub_eigenboundCont_le`,
  `exists_abs_fresnelNumber_mul_discreteEigenbound_sub_one_le`,
  `benchmarkLink30GHz_eigenbound_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Normalized Aperture Measure and Continuous Rank-One Eigenbound -/

/-- Normalized Lebesgue measure on the unit aperture interval `[-1/2, 1/2]`. -/
abbrev apertureMeasure : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))

/-- `apertureMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_apertureMeasure : IsProbabilityMeasure apertureMeasure := by
  refine ⟨?_⟩; rw [apertureMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma norm_sq_lp_eq_integral (g : Lp ℂ 2 apertureMeasure) :
    ‖g‖ ^ 2 = ∫ u : ℝ, ‖g u‖ ^ 2 ∂apertureMeasure := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) g).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g u))
private lemma integral_norm_le_lp_norm (f : Lp ℂ 2 apertureMeasure) :
    ∫ v : ℝ, ‖f v‖ ∂apertureMeasure ≤ ‖f‖ := by
  have := isProbabilityMeasure_apertureMeasure
  let oneLp : Lp ℝ 2 apertureMeasure := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let normLp : Lp ℝ 2 apertureMeasure := (Lp.memLp f).norm.toLp (fun v ↦ ‖f v‖)
  have hinner : ∫ v : ℝ, ‖f v‖ ∂apertureMeasure = ⟪oneLp, normLp⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (Lp.memLp f).norm.coeFn_toLp] with v h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
  have h1 : ‖oneLp‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (memLp_const (1 : ℝ)).coeFn_toLp,
      eLpNorm_const (1 : ℝ) two_ne_zero (NeZero.ne _), Measure.restrict_apply_univ,
      Real.volume_Icc]; norm_num
  have h2 : ‖normLp‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp f).norm.coeFn_toLp,
      eLpNorm_norm (f := (f : ℝ → ℂ))]; exact Lp.aestronglyMeasurable f
  exact hinner ▸ (real_inner_le_norm oneLp normLp).trans_eq (by rw [h1, h2, one_mul])
private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
private lemma norm_exp_neg_I_ofReal (θ : ℝ) : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_ofReal (-θ)
private lemma memLp_unitPhase (φ : ℝ → ℝ) (hφ : Continuous φ) :
    MemLp (fun u : ℝ ↦ Complex.exp (Complex.I * (φ u : ℂ))) 2 apertureMeasure := by
  have := isProbabilityMeasure_apertureMeasure
  exact (memLp_const (1 : ℂ)).mono (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun _ ↦ by rw [norm_exp_I_ofReal, norm_one])
private def unitPhaseLp (φ : ℝ → ℝ) (hφ : Continuous φ) : Lp ℂ 2 apertureMeasure :=
  (memLp_unitPhase φ hφ).toLp (fun u ↦ Complex.exp (Complex.I * (φ u : ℂ)))
private lemma norm_unitPhaseLp (φ : ℝ → ℝ) (hφ : Continuous φ) : ‖unitPhaseLp φ hφ‖ = 1 := by
  have := isProbabilityMeasure_apertureMeasure
  have hae : (fun u : ℝ ↦ ‖(unitPhaseLp φ hφ : ℝ → ℂ) u‖ ^ 2) =ᵐ[apertureMeasure] fun _ ↦ 1 :=
    (memLp_unitPhase φ hφ).coeFn_toLp.mono fun u hu ↦ by
      dsimp only [unitPhaseLp]; rw [hu, norm_exp_I_ofReal, one_pow]
  have hsq : ‖unitPhaseLp φ hφ‖ ^ 2 = 1 := by
    rw [norm_sq_lp_eq_integral, integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  nlinarith [norm_nonneg (unitPhaseLp φ hφ)]

/-- Continuous-aperture rank-one eigenbound
$G_{\mathrm{eig}}(N_{\mathrm{F}}) = \|T_{2\pi N_{\mathrm{F}}}\|^2$ on $L^2([-1/2, 1/2])$. -/
def eigenboundCont (NF : ℝ) : ℝ :=
  ‖MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF)‖ ^ 2

theorem eigenboundCont_def (NF : ℝ) :
    eigenboundCont NF = ‖MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF)‖ ^ 2 := by
  rw [eigenboundCont]
theorem eigenboundCont_nonneg (NF : ℝ) : 0 ≤ eigenboundCont NF := by
  rw [eigenboundCont_def]; exact sq_nonneg _
theorem eigenboundCont_le_one (NF : ℝ) : eigenboundCont NF ≤ 1 := by
  rw [eigenboundCont_def]
  simpa using pow_le_pow_left₀ (norm_nonneg _)
    (MeasureTheory.norm_finiteFourierKernelOp_le_one (2 * Real.pi * NF)) 2
theorem eigenboundCont_zero : eigenboundCont 0 = 1 := by
  rw [eigenboundCont_def, mul_zero, MeasureTheory.norm_finiteFourierKernelOp_zero, one_pow]

/-- Continuous-aperture rank-one normalized power gain
$|\langle w_{\mathrm{r}}, T_{2\pi N_{\mathrm{F}}} w_{\mathrm{t}}\rangle|^2$ for arbitrary
square-integrable transmit and receive aperture distributions (covering amplitude-tapered and
channel-aware rank-one schemes). -/
def continuousRankOneGain (NF : ℝ) (wt wr : Lp ℂ 2 apertureMeasure) : ℝ :=
  ‖inner ℂ wr (MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF) wt)‖ ^ 2

theorem continuousRankOneGain_def (NF : ℝ) (wt wr : Lp ℂ 2 apertureMeasure) :
    continuousRankOneGain NF wt wr =
      ‖inner ℂ wr (MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF) wt)‖ ^ 2 := by
  rw [continuousRankOneGain]
theorem continuousRankOneGain_nonneg (NF : ℝ) (wt wr : Lp ℂ 2 apertureMeasure) :
    0 ≤ continuousRankOneGain NF wt wr := by
  rw [continuousRankOneGain_def]; exact sq_nonneg _

private lemma norm_inner_op_sq_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) {x : E} {y : F}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖inner ℂ y (T x)‖ ^ 2 ≤ ‖T‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (calc
    ‖inner ℂ y (T x)‖ ≤ ‖y‖ * ‖T x‖ := norm_inner_le_norm y (T x)
    _ ≤ 1 * (‖T‖ * 1) := mul_le_mul hy ((T.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg T))) (norm_nonneg _) zero_le_one
    _ = ‖T‖ := by ring) 2

/-- Every unit-norm (or sub-unit-norm) continuous rank-one transmit/receive aperture pair obeys
`continuousRankOneGain NF wt wr ≤ eigenboundCont NF`. -/
theorem continuousRankOneGain_le_eigenboundCont (NF : ℝ) {wt wr : Lp ℂ 2 apertureMeasure}
    (hwt : ‖wt‖ ≤ 1) (hwr : ‖wr‖ ≤ 1) :
    continuousRankOneGain NF wt wr ≤ eigenboundCont NF := by
  rw [continuousRankOneGain_def, eigenboundCont_def]; exact norm_inner_op_sq_le _ hwt hwr

private lemma memLp_phaseMul (φ : ℝ → ℝ) (hφ : Continuous φ) (f : Lp ℂ 2 apertureMeasure) :
    MemLp (fun u : ℝ ↦ Complex.exp (Complex.I * (φ u : ℂ)) * f u) 2 apertureMeasure :=
  (Lp.memLp f).mono
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable f))
    (.of_forall fun _ ↦ by rw [norm_mul, norm_exp_I_ofReal, one_mul])

private lemma phaseMul_inv {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hsum : ∀ u, φ u + ψ u = 0) (f : Lp ℂ 2 apertureMeasure) :
    (memLp_phaseMul φ hφ ((memLp_phaseMul ψ hψ f).toLp _)).toLp _ = f := by
  apply Lp.ext
  filter_upwards [(memLp_phaseMul φ hφ _).coeFn_toLp, (memLp_phaseMul ψ hψ f).coeFn_toLp]
    with u h1 h2
  rw [h1, h2, ← mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, hsum u,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- Unitary pointwise multiplication `f ↦ (u ↦ e^{i φ(u)} f(u))` on `Lp ℂ 2 apertureMeasure`
for any continuous real phase `φ`. -/
def phaseMulEquiv (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Lp ℂ 2 apertureMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 apertureMeasure where
  toFun f := (memLp_phaseMul φ hφ f).toLp _
  invFun f := (memLp_phaseMul (fun u ↦ -φ u) hφ.neg f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with u hu; rw [hu, Pi.add_apply, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with u hu
    rw [hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  left_inv f := phaseMul_inv hφ.neg hφ (fun u ↦ neg_add_cancel (φ u)) f
  right_inv f := phaseMul_inv hφ hφ.neg (fun u ↦ add_neg_cancel (φ u)) f
  norm_map' f := by
    change ‖(memLp_phaseMul φ hφ f).toLp _‖ = ‖f‖
    have hsq : ‖(memLp_phaseMul φ hφ f).toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral, norm_sq_lp_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [(memLp_phaseMul φ hφ f).coeFn_toLp] with u hu
      rw [hu, norm_mul, norm_exp_I_ofReal, one_mul]
    nlinarith [norm_nonneg ((memLp_phaseMul φ hφ f).toLp _), norm_nonneg f]

/-- Almost-everywhere evaluation of `phaseMulEquiv`. -/
theorem coeFn_phaseMulEquiv (φ : ℝ → ℝ) (hφ : Continuous φ) (f : Lp ℂ 2 apertureMeasure) :
    (⇑(phaseMulEquiv φ hφ f) : ℝ → ℂ) =ᵐ[apertureMeasure]
      fun u ↦ Complex.exp (Complex.I * (φ u : ℂ)) * f u := by
  rw [phaseMulEquiv]; exact (memLp_phaseMul φ hφ f).coeFn_toLp

/-- Continuous Fresnel channel operator
`(fresnelChannelOp L f)(u) = e^{-i π N_r u^2} ∫_{-1/2}^{1/2} e^{i 2π N_F u v}
e^{-i π N_t v^2} f(v) dv`, factored as `D_r ∘ T_{2π N_F} ∘ D_t`. -/
def fresnelChannelOp (L : LinearApertureLink) :
    Lp ℂ 2 apertureMeasure →L[ℂ] Lp ℂ 2 apertureMeasure :=
  let Dr := phaseMulEquiv (fun u ↦ -(Real.pi * rxFresnelNumber L * u ^ 2)) (by fun_prop)
  let Dt := phaseMulEquiv (fun v ↦ -(Real.pi * txFresnelNumber L * v ^ 2)) (by fun_prop)
  Dr.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((MeasureTheory.finiteFourierKernelOp (2 * Real.pi * fresnelNumber L)).comp
      Dt.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Almost-everywhere integral kernel evaluation of `fresnelChannelOp`. -/
theorem coeFn_fresnelChannelOp (L : LinearApertureLink) (f : Lp ℂ 2 apertureMeasure) :
    (⇑(fresnelChannelOp L f) : ℝ → ℂ) =ᵐ[apertureMeasure]
      fun u ↦ Complex.exp (-Complex.I * ((Real.pi * rxFresnelNumber L * u ^ 2 : ℝ) : ℂ)) *
        ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (Complex.I * ((2 * Real.pi * fresnelNumber L * u * v : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((Real.pi * txFresnelNumber L * v ^ 2 : ℝ) : ℂ)) * f v) := by
  let φr : ℝ → ℝ := fun u ↦ -(Real.pi * rxFresnelNumber L * u ^ 2)
  let φt : ℝ → ℝ := fun v ↦ -(Real.pi * txFresnelNumber L * v ^ 2)
  set Dr := phaseMulEquiv φr (by fun_prop); set Dt := phaseMulEquiv φt (by fun_prop)
  set T := MeasureTheory.finiteFourierKernelOp (2 * Real.pi * fresnelNumber L)
  filter_upwards [coeFn_phaseMulEquiv φr (by fun_prop) (T (Dt f)),
    MeasureTheory.coeFn_finiteFourierKernelOp (2 * Real.pi * fresnelNumber L) (Dt f)] with u hu1 hu2
  change (Dr (T (Dt f)) : ℝ → ℂ) u = _
  rw [hu1, hu2, show Complex.I * ((φr u : ℝ) : ℂ) =
      -Complex.I * ((Real.pi * rxFresnelNumber L * u ^ 2 : ℝ) : ℂ) by dsimp [φr]; push_cast; ring]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [coeFn_phaseMulEquiv φt (by fun_prop) f] with v hv
  rw [hv, show Complex.I * ((φt v : ℝ) : ℂ) =
      -Complex.I * ((Real.pi * txFresnelNumber L * v ^ 2 : ℝ) : ℂ) by dsimp [φt]; push_cast; ring]

/-- Unitary invariance of the continuous Fresnel channel operator norm:
`‖fresnelChannelOp L‖ = ‖finiteFourierKernelOp (2 * π * fresnelNumber L)‖`. -/
theorem norm_fresnelChannelOp (L : LinearApertureLink) :
    ‖fresnelChannelOp L‖ =
      ‖MeasureTheory.finiteFourierKernelOp (2 * Real.pi * fresnelNumber L)‖ := by
  set Dr := phaseMulEquiv (fun u ↦ -(Real.pi * rxFresnelNumber L * u ^ 2)) (by fun_prop)
  set Dt := phaseMulEquiv (fun v ↦ -(Real.pi * txFresnelNumber L * v ^ 2)) (by fun_prop)
  set T := MeasureTheory.finiteFourierKernelOp (2 * Real.pi * fresnelNumber L)
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_)
  · change ‖Dr (T (Dt f))‖ ≤ ‖T‖ * ‖f‖; rw [Dr.norm_map]
    exact (T.le_opNorm (Dt f)).trans_eq (by rw [Dt.norm_map])
  · have hstep : ‖T g‖ = ‖(fresnelChannelOp L) (Dt.symm g)‖ := by
      change ‖T g‖ = ‖Dr (T (Dt (Dt.symm g)))‖; rw [Dr.norm_map, Dt.apply_symm_apply]
    exact hstep ▸ ((fresnelChannelOp L).le_opNorm (Dt.symm g)).trans_eq (by rw [Dt.symm.norm_map])

/-- Every unit-norm (or sub-unit-norm) rank-one scheme acting on the full continuous Fresnel
channel operator obeys `‖⟪wr, fresnelChannelOp L wt⟫_ℂ‖ ^ 2 ≤ eigenboundCont (fresnelNumber L)`. -/
theorem fresnelRankOneGain_le_eigenboundCont (L : LinearApertureLink)
    {wt wr : Lp ℂ 2 apertureMeasure} (hwt : ‖wt‖ ≤ 1) (hwr : ‖wr‖ ≤ 1) :
    ‖inner ℂ wr (fresnelChannelOp L wt)‖ ^ 2 ≤ eigenboundCont (fresnelNumber L) := by
  rw [eigenboundCont_def, ← norm_fresnelChannelOp L]; exact norm_inner_op_sq_le _ hwt hwr

/-- Representation of `fieldIntegral NF A B α β` as the Hilbert-space inner product
`⟪wr, finiteFourierKernelOp (2π NF) wt⟫_ℂ` for explicit unit-modulus `Lp` functions `wt, wr`. -/
theorem fieldIntegral_eq_inner_finiteFourierKernelOp (NF A B α β : ℝ) :
    ∃ wt wr : Lp ℂ 2 apertureMeasure, ‖wt‖ = 1 ∧ ‖wr‖ = 1 ∧
      fieldIntegral NF A B α β =
        inner ℂ wr (MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF) wt) := by
  let φt : ℝ → ℝ := fun v ↦ B * v ^ 2 + β * v
  let φr : ℝ → ℝ := fun u ↦ -(A * u ^ 2 + α * u)
  let wt := unitPhaseLp φt (by fun_prop); let wr := unitPhaseLp φr (by fun_prop)
  refine ⟨wt, wr, norm_unitPhaseLp φt (by fun_prop), norm_unitPhaseLp φr (by fun_prop), ?_⟩
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hinner : inner ℂ wr (MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF) wt) =
      ∫ u in Set.Icc (-1 / 2 : ℝ) (1 / 2), ∫ v in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (Complex.I * ((residualPhaseWithOffset NF A B α β u v : ℝ) : ℂ)) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_unitPhase φr (by fun_prop)).coeFn_toLp,
      MeasureTheory.coeFn_finiteFourierKernelOp (2 * Real.pi * NF) wt] with u hur huT
    rw [show (wr : ℝ → ℂ) u = Complex.exp (Complex.I * (φr u : ℂ)) from hur, huT,
      RCLike.inner_apply, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← integral_mul_const]; refine integral_congr_ae ?_
    filter_upwards [(memLp_unitPhase φt (by fun_prop)).coeFn_toLp] with v hvt
    rw [show (wt : ℝ → ℂ) v = Complex.exp (Complex.I * (φt v : ℂ)) from hvt,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [residualPhaseWithOffset_def, residualPhase_def]
    dsimp only [φt, φr]; push_cast; ring
  rw [hinner, fieldIntegral_def, intervalIntegral.integral_of_le hle,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by
    rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- **Lemma 1(ii) (Eigenbound cap)**: for every Fresnel number `NF`, curvatures `A, B`, and
linear offsets `α, β`, `continuousGain NF A B α β ≤ eigenboundCont NF`. -/
theorem continuousGain_le_eigenboundCont (NF A B α β : ℝ) :
    continuousGain NF A B α β ≤ eigenboundCont NF := by
  obtain ⟨wt, wr, hwt, hwr, heq⟩ := fieldIntegral_eq_inner_finiteFourierKernelOp NF A B α β
  rw [continuousGain_def, heq]; exact continuousRankOneGain_le_eigenboundCont NF hwt.le hwr.le

/-- **Plancherel upper eigenbound**: for every `0 < NF`, `eigenboundCont NF ≤ NF⁻¹`. -/
theorem eigenboundCont_le_inv {NF : ℝ} (hNF : 0 < NF) : eigenboundCont NF ≤ NF⁻¹ := by
  rw [eigenboundCont_def]
  have h := MeasureTheory.norm_finiteFourierKernelOp_sq_le (by positivity : 0 < 2 * Real.pi * NF)
  rwa [show 2 * Real.pi / (2 * Real.pi * NF) = NF⁻¹ by field_simp [Real.pi_ne_zero, hNF.ne']] at h

/-- **Lemma 1(ii) (`NF⁻¹` cap)**: for every `0 < NF` and all `(A, B, α, β)`,
`continuousGain NF A B α β ≤ NF⁻¹`. -/
theorem continuousGain_le_inv_fresnelNumber {NF : ℝ} (hNF : 0 < NF) (A B α β : ℝ) :
    continuousGain NF A B α β ≤ NF⁻¹ :=
  (continuousGain_le_eigenboundCont NF A B α β).trans (eigenboundCont_le_inv hNF)

/-- **Theorem 4(ii) (lower prolate eigenbound)**: there exists a universal constant `C > 0`
such that for all `2 / π ≤ NF`,
`NF⁻¹ * (1 - C * √NF * exp (-π * NF)) ≤ eigenboundCont NF`. -/
theorem exists_eigenboundCont_ge :
    ∃ C > 0, ∀ {NF : ℝ}, 2 / Real.pi ≤ NF →
      NF⁻¹ * (1 - C * Real.sqrt NF * Real.exp (-Real.pi * NF)) ≤ eigenboundCont NF := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := MeasureTheory.exists_norm_finiteFourierKernelOp_sq_ge
  refine ⟨C₀ * Real.sqrt (2 * Real.pi), by positivity, fun {NF} hNF ↦ ?_⟩
  have hNF_pos : 0 < NF := lt_of_lt_of_le (by positivity) hNF
  have hκ : 4 ≤ 2 * Real.pi * NF := by
    have h4 : 2 * Real.pi * (2 / Real.pi) = 4 := by field_simp [Real.pi_ne_zero]; ring
    linarith [mul_le_mul_of_nonneg_left hNF (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have h := hC₀ hκ
  rw [show 2 * Real.pi / (2 * Real.pi * NF) = NF⁻¹ by field_simp [Real.pi_ne_zero, hNF_pos.ne'],
    Real.sqrt_mul (by positivity) NF, show -(2 * Real.pi * NF) / 2 = -Real.pi * NF by ring] at h
  rw [eigenboundCont_def]; linarith

/-- **Theorem 4(ii) (two-sided continuous eigenbound asymptotic)**: there exists `C > 0` such
that for all `2 / π ≤ NF`, `|NF * eigenboundCont NF - 1| ≤ C * √NF * exp (-π * NF)`. -/
theorem eigenboundCont_asymptotic :
    ∃ C > 0, ∀ {NF : ℝ}, 2 / Real.pi ≤ NF →
      |NF * eigenboundCont NF - 1| ≤ C * Real.sqrt NF * Real.exp (-Real.pi * NF) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eigenboundCont_ge
  refine ⟨C, hC_pos, fun {NF} hNF ↦ ?_⟩
  have hNF_pos : 0 < NF := lt_of_lt_of_le (by positivity) hNF
  have hup : NF * eigenboundCont NF ≤ 1 :=
    (mul_le_mul_of_nonneg_left (eigenboundCont_le_inv hNF_pos) hNF_pos.le).trans_eq
      (mul_inv_cancel₀ hNF_pos.ne')
  have hlo : 1 - C * Real.sqrt NF * Real.exp (-Real.pi * NF) ≤ NF * eigenboundCont NF := by
    have h := mul_le_mul_of_nonneg_left (hC hNF) hNF_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hNF_pos.ne', one_mul] at h
  have herr_nn : 0 ≤ C * Real.sqrt NF * Real.exp (-Real.pi * NF) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Part 2: Discrete Rank-One Eigenbound and Unitary Diagonal Factorization -/

/-- Spectral norm (largest singular value `σ_max(H)`) of an `M × N` complex channel matrix `H`,
defined as the operator norm of `Matrix.toEuclideanLin H` on `EuclideanSpace ℂ`. -/
def discreteSpectralNorm {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin H).toContinuousLinearMap‖

theorem discreteSpectralNorm_def {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    discreteSpectralNorm H = ‖(Matrix.toEuclideanLin H).toContinuousLinearMap‖ := by
  rw [discreteSpectralNorm]
theorem discreteSpectralNorm_nonneg {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ discreteSpectralNorm H := by rw [discreteSpectralNorm_def]; exact norm_nonneg _

/-- Discrete rank-one eigenbound `σ_max(H)^2 / (N * M)` for an `M × N` complex channel matrix. -/
def discreteEigenbound {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  discreteSpectralNorm H ^ 2 / ((N : ℝ) * (M : ℝ))

theorem discreteEigenbound_def {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    discreteEigenbound H = discreteSpectralNorm H ^ 2 / ((N : ℝ) * (M : ℝ)) := by
  rw [discreteEigenbound]
theorem discreteEigenbound_nonneg {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ) :
    0 ≤ discreteEigenbound H := by
  rw [discreteEigenbound_def]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg M))

private lemma inner_toEuclideanLin_eq_sum {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ) :
    inner ℂ (WithLp.toLp 2 wr)
        ((Matrix.toEuclideanLin H).toContinuousLinearMap (WithLp.toLp 2 wt)) =
      ∑ m : Fin M, ∑ n : Fin N, star (wr m) * H m n * wt n := by
  change inner ℂ (WithLp.toLp 2 wr) (Matrix.toEuclideanLin H (WithLp.toLp 2 wt)) = _
  rw [Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Discrete rank-one SVD upper bound (`supplementary.tex:344-351`)**: for every transmit/receive
beamforming pair `wt, wr` with `∑ n, ‖wt n‖ ^ 2 ≤ 1` and `∑ m, ‖wr m‖ ^ 2 ≤ 1` (covering
arbitrary amplitude-tapered and channel-aware rank-one schemes),
`arrayGain H wt wr ≤ discreteEigenbound H`. -/
theorem arrayGain_le_discreteEigenbound {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ)
    (hwt : ∑ n : Fin N, ‖wt n‖ ^ 2 ≤ 1) (hwr : ∑ m : Fin M, ‖wr m‖ ^ 2 ≤ 1) :
    arrayGain H wt wr ≤ discreteEigenbound H := by
  rw [arrayGain_def, discreteEigenbound_def, discreteSpectralNorm_def,
    ← inner_toEuclideanLin_eq_sum H wt wr]
  have hnorm : ∀ {k : ℕ} (w : Fin k → ℂ), ∑ i : Fin k, ‖w i‖ ^ 2 ≤ 1 →
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin k))‖ ≤ 1 := fun {k} w hw ↦ by
    have : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin k))‖ ^ 2 ≤ 1 := by
      simpa [PiLp.norm_sq_eq_of_L2] using hw
    nlinarith [norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin k))]
  exact div_le_div_of_nonneg_right
    (norm_inner_op_sq_le _ (hnorm wt hwt) (hnorm wr hwr)) (by positivity)

/-- **Attainment of the discrete rank-one eigenbound**: whenever `0 < N` and `0 < M`, there exist
unit-norm vectors `wt : Fin N → ℂ` and `wr : Fin M → ℂ` attaining
`arrayGain H wt wr = discreteEigenbound H`. -/
theorem exists_arrayGain_eq_discreteEigenbound {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (H : Matrix (Fin M) (Fin N) ℂ) :
    ∃ (wt : Fin N → ℂ) (wr : Fin M → ℂ),
      (∑ n : Fin N, ‖wt n‖ ^ 2 = 1) ∧ (∑ m : Fin M, ‖wr m‖ ^ 2 = 1) ∧
        arrayGain H wt wr = discreteEigenbound H := by
  set L := (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hs_ne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1).Nonempty :=
    ⟨PiLp.single 2 ⟨0, hN⟩ (1 : ℂ), by simp [PiLp.norm_single]⟩
  obtain ⟨u0, hu0_mem, hu0_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).exists_isMaxOn hs_ne
      L.continuous.norm.continuousOn
  have hu0_norm : ‖u0‖ = 1 := by simpa using hu0_mem
  have hLu0_eq : ‖L u0‖ = ‖L‖ := by
    refine le_antisymm ((L.le_opNorm u0).trans_eq (by rw [hu0_norm, mul_one]))
      (ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (L u0)) fun u ↦ ?_)
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hle : ‖u‖⁻¹ * ‖L u‖ ≤ ‖L u0‖ := by
        simpa [norm_smul] using hu0_max (show (‖u‖⁻¹ : ℝ) • u ∈
          Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 by
            simp [norm_smul, inv_mul_cancel₀ hu_pos.ne'])
      calc ‖L u‖ = ‖u‖⁻¹ * ‖L u‖ * ‖u‖ := by field_simp [hu_pos.ne']
        _ ≤ ‖L u0‖ * ‖u‖ := mul_le_mul_of_nonneg_right hle hu_pos.le
  have hv_exists : ∃ v0 : EuclideanSpace ℂ (Fin M), ‖v0‖ = 1 ∧ ‖inner ℂ v0 (L u0)‖ = ‖L u0‖ := by
    by_cases h0 : L u0 = 0
    · exact ⟨PiLp.single 2 ⟨0, hM⟩ (1 : ℂ), by simp [PiLp.norm_single], by simp [h0]⟩
    · have hpos : 0 < ‖L u0‖ := norm_pos_iff.mpr h0
      refine ⟨((‖L u0‖⁻¹ : ℝ) : ℂ) • L u0, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      · rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_mul,
          norm_pow, Complex.norm_real, RCLike.norm_ofReal,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), abs_of_nonneg hpos.le]
        field_simp [hpos.ne']
  obtain ⟨v0, hv0_norm, hv0_inner⟩ := hv_exists
  refine ⟨u0.ofLp, v0.ofLp,
    by simpa [hu0_norm] using (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ ℂ) u0).symm,
    by simpa [hv0_norm] using (PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin M ↦ ℂ) v0).symm, ?_⟩
  rw [arrayGain_def, discreteEigenbound_def, discreteSpectralNorm_def,
    ← inner_toEuclideanLin_eq_sum H u0.ofLp v0.ofLp, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
    hv0_inner, hLu0_eq]

private lemma norm_toEuclideanLin_diagonal_of_unit {k : ℕ} (d : Fin k → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (x : EuclideanSpace ℂ (Fin k)) : ‖Matrix.toEuclideanLin (Matrix.diagonal d) x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal d) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(Matrix.diagonal d *ᵥ x.ofLp) i‖ ^ 2 = ‖x i‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, hd i, one_mul]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.diagonal d) x), norm_nonneg x]
private lemma diagonal_star_mul_self_of_unit {k : ℕ} (d : Fin k → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal (fun i ↦ star (d i)) * Matrix.diagonal d = 1 := by
  ext i j; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h <;> simp [Complex.conj_mul', hd i]
private lemma discreteSpectralNorm_diagonal_mul_mul_diagonal_le {N M : ℕ}
    (dr : Fin M → ℂ) (K : Matrix (Fin M) (Fin N) ℂ) (dt : Fin N → ℂ)
    (hdr : ∀ m, ‖dr m‖ = 1) (hdt : ∀ n, ‖dt n‖ = 1) :
    discreteSpectralNorm (Matrix.diagonal dr * K * Matrix.diagonal dt) ≤
      discreteSpectralNorm K := by
  rw [discreteSpectralNorm_def, discreteSpectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  change ‖Matrix.toEuclideanLin (Matrix.diagonal dr * K * Matrix.diagonal dt) x‖ ≤ _
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    norm_toEuclideanLin_diagonal_of_unit dr hdr]
  exact ((Matrix.toEuclideanLin K).toContinuousLinearMap.le_opNorm _).trans_eq
    (by rw [norm_toEuclideanLin_diagonal_of_unit dt hdt])

/-- **Unitary diagonal invariance of the discrete spectral norm**: multiplying on left and right
by unit-modulus diagonal matrices preserves `discreteSpectralNorm`. -/
theorem discreteSpectralNorm_diagonal_mul_mul_diagonal {N M : ℕ}
    (dr : Fin M → ℂ) (K : Matrix (Fin M) (Fin N) ℂ) (dt : Fin N → ℂ)
    (hdr : ∀ m, ‖dr m‖ = 1) (hdt : ∀ n, ‖dt n‖ = 1) :
    discreteSpectralNorm (Matrix.diagonal dr * K * Matrix.diagonal dt) =
      discreteSpectralNorm K := by
  refine le_antisymm (discreteSpectralNorm_diagonal_mul_mul_diagonal_le dr K dt hdr hdt) ?_
  have hdt_inv : Matrix.diagonal dt * Matrix.diagonal (fun n ↦ star (dt n)) = 1 := by
    simpa [star_star] using diagonal_star_mul_self_of_unit (fun n ↦ star (dt n))
      (fun n ↦ by rw [norm_star, hdt n])
  have hinv : K = Matrix.diagonal (fun m ↦ star (dr m)) *
      (Matrix.diagonal dr * K * Matrix.diagonal dt) * Matrix.diagonal (fun n ↦ star (dt n)) := by
    simp only [← Matrix.mul_assoc, diagonal_star_mul_self_of_unit dr hdr, Matrix.one_mul]
    rw [Matrix.mul_assoc, hdt_inv, Matrix.mul_one]
  conv_lhs => rw [hinv]
  exact discreteSpectralNorm_diagonal_mul_mul_diagonal_le _ _ _
    (fun m ↦ by rw [norm_star, hdr m]) (fun n ↦ by rw [norm_star, hdt n])

/-- Discrete Fresnel-approximated LoS channel matrix
`H_{mn} = exp(-i k (D + x_n^2 / (2 D) + y_m^2 / (2 D) - x_n y_m / D))`. -/
def fresnelChannelMatrix (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦
    Complex.exp (-Complex.I * ((wavenumber L * (L.distance + (x n) ^ 2 / (2 * L.distance) +
      (y m) ^ 2 / (2 * L.distance) - x n * y m / L.distance) : ℝ) : ℂ))
@[simp]
theorem fresnelChannelMatrix_apply (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    fresnelChannelMatrix L x y m n =
      Complex.exp (-Complex.I * ((wavenumber L * (L.distance + (x n) ^ 2 / (2 * L.distance) +
        (y m) ^ 2 / (2 * L.distance) - x n * y m / L.distance) : ℝ) : ℂ)) := by
  rw [fresnelChannelMatrix]; rfl

/-- Discrete bilinear Fourier kernel matrix `K_{mn} = exp(i 2π N_F u_n v_m)`. -/
def bilinearKernelMatrix (NF : ℝ) {N M : ℕ}
    (u : Fin N → ℝ) (v : Fin M → ℝ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ Complex.exp (Complex.I * ((2 * Real.pi * NF * u n * v m : ℝ) : ℂ))
@[simp]
theorem bilinearKernelMatrix_apply (NF : ℝ) {N M : ℕ}
    (u : Fin N → ℝ) (v : Fin M → ℝ) (m : Fin M) (n : Fin N) :
    bilinearKernelMatrix NF u v m n =
      Complex.exp (Complex.I * ((2 * Real.pi * NF * u n * v m : ℝ) : ℂ)) := by
  rw [bilinearKernelMatrix]; rfl

/-- **Unitary diagonal factorization of the discrete Fresnel channel**
(`supplementary.tex:351-358`):
`fresnelChannelMatrix L x y = D_r * bilinearKernelMatrix (fresnelNumber L) u v * D_t` where
`u n = x n / L_t`, `v m = y m / L_r`, and `D_r, D_t` are unit-modulus diagonal phase matrices. -/
theorem fresnelChannelMatrix_eq_diagonal_mul_bilinear_mul_diagonal
    (L : LinearApertureLink) {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ) :
    fresnelChannelMatrix L x y =
      Matrix.diagonal (fun m ↦ Complex.exp (-Complex.I *
          ((wavenumber L * (L.distance + (y m) ^ 2 / (2 * L.distance)) : ℝ) : ℂ))) *
        bilinearKernelMatrix (fresnelNumber L)
          (fun n ↦ x n / L.txApertureLen) (fun m ↦ y m / L.rxApertureLen) *
        Matrix.diagonal (fun n ↦ Complex.exp (-Complex.I *
          ((wavenumber L * ((x n) ^ 2 / (2 * L.distance)) : ℝ) : ℂ))) := by
  ext m n
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, fresnelChannelMatrix_apply,
    bilinearKernelMatrix_apply, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hcross : 2 * Real.pi * fresnelNumber L * (x n / L.txApertureLen) *
      (y m / L.rxApertureLen) = wavenumber L * (x n * y m / L.distance) := by
    rw [fresnelNumber_def, wavenumber_def]
    field_simp [L.txApertureLen_ne_zero, L.rxApertureLen_ne_zero,
      L.distance_ne_zero, L.wavelength_ne_zero]
  rw [hcross]; push_cast; ring

/-- The discrete Fresnel channel and its bilinear Fourier kernel share the exact same discrete
rank-one eigenbound. -/
theorem discreteEigenbound_fresnel_eq_bilinear (L : LinearApertureLink) {N M : ℕ}
    (x : Fin N → ℝ) (y : Fin M → ℝ) :
    discreteEigenbound (fresnelChannelMatrix L x y) =
      discreteEigenbound (bilinearKernelMatrix (fresnelNumber L)
        (fun n ↦ x n / L.txApertureLen) (fun m ↦ y m / L.rxApertureLen)) := by
  rw [discreteEigenbound_def, discreteEigenbound_def,
    fresnelChannelMatrix_eq_diagonal_mul_bilinear_mul_diagonal L x y,
    discreteSpectralNorm_diagonal_mul_mul_diagonal] <;>
    exact fun _ ↦ norm_exp_neg_I_ofReal _

/-- Any matrix with entries bounded in modulus by `1` has `discreteEigenbound H ≤ 1`. -/
theorem discreteEigenbound_le_one {N M : ℕ} (H : Matrix (Fin M) (Fin N) ℂ)
    (hH : ∀ m n, ‖H m n‖ ≤ 1) : discreteEigenbound H ≤ 1 := by
  by_cases hNM : (N : ℝ) * (M : ℝ) = 0
  · rw [discreteEigenbound_def, hNM, div_zero]; exact zero_le_one
  have hNM_pos : 0 < (N : ℝ) * (M : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hNM)
  rw [discreteEigenbound_def, div_le_one hNM_pos, discreteSpectralNorm_def]
  have hle : ‖(Matrix.toEuclideanLin H).toContinuousLinearMap‖ ≤ Real.sqrt ((N : ℝ) * (M : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hcs : (∑ n : Fin N, ‖x n‖) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by
      let a : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      let b : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n ↦ ‖x n‖
      have hinner : ⟪a, b⟫_ℝ = ∑ n : Fin N, ‖x n‖ := by
        simp [a, b, EuclideanSpace.inner_toLp_toLp, dotProduct]
      have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun n _ ↦ norm_nonneg (x n))
        (hinner ▸ real_inner_le_norm a b) 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
      simpa [a, b, PiLp.norm_sq_eq_of_L2] using hsq
    have hsq : ‖(Matrix.toEuclideanLin H).toContinuousLinearMap x‖ ^ 2 ≤
        (Real.sqrt ((N : ℝ) * (M : ℝ)) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNM_pos.le, PiLp.norm_sq_eq_of_L2]
      calc ∑ m : Fin M, ‖(H *ᵥ x.ofLp) m‖ ^ 2 ≤ ∑ _m : Fin M, (N : ℝ) * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun m _ ↦ (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans hcs
            change ‖∑ n : Fin N, H m n * x n‖ ≤ _
            exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦ by
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_right (hH m n) (norm_nonneg _)).trans_eq (one_mul _)
        _ = (N : ℝ) * (M : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const]; ring
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin H).toContinuousLinearMap x),
      mul_nonneg (Real.sqrt_nonneg ((N : ℝ) * (M : ℝ))) (norm_nonneg x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hNM_pos.le)

/-! ### Part 3: Step-Function Isometric Embedding and Discretization Error -/

/-- Uniform half-open subinterval `[-1/2 + i/k, -1/2 + (i+1)/k)` partitioning `[-1/2, 1/2)`. -/
def gridBin (k : ℕ) (i : Fin k) : Set ℝ :=
  Set.Ico (-1 / 2 + (i : ℝ) / (k : ℝ)) (-1 / 2 + ((i : ℝ) + 1) / (k : ℝ))
theorem gridBin_def (k : ℕ) (i : Fin k) :
    gridBin k i = Set.Ico (-1 / 2 + (i : ℝ) / (k : ℝ)) (-1 / 2 + ((i : ℝ) + 1) / (k : ℝ)) := by
  rw [gridBin]
theorem gridBin_subset_Ico {k : ℕ} (i : Fin k) : gridBin k i ⊆ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  intro t ht; rw [gridBin_def] at ht
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi1 : ((i : ℝ) + 1) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨by linarith [ht.1, div_nonneg (Nat.cast_nonneg (i : ℕ)) hk_pos.le], by linarith [ht.2]⟩
theorem gridBin_subset_Icc {k : ℕ} (i : Fin k) : gridBin k i ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
  (gridBin_subset_Ico i).trans Set.Ico_subset_Icc_self
theorem pairwise_disjoint_gridBin (k : ℕ) :
    Pairwise fun i j : Fin k ↦ Disjoint (gridBin k i) (gridBin k j) := by
  intro i j hij; rw [Set.disjoint_left]; intro t hti htj; rw [gridBin_def] at hti htj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have : ((i : ℝ) + 1) / (k : ℝ) ≤ (j : ℝ) / (k : ℝ) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hti.2, htj.1]
  · have : ((j : ℝ) + 1) / (k : ℝ) ≤ (i : ℝ) / (k : ℝ) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [htj.2, hti.1]
theorem iUnion_gridBin_eq_Ico {k : ℕ} (hk : 0 < k) :
    (⋃ i : Fin k, gridBin k i) = Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  ext t; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ gridBin_subset_Ico i hi, fun ht ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set x : ℝ := (t + 1 / 2) * (k : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (by linarith [ht.1]) hk_pos.le
  refine ⟨⟨Nat.floor x, (Nat.floor_lt hx0).mpr (by dsimp only [x]; nlinarith [ht.2])⟩, ?_⟩
  rw [gridBin_def]
  exact ⟨by linarith [(div_le_iff₀ hk_pos).mpr (Nat.floor_le hx0)],
    by linarith [(lt_div_iff₀ hk_pos).mpr (Nat.lt_floor_add_one x)]⟩
private lemma measurableSet_gridBin {k : ℕ} (i : Fin k) : MeasurableSet (gridBin k i) := by
  rw [gridBin_def]; exact measurableSet_Ico
theorem volume_real_gridBin {k : ℕ} (i : Fin k) :
    apertureMeasure.real (gridBin k i) = 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  rw [apertureMeasure, Measure.real, Measure.restrict_apply (measurableSet_gridBin i),
    Set.inter_eq_left.mpr (gridBin_subset_Icc i), gridBin_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (by
      have : ((i : ℝ) + 1) / (k : ℝ) - (i : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by ring
      linarith [div_nonneg zero_le_one hk_pos.le])]
  ring
private lemma ae_mem_iUnion_gridBin {k : ℕ} (hk : 0 < k) :
    ∀ᵐ t : ℝ ∂apertureMeasure, t ∈ ⋃ i : Fin k, gridBin k i := by
  rw [iUnion_gridBin_eq_Ico hk, ae_iff, apertureMeasure, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null (t := {(1 / 2 : ℝ)}) (fun t ⟨h1, h2⟩ ↦ ?_) Real.volume_singleton
  simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at h1
  rcases h1 with hlt | hge
  · linarith [h2.1]
  · exact Set.mem_singleton_iff.mpr (le_antisymm h2.2 hge)
private lemma integrableOn_gridBin {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Integrable g apertureMeasure) {k : ℕ} (i : Fin k) :
    IntegrableOn g (gridBin k i) volume := by
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (gridBin_subset_Icc i)]
  exact hg.integrableOn
private lemma integral_aperture_eq_sum_gridBin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Integrable g apertureMeasure) {k : ℕ} (hk : 0 < k) :
    ∫ t : ℝ, g t ∂apertureMeasure = ∑ i : Fin k, ∫ t in gridBin k i, g t := by
  rw [apertureMeasure, MeasureTheory.integral_Icc_eq_integral_Ico, ← iUnion_gridBin_eq_Ico hk,
    show (⋃ i : Fin k, gridBin k i) = ⋃ i ∈ (Finset.univ : Finset (Fin k)), gridBin k i by simp]
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_gridBin i)
    (fun i _ j _ hij ↦ pairwise_disjoint_gridBin k hij) (fun i _ ↦ integrableOn_gridBin hg i)
private lemma sum_indicator_gridBin_of_mem {α : Type*} [AddCommMonoid α] {k : ℕ} (f : Fin k → α)
    {i : Fin k} {t : ℝ} (ht : t ∈ gridBin k i) :
    ∑ j : Fin k, (gridBin k j).indicator (fun _ ↦ f j) t = f i :=
  Finset.sum_eq_single i (fun _ _ hji ↦ Set.indicator_of_notMem
    (Set.disjoint_right.mp (pairwise_disjoint_gridBin k hji) ht) _)
    (fun h ↦ absurd (Finset.mem_univ i) h) |>.trans (Set.indicator_of_mem ht _)
private def stepFun {k : ℕ} (c : Fin k → ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt k : ℝ) : ℂ) * ∑ i : Fin k, (gridBin k i).indicator (fun _ ↦ c i) t
private lemma memLp_stepFun {k : ℕ} (c : Fin k → ℂ) : MemLp (stepFun c) 2 apertureMeasure := by
  have := isProbabilityMeasure_apertureMeasure
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_const (c i)).indicator (measurableSet_gridBin i).nullMeasurableSet).const_mul _
private lemma norm_sq_stepFun {k : ℕ} (c : Fin k → ℂ) (t : ℝ) :
    ‖stepFun c t‖ ^ 2 = ∑ i : Fin k, (gridBin k i).indicator (fun _ ↦ (k : ℝ) * ‖c i‖ ^ 2) t := by
  by_cases hmem : ∃ i : Fin k, t ∈ gridBin k i
  · obtain ⟨i, hi⟩ := hmem
    rw [stepFun, sum_indicator_gridBin_of_mem c hi,
      sum_indicator_gridBin_of_mem (fun j ↦ (k : ℝ) * ‖c j‖ ^ 2) hi, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  · push Not at hmem
    rw [stepFun, Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hmem j) _,
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hmem j) _, mul_zero, norm_zero,
      zero_pow two_ne_zero]

/-- Piecewise-constant isometric embedding `EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] Lp ℂ 2 apertureMeasure`
mapping a vector `c` to `√k ∑_i c_i 1_{gridBin k i}`. -/
def stepEmbed {k : ℕ} (hk : 0 < k) :
    EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] Lp ℂ 2 apertureMeasure where
  toFun c := (memLp_stepFun c.ofLp).toLp (stepFun c.ofLp)
  map_add' c d := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply, stepFun, ← mul_add, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases ht : t ∈ gridBin k i <;> simp [ht]
  map_smul' a c := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_forall fun t ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, stepFun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases ht : t ∈ gridBin k i <;> simp [ht]; ring
  norm_map' c := by
    change ‖(memLp_stepFun c.ofLp).toLp (stepFun c.ofLp)‖ = ‖c‖
    have := isProbabilityMeasure_apertureMeasure; have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hae : (fun t ↦ ‖((memLp_stepFun c.ofLp).toLp (stepFun c.ofLp) : ℝ → ℂ) t‖ ^ 2)
        =ᵐ[apertureMeasure]
          fun t ↦ ∑ i : Fin k, (gridBin k i).indicator (fun _ ↦ (k : ℝ) * ‖c.ofLp i‖ ^ 2) t :=
      (memLp_stepFun c.ofLp).coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht, norm_sq_stepFun]
    have hsq : ‖(memLp_stepFun c.ofLp).toLp (stepFun c.ofLp)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral, PiLp.norm_sq_eq_of_L2, integral_congr_ae hae,
        integral_finsetSum Finset.univ fun i _ ↦
          (integrable_const _).indicator (measurableSet_gridBin i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_indicator_const _ (measurableSet_gridBin i), smul_eq_mul, volume_real_gridBin i]
      field_simp [hk_ne]
    nlinarith [norm_nonneg ((memLp_stepFun c.ofLp).toLp (stepFun c.ofLp)), norm_nonneg c]

/-- Almost-everywhere evaluation of `stepEmbed`. -/
theorem coeFn_stepEmbed {k : ℕ} (hk : 0 < k) (c : EuclideanSpace ℂ (Fin k)) :
    (⇑(stepEmbed hk c) : ℝ → ℂ) =ᵐ[apertureMeasure]
      fun t ↦ ((Real.sqrt k : ℝ) : ℂ) * ∑ i : Fin k, (gridBin k i).indicator (fun _ ↦ c i) t := by
  rw [stepEmbed]; exact (memLp_stepFun c.ofLp).coeFn_toLp

private def binAverageLin {k : ℕ} (_hk : 0 < k) :
    Lp ℂ 2 apertureMeasure →ₗ[ℂ] EuclideanSpace ℂ (Fin k) where
  toFun f := WithLp.toLp 2 fun i ↦ ((Real.sqrt k : ℝ) : ℂ) * ∫ t in gridBin k i, f t
  map_add' f g := by
    have := isProbabilityMeasure_apertureMeasure; ext i; simp only [PiLp.add_apply]
    rw [← mul_add, ← integral_add (integrableOn_gridBin ((Lp.memLp f).integrable one_le_two) i)
      (integrableOn_gridBin ((Lp.memLp g).integrable one_le_two) i)]
    congr 1; refine integral_congr_ae ?_
    rw [← Measure.restrict_restrict_of_subset (gridBin_subset_Icc i)]
    exact ae_restrict_of_ae (Lp.coeFn_add f g)
  map_smul' a f := by
    ext i; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm a, mul_assoc]; congr 1; rw [← integral_const_mul]
    refine integral_congr_ae ?_; rw [← Measure.restrict_restrict_of_subset (gridBin_subset_Icc i)]
    exact (ae_restrict_of_ae (Lp.coeFn_smul a f)).mono fun t ht ↦ by
      rw [ht, Pi.smul_apply, smul_eq_mul]
private lemma inner_stepEmbed_eq_inner_binAverageLin {k : ℕ} (hk : 0 < k)
    (c : EuclideanSpace ℂ (Fin k)) (f : Lp ℂ 2 apertureMeasure) :
    inner ℂ (stepEmbed hk c) f = inner ℂ c (binAverageLin hk f) := by
  have := isProbabilityMeasure_apertureMeasure
  have hf_int : Integrable (f : ℝ → ℂ) apertureMeasure := (Lp.memLp f).integrable one_le_two
  rw [L2.inner_def]
  have hae : (fun t ↦ inner ℂ ((stepEmbed hk c : ℝ → ℂ) t) (f t)) =ᵐ[apertureMeasure]
      fun t ↦ ∑ i : Fin k, (gridBin k i).indicator
        (fun s ↦ ((Real.sqrt k : ℝ) : ℂ) * star (c i) * f s) t := by
    filter_upwards [coeFn_stepEmbed hk c] with t ht
    rw [ht, RCLike.inner_apply, map_mul, Complex.conj_ofReal, map_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : t ∈ gridBin k i
    · simp only [Set.indicator_of_mem hmem, Complex.star_def]; ring
    · simp only [Set.indicator_of_notMem hmem, map_zero, mul_zero]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦
      (hf_int.const_mul _).indicator (measurableSet_gridBin i),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, binAverageLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (measurableSet_gridBin i),
    Measure.restrict_restrict_of_subset (gridBin_subset_Icc i), integral_const_mul]; ring
private lemma norm_binAverageLin_le {k : ℕ} (hk : 0 < k) (f : Lp ℂ 2 apertureMeasure) :
    ‖binAverageLin hk f‖ ≤ ‖f‖ := by
  set c := binAverageLin hk f; have h1 : 0 ≤ ‖f - stepEmbed hk c‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ)] at h1
  have hre : RCLike.re (inner ℂ f (stepEmbed hk c)) = ‖c‖ ^ 2 := by
    rw [← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re, ← RCLike.re_to_complex,
      inner_stepEmbed_eq_inner_binAverageLin hk c f, inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [hre, (stepEmbed hk).norm_map] at h1; nlinarith [norm_nonneg c, norm_nonneg f]
private def binAverage {k : ℕ} (hk : 0 < k) :
    Lp ℂ 2 apertureMeasure →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  (binAverageLin hk).mkContinuous 1 fun f ↦ by simpa using norm_binAverageLin_le hk f
private lemma binAverage_stepEmbed {k : ℕ} (hk : 0 < k) (d : EuclideanSpace ℂ (Fin k)) :
    binAverage hk (stepEmbed hk d) = d := by
  refine ext_inner_left ℂ fun c ↦ ?_
  change inner ℂ c (binAverageLin hk (stepEmbed hk d)) = inner ℂ c d
  rw [← inner_stepEmbed_eq_inner_binAverageLin hk c (stepEmbed hk d), (stepEmbed hk).inner_map_map]

/-- Piecewise-constant integral operator on `Lp ℂ 2 apertureMeasure` associated to an `M × N`
matrix `K`, scaled by `(NM)^{-1/2}` so that its operator norm equals `σ_max(K) / √(NM)`. -/
def stepKernelOp {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (K : Matrix (Fin M) (Fin N) ℂ) :
    Lp ℂ 2 apertureMeasure →L[ℂ] Lp ℂ 2 apertureMeasure :=
  ((1 / Real.sqrt ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) •
    ((stepEmbed hM).toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin K).toContinuousLinearMap.comp (binAverage hN)))

/-- The operator norm of `stepKernelOp hN hM K` equals `discreteSpectralNorm K / √(N * M)`. -/
theorem norm_stepKernelOp_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (K : Matrix (Fin M) (Fin N) ℂ) :
    ‖stepKernelOp hN hM K‖ = discreteSpectralNorm K / Real.sqrt ((N : ℝ) * (M : ℝ)) := by
  have hNM_pos : 0 < Real.sqrt ((N : ℝ) * (M : ℝ)) := by positivity
  set L := (Matrix.toEuclideanLin K).toContinuousLinearMap
  have hnorm_at : ∀ f : Lp ℂ 2 apertureMeasure,
      ‖stepKernelOp hN hM K f‖ = ‖L (binAverage hN f)‖ / Real.sqrt ((N : ℝ) * (M : ℝ)) := fun f ↦ by
    rw [stepKernelOp, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg zero_le_one hNM_pos.le),
      LinearIsometry.coe_toContinuousLinearMap, (stepEmbed hM).norm_map]; ring
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
      (discreteSpectralNorm_nonneg K) hNM_pos.le) fun f ↦ ?_) ?_
  · rw [hnorm_at f, discreteSpectralNorm_def, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hNM_pos.le)
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_binAverageLin_le hN f) (norm_nonneg _))
  · rw [div_le_iff₀ hNM_pos, discreteSpectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg (norm_nonneg _) hNM_pos.le) fun c ↦ ?_
    have hbd := (stepKernelOp hN hM K).le_opNorm (stepEmbed hN c)
    rw [hnorm_at, binAverage_stepEmbed hN c, (stepEmbed hN).norm_map, div_le_iff₀ hNM_pos] at hbd
    linarith

/-- The squared operator norm of `stepKernelOp hN hM K` equals `discreteEigenbound K`. -/
theorem norm_stepKernelOp_sq_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (K : Matrix (Fin M) (Fin N) ℂ) :
    ‖stepKernelOp hN hM K‖ ^ 2 = discreteEigenbound K := by
  rw [norm_stepKernelOp_eq, discreteEigenbound_def, div_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg M))]

/-- Almost-everywhere evaluation of `stepKernelOp`. -/
theorem coeFn_stepKernelOp {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (K : Matrix (Fin M) (Fin N) ℂ)
    (f : Lp ℂ 2 apertureMeasure) :
    (⇑(stepKernelOp hN hM K f) : ℝ → ℂ) =ᵐ[apertureMeasure]
      fun s ↦ ∑ m : Fin M, (gridBin M m).indicator
        (fun _ ↦ ∑ n : Fin N, K m n * ∫ t in gridBin N n, f t) s := by
  set y := (Matrix.toEuclideanLin K).toContinuousLinearMap (binAverage hN f)
  set α : ℂ := ((1 / Real.sqrt ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ)
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne'
  have hscale : α * ((Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ) = 1 := by
    dsimp only [α]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.sqrt_mul (Nat.cast_nonneg N)]
    exact_mod_cast (by field_simp [hsN, hsM] :
      1 / (Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) = 1)
  filter_upwards [Lp.coeFn_smul α (stepEmbed hM y), coeFn_stepEmbed hM y] with s hs1 hs2
  change (⇑(α • stepEmbed hM y) : ℝ → ℂ) s = _
  rw [hs1, Pi.smul_apply, smul_eq_mul, hs2, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : s ∈ gridBin M m
  · simp only [Set.indicator_of_mem hm]
    have hy : y m = ∑ n : Fin N, K m n * (((Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∫ t in gridBin N n, f t) := by
      change (K *ᵥ (binAverageLin hN f).ofLp) m = _; simp [Matrix.mulVec, dotProduct, binAverageLin]
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc _ = (α * ((Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            (K m n * ∫ t in gridBin N n, f t) := by ring
      _ = K m n * ∫ t in gridBin N n, f t := by rw [hscale, one_mul]
  · simp only [Set.indicator_of_notMem hm, mul_zero]

private lemma norm_exp_I_sub_exp_I_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hfac : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, norm_exp_I_ofReal, one_mul]; set δ := θ₁ - θ₂
  have hsq : ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ ^ 2 ≤ |δ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero,
      show Complex.I * (δ : ℂ) = (δ : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hc : Real.cos δ = 1 - 2 * (Real.sin (δ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (δ / 2); rw [show 2 * (δ / 2) = δ by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (δ / 2)]
    have hsin_sq : (Real.sin (δ / 2)) ^ 2 ≤ (δ / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := δ / 2)) 2
    rw [sq_abs]; nlinarith [Real.sin_sq_add_cos_sq δ]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (δ : ℂ)) - 1), abs_nonneg δ]

private lemma norm_bilinear_sub_exp_le {N M : ℕ} (hN : 0 < N) {NF s t : ℝ} {n : Fin N} {m : Fin M}
    {u : Fin N → ℝ} {v : Fin M → ℝ} (hm : s ∈ gridBin M m) (ht : t ∈ gridBin N n)
    (hun : u n ∈ Set.Icc (-1 / 2 + (n : ℝ) / (N : ℝ)) (-1 / 2 + ((n : ℝ) + 1) / (N : ℝ)))
    (hvm : v m ∈ Set.Icc (-1 / 2 + (m : ℝ) / (M : ℝ)) (-1 / 2 + ((m : ℝ) + 1) / (M : ℝ))) :
    ‖bilinearKernelMatrix NF u v m n -
        Complex.exp (Complex.I * ((2 * Real.pi * NF * s * t : ℝ) : ℂ))‖ ≤
      Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  rw [bilinearKernelMatrix_apply]
  have hs_abs : |s| ≤ 1 / 2 := by
    have hs := gridBin_subset_Icc m hm; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn1 : ((n : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]; exact_mod_cast Nat.succ_le_of_lt n.isLt
  have hun_abs : |u n| ≤ 1 / 2 := abs_le.mpr
    ⟨by linarith [hun.1, div_nonneg (Nat.cast_nonneg (n : ℕ)) hN_pos.le], by linarith [hun.2]⟩
  rw [gridBin_def] at hm ht
  have hdu : |u n - t| ≤ 1 / (N : ℝ) := by
    have : ((n : ℝ) + 1) / (N : ℝ) - (n : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    exact abs_le.mpr ⟨by linarith [hun.1, ht.2], by linarith [hun.2, ht.1]⟩
  have hdv : |v m - s| ≤ 1 / (M : ℝ) := by
    have : ((m : ℝ) + 1) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
    exact abs_le.mpr ⟨by linarith [hvm.1, hm.2], by linarith [hvm.2, hm.1]⟩
  have hprod : |u n * v m - s * t| ≤ (1 / 2) * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
    rw [show u n * v m - s * t = u n * (v m - s) + s * (u n - t) by ring]
    calc _ ≤ |u n| * |v m - s| + |s| * |u n - t| := by
          simpa [abs_mul] using abs_add_le (u n * (v m - s)) (s * (u n - t))
      _ ≤ (1 / 2) * (1 / (M : ℝ)) + (1 / 2) * (1 / (N : ℝ)) := by gcongr
      _ = (1 / 2) * (1 / (N : ℝ) + 1 / (M : ℝ)) := by ring
  have hfac : |2 * Real.pi * NF * u n * v m - 2 * Real.pi * NF * s * t| =
      2 * Real.pi * |NF| * |u n * v m - s * t| := by
    rw [show 2 * Real.pi * NF * u n * v m - 2 * Real.pi * NF * s * t =
      (2 * Real.pi * NF) * (u n * v m - s * t) by ring, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  calc _ ≤ 2 * Real.pi * |NF| * |u n * v m - s * t| :=
        hfac ▸ norm_exp_I_sub_exp_I_le _ _
    _ ≤ 2 * Real.pi * |NF| * ((1 / 2) * (1 / (N : ℝ) + 1 / (M : ℝ))) := by gcongr
    _ = Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ)) := by ring

private lemma norm_stepKernelOp_sub_finiteFourierKernelOp_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (NF : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ)
    (hu : ∀ n : Fin N,
      u n ∈ Set.Icc (-1 / 2 + (n : ℝ) / (N : ℝ)) (-1 / 2 + ((n : ℝ) + 1) / (N : ℝ)))
    (hv : ∀ m : Fin M,
      v m ∈ Set.Icc (-1 / 2 + (m : ℝ) / (M : ℝ)) (-1 / 2 + ((m : ℝ) + 1) / (M : ℝ))) :
    ‖stepKernelOp hN hM (bilinearKernelMatrix NF u v) -
        MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF)‖ ≤
      Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  have := isProbabilityMeasure_apertureMeasure
  set E : ℝ := Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ))
  have hE_nn : 0 ≤ E := by positivity
  set K := bilinearKernelMatrix NF u v
  set T := MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF)
  refine ContinuousLinearMap.opNorm_le_bound _ hE_nn fun f ↦ ?_
  have hf_int : Integrable (f : ℝ → ℂ) apertureMeasure := (Lp.memLp f).integrable one_le_two
  have hpt : ∀ᵐ s : ℝ ∂apertureMeasure, ‖((stepKernelOp hN hM K - T) f : ℝ → ℂ) s‖ ≤ E * ‖f‖ := by
    filter_upwards [Lp.coeFn_sub (stepKernelOp hN hM K f) (T f), coeFn_stepKernelOp hN hM K f,
      MeasureTheory.coeFn_finiteFourierKernelOp (2 * Real.pi * NF) f,
      ae_mem_iUnion_gridBin hM] with s hsub hstep hT hsM
    rcases Set.mem_iUnion.mp hsM with ⟨m, hm⟩
    have hT_int' : Integrable
        (fun t ↦ Complex.exp (Complex.I * ((2 * Real.pi * NF * s * t : ℝ) : ℂ)) * f t)
        apertureMeasure :=
      hf_int.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun _ ↦ by rw [norm_exp_I_ofReal])
    have hdiff : ((stepKernelOp hN hM K - T) f : ℝ → ℂ) s =
        ∑ n : Fin N, ∫ t in gridBin N n,
          (K m n - Complex.exp (Complex.I * ((2 * Real.pi * NF * s * t : ℝ) : ℂ))) * f t := by
      have hsub' : ((stepKernelOp hN hM K - T) f) = stepKernelOp hN hM K f - T f := rfl
      rw [hsub', hsub, Pi.sub_apply, hstep, sum_indicator_gridBin_of_mem _ hm, hT,
        integral_aperture_eq_sum_gridBin hT_int' hN, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← integral_const_mul, ← integral_sub (integrableOn_gridBin (hf_int.const_mul _) n)
        (integrableOn_gridBin hT_int' n)]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    have hnorm_sum : ‖((stepKernelOp hN hM K - T) f : ℝ → ℂ) s‖ ≤
        ∑ n : Fin N, ∫ t in gridBin N n, E * ‖f t‖ := by
      rw [hdiff]
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ ↦
        (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on ?_
          (integrableOn_gridBin (hf_int.norm.const_mul E) n) (measurableSet_gridBin n) fun t ht ↦ ?_
      · refine integrableOn_gridBin ((hf_int.norm.const_mul 2).mono ?_ (.of_forall fun t ↦ ?_)) n
        · exact ((Continuous.aestronglyMeasurable (by fun_prop : Continuous fun t : ℝ ↦
            K m n - Complex.exp (Complex.I * ((2 * Real.pi * NF * s * t : ℝ) : ℂ)))).mul
            (Lp.aestronglyMeasurable f)).norm
        · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), norm_mul]
          gcongr; dsimp only [K]
          exact (norm_sub_le _ _).trans_eq (by
            rw [bilinearKernelMatrix_apply, norm_exp_I_ofReal, norm_exp_I_ofReal]; norm_num)
      · rw [norm_mul]; gcongr; exact norm_bilinear_sub_exp_le hN hm ht (hu n) (hv m)
    rw [← integral_aperture_eq_sum_gridBin (hf_int.norm.const_mul E) hN,
      integral_const_mul] at hnorm_sum
    exact hnorm_sum.trans (mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm f) hE_nn)
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hE_nn (norm_nonneg f)) ?_
  calc eLpNorm ((stepKernelOp hN hM K - T) f) 2 apertureMeasure
      ≤ eLpNorm (fun _ : ℝ ↦ E * ‖f‖) 2 apertureMeasure :=
        eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hpt.mono fun _ hs ↦ by
          simpa [Real.norm_of_nonneg (mul_nonneg hE_nn (norm_nonneg f))] using hs)
    _ = ENNReal.ofReal (E * ‖f‖) := by
        rw [eLpNorm_const (E * ‖f‖) two_ne_zero (NeZero.ne _), Measure.restrict_apply_univ,
          Real.volume_Icc]
        norm_num [Real.eNorm_eq_ofReal (mul_nonneg hE_nn (norm_nonneg f))]

/-- **General discrete-to-continuous eigenbound error (`supplementary.tex:366-374`)**: for any
`N, M ≥ 1` and grid nodes `u_n ∈ [-1/2 + n/N, -1/2 + (n+1)/N]` and
`v_m ∈ [-1/2 + m/M, -1/2 + (m+1)/M]`,
`|discreteEigenbound (bilinearKernelMatrix NF u v) - eigenboundCont NF| ≤
2π |NF| (1 / N + 1 / M)`. -/
theorem abs_discreteEigenbound_bilinear_sub_eigenboundCont_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (NF : ℝ) (u : Fin N → ℝ) (v : Fin M → ℝ)
    (hu : ∀ n : Fin N,
      u n ∈ Set.Icc (-1 / 2 + (n : ℝ) / (N : ℝ)) (-1 / 2 + ((n : ℝ) + 1) / (N : ℝ)))
    (hv : ∀ m : Fin M,
      v m ∈ Set.Icc (-1 / 2 + (m : ℝ) / (M : ℝ)) (-1 / 2 + ((m : ℝ) + 1) / (M : ℝ))) :
    |discreteEigenbound (bilinearKernelMatrix NF u v) - eigenboundCont NF| ≤
      2 * Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  set S := stepKernelOp hN hM (bilinearKernelMatrix NF u v)
  set T := MeasureTheory.finiteFourierKernelOp (2 * Real.pi * NF)
  have hS_sq : ‖S‖ ^ 2 = discreteEigenbound (bilinearKernelMatrix NF u v) :=
    norm_stepKernelOp_sq_eq hN hM _
  have hS_le : ‖S‖ ≤ 1 := by
    have : ‖S‖ ^ 2 ≤ 1 := hS_sq ▸ discreteEigenbound_le_one _ fun _ _ ↦ by
      rw [bilinearKernelMatrix_apply, norm_exp_I_ofReal]
    nlinarith [norm_nonneg S]
  have hT_le : ‖T‖ ≤ 1 := MeasureTheory.norm_finiteFourierKernelOp_le_one _
  have hdiff := (abs_norm_sub_norm_le S T).trans
    (norm_stepKernelOp_sub_finiteFourierKernelOp_le hN hM NF u v hu hv)
  rw [← hS_sq, eigenboundCont_def,
    show ‖S‖ ^ 2 - ‖T‖ ^ 2 = (‖S‖ - ‖T‖) * (‖S‖ + ‖T‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg S) (norm_nonneg T))]
  calc |‖S‖ - ‖T‖| * (‖S‖ + ‖T‖)
      ≤ (Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ))) * 2 := by gcongr; linarith
    _ = 2 * Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ)) := by ring

private lemma uniformGridNode_one_mem_bin {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    uniformGridNode 1 k i ∈
      Set.Icc (-1 / 2 + (i : ℝ) / (k : ℝ)) (-1 / 2 + ((i : ℝ) + 1) / (k : ℝ)) := by
  rw [uniformGridNode_eq_of_two_le hk, mul_one]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hi_le : (i : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((i : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt i.isLt)
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
  have hlo : (i : ℝ) / (k : ℝ) ≤ (i : ℝ) / ((k : ℝ) - 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg (i : ℕ)) hk1_pos (by linarith)
  have hdiff : (i : ℝ) / ((k : ℝ) - 1) - (i : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [show (i : ℝ) / ((k : ℝ) - 1) - (i : ℝ) / (k : ℝ) =
      (i : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) by field_simp [hk_pos.ne', hk1_pos.ne']; ring,
      div_le_div_iff₀ (mul_pos hk_pos hk1_pos) hk_pos]; nlinarith
  have hsplit : ((i : ℝ) + 1) / (k : ℝ) = (i : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by ring
  exact ⟨by linarith, by linarith⟩

/-- **Uniform-grid discrete-to-continuous eigenbound error (`supplementary.tex:366-374`)**:
for any `N, M ≥ 2` and any `NF : ℝ`,
`|discreteEigenbound (bilinearKernelMatrix NF (uniformGridNode 1 N) (uniformGridNode 1 M)) -
eigenboundCont NF| ≤ 2π |NF| (1 / N + 1 / M)`. -/
theorem abs_discreteEigenbound_bilinear_uniformGrid_sub_eigenboundCont_le {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (NF : ℝ) :
    |discreteEigenbound (bilinearKernelMatrix NF (uniformGridNode 1 N) (uniformGridNode 1 M)) -
        eigenboundCont NF| ≤
      2 * Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ)) :=
  abs_discreteEigenbound_bilinear_sub_eigenboundCont_le (by omega) (by omega) NF _ _
    (uniformGridNode_one_mem_bin hN) (uniformGridNode_one_mem_bin hM)

/-- **Uniform-grid discrete Fresnel channel eigenbound error**: for any physical link
`L : LinearApertureLink` and uniform linear arrays with `N, M ≥ 2` elements,
`|discreteEigenbound (fresnelChannelMatrix L (uniformGridNode L.txApertureLen N)
(uniformGridNode L.rxApertureLen M)) - eigenboundCont (fresnelNumber L)| ≤
2π N_F (1 / N + 1 / M)`. -/
theorem abs_discreteEigenbound_fresnel_uniformGrid_sub_eigenboundCont_le
    (L : LinearApertureLink) {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    |discreteEigenbound (fresnelChannelMatrix L (uniformGridNode L.txApertureLen N)
          (uniformGridNode L.rxApertureLen M)) -
        eigenboundCont (fresnelNumber L)| ≤
      2 * Real.pi * fresnelNumber L * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  rw [discreteEigenbound_fresnel_eq_bilinear]
  have hscale : ∀ {ℓ : ℝ} {k : ℕ}, ℓ ≠ 0 → 2 ≤ k →
      (fun i : Fin k ↦ uniformGridNode ℓ k i / ℓ) = uniformGridNode 1 k := fun hℓ hk ↦ by
    ext i; rw [uniformGridNode_eq_of_two_le hk, uniformGridNode_eq_of_two_le hk, mul_one,
      mul_div_cancel_right₀ _ hℓ]
  rw [hscale L.txApertureLen_ne_zero hN, hscale L.rxApertureLen_ne_zero hM]
  simpa [abs_of_pos (fresnelNumber_pos L)] using
    abs_discreteEigenbound_bilinear_uniformGrid_sub_eigenboundCont_le hN hM (fresnelNumber L)

/-- **Combined discrete Theorem 4(ii) eigenbound asymptotic (`supplementary.tex:370-374`)**:
there exists `C > 0` such that for all `2 / π ≤ NF` and `N, M ≥ 2`,
`|NF * discreteEigenbound (bilinearKernelMatrix NF (uniformGridNode 1 N) (uniformGridNode 1 M)) - 1|
≤ C √NF e^{-π NF} + 2π NF^2 (1 / N + 1 / M)`. -/
theorem exists_abs_fresnelNumber_mul_discreteEigenbound_sub_one_le :
    ∃ C > 0, ∀ {NF : ℝ}, 2 / Real.pi ≤ NF → ∀ {N M : ℕ}, 2 ≤ N → 2 ≤ M →
      |NF * discreteEigenbound (bilinearKernelMatrix NF
            (uniformGridNode 1 N) (uniformGridNode 1 M)) - 1| ≤
        C * Real.sqrt NF * Real.exp (-Real.pi * NF) +
          2 * Real.pi * NF ^ 2 * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := eigenboundCont_asymptotic
  refine ⟨C, hC_pos, fun {NF} hNF {N M} hN hM ↦ ?_⟩
  have hNF_pos : 0 < NF := lt_of_lt_of_le (by positivity) hNF
  set Gd := discreteEigenbound (bilinearKernelMatrix NF (uniformGridNode 1 N) (uniformGridNode 1 M))
  have hdisc := abs_discreteEigenbound_bilinear_uniformGrid_sub_eigenboundCont_le hN hM NF
  have hcont := hC hNF
  rw [show NF * Gd - 1 = (NF * eigenboundCont NF - 1) + NF * (Gd - eigenboundCont NF) by ring]
  calc _ ≤ |NF * eigenboundCont NF - 1| + NF * |Gd - eigenboundCont NF| := by
        simpa [abs_mul, abs_of_pos hNF_pos] using
          abs_add_le (NF * eigenboundCont NF - 1) (NF * (Gd - eigenboundCont NF))
    _ ≤ C * Real.sqrt NF * Real.exp (-Real.pi * NF) +
          NF * (2 * Real.pi * |NF| * (1 / (N : ℝ) + 1 / (M : ℝ))) := by gcongr
    _ = C * Real.sqrt NF * Real.exp (-Real.pi * NF) +
          2 * Real.pi * NF ^ 2 * (1 / (N : ℝ) + 1 / (M : ℝ)) := by rw [abs_of_pos hNF_pos]; ring

/-! ### Part 4: Non-Vacuity Witness on the 30 GHz Benchmark Link -/

/-- Non-vacuity witness on `benchmarkLink30GHz` (`NF = 128/125 > 2/π`): the continuous eigenbound
satisfies `eigenboundCont (fresnelNumber benchmarkLink30GHz) ≤ 125 / 128`, and the discrete Fresnel
eigenbound for `N, M ≥ 2` uniform arrays lies within `2π (128/125) (1/N + 1/M)` of it. -/
theorem benchmarkLink30GHz_eigenbound_witness {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    2 / Real.pi ≤ fresnelNumber benchmarkLink30GHz ∧
      eigenboundCont (fresnelNumber benchmarkLink30GHz) ≤ 125 / 128 ∧
      |discreteEigenbound (fresnelChannelMatrix benchmarkLink30GHz
            (uniformGridNode benchmarkLink30GHz.txApertureLen N)
            (uniformGridNode benchmarkLink30GHz.rxApertureLen M)) -
          eigenboundCont (fresnelNumber benchmarkLink30GHz)| ≤
        2 * Real.pi * (128 / 125 : ℝ) * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  have hNF : fresnelNumber benchmarkLink30GHz = 128 / 125 := benchmarkLink30GHz_fresnelNumber
  refine ⟨by rw [hNF, div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three], ?_,
    by simpa [hNF] using
      abs_discreteEigenbound_fresnel_uniformGrid_sub_eigenboundCont_le benchmarkLink30GHz hN hM⟩
  have hinv := eigenboundCont_le_inv (fresnelNumber_pos benchmarkLink30GHz)
  rw [hNF] at hinv; norm_num at hinv; rwa [hNF]

end Papers.arxiv_2606_28454

end
