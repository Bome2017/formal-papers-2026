module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_14947.KernelGains
public import Papers.arxiv_2609_14947.ShiftInvertibility

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Displacement Backstepping, Trolley Traces, and Augmented Norm Equivalence

Formalizes Section 3.3 (`sec:displacement`: `eq:bridge`, `lem:trace`, `eq:trolley`, `eq:tracefwd`,
`eq:normequiv`) of the heavy-chain paper: displacement and shifted Riemann lifts
(`dispRiemannLift`, `shiftedStatePair`, `dispBackstepPair`, `targetShiftedPair`), trolley
functionals (`trolleyI1`, `trolleyI2`, `trolleyJ1`, `trolleyJ2`, `trolleyPsi`, `trolleyOmega`,
`trolley_eq_targetDispFromRiemann`), Bessel spectral basis and `augmentedBackstepEquiv`
(`besselEigenChainState`, `dense_span_besselEigenChain`, `augmentedBackstepOp`,
`chainVToL2_augmentedBackstepOp`, `impulseWeightedOp_augmentedBackstepOp`), and Lemma `lem:trace`
with norm equivalence (`trolleyPsi_le`, `chainVTrace_le_targetNorm`, `augmented_norm_equiv`,
`norm_equiv_targetState`).

## Source correspondence

- `\label{eq:riemanndisp}`, `\label{eq:transfdisp}`, `\label{eq:psiomegadef}`,
  `\label{eq:bridge}`: `dispRiemannLift`, `shiftedStatePair`, `dispBackstepPair`,
  `targetShiftedPair`.
- `\label{eq:PsiOmega}`, `\label{eq:Idef}`, `\label{eq:trolley}`: `trolleyI1`, `trolleyI2`,
  `trolleyJ1`, `trolleyJ2`, `trolleyPsi`, `trolleyOmega`, `trolley_eq_targetDispFromRiemann`.
- `\label{lem:trace}`, `\label{eq:tracefwd}`, `\label{eq:normequiv}`: `trolleyPsi_le`,
  `chainVTrace_le_targetNorm`, `augmented_norm_equiv`, `norm_equiv_targetState`.

## Formalization notes
None. -/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval

namespace Papers.arxiv_2609_14947

/-! ### Helper clamping, API bridge, and measure-a.e. lemmas -/

private lemma poincareIntegralVal_eq (f : ℝ → ℝ) (x : ℝ) :
    poincareIntegralVal f x = ∫ s in Set.Ioc x 1, f s / √s := rfl
private lemma impulseWeightedVal_eq (g : ℝ → ℝ) (x : ℝ) :
    impulseWeightedVal g x = if 0 < x then (1 / √x) * ∫ s in Set.Ioo 0 x, g s else 0 := rfl
private lemma riemannXiBarXhPointwise_eq (xh ux ut : ℝ) :
    riemannXiBarXhPointwise xh ux ut = √xh / 2 * (ux + ut) := rfl
private lemma riemannEtaBarXhPointwise_eq (xh ux ut : ℝ) :
    riemannEtaBarXhPointwise xh ux ut = √xh / 2 * (ux - ut) := rfl

private def clampIccBcf {b : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) b)) : ℝ →ᵇ ℝ where
  toFun x := f (Set.projIcc 0 b hb x)
  continuous_toFun := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun x ↦ (Set.projIcc 0 b hb x).2
  map_bounded' := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.abs; refine ⟨2 * max M 0, fun x y ↦ ?_⟩
    have hx := (hM ⟨_, (Set.projIcc 0 b hb x).2, rfl⟩).trans (le_max_left M 0)
    have hy := (hM ⟨_, (Set.projIcc 0 b hb y).2, rfl⟩).trans (le_max_left M 0)
    rw [Real.dist_eq]; linarith [abs_sub (f (Set.projIcc 0 b hb x)) (f (Set.projIcc 0 b hb y))]

private lemma clampIccBcf_ae_eq {b : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) b)) :
    (BoundedContinuousFunction.toLp 2 (volume.restrict (Set.Ioo (0 : ℝ) b)) ℝ
      (clampIccBcf hb f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) b)] f := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2)
    (μ := volume.restrict (Set.Ioo (0 : ℝ) b)) (𝕜 := ℝ) (clampIccBcf hb f hf),
    ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe]; exact congrArg f (congrArg Subtype.val (Set.projIcc_of_mem hb
    (Set.Ioo_subset_Icc_self hx)))

private def oneL2 : L2Chain :=
  BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ (1 : ℝ))

private lemma oneL2_ae : (oneL2 : ℝ → ℝ) =ᵐ[μ01] fun _ ↦ 1 := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ01) (𝕜 := ℝ)
    (BoundedContinuousFunction.const ℝ (1 : ℝ))] with x hx
  rw [oneL2, hx, BoundedContinuousFunction.const_apply]

private lemma ae_mem_Ioo_μ01 : ∀ᵐ x ∂μ01, x ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo
private lemma ae_mem_Ioo_μ02 : ∀ᵐ xh ∂μ02, xh ∈ Set.Ioo (0 : ℝ) 2 :=
  ae_restrict_mem measurableSet_Ioo

private lemma chainVEquiv_symm_grad_trace (c₀ : ℝ) (hc₀ : 0 < c₀) (f : L2Chain) (a : ℝ) :
    let u := (chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (f, √c₀ * a))
    chainVGrad c₀ hc₀ u = f ∧ chainVTrace c₀ hc₀ u = a := by
  intro u; have happ := (shiftB0Equiv c₀ hc₀).apply_symm_apply
    (WithLp.toLp 2 (WithLp.toLp 2 (f, (0 : L2Chain)), √c₀ * a))
  exact ⟨by simpa [shiftB0Equiv_apply] using congrArg (fun w : ShiftSpace ↦ w.fst.fst) happ,
    mul_left_cancel₀ (Real.sqrt_pos.mpr hc₀).ne'
      (by simpa [shiftB0Equiv_apply] using congrArg (fun w : ShiftSpace ↦ w.snd) happ)⟩

/-! ### Section 1: Displacement and Shifted Riemann Lifts (`eq:bridge`, `eq:transfdisp`) -/

section DisplacementLifts

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Displacement Riemann lift \eqref{eq:riemanndisp}: maps `(u, u_t) : ChainStateSpace c₀ hc₀` to
`(ξ̄_d, η̄_d) = riemannL2Equiv (impulseWeightedOp u_t, chainVToL2 u)`. -/
@[expose] def dispRiemannLift : ChainStateSpace c₀ hc₀ →L[ℝ] L2RiemannPair :=
  riemannL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ L2Chain L2Chain).symm.toContinuousLinearMap.comp
      ((impulseWeightedOp.comp (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain)).prod
        ((chainVToL2 c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain))))

@[simp] theorem dispRiemannLift_apply (z : ChainStateSpace c₀ hc₀) : dispRiemannLift c₀ hc₀ z =
    riemannL2Equiv (WithLp.toLp 2 (impulseWeightedOp z.snd, chainVToL2 c₀ hc₀ z.fst)) := rfl

/-- Shifted state pair `(√x u_x + λ w, u_t + λ u)` of \eqref{eq:bridge} and Lemma
`lem:shift`. -/
@[expose] def shiftedStatePair (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →L[ℝ] WithLp 2 (L2Chain × L2Chain) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L2Chain L2Chain).symm.toContinuousLinearMap.comp
    (((chainVGrad c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain) +
        lam • impulseWeightedOp.comp (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain)).prod
      (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain +
        lam • (chainVToL2 c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain)))

@[simp] theorem shiftedStatePair_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    shiftedStatePair c₀ hc₀ lam z = WithLp.toLp 2
      (chainVGrad c₀ hc₀ z.fst + lam • impulseWeightedOp z.snd,
       z.snd + lam • chainVToL2 c₀ hc₀ z.fst) := rfl

/-- Target displacement pair `(ω, ψ)` of \eqref{eq:psiomegadef}: undoes `riemannL2Equiv` after
applying `backstepTransform lam` to `dispRiemannLift c₀ hc₀ z`. -/
@[expose] def dispBackstepPair (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →L[ℝ] WithLp 2 (L2Chain × L2Chain) :=
  (riemannL2Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((backstepTransform lam).comp (dispRiemannLift c₀ hc₀))

@[simp] theorem dispBackstepPair_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    dispBackstepPair c₀ hc₀ lam z =
      riemannL2Equiv.symm (backstepTransform lam (dispRiemannLift c₀ hc₀ z)) := rfl

/-- Target shifted pair `(ω_t + λ ω, ψ_t + λ ψ) = (√x ψ_x, ψ_t + λ ψ)` of
\eqref{eq:bridge}. -/
@[expose] def targetShiftedPair (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →L[ℝ] WithLp 2 (L2Chain × L2Chain) :=
  (riemannL2Equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((backstepTransform lam).comp (riemannL2Equiv.toContinuousLinearEquiv.toContinuousLinearMap))
    |>.comp (shiftedStatePair c₀ hc₀ lam)

@[simp] theorem targetShiftedPair_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    targetShiftedPair c₀ hc₀ lam z = riemannL2Equiv.symm
      (backstepTransform lam (riemannL2Equiv (shiftedStatePair c₀ hc₀ lam z))) := rfl

theorem shiftBLamOp_eq_shiftedStatePair (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    shiftBLamOp c₀ hc₀ lam z =
      WithLp.toLp 2 (shiftedStatePair c₀ hc₀ lam z, √c₀ * chainVTrace c₀ hc₀ z.fst) := by
  rw [shiftBLamOp_apply, shiftedStatePair_apply]

theorem norm_sq_shiftBLamOp_eq (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 =
      ‖shiftedStatePair c₀ hc₀ lam z‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  rw [shiftBLamOp_eq_shiftedStatePair, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.sq_sqrt hc₀.le, mul_pow]

theorem norm_targetShiftedPair_le (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    ‖targetShiftedPair c₀ hc₀ lam z‖ ≤
      ‖backstepTransform lam‖ * ‖shiftedStatePair c₀ hc₀ lam z‖ := by
  rw [targetShiftedPair_apply, riemannL2Equiv.symm.norm_map,
    ← riemannL2Equiv.norm_map (shiftedStatePair c₀ hc₀ lam z)]
  exact ContinuousLinearMap.le_opNorm _ _

theorem norm_shiftedStatePair_le_target (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    ‖shiftedStatePair c₀ hc₀ lam z‖ ≤
      ‖backstepTransform (-lam)‖ * ‖targetShiftedPair c₀ hc₀ lam z‖ := by
  have heq : riemannL2Equiv (shiftedStatePair c₀ hc₀ lam z) =
      backstepTransform (-lam) (riemannL2Equiv (targetShiftedPair c₀ hc₀ lam z)) := by
    rw [targetShiftedPair_apply, riemannL2Equiv.apply_symm_apply,
      ← ContinuousLinearMap.comp_apply, backstepTransform_neg_comp, one_apply_eq_self]
  rw [← riemannL2Equiv.norm_map (shiftedStatePair c₀ hc₀ lam z), heq,
    ← riemannL2Equiv.norm_map (targetShiftedPair c₀ hc₀ lam z)]
  exact ContinuousLinearMap.le_opNorm _ _

end DisplacementLifts

/-! ### Section 2: Trolley Functionals `I₁, I₂, J₁, J₂, Ψ, Ω` (`eq:PsiOmega`, `eq:Idef`) -/

section TrolleyFunctionals

private lemma continuousOn_kernel_at_two {K sk : ℝ → ℝ → ℝ} (lam : ℝ)
    (hsk : ContDiff ℝ 1 (Function.uncurry sk))
    (hK : ∀ yh, 0 ≤ yh → K 2 yh = √(yh / 2) / 2 * sk (lam * 2) (yh / 2)) :
    ContinuousOn (K 2) (Set.Icc (0 : ℝ) 2) :=
  (((Real.continuous_sqrt.comp (continuous_id.div_const 2)).div_const 2).mul (hsk.continuous.comp
    (continuous_const.prodMk (continuous_id.div_const 2)))).continuousOn.congr fun yh hyh ↦
    hK yh hyh.1

private lemma kernel_at_two_repr (lam : ℝ) {yh : ℝ} (hyh : 0 ≤ yh) :
    kernelXX lam 2 yh = √(yh / 2) / 2 * scaledKXX (lam * 2) (yh / 2) ∧
    kernelXY lam 2 yh = √(yh / 2) / 2 * scaledKXY (lam * 2) (yh / 2) ∧
    kernelYX lam 2 yh = √(yh / 2) / 2 * scaledKYX (lam * 2) (yh / 2) ∧
    kernelYY lam 2 yh = √(yh / 2) / 2 * scaledKYY (lam * 2) (yh / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change (if 0 < (2 : ℝ) ∧ 0 ≤ yh then _ else 0) = _; exact ite_eq_left ⟨zero_lt_two, hyh⟩

private def kernelTwoLp (K : ℝ → ℝ → ℝ) (hK : ContinuousOn (K 2) (Set.Icc (0 : ℝ) 2)) :
    L2Riemann := BoundedContinuousFunction.toLp 2 μ02 ℝ (clampIccBcf zero_le_two (K 2) hK)

/-- Trolley kernel functional $I_1(\bar{\xi}, \bar{\eta}) =
\int_0^2 \bigl(K^{\xi\xi}(2, \hat{y})\bar{\xi}(\hat{y}) +
K^{\xi\eta}(2, \hat{y})\bar{\eta}(\hat{y})\bigr)\,d\hat{y}$ of \eqref{eq:Idefa}. -/
def trolleyI1 (lam : ℝ) : L2RiemannPair →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2
    (kernelTwoLp (kernelXX lam) (continuousOn_kernel_at_two lam scaledK_contDiff_one.1
      fun _ hyh ↦ (kernel_at_two_repr lam hyh).1),
     kernelTwoLp (kernelXY lam) (continuousOn_kernel_at_two lam scaledK_contDiff_one.2.1
      fun _ hyh ↦ (kernel_at_two_repr lam hyh).2.1)))

/-- Trolley kernel functional $I_2(\bar{\xi}, \bar{\eta}) =
\int_0^2 \bigl(K^{\eta\xi}(2, \hat{y})\bar{\xi}(\hat{y}) +
K^{\eta\eta}(2, \hat{y})\bar{\eta}(\hat{y})\bigr)\,d\hat{y}$ of \eqref{eq:Idefa}. -/
def trolleyI2 (lam : ℝ) : L2RiemannPair →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2
    (kernelTwoLp (kernelYX lam) (continuousOn_kernel_at_two lam scaledK_contDiff_one.2.2.1
      fun _ hyh ↦ (kernel_at_two_repr lam hyh).2.2.1),
     kernelTwoLp (kernelYY lam) (continuousOn_kernel_at_two lam scaledK_contDiff_one.2.2.2
      fun _ hyh ↦ (kernel_at_two_repr lam hyh).2.2.2)))

private lemma inner_kernelTwoLp_pair {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : ContinuousOn (K₁ 2) (Set.Icc (0 : ℝ) 2))
    (hK₂ : ContinuousOn (K₂ 2) (Set.Icc (0 : ℝ) 2)) (p : L2RiemannPair) :
    innerSL ℝ (WithLp.toLp 2 (kernelTwoLp K₁ hK₁, kernelTwoLp K₂ hK₂)) p =
      ∫ yh in (0 : ℝ)..2, (K₁ 2 yh * (p.fst : ℝ → ℝ) yh + K₂ 2 yh * (p.snd : ℝ → ℝ) yh) := by
  have h1 (K : ℝ → ℝ → ℝ) (hK : ContinuousOn (K 2) (Set.Icc (0 : ℝ) 2)) (g : L2Riemann) :
      ⟪kernelTwoLp K hK, g⟫_ℝ = ∫ yh in (0 : ℝ)..2, K 2 yh * g yh ∧
      IntervalIntegrable (fun yh ↦ K 2 yh * g yh) volume 0 2 := by
    have hae : (fun yh ↦ ⟪(kernelTwoLp K hK : ℝ → ℝ) yh, (g : ℝ → ℝ) yh⟫_ℝ) =ᵐ[μ02]
        fun yh ↦ K 2 yh * (g : ℝ → ℝ) yh := by
      filter_upwards [clampIccBcf_ae_eq zero_le_two (K 2) hK] with yh hyh
      dsimp only [kernelTwoLp]; rw [hyh, RCLike.inner_apply, conj_trivial, mul_comm]
    refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      ((MeasureTheory.L2.integrable_inner (kernelTwoLp K hK) g).congr hae)⟩
    rw [MeasureTheory.L2.inner_def, integral_congr_ae hae,
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [innerSL_apply_apply, WithLp.prod_inner_apply]
  change ⟪kernelTwoLp K₁ hK₁, p.fst⟫_ℝ + ⟪kernelTwoLp K₂ hK₂, p.snd⟫_ℝ = _
  rw [(h1 K₁ hK₁ p.fst).1, (h1 K₂ hK₂ p.snd).1,
    ← intervalIntegral.integral_add (h1 K₁ hK₁ p.fst).2 (h1 K₂ hK₂ p.snd).2]

/-- Integral formula for `trolleyI1` matching \eqref{eq:Idefa}. -/
theorem trolleyI1_apply_eq_integral (lam : ℝ) (p : L2RiemannPair) : trolleyI1 lam p =
    ∫ yh in (0 : ℝ)..2,
      (kernelXX lam 2 yh * (p.fst : ℝ → ℝ) yh + kernelXY lam 2 yh * (p.snd : ℝ → ℝ) yh) :=
  inner_kernelTwoLp_pair _ _ p

/-- Integral formula for `trolleyI2` matching \eqref{eq:Idefa}. -/
theorem trolleyI2_apply_eq_integral (lam : ℝ) (p : L2RiemannPair) : trolleyI2 lam p =
    ∫ yh in (0 : ℝ)..2,
      (kernelYX lam 2 yh * (p.fst : ℝ → ℝ) yh + kernelYY lam 2 yh * (p.snd : ℝ → ℝ) yh) :=
  inner_kernelTwoLp_pair _ _ p

private lemma trolley_riemannL2Equiv_of_ae_aux {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁ : ContinuousOn (K₁ 2) (Set.Icc (0 : ℝ) 2))
    (hK₂ : ContinuousOn (K₂ 2) (Set.Icc (0 : ℝ) 2)) {y_lp v_lp : L2Chain} {w u : ℝ → ℝ}
    (hw : (y_lp : ℝ → ℝ) =ᵐ[μ01] fun x ↦ w (xhCoord x))
    (hu : (v_lp : ℝ → ℝ) =ᵐ[μ01] fun x ↦ u (xhCoord x)) :
    innerSL ℝ (WithLp.toLp 2 (kernelTwoLp K₁ hK₁, kernelTwoLp K₂ hK₂))
        (riemannL2Equiv (WithLp.toLp 2 (y_lp, v_lp))) =
      ∫ yh in (0 : ℝ)..2, K₁ 2 yh * riemannXiBarXhPointwise yh (w yh) (u yh) +
        K₂ 2 yh * riemannEtaBarXhPointwise yh (w yh) (u yh) := by
  rw [inner_kernelTwoLp_pair, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]; refine integral_congr_ae ?_
  filter_upwards [riemannL2Equiv_fst_ae_eq (WithLp.toLp 2 (y_lp, v_lp)),
    riemannL2Equiv_snd_ae_eq (WithLp.toLp 2 (y_lp, v_lp)),
    ae_comp_xFromXh_of_ae_μ01 hw, ae_comp_xFromXh_of_ae_μ01 hu, ae_mem_Ioo_μ02]
    with yh hfst hsnd hyh hvh hmem; dsimp only [WithLp.toLp_fst, WithLp.toLp_snd] at hfst hsnd
  rw [xhCoord_xFromXh hmem.1.le] at hyh hvh; rw [hfst, hsnd, hyh, hvh]

/-- Evaluation of `trolleyI1` on `riemannL2Equiv (y_lp, v_lp)` whenever `(y_lp, v_lp)` agrees
a.e. with `(w ∘ xhCoord, u ∘ xhCoord)` on `(0, 1)`. -/
theorem trolleyI1_riemannL2Equiv_of_ae (lam : ℝ) {y_lp v_lp : L2Chain} {w u : ℝ → ℝ}
    (hw : (y_lp : ℝ → ℝ) =ᵐ[μ01] fun x ↦ w (xhCoord x))
    (hu : (v_lp : ℝ → ℝ) =ᵐ[μ01] fun x ↦ u (xhCoord x)) :
    trolleyI1 lam (riemannL2Equiv (WithLp.toLp 2 (y_lp, v_lp))) = riemannFeedbackI1 lam w u :=
  trolley_riemannL2Equiv_of_ae_aux _ _ hw hu

/-- Evaluation of `trolleyI2` on `riemannL2Equiv (y_lp, v_lp)` whenever `(y_lp, v_lp)` agrees
a.e. with `(w ∘ xhCoord, u ∘ xhCoord)` on `(0, 1)`. -/
theorem trolleyI2_riemannL2Equiv_of_ae (lam : ℝ) {y_lp v_lp : L2Chain} {w u : ℝ → ℝ}
    (hw : (y_lp : ℝ → ℝ) =ᵐ[μ01] fun x ↦ w (xhCoord x))
    (hu : (v_lp : ℝ → ℝ) =ᵐ[μ01] fun x ↦ u (xhCoord x)) :
    trolleyI2 lam (riemannL2Equiv (WithLp.toLp 2 (y_lp, v_lp))) = riemannFeedbackI2 lam w u :=
  trolley_riemannL2Equiv_of_ae_aux _ _ hw hu

private lemma bcf_toLp_ae_comp_xhCoord (y : ℝ →ᵇ ℝ) :
    (BoundedContinuousFunction.toLp 2 μ01 ℝ y : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ y (xFromXh (xhCoord x)) := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ01) (𝕜 := ℝ) y,
    ae_mem_Ioo_μ01] with x hx hm; rw [hx, xFromXh_xhCoord hm.1.le]

/-- Exact evaluation of `trolleyI1` on bounded continuous `(y, v)` in `L2Chain`, matching
`riemannFeedbackI1` in `integral_trueGains_eq_rapidfb`. -/
theorem trolleyI1_riemannL2Equiv_continuous (lam : ℝ) (y v : ℝ →ᵇ ℝ) :
    trolleyI1 lam (riemannL2Equiv (WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ01 ℝ y,
        BoundedContinuousFunction.toLp 2 μ01 ℝ v))) =
      riemannFeedbackI1 lam (fun yh ↦ y (xFromXh yh)) (fun yh ↦ v (xFromXh yh)) :=
  trolleyI1_riemannL2Equiv_of_ae lam (bcf_toLp_ae_comp_xhCoord y) (bcf_toLp_ae_comp_xhCoord v)

/-- Exact evaluation of `trolleyI2` on bounded continuous `(y, v)` in `L2Chain`, matching
`riemannFeedbackI2` in `integral_trueGains_eq_rapidfb`. -/
theorem trolleyI2_riemannL2Equiv_continuous (lam : ℝ) (y v : ℝ →ᵇ ℝ) :
    trolleyI2 lam (riemannL2Equiv (WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ01 ℝ y,
        BoundedContinuousFunction.toLp 2 μ01 ℝ v))) =
      riemannFeedbackI2 lam (fun yh ↦ y (xFromXh yh)) (fun yh ↦ v (xFromXh yh)) :=
  trolleyI2_riemannL2Equiv_of_ae lam (bcf_toLp_ae_comp_xhCoord y) (bcf_toLp_ae_comp_xhCoord v)

/-- Bounded linear integral functional $g \mapsto \int_0^1 g(x)\,dx$ on `L2Chain`. -/
def chainVelIntegral : L2Chain →L[ℝ] ℝ := innerSL ℝ oneL2

@[simp] theorem chainVelIntegral_apply (g : L2Chain) :
    chainVelIntegral g = ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
  rw [chainVelIntegral, innerSL_apply_apply, MeasureTheory.L2.inner_def]; exact integral_congr_ae
    (by filter_upwards [oneL2_ae] with x hx; rw [hx, RCLike.inner_apply, conj_trivial, mul_one])

section StateTrolleyFunctionals

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- Trolley displacement kernel functional $J_1$ of \eqref{eq:Idefb}. -/
@[expose] def trolleyJ1 (lam : ℝ) : ChainStateSpace c₀ hc₀ →L[ℝ] ℝ :=
  (trolleyI1 lam).comp (dispRiemannLift c₀ hc₀)

/-- Trolley displacement kernel functional $J_2$ of \eqref{eq:Idefb}. -/
@[expose] def trolleyJ2 (lam : ℝ) : ChainStateSpace c₀ hc₀ →L[ℝ] ℝ :=
  (trolleyI2 lam).comp (dispRiemannLift c₀ hc₀)

@[simp] theorem trolleyJ1_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    trolleyJ1 c₀ hc₀ lam z = trolleyI1 lam (dispRiemannLift c₀ hc₀ z) := rfl
@[simp] theorem trolleyJ2_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    trolleyJ2 c₀ hc₀ lam z = trolleyI2 lam (dispRiemannLift c₀ hc₀ z) := rfl

/-- Trolley displacement functional $\Psi(u, u_t)$ of \eqref{eq:Psidef} and \eqref{eq:trolley}. -/
@[expose] def trolleyPsi (lam : ℝ) : ChainStateSpace c₀ hc₀ →L[ℝ] ℝ :=
  Real.cosh (2 * lam) • ((chainVTrace c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain)) +
    Real.sinh (2 * lam) • (chainVelIntegral.comp (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain)) +
    (1 / √2) • (Real.exp (-2 * lam) • trolleyJ2 c₀ hc₀ lam -
      Real.exp (2 * lam) • trolleyJ1 c₀ hc₀ lam)

/-- Trolley companion functional $\Omega(u, u_t)$ of \eqref{eq:Omegadef}. -/
@[expose] def trolleyOmega (lam : ℝ) : ChainStateSpace c₀ hc₀ →L[ℝ] ℝ :=
  Real.sinh (2 * lam) • ((chainVTrace c₀ hc₀).comp (WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain)) +
    Real.cosh (2 * lam) • (chainVelIntegral.comp (WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain)) -
    (1 / √2) • (Real.exp (2 * lam) • trolleyJ1 c₀ hc₀ lam +
      Real.exp (-2 * lam) • trolleyJ2 c₀ hc₀ lam)

@[simp] theorem trolleyPsi_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    trolleyPsi c₀ hc₀ lam z = Real.cosh (2 * lam) * chainVTrace c₀ hc₀ z.fst +
      Real.sinh (2 * lam) * (∫ x in Set.Ioo (0 : ℝ) 1, z.snd x) +
      (Real.exp (-2 * lam) * trolleyJ2 c₀ hc₀ lam z -
        Real.exp (2 * lam) * trolleyJ1 c₀ hc₀ lam z) / √2 := by
  simp only [trolleyPsi, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, chainVelIntegral_apply]; ring

@[simp] theorem trolleyOmega_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    trolleyOmega c₀ hc₀ lam z = Real.sinh (2 * lam) * chainVTrace c₀ hc₀ z.fst +
      Real.cosh (2 * lam) * (∫ x in Set.Ioo (0 : ℝ) 1, z.snd x) -
      (Real.exp (2 * lam) * trolleyJ1 c₀ hc₀ lam z +
        Real.exp (-2 * lam) * trolleyJ2 c₀ hc₀ lam z) / √2 := by
  simp only [trolleyOmega, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, smul_eq_mul, chainVelIntegral_apply]; ring

private lemma eval_at_one_of_ae_μ01 {F u : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc (1 / 2 : ℝ) 1)) (hu : ContinuousOn u (Set.Icc (0 : ℝ) 2))
    (hae : F =ᵐ[μ01] fun x ↦ u (xhCoord x)) : F 1 = u 2 := by
  have hxh : ContinuousOn xhCoord (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul Real.continuous_sqrt).continuousOn).congr
      fun x _ ↦ (xhCoord_def x).symm
  have hc : ContinuousOn (fun x ↦ u (xhCoord x)) (Set.Icc (1 / 2 : ℝ) 1) := (hu.comp hxh
    fun x hx ↦ ⟨by rw [xhCoord_def]; positivity, by
      rw [xhCoord_def]; nlinarith [Real.sqrt_le_sqrt hx.2, Real.sqrt_one]⟩).mono
    (Set.Icc_subset_Icc_left (by norm_num)); have hEq := Measure.eqOn_open_of_ae_eq
    (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left (by norm_num)) le_rfl) hae)
    isOpen_Ioo (hF.mono Set.Ioo_subset_Icc_self) (hc.mono Set.Ioo_subset_Icc_self)
  have hnh := nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
  simpa [xhCoord_def] using tendsto_nhds_unique
    (((hF 1 (Set.right_mem_Icc.mpr (by norm_num))).mono_left hnh).congr'
      (Eventually.mono (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) fun x hx ↦ hEq hx))
    ((hc 1 (Set.right_mem_Icc.mpr (by norm_num))).mono_left hnh)

private lemma chainVTrace_eq_of_ae_continuous {u_V : ChainV c₀ hc₀} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 2))
    (hu_ae : (chainVToL2 c₀ hc₀ u_V : ℝ → ℝ) =ᵐ[μ01] fun x ↦ u (xhCoord x)) :
    chainVTrace c₀ hc₀ u_V = u 2 := by
  let f := chainVGrad c₀ hc₀ u_V
  have hf1 : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable (by norm_num)
  have hf_ioc : IntegrableOn (f : ℝ → ℝ) (Set.Ioc (1 / 2 : ℝ) 1) volume :=
    (hf1.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hf_int : IntegrableOn (fun s ↦ f s / √s) (Set.Ioc (1 / 2 : ℝ) 1) volume := by
    refine (hf_ioc.norm.const_mul √2).mono' (hf_ioc.aestronglyMeasurable.mul
      Real.continuous_sqrt.measurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hinv : (√s)⁻¹ ≤ √2 := (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_le_sqrt hs.1.le)).trans_eq
      (by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (lt_trans (by norm_num) hs.1)),
      div_eq_mul_inv, mul_comm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hf_int)
    (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)
  rw [Set.uIcc_of_le (by norm_num)] at hprim
  have hcont_P : ContinuousOn (fun x ↦ chainVTrace c₀ hc₀ u_V - poincareIntegralVal f x)
      (Set.Icc (1 / 2 : ℝ) 1) := by
    refine continuousOn_const.sub ((continuousOn_const (c := poincareIntegralVal f (1 / 2)).sub
      hprim).congr fun x hx ↦ ?_)
    have hadd := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf_int.mono_set (Set.Ioc_subset_Ioc_right hx.2))
      (hf_int.mono_set (Set.Ioc_subset_Ioc_left hx.1))
    rw [Set.Ioc_union_Ioc_eq_Ioc hx.1 hx.2, ← intervalIntegral.integral_of_le hx.1] at hadd
    rw [poincareIntegralVal_eq, poincareIntegralVal_eq, Pi.sub_apply]; linarith
  simpa [poincareIntegralVal_eq] using eval_at_one_of_ae_μ01 hcont_P hu_cont
    ((chainVToL2_ae_eq c₀ hc₀ u_V).symm.trans hu_ae)

private lemma integral_vel_eq_of_ae_continuous {v : L2Chain} {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 2))
    (hw_ae : (impulseWeightedOp v : ℝ → ℝ) =ᵐ[μ01] fun x ↦ w (xhCoord x)) :
    (∫ x in Set.Ioo (0 : ℝ) 1, v x) = w 2 := by
  have hv1 : IntegrableOn (v : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp v).integrable (by norm_num)
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hv1.congr_set_ae Ioo_ae_eq_Ioc.symm))
    (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  rw [Set.uIcc_of_le zero_le_one] at hprim
  have hcont_W : ContinuousOn (impulseWeightedVal v) (Set.Icc (1 / 2 : ℝ) 1) := by
    have hdiv : ContinuousOn (fun x : ℝ ↦ (1 / √x)) (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_const.div Real.continuous_sqrt.continuousOn fun x (hx : x ∈ Set.Icc _ _) ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hx.1)).ne'
    refine (hdiv.mul (hprim.mono (Set.Icc_subset_Icc_left (by norm_num)))).congr fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    rw [impulseWeightedVal_eq, ite_eq_left hx_pos, Pi.mul_apply,
      intervalIntegral.integral_of_le hx_pos.le, integral_Ioc_eq_integral_Ioo]
  simpa [impulseWeightedVal_eq] using eval_at_one_of_ae_μ01 hcont_W hw_cont
    ((impulseWeightedOp_ae_eq v).symm.trans hw_ae)

/-- Evaluation identity \eqref{eq:trolley} of Lemma `lem:trace`: on regular `ClassX0State`
`(w, u)`, `trolleyPsi` and `trolleyOmega` coincide with `targetDispFromRiemann 2` and
`targetCompanionFromRiemann 2` of `backstepTransformPointwise lam (riemannFromVelStrain w u) 2`.
Note `riemannFromVelStrain ur ut` takes `(w, u)` in order `(w, u)`. -/
theorem trolley_eq_targetDispFromRiemann (lam : ℝ) {w u : ℝ → ℝ} (hX0 : ClassX0State w u)
    {z : ChainStateSpace c₀ hc₀}
    (hu_ae : (chainVToL2 c₀ hc₀ z.fst : ℝ → ℝ) =ᵐ[μ01] fun x ↦ u (xhCoord x))
    (hw_ae : (impulseWeightedOp z.snd : ℝ → ℝ) =ᵐ[μ01] fun x ↦ w (xhCoord x)) :
    trolleyPsi c₀ hc₀ lam z = targetDispFromRiemann 2
        (backstepTransformPointwise lam (riemannFromVelStrain w u) 2).1
        (backstepTransformPointwise lam (riemannFromVelStrain w u) 2).2 ∧
    trolleyOmega c₀ hc₀ lam z = targetCompanionFromRiemann 2
        (backstepTransformPointwise lam (riemannFromVelStrain w u) 2).1
        (backstepTransformPointwise lam (riemannFromVelStrain w u) 2).2 := by
  have hI1 : (∫ yh in (0 : ℝ)..2, kernelXX lam 2 yh * (riemannFromVelStrain w u yh).1 +
        kernelXY lam 2 yh * (riemannFromVelStrain w u yh).2) = riemannFeedbackI1 lam w u := rfl
  have hI2 : (∫ yh in (0 : ℝ)..2, kernelYX lam 2 yh * (riemannFromVelStrain w u yh).1 +
        kernelYY lam 2 yh * (riemannFromVelStrain w u yh).2) = riemannFeedbackI2 lam w u := rfl
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'; refine ⟨?_, ?_⟩ <;>
  · first | rw [trolleyPsi_apply, targetDispFromRiemann_def] |
            rw [trolleyOmega_apply, targetCompanionFromRiemann_def]
    rw [chainVTrace_eq_of_ae_continuous c₀ hc₀ hX0.2.1 hu_ae,
      integral_vel_eq_of_ae_continuous hX0.1 hw_ae, trolleyJ1_apply, dispRiemannLift_apply,
      trolleyI1_riemannL2Equiv_of_ae lam hw_ae hu_ae, trolleyJ2_apply, dispRiemannLift_apply,
      trolleyI2_riemannL2Equiv_of_ae lam hw_ae hu_ae, backstepTransformPointwise_def]
    dsimp only; rw [hI1, hI2, riemannFromVelStrain_apply, Real.cosh_eq, Real.sinh_eq, neg_mul,
      show 2 * lam = lam * 2 by ring, show -(lam * 2) = -lam * 2 by ring]; field_simp [hs2]; ring

end StateTrolleyFunctionals

end TrolleyFunctionals

/-! ### Section 3: Bessel Spectral Basis and Augmented Backstepping Equivalence -/

section BesselBasisAndEquiv

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private lemma continuous_besselI_int_mul_sqrt (n : ℤ) (s : ℝ) :
    Continuous (fun x : ℝ ↦ Real.besselI (n : ℝ) (2 * s * √x)) :=
  (Real.contDiff_besselI_int n).continuous.comp (continuous_const.mul Real.continuous_sqrt)

private lemma continuousOn_besselGrad (s : ℝ) :
    ContinuousOn (fun x : ℝ ↦ s * Real.besselI 1 (2 * s * √x)) (Set.Icc (0 : ℝ) 1) :=
  (continuous_const.mul (by simpa using continuous_besselI_int_mul_sqrt 1 s)).continuousOn

private lemma continuousOn_besselVel (s : ℝ) :
    ContinuousOn (fun x : ℝ ↦ s * Real.besselI 0 (2 * s * √x)) (Set.Icc (0 : ℝ) 1) :=
  (continuous_const.mul (by simpa using continuous_besselI_int_mul_sqrt 0 s)).continuousOn

/-- Radial Bessel eigenstate `(u_s, v_s)` in `ChainStateSpace c₀ hc₀`:
`u_s(x) = I_0(2 s √x)` with `√x u_s'(x) = s I_1(2 s √x)`, `u_s(1) = I_0(2 s)`, and
`v_s(x) = s I_0(2 s √x)`. -/
def besselEigenChainState (s : ℝ) : ChainStateSpace c₀ hc₀ := WithLp.toLp 2
  ((chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ01 ℝ
      (clampIccBcf zero_le_one _ (continuousOn_besselGrad s)), √c₀ * Real.besselI 0 (2 * s))),
   BoundedContinuousFunction.toLp 2 μ01 ℝ (clampIccBcf zero_le_one _ (continuousOn_besselVel s)))

theorem chainVGrad_besselEigenChainState_ae (s : ℝ) :
    (chainVGrad c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ s * Real.besselI 1 (2 * s * √x) := by
  have h1 := (chainVEquiv_symm_grad_trace c₀ hc₀ (BoundedContinuousFunction.toLp 2 μ01 ℝ
    (clampIccBcf zero_le_one _ (continuousOn_besselGrad s))) (Real.besselI 0 (2 * s))).1
  change chainVGrad c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst = _ at h1
  rw [h1]; exact clampIccBcf_ae_eq zero_le_one _ (continuousOn_besselGrad s)

theorem chainVTrace_besselEigenChainState (s : ℝ) :
    chainVTrace c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst = Real.besselI 0 (2 * s) :=
  (chainVEquiv_symm_grad_trace c₀ hc₀ _ (Real.besselI 0 (2 * s))).2

theorem besselEigenChainState_snd_ae (s : ℝ) :
    ((besselEigenChainState c₀ hc₀ s).snd : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ s * Real.besselI 0 (2 * s * √x) :=
  clampIccBcf_ae_eq zero_le_one _ (continuousOn_besselVel s)

private lemma hasDerivAt_besselI0_sqrt (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ Real.besselI 0 (2 * s * √r))
      (s * Real.besselI 1 (2 * s * √t) / √t) t := by
  have hb := Real.hasDerivAt_besselI_int 0 (2 * s * √t)
  rw [Int.cast_zero, zero_sub, zero_add, show Real.besselI (-1) (2 * s * √t) =
    Real.besselI 1 (2 * s * √t) by simpa using Real.besselI_neg_int 1 (2 * s * √t),
    add_self_div_two] at hb
  refine (hb.comp t ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * s))).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr ht).ne']

private lemma hasDerivAt_sqrt_mul_besselI1_sqrt (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ √r * Real.besselI 1 (2 * s * √r))
      (s * Real.besselI 0 (2 * s * √t)) t := by
  have hd_sq := Real.hasDerivAt_sqrt ht.ne'
  have hb0 := Real.hasDerivAt_besselI_int 1 (2 * s * √t); rw [Int.cast_one] at hb0
  have hrec := Real.two_mul_self_mul_besselI (1 : ℝ) (2 * √t * s)
  simp only [sub_self, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at hrec
  refine (hd_sq.mul (hb0.comp t (hd_sq.const_mul (2 * s)))).congr_deriv ?_
  change _ / _ * Real.besselI 1 (2 * s * √t) + _ = _
  simp only [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  rw [show 2 * s * √t = 2 * √t * s by ring]; field_simp [(Real.sqrt_pos.mpr ht).ne']; linarith

theorem chainVToL2_besselEigenChainState_ae (s : ℝ) :
    (chainVToL2 c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ Real.besselI 0 (2 * s * √x) := by
  let b := besselEigenChainState c₀ hc₀ s
  filter_upwards [chainVToL2_ae_eq c₀ hc₀ b.fst, ae_mem_Ioo_μ01] with x hx hm
  rw [hx, chainVTrace_besselEigenChainState]
  have hae := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_left hm.1.le) le_rfl)
    (chainVGrad_besselEigenChainState_ae c₀ hc₀ s)
  have hcont : ContinuousOn (fun t ↦ s * Real.besselI 1 (2 * s * √t) / √t) (Set.Icc x 1) :=
    ((continuousOn_besselGrad s).mono (Set.Icc_subset_Icc_left hm.1.le)).div
      Real.continuous_sqrt.continuousOn fun t (ht : t ∈ Set.Icc x 1) ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hm.1 ht.1)).ne'
  rw [poincareIntegralVal_eq, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
      (by filter_upwards [hae] with t ht; rw [ht])),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.2.le
      (by simpa using (continuous_besselI_int_mul_sqrt 0 s).continuousOn :
        ContinuousOn (fun r ↦ Real.besselI 0 (2 * s * √r)) (Set.Icc x 1))
      (fun t ht ↦ hasDerivAt_besselI0_sqrt s (lt_trans hm.1 ht.1))
      (hcont.intervalIntegrable_of_Icc hm.2.le)]; simp only [Real.sqrt_one, mul_one]; ring

theorem impulseWeightedOp_besselEigenChainState_ae (s : ℝ) :
    (impulseWeightedOp (besselEigenChainState c₀ hc₀ s).snd : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ Real.besselI 1 (2 * s * √x) := by
  let b := besselEigenChainState c₀ hc₀ s
  filter_upwards [impulseWeightedOp_ae_eq b.snd, ae_mem_Ioo_μ01] with x hx hm
  rw [hx, impulseWeightedVal_eq, ite_eq_left hm.1]
  have hae := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hm.2.le) le_rfl)
    (besselEigenChainState_snd_ae c₀ hc₀ s)
  rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hae),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.1.le
      (Real.continuous_sqrt.mul (by simpa using continuous_besselI_int_mul_sqrt 1 s :
        Continuous (fun r : ℝ ↦ Real.besselI 1 (2 * s * √r)))).continuousOn
      (fun t ht ↦ hasDerivAt_sqrt_mul_besselI1_sqrt s ht.1) (((continuousOn_besselVel s).mono
        (Set.Icc_subset_Icc_right hm.2.le)).intervalIntegrable_of_Icc hm.1.le)]
  change (1 / √x) * (√x * Real.besselI 1 (2 * s * √x) -
    √0 * Real.besselI 1 (2 * s * √0)) = Real.besselI 1 (2 * s * √x)
  rw [Real.sqrt_zero, zero_mul, sub_zero, one_div,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hm.1).ne']

theorem dispRiemannLift_besselEigenChainState (s : ℝ) :
    dispRiemannLift c₀ hc₀ (besselEigenChainState c₀ hc₀ s) = radialEigenPsiLp s := by
  let b := besselEigenChainState c₀ hc₀ s; let z : WithLp 2 (L2Chain × L2Chain) :=
    WithLp.toLp 2 (impulseWeightedOp b.snd, chainVToL2 c₀ hc₀ b.fst)
  have hxh {xh : ℝ} (h0 : 0 ≤ xh) : 2 * s * √(xFromXh xh) = s * xh := by
    rw [show 2 * s * √(xFromXh xh) = s * xhCoord (xFromXh xh) by rw [xhCoord_def]; ring,
      xhCoord_xFromXh h0]
  change riemannL2Equiv z = radialEigenPsiLp s
  refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_)) <;>
  · filter_upwards [riemannL2Equiv_fst_ae_eq z, riemannL2Equiv_snd_ae_eq z,
      ae_comp_xFromXh_of_ae_μ01 (impulseWeightedOp_besselEigenChainState_ae c₀ hc₀ s),
      ae_comp_xFromXh_of_ae_μ01 (chainVToL2_besselEigenChainState_ae c₀ hc₀ s),
      radialEigenPsiLp_fst_ae s, radialEigenPsiLp_snd_ae s, ae_mem_Ioo_μ02]
      with xh h1f h1s h2 h3 h4f h4s hm
    dsimp only [z, WithLp.toLp_fst, WithLp.toLp_snd] at h1f h1s
    first | (change ((riemannL2Equiv z).fst : ℝ → ℝ) xh = ((radialEigenPsiLp s).fst : ℝ → ℝ) xh
             rw [h1f, h2, h3, h4f, hxh hm.1.le, riemannXiBarXhPointwise_eq, radialEigenPsi_def]
             dsimp only; ring)
          | (change ((riemannL2Equiv z).snd : ℝ → ℝ) xh = ((radialEigenPsiLp s).snd : ℝ → ℝ) xh
             rw [h1s, h2, h3, h4s, hxh hm.1.le, riemannEtaBarXhPointwise_eq, radialEigenPsi_def])

private lemma l2Chain_smul_ae_eq {g h : L2Chain} {f : ℝ → ℝ} {c : ℝ}
    (hg : (g : ℝ → ℝ) =ᵐ[μ01] fun x ↦ c * f x) (hf : (h : ℝ → ℝ) =ᵐ[μ01] f) : c • h = g :=
  Lp.ext (by filter_upwards [Lp.coeFn_smul c h, hf, hg] with x hsm hfx hgx
             rw [hsm, Pi.smul_apply, smul_eq_mul, hfx, hgx])

theorem shiftedStatePair_besselEigenChainState (lam s : ℝ) :
    riemannL2Equiv (shiftedStatePair c₀ hc₀ lam (besselEigenChainState c₀ hc₀ s)) =
      (s + lam) • radialEigenPsiLp s := by
  let b := besselEigenChainState c₀ hc₀ s
  have h1 := l2Chain_smul_ae_eq (chainVGrad_besselEigenChainState_ae c₀ hc₀ s)
    (impulseWeightedOp_besselEigenChainState_ae c₀ hc₀ s)
  have h2 := l2Chain_smul_ae_eq (besselEigenChainState_snd_ae c₀ hc₀ s)
    (chainVToL2_besselEigenChainState_ae c₀ hc₀ s)
  have heq : shiftedStatePair c₀ hc₀ lam b = (s + lam) •
      WithLp.toLp 2 (impulseWeightedOp b.snd, chainVToL2 c₀ hc₀ b.fst) :=
    WithLp.ofLp_injective 2 (Prod.ext
      (by change chainVGrad c₀ hc₀ b.fst + lam • impulseWeightedOp b.snd =
            (s + lam) • impulseWeightedOp b.snd; rw [← h1, add_smul])
      (by change b.snd + lam • chainVToL2 c₀ hc₀ b.fst =
            (s + lam) • chainVToL2 c₀ hc₀ b.fst; rw [← h2, add_smul]))
  rw [heq, map_smul, ← dispRiemannLift_apply, dispRiemannLift_besselEigenChainState]

theorem targetShiftedPair_besselEigenChainState (lam s : ℝ) :
    targetShiftedPair c₀ hc₀ lam (besselEigenChainState c₀ hc₀ s) =
      WithLp.toLp 2 (chainVGrad c₀ hc₀ (besselEigenChainState c₀ hc₀ (s + lam)).fst,
        (besselEigenChainState c₀ hc₀ (s + lam)).snd) := by
  rw [targetShiftedPair_apply, shiftedStatePair_besselEigenChainState, map_smul,
    backstepTransform_radialEigenPsiLp, map_smul, ← dispRiemannLift_besselEigenChainState c₀ hc₀,
    dispRiemannLift_apply, riemannL2Equiv.symm_apply_apply]
  exact WithLp.ofLp_injective 2 (Prod.ext
    (l2Chain_smul_ae_eq (chainVGrad_besselEigenChainState_ae c₀ hc₀ (s + lam))
      (impulseWeightedOp_besselEigenChainState_ae c₀ hc₀ (s + lam)))
    (l2Chain_smul_ae_eq (besselEigenChainState_snd_ae c₀ hc₀ (s + lam))
      (chainVToL2_besselEigenChainState_ae c₀ hc₀ (s + lam))))

theorem trolleyPsi_besselEigenChainState (lam s : ℝ) :
    trolleyPsi c₀ hc₀ lam (besselEigenChainState c₀ hc₀ s) = Real.besselI 0 (2 * (s + lam)) := by
  let w : ℝ → ℝ := fun r ↦ Real.besselI 1 (s * r); let u : ℝ → ℝ := fun r ↦ Real.besselI 0 (s * r)
  have hw_c : Continuous (fun r : ℝ ↦ Real.besselI ((1 : ℤ) : ℝ) (s * r)) :=
    (Real.contDiff_besselI_int 1).continuous.comp (continuous_const.mul continuous_id)
  have hu_c : Continuous (fun r : ℝ ↦ Real.besselI ((0 : ℤ) : ℝ) (s * r)) :=
    (Real.contDiff_besselI_int 0).continuous.comp (continuous_const.mul continuous_id)
  have hu_ae : (chainVToL2 c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ u (xhCoord x) := (chainVToL2_besselEigenChainState_ae c₀ hc₀ s).mono fun x hx ↦ by
    dsimp only [u]; rw [hx, xhCoord_def, show s * (2 * √x) = 2 * s * √x by ring]
  have hw_ae : (impulseWeightedOp (besselEigenChainState c₀ hc₀ s).snd : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ w (xhCoord x) := (impulseWeightedOp_besselEigenChainState_ae c₀ hc₀ s).mono
    fun x hx ↦ by dsimp only [w]; rw [hx, xhCoord_def, show s * (2 * √x) = 2 * s * √x by ring]
  have htr := (trolley_eq_targetDispFromRiemann c₀ hc₀ lam
    ⟨(by simpa using hw_c : Continuous w).continuousOn,
      (by simpa using hu_c : Continuous u).continuousOn, by simp [w]⟩ hu_ae hw_ae).1
  rw [htr, show riemannFromVelStrain w u = radialEigenPsi s from
    funext fun r ↦ (radialEigenPsi_eq_riemannFromVelStrain s r).symm,
    backstepTransformPointwise_radialEigenPsi lam s zero_le_two,
    targetDispFromRiemann_def, radialEigenPsi_def]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  dsimp only; rw [mul_comm (s + lam) 2]; field_simp [hs2]; ring

theorem besselEigenChainState_neg_fst (s : ℝ) :
    (besselEigenChainState c₀ hc₀ (-s)).fst = (besselEigenChainState c₀ hc₀ s).fst := by
  refine congrArg (chainVEquiv c₀ hc₀).symm (WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) ?_))
  · filter_upwards [clampIccBcf_ae_eq zero_le_one _ (continuousOn_besselGrad (-s)),
      clampIccBcf_ae_eq zero_le_one _ (continuousOn_besselGrad s)] with x h1 h2
    change (BoundedContinuousFunction.toLp 2 μ01 ℝ _ : ℝ → ℝ) x =
      (BoundedContinuousFunction.toLp 2 μ01 ℝ _ : ℝ → ℝ) x
    rw [h1, h2, show 2 * (-s) * √x = -(2 * s * √x) by ring,
      show Real.besselI 1 (-(2 * s * √x)) = -Real.besselI 1 (2 * s * √x) by
        simpa using Real.besselI_int_neg 1 (2 * s * √x)]; ring
  · change √c₀ * Real.besselI 0 (2 * (-s)) = √c₀ * Real.besselI 0 (2 * s)
    rw [show 2 * (-s) = -(2 * s) by ring, show Real.besselI 0 (-(2 * s)) = Real.besselI 0 (2 * s)
      by simpa using Real.besselI_int_neg 0 (2 * s)]

theorem besselEigenChainState_neg_snd (s : ℝ) :
    (besselEigenChainState c₀ hc₀ (-s)).snd = -(besselEigenChainState c₀ hc₀ s).snd := by
  refine Lp.ext ?_; filter_upwards [besselEigenChainState_snd_ae c₀ hc₀ (-s),
    Lp.coeFn_neg (besselEigenChainState c₀ hc₀ s).snd,
    besselEigenChainState_snd_ae c₀ hc₀ s] with x h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, show 2 * (-s) * √x = -(2 * s * √x) by ring,
    show Real.besselI 0 (-(2 * s * √x)) = Real.besselI 0 (2 * s * √x) by
      simpa using Real.besselI_int_neg 0 (2 * s * √x)]; ring

private def inlChain : ChainV c₀ hc₀ →L[ℝ] ChainStateSpace c₀ hc₀ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ChainV c₀ hc₀) L2Chain).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (ChainV c₀ hc₀)).prod 0)

private def inrChain : L2Chain →L[ℝ] ChainStateSpace c₀ hc₀ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ChainV c₀ hc₀) L2Chain).symm.toContinuousLinearMap.comp
    ((0 : L2Chain →L[ℝ] ChainV c₀ hc₀).prod (ContinuousLinearMap.id ℝ L2Chain))

private lemma fst_zero_mem_span_bessel (s : ℝ) :
    inlChain c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst ∈
      Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀)) := by
  let b := besselEigenChainState c₀ hc₀ s; let bm := besselEigenChainState c₀ hc₀ (-s)
  have heq : inlChain c₀ hc₀ b.fst = (1 / 2 : ℝ) • (b + bm) := WithLp.ofLp_injective 2 (Prod.ext
    (by change b.fst = (1 / 2 : ℝ) • (b.fst + bm.fst)
        rw [show bm.fst = b.fst from besselEigenChainState_neg_fst c₀ hc₀ s]; module)
    (by change (0 : L2Chain) = (1 / 2 : ℝ) • (b.snd + bm.snd)
        rw [show bm.snd = -b.snd from besselEigenChainState_neg_snd c₀ hc₀ s]; module))
  exact heq ▸ Submodule.smul_mem _ _
    (add_mem (Submodule.subset_span ⟨s, rfl⟩) (Submodule.subset_span ⟨-s, rfl⟩))

private lemma zero_snd_mem_span_bessel (s : ℝ) :
    inrChain c₀ hc₀ (besselEigenChainState c₀ hc₀ s).snd ∈
      Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀)) := by
  let b := besselEigenChainState c₀ hc₀ s; let bm := besselEigenChainState c₀ hc₀ (-s)
  have heq : inrChain c₀ hc₀ b.snd = (1 / 2 : ℝ) • (b - bm) := WithLp.ofLp_injective 2 (Prod.ext
    (by change (0 : ChainV c₀ hc₀) = (1 / 2 : ℝ) • (b.fst - bm.fst)
        rw [show bm.fst = b.fst from besselEigenChainState_neg_fst c₀ hc₀ s]; module)
    (by change b.snd = (1 / 2 : ℝ) • (b.snd - bm.snd)
        rw [show bm.snd = -b.snd from besselEigenChainState_neg_snd c₀ hc₀ s]; module))
  exact heq ▸ Submodule.smul_mem _ _
    (sub_mem (Submodule.subset_span ⟨s, rfl⟩) (Submodule.subset_span ⟨-s, rfl⟩))

private lemma const_one_mem_closure_besselVel :
    oneL2 ∈ closure (Submodule.span ℝ (Set.range fun s : ℝ ↦
      (besselEigenChainState c₀ hc₀ s).snd) : Set L2Chain) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp (by simpa using
    (Real.contDiff_besselI_int 0).continuous.continuousAt :
    ContinuousAt (fun x : ℝ ↦ Real.besselI 0 x) 0) (ε / 2) (half_pos hε)
  let s : ℝ := min (δ / 4) 1; have hs_pos : 0 < s := lt_min (by positivity) zero_lt_one
  have hg_cont : ContinuousOn (fun x ↦ 1 - Real.besselI 0 (2 * s * √x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.sub (by simpa using continuous_besselI_int_mul_sqrt 0 s)).continuousOn
  refine ⟨(1 / s) • (besselEigenChainState c₀ hc₀ s).snd,
    Submodule.smul_mem _ (1 / s) (Submodule.subset_span ⟨s, rfl⟩), ?_⟩
  rw [dist_eq_norm, show oneL2 - (1 / s) • (besselEigenChainState c₀ hc₀ s).snd =
      BoundedContinuousFunction.toLp 2 μ01 ℝ (clampIccBcf zero_le_one _ hg_cont) from Lp.ext (by
    filter_upwards [Lp.coeFn_sub _ ((1 / s) • (besselEigenChainState c₀ hc₀ s).snd),
      Lp.coeFn_smul (1 / s) (besselEigenChainState c₀ hc₀ s).snd,
      besselEigenChainState_snd_ae c₀ hc₀ s, oneL2_ae, clampIccBcf_ae_eq zero_le_one _ hg_cont]
      with x hsub hsm hv hc1 hg
    rw [hsub, Pi.sub_apply, hc1, hsm, Pi.smul_apply, smul_eq_mul, hv, hg]
    change 1 - 1 / s * (s * Real.besselI 0 (2 * s * √x)) = 1 - Real.besselI 0 (2 * s * √x)
    field_simp [hs_pos.ne'])]
  refine (norm_toLp_le_sup_Ioo (half_pos hε).le fun x hx ↦ ?_).trans_lt (half_lt_self hε)
  have hlt := hδ (show dist (2 * s * √x) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    nlinarith [min_le_left (δ / 4) 1, show √x < 1 by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2])
  rw [Real.dist_eq, Real.besselI_zero, ite_eq_left rfl, abs_sub_comm] at hlt
  have hp := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx))
  change |1 - Real.besselI 0 (2 * s * √((Set.projIcc 0 1 zero_le_one x : _) : ℝ))| ≤ ε / 2
  rw [hp]; exact hlt.le

private lemma besselEigenChainState_zero_grad :
    chainVGrad c₀ hc₀ (besselEigenChainState c₀ hc₀ 0).fst = 0 := Lp.ext (by
  filter_upwards [chainVGrad_besselEigenChainState_ae c₀ hc₀ 0, Lp.coeFn_zero ℝ 2 μ01]
    with x hx hz; rw [hx, hz]; simp)

private lemma besselEigenChainState_zero_impulseWeightedOp :
    impulseWeightedOp (besselEigenChainState c₀ hc₀ 0).snd = 0 := Lp.ext (by
  filter_upwards [impulseWeightedOp_besselEigenChainState_ae c₀ hc₀ 0, Lp.coeFn_zero ℝ 2 μ01]
    with x hx hz; rw [hx, hz, Pi.zero_apply, mul_zero, zero_mul]; simp)

private lemma mem_besselGrad_span (r : L2RiemannPair)
    (hr : r ∈ Submodule.span ℝ (Set.range radialEigenPsiLp)) :
    ∃ u₀ : ChainV c₀ hc₀,
      inlChain c₀ hc₀ u₀ ∈ Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀)) ∧
      chainVGrad c₀ hc₀ u₀ = (riemannL2Equiv.symm r).fst := by
  let S := Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀))
  refine Submodule.span_induction ?_ ⟨0, by simp, by simp⟩
    (fun _ _ _ _ ⟨u₁, hu₁, hg₁⟩ ⟨u₂, hu₂, hg₂⟩ ↦ ⟨u₁ + u₂, (map_add (inlChain c₀ hc₀)
      u₁ u₂).symm ▸ add_mem hu₁ hu₂, by rw [map_add, map_add, hg₁, hg₂]; rfl⟩)
    (fun c _ _ ⟨u₁, hu₁, hg₁⟩ ↦ ⟨c • u₁, (map_smul (inlChain c₀ hc₀) c u₁).symm ▸
      Submodule.smul_mem S c hu₁, by rw [map_smul, map_smul, hg₁]; rfl⟩) hr
  rintro _ ⟨s, rfl⟩; rw [show (riemannL2Equiv.symm (radialEigenPsiLp s)).fst =
      impulseWeightedOp (besselEigenChainState c₀ hc₀ s).snd by
    rw [← dispRiemannLift_besselEigenChainState c₀ hc₀ s, dispRiemannLift_apply,
      riemannL2Equiv.symm_apply_apply]; rfl]; by_cases hs : s = 0
  · subst hs; exact ⟨0, by simp, by rw [map_zero, besselEigenChainState_zero_impulseWeightedOp]⟩
  · refine ⟨(1 / s) • (besselEigenChainState c₀ hc₀ s).fst, (map_smul (inlChain c₀ hc₀)
      _ _).symm ▸ Submodule.smul_mem S _ (fst_zero_mem_span_bessel c₀ hc₀ s), ?_⟩
    rw [map_smul, ← l2Chain_smul_ae_eq (chainVGrad_besselEigenChainState_ae c₀ hc₀ s)
      (impulseWeightedOp_besselEigenChainState_ae c₀ hc₀ s), smul_smul, one_div_mul_cancel hs,
      one_smul]

private lemma mem_besselVel_closure (r : L2RiemannPair)
    (hr : r ∈ Submodule.span ℝ (Set.range radialEigenPsiLp)) :
    inrChain c₀ hc₀ (riemannL2Equiv.symm r).snd ∈
      (Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀))).topologicalClosure := by
  let S := Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀))
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add, WithLp.add_snd, map_add]; exact add_mem hu hv)
    (fun c u _ hu ↦ by rw [map_smul, WithLp.smul_snd, map_smul]; exact Submodule.smul_mem _ c hu)
    hr; rintro _ ⟨s, rfl⟩; rw [show (riemannL2Equiv.symm (radialEigenPsiLp s)).snd =
      chainVToL2 c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst by
    rw [← dispRiemannLift_besselEigenChainState c₀ hc₀ s, dispRiemannLift_apply,
      riemannL2Equiv.symm_apply_apply]; rfl]; by_cases hs : s = 0
  · subst hs; rw [show chainVToL2 c₀ hc₀ (besselEigenChainState c₀ hc₀ 0).fst = oneL2 from Lp.ext
      (by filter_upwards [chainVToL2_besselEigenChainState_ae c₀ hc₀ 0, oneL2_ae] with x hx hc1
          simp [hx, hc1])]
    refine closure_mono ?_ (image_closure_subset_closure_image (inrChain c₀ hc₀).continuous
      (Set.mem_image_of_mem _ (const_one_mem_closure_besselVel c₀ hc₀))); rintro _ ⟨g, hg, rfl⟩
    exact Submodule.span_induction (fun _ ⟨t, ht⟩ ↦ ht ▸ zero_snd_mem_span_bessel c₀ hc₀ t)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem S c ha) hg
  · rw [show chainVToL2 c₀ hc₀ (besselEigenChainState c₀ hc₀ s).fst =
        (1 / s) • (besselEigenChainState c₀ hc₀ s).snd by
      rw [← l2Chain_smul_ae_eq (besselEigenChainState_snd_ae c₀ hc₀ s)
        (chainVToL2_besselEigenChainState_ae c₀ hc₀ s), smul_smul, one_div_mul_cancel hs,
        one_smul], map_smul]; exact Submodule.le_topologicalClosure S
      (Submodule.smul_mem S (1 / s) (zero_snd_mem_span_bessel c₀ hc₀ s))

/-- Density of `Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀))` in
`ChainStateSpace c₀ hc₀`. -/
theorem dense_span_besselEigenChain : Dense (Submodule.span ℝ
    (Set.range (besselEigenChainState c₀ hc₀)) : Set (ChainStateSpace c₀ hc₀)) := by
  let S := Submodule.span ℝ (Set.range (besselEigenChainState c₀ hc₀))
  rw [Metric.dense_iff]; intro z ε hε
  let p : L2RiemannPair := riemannL2Equiv (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd))
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (dense_span_radialEigenPsiLp p) (ε / 2) (half_pos hε)
  obtain ⟨u₀, hu₀_mem, hu₀_grad⟩ := mem_besselGrad_span c₀ hc₀ q hq_mem
  let c : ℝ := chainVTrace c₀ hc₀ z.fst - chainVTrace c₀ hc₀ u₀
  let w₀ : ChainStateSpace c₀ hc₀ := inlChain c₀ hc₀ u₀ +
    c • inlChain c₀ hc₀ (besselEigenChainState c₀ hc₀ 0).fst +
      inrChain c₀ hc₀ (riemannL2Equiv.symm q).snd
  have hw₀_clos : w₀ ∈ S.topologicalClosure := add_mem (Submodule.le_topologicalClosure S
    (add_mem hu₀_mem (Submodule.smul_mem S c (fst_zero_mem_span_bessel c₀ hc₀ 0))))
    (mem_besselVel_closure c₀ hc₀ q hq_mem)
  have hgrad_w0 : chainVGrad c₀ hc₀ w₀.fst = (riemannL2Equiv.symm q).fst := by
    change chainVGrad c₀ hc₀ (u₀ + c • (besselEigenChainState c₀ hc₀ 0).fst + 0) = _
    simp [hu₀_grad, besselEigenChainState_zero_grad c₀ hc₀]
  have htr_w0 : chainVTrace c₀ hc₀ w₀.fst = chainVTrace c₀ hc₀ z.fst := by
    change chainVTrace c₀ hc₀ (u₀ + c • (besselEigenChainState c₀ hc₀ 0).fst + 0) = _
    simp [chainVTrace_besselEigenChainState, c]
  have hw0_snd : w₀.snd = (riemannL2Equiv.symm q).snd := by
    change (0 : L2Chain) + c • 0 + (riemannL2Equiv.symm q).snd = _; simp
  have hw₀_dist : dist w₀ z < ε / 2 := by
    rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp ?_
    rw [norm_sq_chainStateSpace, WithLp.sub_fst, WithLp.sub_snd, map_sub, map_sub,
      hgrad_w0, htr_w0, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, hw0_snd,
      show chainVGrad c₀ hc₀ z.fst = (riemannL2Equiv.symm p).fst by simp [p],
      show z.snd = (riemannL2Equiv.symm p).snd by simp [p],
      ← WithLp.sub_fst (riemannL2Equiv.symm q), ← WithLp.sub_snd (riemannL2Equiv.symm q),
      ← WithLp.prod_norm_sq_eq_of_L2, ← map_sub, riemannL2Equiv.symm.norm_map,
      ← dist_eq_norm, dist_comm]
    exact sq_lt_sq' (by linarith [dist_nonneg (x := p) (y := q)]) hq_dist
  obtain ⟨w, hw_mem, hw_dist⟩ := Metric.mem_closure_iff.mp hw₀_clos (ε / 2) (half_pos hε)
  exact ⟨w, Metric.mem_ball.mpr ((dist_triangle w w₀ z).trans_lt (by
    rw [dist_comm] at hw_dist; linarith)), hw_mem⟩

/-- Augmented backstepping operator `𝒯_λ^{aug} : ChainStateSpace c₀ hc₀ →L[ℝ]
ChainStateSpace c₀ hc₀` sending `(u, u_t)` to `(ψ, ψ_t + λ ψ)` with trace `ψ(1) = Ψ(u, u_t)`
and weighted gradient `√x ψ_x = (targetShiftedPair lam z).fst`. -/
@[expose] def augmentedBackstepOp (lam : ℝ) :
    ChainStateSpace c₀ hc₀ →L[ℝ] ChainStateSpace c₀ hc₀ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (ChainV c₀ hc₀) L2Chain).symm.toContinuousLinearMap.comp
    ((((chainVEquiv c₀ hc₀).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ L2Chain ℝ).symm.toContinuousLinearMap.comp
          (((WithLp.fstL 2 ℝ L2Chain L2Chain).comp (targetShiftedPair c₀ hc₀ lam)).prod
            (√c₀ • trolleyPsi c₀ hc₀ lam)))).prod
      ((WithLp.sndL 2 ℝ L2Chain L2Chain).comp (targetShiftedPair c₀ hc₀ lam))))

@[simp] theorem augmentedBackstepOp_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    augmentedBackstepOp c₀ hc₀ lam z = WithLp.toLp 2 ((chainVEquiv c₀ hc₀).symm
      (WithLp.toLp 2 ((targetShiftedPair c₀ hc₀ lam z).fst, √c₀ * trolleyPsi c₀ hc₀ lam z)),
      (targetShiftedPair c₀ hc₀ lam z).snd) := rfl

theorem augmentedBackstepOp_fst_grad (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    chainVGrad c₀ hc₀ (augmentedBackstepOp c₀ hc₀ lam z).fst =
      (targetShiftedPair c₀ hc₀ lam z).fst := (chainVEquiv_symm_grad_trace c₀ hc₀ _ _).1

theorem augmentedBackstepOp_fst_trace (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    chainVTrace c₀ hc₀ (augmentedBackstepOp c₀ hc₀ lam z).fst = trolleyPsi c₀ hc₀ lam z :=
  (chainVEquiv_symm_grad_trace c₀ hc₀ _ _).2

theorem augmentedBackstepOp_snd (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    (augmentedBackstepOp c₀ hc₀ lam z).snd = (targetShiftedPair c₀ hc₀ lam z).snd := rfl

theorem augmentedBackstepOp_besselEigenChainState (lam s : ℝ) : augmentedBackstepOp c₀ hc₀ lam
    (besselEigenChainState c₀ hc₀ s) = besselEigenChainState c₀ hc₀ (s + lam) := by
  refine (shiftB0Equiv c₀ hc₀).injective ?_
  rw [shiftB0Equiv_apply, shiftB0Equiv_apply, augmentedBackstepOp_fst_grad,
    augmentedBackstepOp_fst_trace, augmentedBackstepOp_snd,
    targetShiftedPair_besselEigenChainState, trolleyPsi_besselEigenChainState,
    chainVTrace_besselEigenChainState]; rfl

private lemma clm_eq_of_eq_besselEigenChainState {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T₁ T₂ : ChainStateSpace c₀ hc₀ →L[ℝ] E}
    (h : ∀ s : ℝ, T₁ (besselEigenChainState c₀ hc₀ s) = T₂ (besselEigenChainState c₀ hc₀ s)) :
    T₁ = T₂ := ContinuousLinearMap.ext_on (dense_span_besselEigenChain c₀ hc₀)
  (by rintro _ ⟨s, rfl⟩; exact h s)

private lemma dispBackstepPair_besselEigenChainState (lam s : ℝ) :
    dispBackstepPair c₀ hc₀ lam (besselEigenChainState c₀ hc₀ s) =
      WithLp.toLp 2 (impulseWeightedOp (besselEigenChainState c₀ hc₀ (s + lam)).snd,
        chainVToL2 c₀ hc₀ (besselEigenChainState c₀ hc₀ (s + lam)).fst) := by
  rw [dispBackstepPair_apply, dispRiemannLift_besselEigenChainState,
    backstepTransform_radialEigenPsiLp, ← dispRiemannLift_besselEigenChainState c₀ hc₀ (s + lam),
    dispRiemannLift_apply, riemannL2Equiv.symm_apply_apply]

/-- Exact identification of `(augmentedBackstepOp lam z).fst` inside $L^2(0, 1)$ with
`(dispBackstepPair lam z).snd = ψ` (`eq:bridge`). -/
theorem chainVToL2_augmentedBackstepOp (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    chainVToL2 c₀ hc₀ (augmentedBackstepOp c₀ hc₀ lam z).fst =
      (dispBackstepPair c₀ hc₀ lam z).snd := by
  have heq : (chainVToL2 c₀ hc₀).comp ((WithLp.fstL 2 ℝ (ChainV c₀ hc₀) L2Chain).comp
      (augmentedBackstepOp c₀ hc₀ lam)) =
      (WithLp.sndL 2 ℝ L2Chain L2Chain).comp (dispBackstepPair c₀ hc₀ lam) :=
    clm_eq_of_eq_besselEigenChainState c₀ hc₀ fun s ↦ by
      change chainVToL2 c₀ hc₀ (augmentedBackstepOp c₀ hc₀ lam
        (besselEigenChainState c₀ hc₀ s)).fst =
        (dispBackstepPair c₀ hc₀ lam (besselEigenChainState c₀ hc₀ s)).snd
      rw [augmentedBackstepOp_besselEigenChainState, dispBackstepPair_besselEigenChainState]; rfl
  exact congrArg (fun T : ChainStateSpace c₀ hc₀ →L[ℝ] L2Chain ↦ T z) heq

/-- Exact identification of `impulseWeightedOp (augmentedBackstepOp lam z).snd` with the target
companion `(dispBackstepPair lam z).fst = ω` (`eq:bridge`). -/
theorem impulseWeightedOp_augmentedBackstepOp (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    impulseWeightedOp (augmentedBackstepOp c₀ hc₀ lam z).snd =
      (dispBackstepPair c₀ hc₀ lam z).fst := by
  have heq : impulseWeightedOp.comp ((WithLp.sndL 2 ℝ (ChainV c₀ hc₀) L2Chain).comp
      (augmentedBackstepOp c₀ hc₀ lam)) =
      (WithLp.fstL 2 ℝ L2Chain L2Chain).comp (dispBackstepPair c₀ hc₀ lam) :=
    clm_eq_of_eq_besselEigenChainState c₀ hc₀ fun s ↦ by
      change impulseWeightedOp (augmentedBackstepOp c₀ hc₀ lam
        (besselEigenChainState c₀ hc₀ s)).snd =
        (dispBackstepPair c₀ hc₀ lam (besselEigenChainState c₀ hc₀ s)).fst
      rw [augmentedBackstepOp_besselEigenChainState, dispBackstepPair_besselEigenChainState]; rfl
  exact congrArg (fun T : ChainStateSpace c₀ hc₀ →L[ℝ] L2Chain ↦ T z) heq

/-- Group composition law `𝒯_μ^{aug} ∘ 𝒯_λ^{aug} = 𝒯_{λ + μ}^{aug}` on `ChainStateSpace`. -/
theorem augmentedBackstepOp_comp (mu lam : ℝ) : (augmentedBackstepOp c₀ hc₀ mu).comp
    (augmentedBackstepOp c₀ hc₀ lam) = augmentedBackstepOp c₀ hc₀ (lam + mu) :=
  clm_eq_of_eq_besselEigenChainState c₀ hc₀ fun s ↦ by
    simp only [ContinuousLinearMap.comp_apply, augmentedBackstepOp_besselEigenChainState,
      add_assoc]

/-- Identity law `𝒯_0^{aug} = I` on `ChainStateSpace`. -/
@[simp] theorem augmentedBackstepOp_zero :
    augmentedBackstepOp c₀ hc₀ 0 = ContinuousLinearMap.id ℝ (ChainStateSpace c₀ hc₀) :=
  clm_eq_of_eq_besselEigenChainState c₀ hc₀ fun s ↦ by
    rw [augmentedBackstepOp_besselEigenChainState, add_zero, ContinuousLinearMap.id_apply]

theorem augmentedBackstepOp_neg_comp (lam : ℝ) :
    (augmentedBackstepOp c₀ hc₀ (-lam)).comp (augmentedBackstepOp c₀ hc₀ lam) = 1 := by
  rw [augmentedBackstepOp_comp, add_neg_cancel, augmentedBackstepOp_zero]; rfl

theorem augmentedBackstepOp_comp_neg (lam : ℝ) :
    (augmentedBackstepOp c₀ hc₀ lam).comp (augmentedBackstepOp c₀ hc₀ (-lam)) = 1 := by
  rw [augmentedBackstepOp_comp, neg_add_cancel, augmentedBackstepOp_zero]; rfl

/-- Boundedly invertible augmented backstepping equivalence `ChainStateSpace c₀ hc₀ ≃L[ℝ]
ChainStateSpace c₀ hc₀` carrying `(u, u_t)` to `(ψ, ψ_t + λ ψ)`. -/
@[expose] def augmentedBackstepEquiv (lam : ℝ) :
    ChainStateSpace c₀ hc₀ ≃L[ℝ] ChainStateSpace c₀ hc₀ :=
  ContinuousLinearEquiv.equivOfInverse' (augmentedBackstepOp c₀ hc₀ lam)
    (augmentedBackstepOp c₀ hc₀ (-lam)) (by rw [augmentedBackstepOp_comp_neg]; rfl)
    (by rw [augmentedBackstepOp_neg_comp]; rfl)

@[simp] theorem augmentedBackstepEquiv_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    augmentedBackstepEquiv c₀ hc₀ lam z = augmentedBackstepOp c₀ hc₀ lam z := rfl
@[simp] theorem augmentedBackstepEquiv_symm (lam : ℝ) :
    (augmentedBackstepEquiv c₀ hc₀ lam).symm = augmentedBackstepEquiv c₀ hc₀ (-lam) := by
  ext z; rfl

theorem augmentedBackstepEquiv_fst_grad (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    chainVGrad c₀ hc₀ (augmentedBackstepEquiv c₀ hc₀ lam z).fst =
      (targetShiftedPair c₀ hc₀ lam z).fst := augmentedBackstepOp_fst_grad c₀ hc₀ lam z

theorem augmentedBackstepEquiv_fst_trace (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    chainVTrace c₀ hc₀ (augmentedBackstepEquiv c₀ hc₀ lam z).fst = trolleyPsi c₀ hc₀ lam z :=
  augmentedBackstepOp_fst_trace c₀ hc₀ lam z

theorem augmentedBackstepEquiv_snd (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    (augmentedBackstepEquiv c₀ hc₀ lam z).snd = (targetShiftedPair c₀ hc₀ lam z).snd := rfl

theorem chainVTrace_eq_trolleyPsi_neg (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    chainVTrace c₀ hc₀ z.fst =
      trolleyPsi c₀ hc₀ (-lam) (augmentedBackstepEquiv c₀ hc₀ lam z) := by
  rw [← augmentedBackstepEquiv_fst_trace c₀ hc₀ (-lam), ← augmentedBackstepEquiv_symm,
    ContinuousLinearEquiv.symm_apply_apply]

end BesselBasisAndEquiv

/-! ### Section 4: Lemma `lem:trace` (`eq:tracefwd`) and Norm Equivalence (`eq:normequiv`) -/

section TraceBoundsAndNormEquiv

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private lemma norm_dispRiemannLift_le (z : ChainStateSpace c₀ hc₀) :
    ‖dispRiemannLift c₀ hc₀ z‖ ≤
      √2 * (‖chainVGrad c₀ hc₀ z.fst‖ + ‖z.snd‖ + |chainVTrace c₀ hc₀ z.fst|) := by
  have hnorm : ‖dispRiemannLift c₀ hc₀ z‖ ≤
      ‖impulseWeightedOp z.snd‖ + ‖chainVToL2 c₀ hc₀ z.fst‖ := by
    rw [dispRiemannLift_apply, riemannL2Equiv.norm_map]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg (impulseWeightedOp z.snd), norm_nonneg (chainVToL2 c₀ hc₀ z.fst)]
  have hw : ‖impulseWeightedOp z.snd‖ ≤ ‖z.snd‖ := (ContinuousLinearMap.le_opNorm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right norm_impulseWeightedOp_le_one (norm_nonneg z.snd))
  have hu : ‖chainVToL2 c₀ hc₀ z.fst‖ ≤
      √2 * (|chainVTrace c₀ hc₀ z.fst| + ‖chainVGrad c₀ hc₀ z.fst‖) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [poincare_bound c₀ hc₀ z.fst, sq_abs (chainVTrace c₀ hc₀ z.fst),
      mul_nonneg (abs_nonneg (chainVTrace c₀ hc₀ z.fst)) (norm_nonneg (chainVGrad c₀ hc₀ z.fst))]
  nlinarith [norm_nonneg z.snd, show 1 ≤ √2 by rw [Real.one_le_sqrt]; norm_num]

/-- Forward trolley trace bound \eqref{eq:tracefwd} of Lemma `lem:trace`:
`|\Psi(u, u_t)| \le C_\lambda (\|\sqrt{x} u_x\| + \|u_t\| + |u(1)|)`. -/
theorem trolleyPsi_le (lam : ℝ) :
    ∃ C > 0, ∀ z : ChainStateSpace c₀ hc₀, |trolleyPsi c₀ hc₀ lam z| ≤
      C * (‖chainVGrad c₀ hc₀ z.fst‖ + ‖z.snd‖ + |chainVTrace c₀ hc₀ z.fst|) := by
  let K : ℝ := Real.exp (-2 * lam) * ‖trolleyI2 lam‖ + Real.exp (2 * lam) * ‖trolleyI1 lam‖
  refine ⟨Real.cosh (2 * lam) + |Real.sinh (2 * lam)| + K, by positivity, fun z ↦ ?_⟩
  let S : ℝ := ‖chainVGrad c₀ hc₀ z.fst‖ + ‖z.snd‖ + |chainVTrace c₀ hc₀ z.fst|
  have hS_tr : |chainVTrace c₀ hc₀ z.fst| ≤ S := by
    dsimp only [S]; linarith [norm_nonneg (chainVGrad c₀ hc₀ z.fst), norm_nonneg z.snd]
  have hS_snd : ‖z.snd‖ ≤ S := by
    dsimp only [S]
    linarith [norm_nonneg (chainVGrad c₀ hc₀ z.fst), abs_nonneg (chainVTrace c₀ hc₀ z.fst)]
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hker : |(Real.exp (-2 * lam) * trolleyJ2 c₀ hc₀ lam z -
      Real.exp (2 * lam) * trolleyJ1 c₀ hc₀ lam z) / √2| ≤ K * S := by
    have hJ1 : |trolleyJ1 c₀ hc₀ lam z| ≤ ‖trolleyI1 lam‖ * ‖dispRiemannLift c₀ hc₀ z‖ :=
      (trolleyI1 lam).le_opNorm _
    have hJ2 : |trolleyJ2 c₀ hc₀ lam z| ≤ ‖trolleyI2 lam‖ * ‖dispRiemannLift c₀ hc₀ z‖ :=
      (trolleyI2 lam).le_opNorm _
    have hnum : |Real.exp (-2 * lam) * trolleyJ2 c₀ hc₀ lam z -
        Real.exp (2 * lam) * trolleyJ1 c₀ hc₀ lam z| ≤ K * (√2 * S) :=
      ((abs_sub _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        dsimp only [K]; nlinarith [Real.exp_pos (-2 * lam), Real.exp_pos (2 * lam)])).trans
        (mul_le_mul_of_nonneg_left (norm_dispRiemannLift_le c₀ hc₀ z) (by positivity))
    rw [abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos]
    linarith [hnum.trans_eq (by ring : K * (√2 * S) = K * S * √2)]
  have htr : |Real.cosh (2 * lam) * chainVTrace c₀ hc₀ z.fst +
      Real.sinh (2 * lam) * ∫ x in Set.Ioo (0 : ℝ) 1, z.snd x| ≤
      (Real.cosh (2 * lam) + |Real.sinh (2 * lam)|) * S := by
    have hadd := abs_add_le (Real.cosh (2 * lam) * chainVTrace c₀ hc₀ z.fst)
      (Real.sinh (2 * lam) * ∫ x in Set.Ioo (0 : ℝ) 1, z.snd x)
    rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _)] at hadd
    nlinarith [mul_le_mul_of_nonneg_left hS_tr (Real.cosh_pos (2 * lam)).le,
      mul_le_mul_of_nonneg_left ((abs_integral_L2Chain_Ioo_one_le z.snd).trans hS_snd)
        (abs_nonneg (Real.sinh (2 * lam)))]
  rw [trolleyPsi_apply]; exact (abs_add_le _ _).trans ((add_le_add htr hker).trans_eq (by ring))

/-- Backward trolley trace bound \eqref{eq:tracefwd} of Lemma `lem:trace`:
`|u(1)| \le C_\lambda N_\psi` for every `λ : ℝ`. -/
theorem chainVTrace_le_targetNorm (lam : ℝ) : ∃ C > 0, ∀ z : ChainStateSpace c₀ hc₀,
    |chainVTrace c₀ hc₀ z.fst| ≤ C * ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ := by
  obtain ⟨C₀, _, hC₀⟩ := trolleyPsi_le c₀ hc₀ (-lam)
  refine ⟨C₀ * (2 + 1 / √c₀), by positivity, fun z ↦ ?_⟩
  let w := augmentedBackstepEquiv c₀ hc₀ lam z; have hnorm_sq := norm_sq_chainStateSpace c₀ hc₀ w
  have hnon := mul_nonneg hc₀.le (sq_nonneg (chainVTrace c₀ hc₀ w.fst))
  have hg : ‖chainVGrad c₀ hc₀ w.fst‖ ≤ ‖w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖w.snd‖])
  have hsnd : ‖w.snd‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith [sq_nonneg ‖chainVGrad c₀ hc₀ w.fst‖])
  have htr : |chainVTrace c₀ hc₀ w.fst| ≤ (1 / √c₀) * ‖w‖ := by
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_; rw [sq_abs, mul_pow, one_div_pow,
      Real.sq_sqrt hc₀.le, one_div_mul_eq_div, le_div_iff₀ hc₀]
    nlinarith [sq_nonneg ‖chainVGrad c₀ hc₀ w.fst‖, sq_nonneg ‖w.snd‖]
  calc |chainVTrace c₀ hc₀ z.fst| = |trolleyPsi c₀ hc₀ (-lam) w| :=
        by rw [chainVTrace_eq_trolleyPsi_neg]
    _ ≤ C₀ * (‖chainVGrad c₀ hc₀ w.fst‖ + ‖w.snd‖ + |chainVTrace c₀ hc₀ w.fst|) := hC₀ w
    _ ≤ C₀ * (‖w‖ + ‖w‖ + (1 / √c₀) * ‖w‖) := by gcongr
    _ = C₀ * (2 + 1 / √c₀) * ‖w‖ := by ring

/-- Augmented norm equivalence \eqref{eq:normequiv}: `N_u^2 ≍ ‖ℬ_λ(u, u_t)‖^2 ≍ N_ψ^2`. -/
theorem augmented_norm_equiv (lam : ℝ) :
    ∃ C₁ C₂ C₃ C₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ ∀ z : ChainStateSpace c₀ hc₀,
      C₁ * ‖z‖ ^ 2 ≤ ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 ∧
        ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 ≤ C₂ * ‖z‖ ^ 2 ∧
        C₃ * ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 ≤ ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ ^ 2 ∧
        ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ ^ 2 ≤ C₄ * ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hshift⟩ := shiftBLamOp_norm_equiv c₀ hc₀ lam
  obtain ⟨Cp, _, hCp⟩ := trolleyPsi_le c₀ hc₀ lam
  obtain ⟨Ctr, _, hCtr⟩ := chainVTrace_le_targetNorm c₀ hc₀ lam
  let M_neg := ‖backstepTransform (-lam)‖; let M_pos := ‖backstepTransform lam‖
  let D₃ := M_neg ^ 2 + c₀ * Ctr ^ 2 + 1; let K_psi := Cp ^ 2 * (3 + 3 / c₀)
  refine ⟨C₁, C₂, 1 / D₃, M_pos ^ 2 + c₀ * K_psi / C₁ + 1, hC₁, hC₂, by positivity,
    by positivity, fun z ↦ ?_⟩; obtain ⟨hs_lo, hs_hi⟩ := hshift z
  let aug := augmentedBackstepEquiv c₀ hc₀ lam z; let shift := shiftBLamOp c₀ hc₀ lam z
  let g := ‖chainVGrad c₀ hc₀ z.fst‖; let tr := chainVTrace c₀ hc₀ z.fst
  have hnorm_aug : ‖aug‖ ^ 2 =
      ‖targetShiftedPair c₀ hc₀ lam z‖ ^ 2 + c₀ * (trolleyPsi c₀ hc₀ lam z) ^ 2 := by
    rw [norm_sq_chainStateSpace, augmentedBackstepEquiv_fst_grad,
      augmentedBackstepEquiv_fst_trace, augmentedBackstepEquiv_snd, WithLp.prod_norm_sq_eq_of_L2]
  have hnorm_shift := norm_sq_shiftBLamOp_eq c₀ hc₀ lam z; refine ⟨hs_lo, hs_hi, ?_, ?_⟩
  · have hpair_lo : ‖shiftedStatePair c₀ hc₀ lam z‖ ^ 2 ≤
        M_neg ^ 2 * ‖targetShiftedPair c₀ hc₀ lam z‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_shiftedStatePair_le_target c₀ hc₀ lam z) 2
    have htr_lo : tr ^ 2 ≤ Ctr ^ 2 * ‖aug‖ ^ 2 := by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg tr) (hCtr z) 2
    have h2 : M_neg ^ 2 * ‖targetShiftedPair c₀ hc₀ lam z‖ ^ 2 ≤ M_neg ^ 2 * ‖aug‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (trolleyPsi c₀ hc₀ lam z)]) (sq_nonneg _)
    have hsum : ‖shift‖ ^ 2 ≤ D₃ * ‖aug‖ ^ 2 := by nlinarith [sq_nonneg ‖aug‖]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  · have hpair_hi : ‖targetShiftedPair c₀ hc₀ lam z‖ ^ 2 ≤
        M_pos ^ 2 * ‖shiftedStatePair c₀ hc₀ lam z‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (norm_targetShiftedPair_le c₀ hc₀ lam z) 2
    have hpsi_hi : (trolleyPsi c₀ hc₀ lam z) ^ 2 ≤ K_psi * ‖z‖ ^ 2 := by
      have h3 : (g + ‖z.snd‖ + |tr|) ^ 2 ≤ 3 * (g ^ 2 + ‖z.snd‖ ^ 2 + tr ^ 2) := by
        nlinarith [sq_nonneg (g - ‖z.snd‖), sq_nonneg (g - |tr|),
          sq_nonneg (‖z.snd‖ - |tr|), sq_abs tr]
      have htri : g ^ 2 + ‖z.snd‖ ^ 2 + tr ^ 2 ≤ (1 + 1 / c₀) * ‖z‖ ^ 2 := by
        rw [norm_sq_chainStateSpace]
        have htr_c : tr ^ 2 ≤ (1 / c₀) * (c₀ * tr ^ 2) := by field_simp [hc₀.ne']; rfl
        nlinarith [one_div_nonneg.mpr hc₀.le, sq_nonneg g, sq_nonneg ‖z.snd‖,
          mul_nonneg hc₀.le (sq_nonneg tr)]
      have hsq : (trolleyPsi c₀ hc₀ lam z) ^ 2 ≤ Cp ^ 2 * (g + ‖z.snd‖ + |tr|) ^ 2 := by
        simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hCp z) 2
      exact (hsq.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left htri
        zero_le_three)) (sq_nonneg Cp))).trans_eq (by dsimp only [K_psi]; ring)
    have hz_le : ‖z‖ ^ 2 ≤ (1 / C₁) * ‖shift‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hC₁]; linarith
    have hshift_le : ‖shiftedStatePair c₀ hc₀ lam z‖ ^ 2 ≤ ‖shift‖ ^ 2 := by
      nlinarith [mul_nonneg hc₀.le (sq_nonneg tr)]
    have h1 := hpair_hi.trans (mul_le_mul_of_nonneg_left hshift_le (sq_nonneg _))
    have hK_nn : 0 ≤ K_psi := by positivity
    have h2 : c₀ * (trolleyPsi c₀ hc₀ lam z) ^ 2 ≤ (c₀ * K_psi / C₁) * ‖shift‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hpsi_hi.trans (mul_le_mul_of_nonneg_left hz_le hK_nn))
        hc₀.le).trans_eq (by ring); nlinarith [sq_nonneg ‖shift‖]

/-- Direct two-sided norm equivalence `N_u ≍ N_ψ` between `ChainStateSpace` and the augmented
target state (`eq:normequiv`). -/
theorem norm_equiv_targetState (lam : ℝ) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ z : ChainStateSpace c₀ hc₀,
      K₁ * ‖z‖ ^ 2 ≤ ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ ^ 2 ∧
        ‖augmentedBackstepEquiv c₀ hc₀ lam z‖ ^ 2 ≤ K₂ * ‖z‖ ^ 2 := by
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, h⟩ := augmented_norm_equiv c₀ hc₀ lam
  refine ⟨C₃ * C₁, C₄ * C₂, mul_pos hC₃ hC₁, mul_pos hC₄ hC₂, fun z ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h z; exact ⟨by nlinarith, by nlinarith⟩

end TraceBoundsAndNormEquiv

end Papers.arxiv_2609_14947
