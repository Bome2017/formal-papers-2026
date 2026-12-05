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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_14947.Defs
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Invertibility of the Shifted State Operator and Modified Bessel Kernel

Formalizes Lemma `lem:shift` (`eq:shiftequiv`, `eq:B0inv`, `eq:shiftker`) of the heavy-chain
paper:

1. **Unshifted and shifted operators (`eq:B0inv`)**: `shiftB0Op` / `shiftB0Equiv` isometrically
   identifies `ChainStateSpace c₀ hc₀` with `L²(0, 1) × L²(0, 1) × ℝ`, with explicit inverse
   `shiftB0Inv` (`u(x) = a / √c₀ - ∫_x^1 (f(s)/√s) ds`, `w(x) = (1/√x) ∫_0^x g(s) ds`), and
   `shiftBLamOp lam := shiftB0Op + lam • shiftCOp`.
2. **Compactness and Fredholm index zero**: `shiftCOp ∘L shiftB0Inv` decomposes into the compact
   Hilbert–Schmidt operators `impulseWeightedOp` and `-poincareIntegralOp` plus a rank-1 trolley
   trace operator, so `shiftBLamOp lam ∘L shiftB0Inv = 1 + lam • (shiftCOp ∘L shiftB0Inv)` is
   Fredholm of index `0`.
3. **Injectivity and radial Bessel kernel (`eq:shiftker`)**: energy integration by parts proves
   `Function.Injective (shiftBLamOp c₀ hc₀ lam)` for every `lam : ℝ`. On `(0, ∞)`, smooth
   kernel elements solve `u_{rr} + u_r/r - λ² u = 0`, whose `K₀(λ r)` component is excluded by
   infinite derivative energy (`∫₀² r (K₀'(λ r))² dr = ∞`) and whose `I₀(λ r)` component
   vanishes from `u(1) = 0` (`I₀(2λ) > 0`).
4. **Topological isomorphism and norm equivalence (`eq:shiftequiv`)**: `shiftBLamEquiv lam` and
   two-sided norm equivalence `C₁ N_u² ≤ ‖√x u_x + λ w‖² + ‖u_t + λ u‖² + c₀ u(1)² ≤ C₂ N_u²`.

## Source correspondence

- `\label{lem:shift}`, `\label{eq:shiftequiv}`, `\label{eq:B0inv}`, `\label{eq:shiftker}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

namespace Papers.arxiv_2609_14947

/-- Codomain Hilbert space `L²(0, 1) × L²(0, 1) × ℝ` for the shifted state operator `ℬ_λ`. -/
abbrev ShiftSpace : Type := WithLp 2 (WithLp 2 (L2Chain × L2Chain) × ℝ)

/-! ### Unshifted isomorphism `ℬ₀`, explicit inverse \eqref{eq:B0inv}, and `ℬ_λ` -/

section ShiftedOperators

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private theorem chainVGrad_eq_fst (u : ChainV c₀ hc₀) :
    chainVGrad c₀ hc₀ u = (chainVEquiv c₀ hc₀ u).fst := by
  let L2 : ChainV c₀ hc₀ →L[ℝ] L2Chain :=
    WithLp.fstL 2 ℝ L2Chain ℝ ∘L (chainVEquiv c₀ hc₀).toContinuousLinearEquiv
  have heq : chainVGrad c₀ hc₀ = L2 := by
    refine ContinuousLinearMap.ext_on ((denseRange_toChainV c₀ hc₀).mono Submodule.subset_span) ?_
    rintro _ ⟨φ, rfl⟩
    simp only [L2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.fstL_apply,
      chainVGrad_toChainV, chainVEquiv_toChainV, WithLp.toLp_fst]
  exact congrArg (fun T : ChainV c₀ hc₀ →L[ℝ] L2Chain ↦ T u) heq

private theorem chainVTrace_eq_snd (u : ChainV c₀ hc₀) :
    chainVTrace c₀ hc₀ u = (1 / √c₀) * (chainVEquiv c₀ hc₀ u).snd := by
  let L2 : ChainV c₀ hc₀ →L[ℝ] ℝ :=
    (1 / √c₀) • (WithLp.sndL 2 ℝ L2Chain ℝ ∘L (chainVEquiv c₀ hc₀).toContinuousLinearEquiv)
  have heq : chainVTrace c₀ hc₀ = L2 := by
    refine ContinuousLinearMap.ext_on ((denseRange_toChainV c₀ hc₀).mono Submodule.subset_span) ?_
    rintro _ ⟨φ, rfl⟩
    simp only [L2, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.sndL_apply, chainVTrace_toChainV,
      chainVEquiv_toChainV, WithLp.toLp_snd, smul_eq_mul]
    field_simp [hc₀.ne']
  exact congrArg (fun T : ChainV c₀ hc₀ →L[ℝ] ℝ ↦ T u) heq

/-- Isometric equivalence `ℬ₀ : ChainStateSpace c₀ hc₀ ≃ₗᵢ[ℝ] ShiftSpace` sending `(u, v)` to
`((√x u_x, v), √c₀ u(1))`. -/
@[expose] def shiftB0Equiv : ChainStateSpace c₀ hc₀ ≃ₗᵢ[ℝ] ShiftSpace where
  toFun z := WithLp.toLp 2
    (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd), √c₀ * chainVTrace c₀ hc₀ z.fst)
  invFun y := WithLp.toLp 2
    ((chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (y.fst.fst, y.snd)), y.fst.snd)
  map_add' z w := by
    rw [WithLp.ext_iff]
    refine Prod.ext (by rw [WithLp.ext_iff]; exact Prod.ext (map_add _ _ _) rfl) ?_
    simp [map_add, mul_add]
  map_smul' r z := by
    rw [WithLp.ext_iff, RingHom.id_apply]
    refine Prod.ext (by rw [WithLp.ext_iff]; exact Prod.ext (map_smul _ _ _) rfl) ?_
    simp [map_smul, smul_eq_mul]; ring
  left_inv z := by
    rw [WithLp.ext_iff]
    refine Prod.ext ?_ rfl
    have heq : WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, √c₀ * chainVTrace c₀ hc₀ z.fst) =
        chainVEquiv c₀ hc₀ z.fst := by
      rw [WithLp.ext_iff]
      refine Prod.ext (chainVGrad_eq_fst c₀ hc₀ z.fst) ?_
      change √c₀ * chainVTrace c₀ hc₀ z.fst = (chainVEquiv c₀ hc₀ z.fst).snd
      rw [chainVTrace_eq_snd c₀ hc₀ z.fst]
      field_simp [hc₀.ne']
    simp [heq]
  right_inv y := by
    let u := (chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (y.fst.fst, y.snd))
    have h1 : chainVGrad c₀ hc₀ u = y.fst.fst := by
      rw [chainVGrad_eq_fst c₀ hc₀ u]; simp [u]
    have h2 : √c₀ * chainVTrace c₀ hc₀ u = y.snd := by
      rw [chainVTrace_eq_snd c₀ hc₀ u]
      simp only [u, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]
      field_simp [hc₀.ne']
    rw [WithLp.ext_iff]
    exact Prod.ext (by rw [WithLp.ext_iff]; exact Prod.ext h1 rfl) h2
  norm_map' z := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd),
      √c₀ * chainVTrace c₀ hc₀ z.fst)‖ = ‖z‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, norm_sq_chainStateSpace]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hc₀.le]

/-- Bounded linear operator `ℬ₀ : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace`. -/
@[expose] def shiftB0Op : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace :=
  (shiftB0Equiv c₀ hc₀).toContinuousLinearEquiv.toContinuousLinearMap

/-- Explicit inverse `ℬ₀⁻¹ : ShiftSpace →L[ℝ] ChainStateSpace c₀ hc₀` of \eqref{eq:B0inv}. -/
@[expose] def shiftB0Inv : ShiftSpace →L[ℝ] ChainStateSpace c₀ hc₀ :=
  (shiftB0Equiv c₀ hc₀).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem shiftB0Equiv_apply (z : ChainStateSpace c₀ hc₀) :
    shiftB0Equiv c₀ hc₀ z = WithLp.toLp 2
      (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd), √c₀ * chainVTrace c₀ hc₀ z.fst) := rfl

@[simp]
theorem shiftB0Equiv_symm_apply (y : ShiftSpace) :
    (shiftB0Equiv c₀ hc₀).symm y = WithLp.toLp 2
      ((chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (y.fst.fst, y.snd)), y.fst.snd) := rfl

@[simp]
theorem shiftB0Op_apply (z : ChainStateSpace c₀ hc₀) :
    shiftB0Op c₀ hc₀ z = WithLp.toLp 2
      (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst, z.snd), √c₀ * chainVTrace c₀ hc₀ z.fst) := rfl

@[simp]
theorem shiftB0Inv_apply (y : ShiftSpace) :
    shiftB0Inv c₀ hc₀ y = WithLp.toLp 2
      ((chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (y.fst.fst, y.snd)), y.fst.snd) := rfl

@[simp]
theorem shiftB0Op_comp_shiftB0Inv :
    (shiftB0Op c₀ hc₀).comp (shiftB0Inv c₀ hc₀) = ContinuousLinearMap.id ℝ ShiftSpace := by
  ext y; exact (shiftB0Equiv c₀ hc₀).apply_symm_apply y

@[simp]
theorem shiftB0Inv_comp_shiftB0Op :
    (shiftB0Inv c₀ hc₀).comp (shiftB0Op c₀ hc₀) =
      ContinuousLinearMap.id ℝ (ChainStateSpace c₀ hc₀) := by
  ext z; exact (shiftB0Equiv c₀ hc₀).symm_apply_apply z

/-- Base norm identity `‖ℬ₀ z‖² = N_u(z)²` (`lem:shift`). -/
theorem shiftB0Op_norm_sq (z : ChainStateSpace c₀ hc₀) :
    ‖shiftB0Op c₀ hc₀ z‖ ^ 2 =
      ‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 + c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  change ‖shiftB0Equiv c₀ hc₀ z‖ ^ 2 = _
  rw [(shiftB0Equiv c₀ hc₀).norm_map, norm_sq_chainStateSpace]

/-- Explicit displacement formula \eqref{eq:B0inv} for `ℬ₀⁻¹(f, g, a)`:
`u(x) = a / √c₀ - ∫_x^1 (f(s) / √s) ds`. -/
theorem shiftB0Inv_fst_ae_eq (y : ShiftSpace) :
    (chainVToL2 c₀ hc₀ (shiftB0Inv c₀ hc₀ y).fst : ℝ → ℝ) =ᵐ[μ01]
      fun x ↦ y.snd / √c₀ - poincareIntegralVal y.fst.fst x := by
  let u := (shiftB0Inv c₀ hc₀ y).fst
  have hgrad : chainVGrad c₀ hc₀ u = y.fst.fst := by
    rw [chainVGrad_eq_fst c₀ hc₀ u]
    simp [u]
  have htrace : chainVTrace c₀ hc₀ u = y.snd / √c₀ := by
    rw [chainVTrace_eq_snd c₀ hc₀ u]
    simp only [u, shiftB0Inv_apply, WithLp.toLp_fst, LinearIsometryEquiv.apply_symm_apply,
      WithLp.toLp_snd]
    ring
  filter_upwards [chainVToL2_ae_eq c₀ hc₀ u] with x hx
  rw [hx, hgrad, htrace]

/-- Explicit companion formula \eqref{eq:B0inv} for `ℬ₀⁻¹(f, g, a)`:
`w(x) = (1 / √x) ∫_0^x g(s) ds`. -/
theorem impulseWeightedOp_shiftB0Inv_snd_ae_eq (y : ShiftSpace) :
    (impulseWeightedOp (shiftB0Inv c₀ hc₀ y).snd : ℝ → ℝ) =ᵐ[μ01]
      impulseWeightedVal y.fst.snd := by
  simpa using impulseWeightedOp_ae_eq y.fst.snd

/-- Lower-order shift perturbation `𝒞(u, v) = (w, j u, 0)` where `w = impulseWeightedOp v`. -/
@[expose] def shiftCOp : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace where
  toFun z := WithLp.toLp 2 (WithLp.toLp 2 (impulseWeightedOp z.snd, chainVToL2 c₀ hc₀ z.fst), 0)
  map_add' z w := by
    rw [WithLp.ext_iff]
    refine Prod.ext (by rw [WithLp.ext_iff]; exact Prod.ext (map_add _ _ _) (map_add _ _ _))
      (add_zero _).symm
  map_smul' r z := by
    rw [WithLp.ext_iff, RingHom.id_apply]
    refine Prod.ext (by rw [WithLp.ext_iff]; exact Prod.ext (map_smul _ _ _) (map_smul _ _ _))
      (smul_zero _).symm
  cont := by fun_prop

@[simp]
theorem shiftCOp_apply (z : ChainStateSpace c₀ hc₀) :
    shiftCOp c₀ hc₀ z =
      WithLp.toLp 2 (WithLp.toLp 2 (impulseWeightedOp z.snd, chainVToL2 c₀ hc₀ z.fst), 0) := rfl

/-- Shifted state operator `ℬ_λ = ℬ₀ + λ 𝒞` (`lem:shift`). -/
@[expose] def shiftBLamOp (lam : ℝ) : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace :=
  shiftB0Op c₀ hc₀ + lam • shiftCOp c₀ hc₀

@[simp]
theorem shiftBLamOp_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    shiftBLamOp c₀ hc₀ lam z = WithLp.toLp 2
      (WithLp.toLp 2 (chainVGrad c₀ hc₀ z.fst + lam • impulseWeightedOp z.snd,
        z.snd + lam • chainVToL2 c₀ hc₀ z.fst), √c₀ * chainVTrace c₀ hc₀ z.fst) := by
  unfold shiftBLamOp
  rw [add_apply, smul_apply, shiftB0Op_apply, shiftCOp_apply, WithLp.ext_iff]
  refine Prod.ext ?_ (by simp)
  rw [WithLp.ext_iff]
  exact Prod.ext rfl rfl

/-- Squared norm formula for `ℬ_λ z`:
`‖√x u_x + λ w‖² + ‖v + λ u‖² + c₀ u(1)²` (`eq:shiftequiv`). -/
theorem shiftBLamOp_norm_sq (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 =
      ‖chainVGrad c₀ hc₀ z.fst + lam • impulseWeightedOp z.snd‖ ^ 2 +
        ‖z.snd + lam • chainVToL2 c₀ hc₀ z.fst‖ ^ 2 +
        c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 := by
  rw [shiftBLamOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt hc₀.le]

end ShiftedOperators

/-! ### Compactness of `𝒞 ∘ ℬ₀⁻¹` and Fredholm index zero -/

section CompactFredholm

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private def shiftProjFst : ShiftSpace →L[ℝ] L2Chain :=
  WithLp.fstL 2 ℝ L2Chain L2Chain ∘L WithLp.fstL 2 ℝ (WithLp 2 (L2Chain × L2Chain)) ℝ

private def shiftProjSnd : ShiftSpace →L[ℝ] L2Chain :=
  WithLp.sndL 2 ℝ L2Chain L2Chain ∘L WithLp.fstL 2 ℝ (WithLp 2 (L2Chain × L2Chain)) ℝ

private def shiftProjTrace : ShiftSpace →L[ℝ] ℝ :=
  WithLp.sndL 2 ℝ (WithLp 2 (L2Chain × L2Chain)) ℝ

private def shiftInclFst : L2Chain →L[ℝ] ShiftSpace where
  toFun f := WithLp.toLp 2 (WithLp.toLp 2 (f, (0 : L2Chain)), (0 : ℝ))
  map_add' f g := by rw [WithLp.ext_iff]; refine Prod.ext (by rw [WithLp.ext_iff]; simp) (by simp)
  map_smul' r f := by
    rw [WithLp.ext_iff]; refine Prod.ext (by rw [WithLp.ext_iff]; simp) (by simp)
  cont := by fun_prop

private theorem shiftInclFst_apply (f : L2Chain) :
    shiftInclFst f = WithLp.toLp 2 (WithLp.toLp 2 (f, (0 : L2Chain)), (0 : ℝ)) := rfl

private def shiftInclSnd : L2Chain →L[ℝ] ShiftSpace where
  toFun g := WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Chain), g), (0 : ℝ))
  map_add' f g := by rw [WithLp.ext_iff]; refine Prod.ext (by rw [WithLp.ext_iff]; simp) (by simp)
  map_smul' r f := by
    rw [WithLp.ext_iff]; refine Prod.ext (by rw [WithLp.ext_iff]; simp) (by simp)
  cont := by fun_prop

private theorem shiftInclSnd_apply (g : L2Chain) :
    shiftInclSnd g = WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Chain), g), (0 : ℝ)) := rfl

private def constOneL2 : L2Chain :=
  BoundedContinuousFunction.toLp 2 μ01 ℝ (BoundedContinuousFunction.const ℝ (1 : ℝ))

private def shiftTraceLift (c₀ : ℝ) : ℝ →L[ℝ] ShiftSpace :=
  (1 / √c₀) • ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Chain), constOneL2), (0 : ℝ)))

/-- Compactness of `𝒞 ∘ ℬ₀⁻¹` on `ShiftSpace` (`lem:shift`): `impulseWeightedOp` and
`-poincareIntegralOp` are compact Hilbert–Schmidt operators, and the trolley trace term has
rank one. -/
theorem isCompactOperator_shiftCOp_comp_shiftB0Inv :
    IsCompactOperator ((shiftCOp c₀ hc₀).comp (shiftB0Inv c₀ hc₀)) := by
  let K1 : ShiftSpace →L[ℝ] ShiftSpace :=
    (shiftInclFst).comp (impulseWeightedOp.comp shiftProjSnd)
  let K2 : ShiftSpace →L[ℝ] ShiftSpace :=
    (shiftInclSnd).comp ((-poincareIntegralOp).comp shiftProjFst)
  let K3 : ShiftSpace →L[ℝ] ShiftSpace :=
    (shiftTraceLift c₀).comp shiftProjTrace
  have hcomp : (shiftCOp c₀ hc₀).comp (shiftB0Inv c₀ hc₀) = K1 + K2 + K3 := by
    ext y
    rw [WithLp.ext_iff]
    refine Prod.ext ?_ ?_
    · rw [WithLp.ext_iff]
      refine Prod.ext ?_ ?_
      · simp [K1, K2, K3, shiftProjFst, shiftProjSnd, shiftProjTrace, shiftInclFst_apply,
          shiftInclSnd_apply, shiftTraceLift]
      · simp only [ContinuousLinearMap.comp_apply, shiftCOp_apply, shiftB0Inv_apply, add_apply,
          WithLp.ofLp_add, WithLp.ofLp_toLp, Prod.fst_add, Prod.snd_add, WithLp.toLp_fst,
          WithLp.toLp_snd, K1, K2, K3, shiftInclFst_apply, shiftInclSnd_apply, shiftTraceLift,
          shiftProjFst, shiftProjSnd, shiftProjTrace, neg_apply, WithLp.fstL_apply,
          WithLp.sndL_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, zero_add]
        let u := (chainVEquiv c₀ hc₀).symm (WithLp.toLp 2 (y.fst.fst, y.snd))
        have hgrad : chainVGrad c₀ hc₀ u = y.fst.fst := by
          rw [chainVGrad_eq_fst c₀ hc₀ u]; simp [u]
        have htrace : chainVTrace c₀ hc₀ u = y.snd / √c₀ := by
          rw [chainVTrace_eq_snd c₀ hc₀ u]
          simp only [u, LinearIsometryEquiv.apply_symm_apply, WithLp.toLp_snd]
          ring
        have hconst : (1 / √c₀) • (y.snd • constOneL2) =
            BoundedContinuousFunction.toLp 2 μ01 ℝ
              (BoundedContinuousFunction.const ℝ (y.snd / √c₀)) := by
          rw [smul_smul, one_div_mul_eq_div]
          change (y.snd / √c₀) • BoundedContinuousFunction.toLp 2 μ01 ℝ
              (BoundedContinuousFunction.const ℝ (1 : ℝ)) = _
          rw [← map_smul]
          congr 1
          ext x
          simp [BoundedContinuousFunction.const_apply]
        rw [chainVToL2_apply, hgrad, htrace, ← hconst, sub_eq_add_neg, add_comm]
    · simp [K1, K2, K3, shiftProjFst, shiftProjSnd, shiftProjTrace, shiftInclFst_apply,
        shiftInclSnd_apply, shiftTraceLift]
  have hK1 : IsCompactOperator K1 :=
    ((isCompactOperator_impulseWeightedOp.comp_clm shiftProjSnd).clm_comp shiftInclFst)
  have hK2 : IsCompactOperator K2 :=
    (((isCompactOperator_poincareIntegralOp.neg).comp_clm shiftProjFst).clm_comp shiftInclSnd)
  have hK3_fin : ((shiftTraceLift c₀ : ℝ →L[ℝ] ShiftSpace) :
      ℝ →ₗ[ℝ] ShiftSpace).HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  have hK3 : IsCompactOperator K3 :=
    (LinearMap.HasFiniteRange.isCompactOperator hK3_fin).comp_clm shiftProjTrace
  rw [hcomp]
  exact (hK1.add hK2).add hK3

/-- Decomposition `ℬ_λ ∘ ℬ₀⁻¹ = I + λ (𝒞 ∘ ℬ₀⁻¹)` (`lem:shift`). -/
theorem shiftBLamOp_comp_shiftB0Inv_eq (lam : ℝ) :
    (shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀) =
      ContinuousLinearMap.id ℝ ShiftSpace +
        lam • ((shiftCOp c₀ hc₀).comp (shiftB0Inv c₀ hc₀)) := by
  unfold shiftBLamOp
  rw [ContinuousLinearMap.add_comp, shiftB0Op_comp_shiftB0Inv, ContinuousLinearMap.smul_comp]

/-- `ℬ_λ ∘ ℬ₀⁻¹` is a Fredholm operator (`lem:shift`). -/
theorem isFredholm_shiftBLamOp_comp_shiftB0Inv (lam : ℝ) :
    ContinuousLinearMap.IsFredholm ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)) := by
  rw [shiftBLamOp_comp_shiftB0Inv_eq]
  exact TauCeti.isFredholm_one_add
    ((isCompactOperator_shiftCOp_comp_shiftB0Inv c₀ hc₀).smul lam)

/-- `ℬ_λ ∘ ℬ₀⁻¹` has Fredholm index `0` (`lem:shift`). -/
theorem index_shiftBLamOp_comp_shiftB0Inv (lam : ℝ) :
    ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)).index = 0 := by
  rw [shiftBLamOp_comp_shiftB0Inv_eq]
  exact ContinuousLinearMap.index_one_add_eq_zero
    ((isCompactOperator_shiftCOp_comp_shiftB0Inv c₀ hc₀).smul lam)

/-- `shiftBLamOp c₀ hc₀ lam` is a Fredholm operator of index `0`. -/
theorem isFredholm_shiftBLamOp (lam : ℝ) :
    ContinuousLinearMap.IsFredholm (shiftBLamOp c₀ hc₀ lam) := by
  have heq : shiftBLamOp c₀ hc₀ lam =
      ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)).comp
        (shiftB0Equiv c₀ hc₀).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext z
    exact congrArg (shiftBLamOp c₀ hc₀ lam) ((shiftB0Equiv c₀ hc₀).symm_apply_apply z).symm
  rw [heq]
  exact (isFredholm_shiftBLamOp_comp_shiftB0Inv c₀ hc₀ lam).comp_equiv
    (shiftB0Equiv c₀ hc₀).toContinuousLinearEquiv

theorem index_shiftBLamOp (lam : ℝ) :
    (shiftBLamOp c₀ hc₀ lam).index = 0 := by
  have heq : shiftBLamOp c₀ hc₀ lam =
      ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)).comp
        (shiftB0Equiv c₀ hc₀).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext z
    exact congrArg (shiftBLamOp c₀ hc₀ lam) ((shiftB0Equiv c₀ hc₀).symm_apply_apply z).symm
  rw [heq, ContinuousLinearMap.index_comp_equiv]
  exact index_shiftBLamOp_comp_shiftB0Inv c₀ hc₀ lam

end CompactFredholm

/-! ### Injectivity by energy IBP and radial Modified Bessel kernel \eqref{eq:shiftker} -/

section InjectivityAndBesselKernel

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

private theorem integrableOn_div_sqrt_Ioc_local (f : L2Chain) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun s ↦ f s / √s) (Set.Ioc ε 1) volume := by
  have hf1 : IntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable (by norm_num)
  have hf_ioc : IntegrableOn (f : ℝ → ℝ) (Set.Ioc ε 1) volume :=
    (hf1.mono_set (Set.Ioo_subset_Ioo_left hε.le)).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hbd : ∀ᵐ s ∂(volume.restrict (Set.Ioc ε 1)), ‖f s / √s‖ ≤ (1 / √ε) * ‖f s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpos : 0 < √s := Real.sqrt_pos.mpr (lt_trans hε hs.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv, one_div,
      mul_comm]
    have hsqrt : √ε ≤ √s := Real.sqrt_le_sqrt hs.1.le
    gcongr
  have h_eq : (fun s ↦ f s / √s) = fun s ↦ f s * (√s)⁻¹ := by ext s; rw [div_eq_mul_inv]
  rw [h_eq]
  exact (hf_ioc.norm.const_mul (1 / √ε)).mono'
    (hf_ioc.aestronglyMeasurable.mul Real.continuous_sqrt.measurable.inv.aestronglyMeasurable)
    (by filter_upwards [hbd] with s hs; simpa [div_eq_mul_inv, Real.norm_eq_abs] using hs)

private theorem abs_poincareIntegralVal_le (f : L2Chain) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    |poincareIntegralVal f ε| ≤ √(-Real.log ε) * ‖f‖ := by
  let kerFn : ℝ → ℝ := (Set.Ioo ε 1).indicator (fun s ↦ 1 / √s)
  have hmeas : AEStronglyMeasurable kerFn μ01 :=
    ((measurable_const.div Real.continuous_sqrt.measurable).indicator
      measurableSet_Ioo).aestronglyMeasurable
  have hbd : ∀ s : ℝ, ‖kerFn s‖ ≤ 1 / √ε := fun s ↦ by
    dsimp only [kerFn]
    by_cases hs : s ∈ Set.Ioo ε 1
    · rw [Set.indicator_of_mem hs, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (lt_trans hε.1 hs.1)))]
      have hsqrt : √ε ≤ √s := Real.sqrt_le_sqrt hs.1.le
      gcongr
      exact Real.sqrt_pos.mpr hε.1
    · rw [Set.indicator_of_notMem hs, norm_zero]
      positivity
  have : IsFiniteMeasure μ01 :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  have hmemLp : MemLp kerFn 2 μ01 := MemLp.of_bound hmeas (1 / √ε) (Eventually.of_forall hbd)
  let kerLp : L2Chain := hmemLp.toLp kerFn
  have hcoe : (kerLp : ℝ → ℝ) =ᵐ[μ01] kerFn := hmemLp.coeFn_toLp
  have hinter : Set.Ioo ε 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo ε 1 :=
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hε.1.le)
  have hinner : ⟪kerLp, f⟫_ℝ = poincareIntegralVal f ε := by
    rw [MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪kerLp s, f s⟫_ℝ) =ᵐ[μ01]
        (Set.Ioo ε 1).indicator (fun s ↦ f s / √s) := by
      filter_upwards [hcoe] with s hs
      rw [hs, RCLike.inner_apply, conj_trivial]
      by_cases hm : s ∈ Set.Ioo ε 1
      · simp [kerFn, hm, div_eq_mul_inv, mul_comm]
      · simp [kerFn, hm]
    change ∫ s, ⟪kerLp s, f s⟫_ℝ ∂μ01 = ∫ s in Set.Ioc ε 1, f s / √s
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter, integral_Ioc_eq_integral_Ioo]
  have hnorm_sq : ‖kerLp‖ ^ 2 = -Real.log ε := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have h_ae : (fun s ↦ ⟪kerLp s, kerLp s⟫_ℝ) =ᵐ[μ01]
        (Set.Ioo ε 1).indicator (fun s ↦ s⁻¹) := by
      filter_upwards [hcoe] with s hs
      rw [hs, RCLike.inner_apply, conj_trivial]
      by_cases hm : s ∈ Set.Ioo ε 1
      · have hspos : 0 < s := lt_trans hε.1 hm.1
        simp only [kerFn, Set.indicator_of_mem hm, one_div, ← mul_inv,
          Real.mul_self_sqrt hspos.le]
      · simp [kerFn, hm]
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hε.2.le, integral_inv_of_pos hε.1 zero_lt_one,
      one_div, Real.log_inv]
  have hnorm : ‖kerLp‖ = √(-Real.log ε) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [hnorm_sq, Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hε.1.le hε.2.le))]
  have hcs := abs_real_inner_le_norm kerLp f
  rwa [hinner, hnorm] at hcs

private theorem energy_ibp_shiftBLamOp_bound {lam : ℝ} {z : ChainStateSpace c₀ hc₀}
    (hz : shiftBLamOp c₀ hc₀ lam z = 0) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in Set.Ioo ε 1, chainVGrad c₀ hc₀ z.fst x * chainVGrad c₀ hc₀ z.fst x ≤
      |lam| * (√ε * ‖z.snd‖) * (√(-Real.log ε) * ‖chainVGrad c₀ hc₀ z.fst‖) := by
  let f := chainVGrad c₀ hc₀ z.fst
  let w := impulseWeightedOp z.snd
  have hf_eq : f = -(lam • w) := by
    have h1 := congrArg (WithLp.fst ∘ WithLp.fst) hz
    simp only [Function.comp_apply, shiftBLamOp_apply, WithLp.toLp_fst, WithLp.zero_fst] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hv_eq : z.snd = -(lam • chainVToL2 c₀ hc₀ z.fst) := by
    have h2 := congrArg (WithLp.snd ∘ WithLp.fst) hz
    simp only [Function.comp_apply, shiftBLamOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.zero_fst, WithLp.zero_snd] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have htr0 : chainVTrace c₀ hc₀ z.fst = 0 := by
    have h3 := congrArg WithLp.snd hz
    simp only [shiftBLamOp_apply, WithLp.toLp_snd, WithLp.zero_snd, mul_eq_zero,
      Real.sqrt_eq_zero'] at h3
    exact h3.resolve_left (not_le_of_gt hc₀)
  let μ : Measure ℝ := volume.restrict (Set.Ioo ε 1)
  have hμ_le : μ ≤ μ01 := Measure.restrict_mono (Set.Ioo_subset_Ioo_left hε.1.le) le_rfl
  have hf_ae : (f : ℝ → ℝ) =ᵐ[μ]
      fun x ↦ -lam * ((1 / √x) * ∫ t in Set.Ioo 0 x, z.snd t) := by
    have h_l2 : (f : ℝ → ℝ) =ᵐ[μ01] fun x ↦ -(lam * w x) := by
      rw [hf_eq]
      filter_upwards [Lp.coeFn_neg (lam • w), Lp.coeFn_smul lam w] with x hx1 hx2
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
      rw [hx1, hx2]
    filter_upwards [ae_mono hμ_le h_l2, ae_mono hμ_le (impulseWeightedOp_ae_eq z.snd),
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
    have hxpos : 0 < x := lt_trans hε.1 hxIoo.1
    have hw_val : impulseWeightedVal z.snd x = (1 / √x) * ∫ t in Set.Ioo 0 x, z.snd t := by
      change (if 0 < x then (1 / √x) * ∫ t in Set.Ioo 0 x, z.snd t else 0) = _
      exact ite_eq_left_iff.mpr fun h ↦ absurd hxpos h
    rw [hx1, hx2, hw_val]
    ring
  have hv_ae : (z.snd : ℝ → ℝ) =ᵐ[μ] fun t ↦ lam * poincareIntegralVal f t := by
    have h_l2 : (z.snd : ℝ → ℝ) =ᵐ[μ01] fun t ↦ -(lam * chainVToL2 c₀ hc₀ z.fst t) := by
      rw [hv_eq]
      filter_upwards [Lp.coeFn_neg (lam • chainVToL2 c₀ hc₀ z.fst),
        Lp.coeFn_smul lam (chainVToL2 c₀ hc₀ z.fst)] with t ht1 ht2
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at ht1 ht2
      rw [ht1, ht2]
    filter_upwards [ae_mono hμ_le h_l2,
      ae_mono hμ_le (chainVToL2_ae_eq c₀ hc₀ z.fst)] with t ht1 ht2
    rw [ht1, ht2, htr0]
    ring
  have hv01_int : IntegrableOn (z.snd : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp z.snd).integrable (by norm_num)
  have hsplit : ∀ x ∈ Set.Ioo ε 1,
      ∫ t in Set.Ioo 0 x, z.snd t =
        (∫ t in Set.Ioo 0 ε, z.snd t) + ∫ t in Set.Ioo ε x, z.snd t := fun x hx ↦ by
    have hi1 : IntervalIntegrable (z.snd : ℝ → ℝ) volume 0 ε :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.1.le).mpr
        ((hv01_int.mono_set (Set.Ioo_subset_Ioo_right hε.2.le)).congr_set_ae Ioo_ae_eq_Ioc.symm)
    have hi2 : IntervalIntegrable (z.snd : ℝ → ℝ) volume ε x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr
        ((hv01_int.mono_set (Set.Ioo_subset_Ioo hε.1.le hx.2.le)).congr_set_ae
          Ioo_ae_eq_Ioc.symm)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [intervalIntegral.integral_of_le hε.1.le, intervalIntegral.integral_of_le hx.1.le,
      intervalIntegral.integral_of_le (lt_trans hε.1 hx.1).le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo] at hadd
    exact hadd.symm
  have h1_int : Integrable (fun x ↦ f x / √x) μ :=
    (integrableOn_div_sqrt_Ioc_local f hε.1).mono_set Set.Ioo_subset_Ioc_self
  have h2_int : Integrable (z.snd : ℝ → ℝ) μ := Integrable.mono_measure hv01_int hμ_le
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ (f p.1 / √p.1) * z.snd p.2
  have hF_int : Integrable F (μ.prod μ) := (h1_int.mul_prod h2_int).indicator hS
  have hswap := MeasureTheory.integral_integral_swap (f := fun x t ↦ F (x, t)) hF_int
  have hF_left : ∀ᵐ x ∂μ, ∫ t, F (x, t) ∂μ = (f x / √x) * ∫ t in Set.Ioo ε x, z.snd t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hfun : (fun t ↦ F (x, t)) = (Set.Iio x).indicator (fun t ↦ (f x / √x) * z.snd t) := by
      ext t; by_cases ht : t < x <;> simp [F, S, ht]
    have hinter : Set.Iio x ∩ Set.Ioo ε 1 = Set.Ioo ε x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx.2⟩⟩
    rw [hfun, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hinter, integral_const_mul]
  have hF_right : ∀ᵐ t ∂μ, ∫ x, F (x, t) ∂μ = lam * poincareIntegralVal f t ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hv_ae] with t ht hvt
    have hfun : (fun x ↦ F (x, t)) = (Set.Ioi t).indicator (fun x ↦ (f x / √x) * z.snd t) := by
      ext x; by_cases hx : t < x <;> simp [F, S, hx]
    have hinter : Set.Ioi t ∩ Set.Ioo ε 1 = Set.Ioo t 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ht.1.trans h1, h3⟩⟩
    have hpoin : ∫ x in Set.Ioo t 1, f x / √x = poincareIntegralVal f t := by
      change _ = ∫ x in Set.Ioc t 1, f x / √x
      exact integral_Ioc_eq_integral_Ioo.symm
    rw [hfun, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hinter, integral_mul_const, hpoin, hvt]
    ring
  have htri : ∫ x in Set.Ioo ε 1, (f x / √x) * ∫ t in Set.Ioo ε x, z.snd t =
      lam * ∫ t in Set.Ioo ε 1, poincareIntegralVal f t ^ 2 := by
    calc ∫ x in Set.Ioo ε 1, (f x / √x) * ∫ t in Set.Ioo ε x, z.snd t
        = ∫ x in Set.Ioo ε 1, ∫ t in Set.Ioo ε 1, F (x, t) :=
            (integral_congr_ae hF_left).symm
      _ = ∫ t in Set.Ioo ε 1, ∫ x in Set.Ioo ε 1, F (x, t) := hswap
      _ = ∫ t in Set.Ioo ε 1, lam * poincareIntegralVal f t ^ 2 :=
            integral_congr_ae hF_right
      _ = lam * ∫ t in Set.Ioo ε 1, poincareIntegralVal f t ^ 2 := integral_const_mul _ _
  have htri_int : IntegrableOn (fun x ↦ (f x / √x) * ∫ t in Set.Ioo ε x, z.snd t)
      (Set.Ioo ε 1) volume :=
    hF_int.integral_prod_left.congr hF_left
  let P0 : ℝ := ∫ t in Set.Ioo 0 ε, z.snd t
  have hff_ae : (fun x ↦ f x * f x) =ᵐ[volume.restrict (Set.Ioo ε 1)] fun x ↦
      (-lam * P0) * (f x / √x) - lam * ((f x / √x) * ∫ t in Set.Ioo ε x, z.snd t) := by
    filter_upwards [hf_ae, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    calc f x * f x = f x * (-lam * ((1 / √x) * ∫ t in Set.Ioo 0 x, z.snd t)) := by rw [hfx]
      _ = f x * (-lam * ((1 / √x) * (P0 + ∫ t in Set.Ioo ε x, z.snd t))) := by
            rw [hsplit x hx]
      _ = (-lam * P0) * (f x / √x) - lam * ((f x / √x) * ∫ t in Set.Ioo ε x, z.snd t) := by
            ring
  have hLHS_eq : ∫ x in Set.Ioo ε 1, f x * f x =
      (-lam * P0) * (∫ x in Set.Ioo ε 1, f x / √x) -
        lam ^ 2 * ∫ t in Set.Ioo ε 1, poincareIntegralVal f t ^ 2 := by
    rw [integral_congr_ae hff_ae,
      integral_sub (h1_int.const_mul (-lam * P0)) (htri_int.const_mul lam),
      integral_const_mul, integral_const_mul, htri]
    ring
  have hpoin_eq : ∫ x in Set.Ioo ε 1, f x / √x = poincareIntegralVal f ε := by
    change _ = ∫ x in Set.Ioc ε 1, f x / √x
    exact integral_Ioc_eq_integral_Ioo.symm
  have hsq_nonneg : 0 ≤ lam ^ 2 * ∫ t in Set.Ioo ε 1, poincareIntegralVal f t ^ 2 :=
    mul_nonneg (sq_nonneg lam) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle1 : ∫ x in Set.Ioo ε 1, f x * f x ≤ |lam| * |P0| * |poincareIntegralVal f ε| := by
    calc ∫ x in Set.Ioo ε 1, f x * f x
        = (-lam * P0) * poincareIntegralVal f ε -
            lam ^ 2 * ∫ t in Set.Ioo ε 1, poincareIntegralVal f t ^ 2 := by rw [hLHS_eq, hpoin_eq]
      _ ≤ (-lam * P0) * poincareIntegralVal f ε := by linarith
      _ ≤ |(-lam * P0) * poincareIntegralVal f ε| := le_abs_self _
      _ = |lam| * |P0| * |poincareIntegralVal f ε| := by simp [abs_mul]
  have hP0_bd : |P0| ≤ √ε * ‖z.snd‖ := abs_integral_L2Chain_Ioo_le z.snd hε.1.le hε.2.le
  have hU_bd : |poincareIntegralVal f ε| ≤ √(-Real.log ε) * ‖f‖ :=
    abs_poincareIntegralVal_le f hε
  calc ∫ x in Set.Ioo ε 1, f x * f x
      ≤ |lam| * |P0| * |poincareIntegralVal f ε| := hle1
    _ ≤ |lam| * (√ε * ‖z.snd‖) * (√(-Real.log ε) * ‖f‖) := by gcongr

/-- Injectivity of `shiftBLamOp c₀ hc₀ lam` for every `lam : ℝ` (`lem:shift`). -/
theorem injective_shiftBLamOp (lam : ℝ) : Function.Injective (shiftBLamOp c₀ hc₀ lam) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  let f := chainVGrad c₀ hc₀ z.fst
  have htr0 : chainVTrace c₀ hc₀ z.fst = 0 := by
    have hsnd := congrArg WithLp.snd hz
    simp only [shiftBLamOp_apply, WithLp.toLp_snd, WithLp.zero_snd, mul_eq_zero,
      Real.sqrt_eq_zero'] at hsnd
    exact hsnd.resolve_left (not_le_of_gt hc₀)
  have htend_lhs : Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioo ε 1, f x * f x) (𝓝[>] 0)
      (𝓝 (‖f‖ ^ 2)) := by
    have hint : IntegrableOn (fun x ↦ f x * f x) (Set.Ioo (0 : ℝ) 1) volume := by
      have h_eq : (fun x ↦ f x * f x) = fun x ↦ ⟪f x, f x⟫_ℝ := by
        ext x; rw [RCLike.inner_apply, conj_trivial]
      exact h_eq.symm ▸ L2.integrable_inner f f
    have hnorm : ∫ x in Set.Ioo (0 : ℝ) 1, f x * f x = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial]
    have hint_eq : (fun ε : ℝ ↦ ∫ x in Set.Ioo ε 1, f x * f x) =ᶠ[𝓝[>] 0]
        fun ε ↦ ∫ x in Set.Ioo (0 : ℝ) 1, (Set.Ioi ε).indicator (fun t ↦ f t * f t) x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have hinter : Set.Ioi ε ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo ε 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hε.1.trans h1, h3⟩⟩
      rw [integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, hinter]
    rw [← hnorm]
    refine Tendsto.congr' hint_eq.symm
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x * f x‖)
        (Filter.Eventually.of_forall fun _ ↦
          hint.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun x ↦ by
          by_cases hmem : x ∈ Set.Ioi ε
          · simp [hmem]
          · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg _)
        hint.integrable.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
    simp [Set.mem_Ioi.mpr hε.2]
  have htend_rhs : Tendsto (fun ε : ℝ ↦
      |lam| * (√ε * ‖z.snd‖) * (√(-Real.log ε) * ‖f‖)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.Continuous.mul_log (continuous_id : Continuous (fun x : ℝ ↦ x))).tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hsqrt : Tendsto (fun ε : ℝ ↦ √(-(ε * Real.log ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hmul.neg).sqrt
    have hev : (fun ε : ℝ ↦ |lam| * (√ε * ‖z.snd‖) * (√(-Real.log ε) * ‖f‖)) =ᶠ[𝓝[>] 0]
        fun ε ↦ (|lam| * ‖z.snd‖ * ‖f‖) * √(-(ε * Real.log ε)) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      calc |lam| * (√ε * ‖z.snd‖) * (√(-Real.log ε) * ‖f‖)
          = (|lam| * ‖z.snd‖ * ‖f‖) * (√ε * √(-Real.log ε)) := by ring
        _ = (|lam| * ‖z.snd‖ * ‖f‖) * √(-(ε * Real.log ε)) := by
              rw [← Real.sqrt_mul hε.1.le (-Real.log ε),
                show ε * -Real.log ε = -(ε * Real.log ε) by ring]
    refine Tendsto.congr' hev.symm ?_
    simpa using hsqrt.const_mul (|lam| * ‖z.snd‖ * ‖f‖)
  have hf_norm0 : ‖f‖ ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact energy_ibp_shiftBLamOp_bound c₀ hc₀ hz hε
  have hf0 : f = 0 := by
    have hsq0 : ‖f‖ ^ 2 = 0 := le_antisymm hf_norm0 (sq_nonneg _)
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
  have hu0 : z.fst = 0 := by
    have hsq0 : ‖z.fst‖ ^ 2 = 0 := by
      rw [norm_sq_chainV c₀ hc₀ z.fst, show chainVGrad c₀ hc₀ z.fst = f from rfl, hf0, htr0]
      norm_num
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)
  have hv0 : z.snd = 0 := by
    have hf_snd := congrArg (WithLp.snd ∘ WithLp.fst) hz
    simp only [Function.comp_apply, shiftBLamOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.zero_fst, WithLp.zero_snd, hu0, map_zero, smul_zero, add_zero] at hf_snd
    exact hf_snd
  rw [WithLp.ext_iff]
  exact Prod.ext hu0 hv0

/-- First-order system `u_r + λ w = 0`, `w_r + w/r + λ u = 0` yields the radial modified Bessel
ODE `u_{rr} + (1/r) u_r - λ² u = 0` \eqref{eq:shiftker}. -/
theorem shiftKer_ode_of_system {lam : ℝ} (hlam : lam ≠ 0) {u w : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Ioi 0))
    (h1 : ∀ r ∈ Set.Ioi (0 : ℝ), deriv u r + lam * w r = 0)
    (h2 : ∀ r ∈ Set.Ioi (0 : ℝ), deriv w r + w r / r + lam * u r = 0)
    {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    deriv (deriv u) r + (1 / r) * deriv u r - lam ^ 2 * u r = 0 := by
  have hev : w =ᶠ[𝓝 r] fun t ↦ -(1 / lam) * deriv u t := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    have ht1 := h1 t ht
    field_simp [hlam]
    linarith
  have hw_deriv : deriv w r = -(1 / lam) * deriv (deriv u) r := by
    have hd_diff : DifferentiableAt ℝ (deriv u) r := by
      have hdw : ContDiffOn ℝ 1 (derivWithin u (Set.Ioi 0)) (Set.Ioi 0) :=
        hu.derivWithin isOpen_Ioi.uniqueDiffOn (by norm_num)
      have hdiff_on : DifferentiableOn ℝ (deriv u) (Set.Ioi 0) :=
        (hdw.differentiableOn (by norm_num)).congr fun t ht ↦
          (derivWithin_of_isOpen isOpen_Ioi ht).symm
      exact hdiff_on.differentiableAt (isOpen_Ioi.mem_nhds hr)
    rw [hev.deriv_eq, deriv_const_mul _ hd_diff]
  have h1r := h1 r hr
  have h2r := h2 r hr
  have hwr : w r = -(1 / lam) * deriv u r := by field_simp [hlam]; linarith
  rw [hw_deriv, hwr] at h2r
  have hmul := congrArg (fun t ↦ (-lam) * t) h2r
  simp only [mul_zero] at hmul
  field_simp [hlam, hr.ne'] at hmul ⊢
  linarith

private theorem hasDerivAt_besselI_zero_mul (lam t : ℝ) :
    HasDerivAt (fun s ↦ Real.besselI 0 (lam * s)) (lam * Real.besselI 1 (lam * t)) t := by
  have hd : HasDerivAt (Real.besselI 0) (Real.besselI 1 (lam * t)) (lam * t) := by
    have h := Real.hasDerivAt_besselI_int 0 (lam * t)
    simp only [Int.cast_zero, zero_sub, zero_add] at h
    have hneg : Real.besselI (-1 : ℝ) (lam * t) = Real.besselI 1 (lam * t) := by
      simpa using Real.besselI_neg_int 1 (lam * t)
    rw [hneg] at h
    convert h using 1
    ring
  have hcomp := hd.comp t ((hasDerivAt_id t).const_mul lam)
  exact hcomp.congr_deriv (by ring)

private theorem deriv_besselI_zero_eq : deriv (Real.besselI 0) = Real.besselI 1 := by
  ext x
  have h := (Real.hasDerivAt_besselI_int 0 x).deriv
  simp only [Int.cast_zero, zero_sub, zero_add] at h
  have hneg : Real.besselI (-1 : ℝ) x = Real.besselI 1 x := by
    simpa using Real.besselI_neg_int 1 x
  rw [hneg] at h
  linarith

private theorem hasDerivAt_besselK_zero_mul {lam t : ℝ} (hlt : 0 < lam * t) :
    HasDerivAt (fun s ↦ Real.besselK 0 (lam * s)) (-lam * Real.besselK 1 (lam * t)) t := by
  have hd : HasDerivAt (Real.besselK 0) (-Real.besselK 1 (lam * t)) (lam * t) := by
    have h := Real.hasDerivAt_besselK 0 hlt
    rw [← Real.deriv_besselK_eq_neg_add_div 0 hlt, Real.deriv_besselK 0 hlt] at h
    simpa using h
  have hcomp := hd.comp t ((hasDerivAt_id t).const_mul lam)
  exact hcomp.congr_deriv (by ring)

/-- `r ↦ I₀(λ r)` solves the radial modified Bessel ODE \eqref{eq:shiftker} for all `r ≠ 0`. -/
theorem besselI_zero_solves_shiftKer (lam : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun t ↦ Real.besselI 0 (lam * t))) r +
      (1 / r) * deriv (fun t ↦ Real.besselI 0 (lam * t)) r -
      lam ^ 2 * Real.besselI 0 (lam * r) = 0 := by
  have hd : deriv (fun s ↦ Real.besselI 0 (lam * s)) = fun t ↦ lam * Real.besselI 1 (lam * t) :=
    funext fun t ↦ (hasDerivAt_besselI_zero_mul lam t).deriv
  have hd1 : deriv (fun t ↦ Real.besselI 0 (lam * t)) r =
      lam * deriv (Real.besselI 0) (lam * r) := by
    rw [congrFun hd r, deriv_besselI_zero_eq]
  have hd2 : deriv (deriv (fun t ↦ Real.besselI 0 (lam * t))) r =
      lam ^ 2 * deriv (deriv (Real.besselI 0)) (lam * r) := by
    have hI1 : HasDerivAt (Real.besselI 1) (deriv (Real.besselI 1) (lam * r)) (lam * r) := by
      have h := Real.hasDerivAt_besselI_int 1 (lam * r)
      simp only [Int.cast_one] at h
      exact h.differentiableAt.hasDerivAt
    have hda : HasDerivAt (fun t ↦ lam * Real.besselI 1 (lam * t))
        (lam * (deriv (Real.besselI 1) (lam * r) * lam)) r := by
      have h1 := (hI1.comp r ((hasDerivAt_id r).const_mul lam)).const_mul lam
      exact h1.congr_deriv (by ring)
    rw [hd, hda.deriv, deriv_besselI_zero_eq]
    ring
  rw [hd1, hd2]
  have hode := Real.sq_mul_deriv_deriv_besselI_int_sub 0 (lam * r)
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hode
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  calc r ^ 2 * (lam ^ 2 * deriv (deriv (Real.besselI 0)) (lam * r) +
          (1 / r) * (lam * deriv (Real.besselI 0) (lam * r)) -
          lam ^ 2 * Real.besselI 0 (lam * r))
      = (lam * r) ^ 2 * deriv (deriv (Real.besselI 0)) (lam * r) +
          lam * r * deriv (Real.besselI 0) (lam * r) -
          (lam * r) ^ 2 * Real.besselI 0 (lam * r) := by field_simp [hr]
    _ = r ^ 2 * 0 := by rw [hode, mul_zero]

/-- `r ↦ K₀(λ r)` solves the radial modified Bessel ODE \eqref{eq:shiftker} for `0 < λ r`. -/
theorem besselK_zero_solves_shiftKer {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    deriv (deriv (fun t ↦ Real.besselK 0 (lam * t))) r +
      (1 / r) * deriv (fun t ↦ Real.besselK 0 (lam * t)) r -
      lam ^ 2 * Real.besselK 0 (lam * r) = 0 := by
  have hlr : 0 < lam * r := mul_pos hlam hr
  have hd_on : ∀ t : ℝ, 0 < t → deriv (fun s ↦ Real.besselK 0 (lam * s)) t =
      -lam * Real.besselK 1 (lam * t) :=
    fun t ht ↦ (hasDerivAt_besselK_zero_mul (mul_pos hlam ht)).deriv
  have hd1 : deriv (fun t ↦ Real.besselK 0 (lam * t)) r =
      lam * deriv (Real.besselK 0) (lam * r) := by
    rw [hd_on r hr, Real.deriv_besselK 0 hlr]
    simp
  have hev : deriv (fun s ↦ Real.besselK 0 (lam * s)) =ᶠ[𝓝 r]
      fun t ↦ -lam * Real.besselK 1 (lam * t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact hd_on t ht
  have hev_k : deriv (Real.besselK 0) =ᶠ[𝓝 (lam * r)] fun s ↦ -Real.besselK 1 s := by
    filter_upwards [isOpen_Ioi.mem_nhds hlr] with s hs
    rw [Real.deriv_besselK 0 hs]; simp
  have hd2 : deriv (deriv (fun t ↦ Real.besselK 0 (lam * t))) r =
      lam ^ 2 * deriv (deriv (Real.besselK 0)) (lam * r) := by
    have hdaK : HasDerivAt (fun t ↦ -lam * Real.besselK 1 (lam * t))
        (-lam * (deriv (Real.besselK 1) (lam * r) * lam)) r := by
      have h1 := ((Real.hasDerivAt_besselK 1 hlr).differentiableAt.hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul lam)).const_mul (-lam)
      exact h1.congr_deriv (by ring)
    have hdK2 : deriv (deriv (Real.besselK 0)) (lam * r) = -deriv (Real.besselK 1) (lam * r) := by
      rw [hev_k.deriv_eq, deriv.fun_neg]
    rw [hev.deriv_eq, hdaK.deriv, hdK2]
    ring
  rw [hd1, hd2]
  have hode := Real.sq_mul_deriv_deriv_besselK_sub 0 hlr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hode
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc r ^ 2 * (lam ^ 2 * deriv (deriv (Real.besselK 0)) (lam * r) +
          (1 / r) * (lam * deriv (Real.besselK 0) (lam * r)) -
          lam ^ 2 * Real.besselK 0 (lam * r))
      = (lam * r) ^ 2 * deriv (deriv (Real.besselK 0)) (lam * r) +
          lam * r * deriv (Real.besselK 0) (lam * r) -
          (lam * r) ^ 2 * Real.besselK 0 (lam * r) := by field_simp [hr.ne']
    _ = r ^ 2 * 0 := by rw [hode, mul_zero]

/-- Small-radius derivative asymptotic `r · d/dr K₀(λ r) → -1` as `r → 0⁺`. -/
theorem tendsto_mul_deriv_besselK_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ ↦ r * deriv (fun t ↦ Real.besselK 0 (lam * t)) r) (𝓝[>] 0) (𝓝 (-1)) := by
  have hK1 : Tendsto (fun s : ℝ ↦ s * Real.besselK 1 s) (𝓝[>] 0) (𝓝 1) := by
    simpa using Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) one_pos
  have hscale : Tendsto (fun r : ℝ ↦ lam * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_const_mul lam).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos hlam hr
  refine (hK1.comp hscale).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  dsimp only [Function.comp_def]
  rw [(hasDerivAt_besselK_zero_mul (mul_pos hlam hr)).deriv]
  ring

/-- Exclusion of `K₀` from the energy space (`eq:shiftker`): if `C₂ ≠ 0`, then
`u(r) = C₁ I₀(λ r) + C₂ K₀(λ r)` has infinite derivative energy on `(0, 2)`. -/
theorem not_integrableOn_mul_deriv_sq_bessel_combo {lam C₁ C₂ : ℝ} (hlam : 0 < lam)
    (hC₂ : C₂ ≠ 0) :
    ¬ IntegrableOn (fun r : ℝ ↦ r * deriv (fun t ↦
      C₁ * Real.besselI 0 (lam * t) + C₂ * Real.besselK 0 (lam * t)) r ^ 2)
      (Set.Ioo (0 : ℝ) 2) volume := by
  let u : ℝ → ℝ := fun t ↦ C₁ * Real.besselI 0 (lam * t) + C₂ * Real.besselK 0 (lam * t)
  have hlimI : Tendsto (fun r : ℝ ↦ r * deriv (fun t ↦ Real.besselI 0 (lam * t)) r)
      (𝓝[>] 0) (𝓝 0) := by
    have hcontI1 : Continuous (Real.besselI 1) := by
      simpa using Real.continuous_besselI_natCast 1
    have hcont : Continuous (fun t ↦ lam * Real.besselI 1 (lam * t)) :=
      continuous_const.mul (hcontI1.comp (continuous_const_mul lam))
    have h0 : Tendsto (fun r : ℝ ↦ r * (lam * Real.besselI 1 (lam * r))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r * (lam * Real.besselI 1 (lam * r))) :=
        continuous_id.mul hcont
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [(hasDerivAt_besselI_zero_mul lam r).deriv]
  have hlim_u : Tendsto (fun r : ℝ ↦ r * deriv u r) (𝓝[>] 0) (𝓝 (-C₂)) := by
    have hlin := (hlimI.const_mul C₁).add ((tendsto_mul_deriv_besselK_zero hlam).const_mul C₂)
    have heq : C₁ * 0 + C₂ * (-1) = -C₂ := by ring
    rw [heq] at hlin
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hdaI := hasDerivAt_besselI_zero_mul lam r
    have hdaK := hasDerivAt_besselK_zero_mul (mul_pos hlam hr)
    have hd : deriv u r = C₁ * deriv (fun t ↦ Real.besselI 0 (lam * t)) r +
        C₂ * deriv (fun t ↦ Real.besselK 0 (lam * t)) r := by
      rw [hdaI.deriv, hdaK.deriv]
      exact ((hdaI.const_mul C₁).add (hdaK.const_mul C₂)).deriv
    rw [hd]
    ring
  intro hint
  have hC₂_pos : 0 < |C₂| := abs_pos.mpr hC₂
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), |r * deriv u r - (-C₂)| < |C₂| / 2 :=
    Metric.tendsto_nhds.mp hlim_u (|C₂| / 2) (half_pos hC₂_pos)
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ₀ : ℝ := min δ 2
  have hδ₀pos : 0 < δ₀ := lt_min hδpos zero_lt_two
  let normInt : ℝ := ∫ r in Set.Ioo (0 : ℝ) 2, r * deriv u r ^ 2
  let a : ℝ := δ₀ * Real.exp (-((4 * (|normInt| + 1)) / (C₂ ^ 2)))
  have hapos : 0 < a := mul_pos hδ₀pos (Real.exp_pos _)
  have ha_lt : a < δ₀ := by
    have hneg : -((4 * (|normInt| + 1)) / (C₂ ^ 2)) < 0 := by
      have : 0 < (4 * (|normInt| + 1)) / (C₂ ^ 2) := by positivity
      linarith
    calc a < δ₀ * 1 := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr hneg) hδ₀pos
      _ = δ₀ := mul_one _
  have hlog : (C₂ ^ 2 / 4) * Real.log (δ₀ / a) = |normInt| + 1 := by
    have hdiv : δ₀ / a = Real.exp ((4 * (|normInt| + 1)) / (C₂ ^ 2)) := by
      dsimp [a]; rw [div_mul_eq_div_div, div_self hδ₀pos.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [hdiv, Real.log_exp]
    have hC2 : C₂ ^ 2 ≠ 0 := pow_ne_zero 2 hC₂
    field_simp [hC2]
  have hlow_int : (C₂ ^ 2 / 4) * Real.log (δ₀ / a) =
      ∫ r in Set.Ioo a δ₀, (C₂ ^ 2 / 4) * r⁻¹ := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha_lt.le, integral_inv_of_pos hapos hδ₀pos]
  have hsub_set : Set.Ioo a δ₀ ⊆ Set.Ioo (0 : ℝ) 2 :=
    Set.Ioo_subset_Ioo hapos.le (min_le_right _ _)
  have hint_sub : IntegrableOn (fun r ↦ r * deriv u r ^ 2) (Set.Ioo a δ₀) volume :=
    hint.mono_set hsub_set
  have hint_l : IntegrableOn (fun r : ℝ ↦ (C₂ ^ 2 / 4) * r⁻¹) (Set.Ioo a δ₀) volume :=
    Integrable.const_mul ((continuousOn_inv₀.mono fun r hr ↦
      (lt_of_lt_of_le hapos (Set.mem_Icc.mp hr).1).ne').integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self) _
  have hle_pt : ∀ r ∈ Set.Ioo a δ₀, (C₂ ^ 2 / 4) * r⁻¹ ≤ r * deriv u r ^ 2 := fun r hr ↦ by
    have hrδ : r ∈ Set.Ioo (0 : ℝ) δ := ⟨lt_trans hapos hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hnear : |r * deriv u r - (-C₂)| < |C₂| / 2 :=
      hδsub ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hrδ.1] using hrδ.2, hrδ.1⟩
    have hge : |C₂| / 2 ≤ |r * deriv u r| := by
      have := abs_sub_abs_le_abs_sub (-C₂) (r * deriv u r)
      rw [abs_neg, abs_sub_comm] at this
      linarith
    have hsq : C₂ ^ 2 / 4 ≤ (r * deriv u r) ^ 2 := by
      calc C₂ ^ 2 / 4 = (|C₂| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
        _ ≤ |r * deriv u r| ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
        _ = (r * deriv u r) ^ 2 := sq_abs _
    have hr_eq : r * deriv u r ^ 2 = (r * deriv u r) ^ 2 * r⁻¹ := by field_simp [hrδ.1.ne']
    rw [hr_eq]
    exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hrδ.1.le)
  have hmono : ∫ r in Set.Ioo a δ₀, (C₂ ^ 2 / 4) * r⁻¹ ≤ ∫ r in Set.Ioo a δ₀, r * deriv u r ^ 2 :=
    setIntegral_mono_on hint_l hint_sub measurableSet_Ioo hle_pt
  have hle_norm : ∫ r in Set.Ioo a δ₀, r * deriv u r ^ 2 ≤ normInt := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall hsub_set)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg hr.1.le (sq_nonneg _)
  linarith [le_abs_self normInt]

/-- Kernel uniqueness for \eqref{eq:shiftker}: if `u(r) = C₁ I₀(λ r) + C₂ K₀(λ r)` (`λ > 0`)
has finite derivative energy `∫₀² r u_r² dr < ∞` and trolley condition `u(2) = 0`, then
`C₁ = 0` and `C₂ = 0`. -/
theorem eq_zero_of_bessel_shiftKer {lam C₁ C₂ : ℝ} (hlam : 0 < lam)
    (henergy : IntegrableOn (fun r : ℝ ↦ r * deriv (fun t ↦
      C₁ * Real.besselI 0 (lam * t) + C₂ * Real.besselK 0 (lam * t)) r ^ 2)
      (Set.Ioo (0 : ℝ) 2) volume)
    (hbc : C₁ * Real.besselI 0 (lam * 2) + C₂ * Real.besselK 0 (lam * 2) = 0) :
    C₁ = 0 ∧ C₂ = 0 := by
  have hC₂ : C₂ = 0 := by
    by_contra hne
    exact not_integrableOn_mul_deriv_sq_bessel_combo hlam hne henergy
  subst hC₂
  simp only [zero_mul, add_zero] at hbc
  have hI0 : 0 < Real.besselI 0 (lam * 2) := Real.besselI_zero_left_pos (lam * 2)
  exact ⟨(mul_eq_zero.mp hbc).resolve_right hI0.ne', rfl⟩

end InjectivityAndBesselKernel

/-! ### Topological equivalence `shiftBLamEquiv` and norm equivalence \eqref{eq:shiftequiv} -/

section Equivalence

variable (c₀ : ℝ) (hc₀ : 0 < c₀)

/-- `shiftBLamOp c₀ hc₀ lam` is invertible for every `lam : ℝ` (`lem:shift`). -/
theorem isInvertible_shiftBLamOp (lam : ℝ) : (shiftBLamOp c₀ hc₀ lam).IsInvertible := by
  have hcomp_inj : Function.Injective ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)) :=
    (injective_shiftBLamOp c₀ hc₀ lam).comp (shiftB0Equiv c₀ hc₀).symm.injective
  have hcomp_inv : ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)).IsInvertible :=
    (isFredholm_shiftBLamOp_comp_shiftB0Inv c₀ hc₀ lam).isInvertible_of_injective_of_index_eq_zero
      hcomp_inj (index_shiftBLamOp_comp_shiftB0Inv c₀ hc₀ lam)
  have heq : shiftBLamOp c₀ hc₀ lam =
      ((shiftBLamOp c₀ hc₀ lam).comp (shiftB0Inv c₀ hc₀)).comp
        (shiftB0Equiv c₀ hc₀).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext z
    exact congrArg (shiftBLamOp c₀ hc₀ lam) ((shiftB0Equiv c₀ hc₀).symm_apply_apply z).symm
  rw [heq]
  exact hcomp_inv.comp ContinuousLinearMap.isInvertible_equiv

/-- Continuous linear equivalence `ℬ_λ : ChainStateSpace c₀ hc₀ ≃L[ℝ] ShiftSpace`
(`lem:shift`). -/
@[expose] def shiftBLamEquiv (lam : ℝ) : ChainStateSpace c₀ hc₀ ≃L[ℝ] ShiftSpace where
  toLinearMap := (shiftBLamOp c₀ hc₀ lam).toLinearMap
  invFun := (shiftBLamOp c₀ hc₀ lam).inverse
  left_inv z := by
    obtain ⟨A, hA⟩ := isInvertible_shiftBLamOp c₀ hc₀ lam
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact A.left_inv z
  right_inv y := by
    obtain ⟨A, hA⟩ := isInvertible_shiftBLamOp c₀ hc₀ lam
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact A.right_inv y
  continuous_toFun := (shiftBLamOp c₀ hc₀ lam).continuous
  continuous_invFun := (shiftBLamOp c₀ hc₀ lam).inverse.continuous

@[simp]
theorem shiftBLamEquiv_apply (lam : ℝ) (z : ChainStateSpace c₀ hc₀) :
    shiftBLamEquiv c₀ hc₀ lam z = shiftBLamOp c₀ hc₀ lam z := rfl

theorem shiftBLamEquiv_toContinuousLinearMap (lam : ℝ) :
    (shiftBLamEquiv c₀ hc₀ lam : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace) =
      shiftBLamOp c₀ hc₀ lam := by
  unfold shiftBLamEquiv; ext z; rfl

/-- Compact norm equivalence `C₁ ‖z‖² ≤ ‖ℬ_λ z‖² ≤ C₂ ‖z‖²`. -/
theorem shiftBLamOp_norm_equiv (lam : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ z : ChainStateSpace c₀ hc₀,
        C₁ * ‖z‖ ^ 2 ≤ ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 ∧
          ‖shiftBLamOp c₀ hc₀ lam z‖ ^ 2 ≤ C₂ * ‖z‖ ^ 2 := by
  let e := shiftBLamEquiv c₀ hc₀ lam
  let B : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace := (e : ChainStateSpace c₀ hc₀ →L[ℝ] ShiftSpace)
  let Binv : ShiftSpace →L[ℝ] ChainStateSpace c₀ hc₀ :=
    (e.symm : ShiftSpace →L[ℝ] ChainStateSpace c₀ hc₀)
  let C₁ : ℝ := 1 / (‖Binv‖ + 1) ^ 2
  let C₂ : ℝ := ‖B‖ ^ 2 + 1
  refine ⟨C₁, C₂, by positivity, by positivity, fun z ↦ ⟨?_, ?_⟩⟩
  · have hz_le : ‖z‖ ≤ (‖Binv‖ + 1) * ‖B z‖ := by
      calc ‖z‖ = ‖Binv (B z)‖ := by
            simp only [B, Binv, ContinuousLinearEquiv.coe_coe,
              ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ ‖Binv‖ * ‖B z‖ := Binv.le_opNorm _
        _ ≤ (‖Binv‖ + 1) * ‖B z‖ := by gcongr; linarith
    have hz_sq : ‖z‖ ^ 2 ≤ (‖Binv‖ + 1) ^ 2 * ‖B z‖ ^ 2 := by
      calc ‖z‖ ^ 2 ≤ ((‖Binv‖ + 1) * ‖B z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le 2
        _ = (‖Binv‖ + 1) ^ 2 * ‖B z‖ ^ 2 := by ring
    change C₁ * ‖z‖ ^ 2 ≤ ‖B z‖ ^ 2
    rw [show C₁ * ‖z‖ ^ 2 = ‖z‖ ^ 2 / (‖Binv‖ + 1) ^ 2 by ring, div_le_iff₀ (by positivity)]
    linarith
  · have hB_le : ‖B z‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖z‖ ^ 2 := by
      calc ‖B z‖ ^ 2 ≤ (‖B‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm z) 2
        _ = ‖B‖ ^ 2 * ‖z‖ ^ 2 := by ring
    change ‖B z‖ ^ 2 ≤ C₂ * ‖z‖ ^ 2
    nlinarith [sq_nonneg ‖z‖]

/-- Shifted state norm equivalence \eqref{eq:shiftequiv} (`lem:shift`):
`C₁ N_u² ≤ ‖√x u_x + λ w‖² + ‖u_t + λ u‖² + c₀ u(1)² ≤ C₂ N_u²`. -/
theorem norm_equiv_shiftBLamOp (lam : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ z : ChainStateSpace c₀ hc₀,
        C₁ * (‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 +
            c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2) ≤
          ‖chainVGrad c₀ hc₀ z.fst + lam • impulseWeightedOp z.snd‖ ^ 2 +
            ‖z.snd + lam • chainVToL2 c₀ hc₀ z.fst‖ ^ 2 +
            c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 ∧
        ‖chainVGrad c₀ hc₀ z.fst + lam • impulseWeightedOp z.snd‖ ^ 2 +
            ‖z.snd + lam • chainVToL2 c₀ hc₀ z.fst‖ ^ 2 +
            c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2 ≤
          C₂ * (‖chainVGrad c₀ hc₀ z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 +
            c₀ * (chainVTrace c₀ hc₀ z.fst) ^ 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ := shiftBLamOp_norm_equiv c₀ hc₀ lam
  refine ⟨C₁, C₂, hC₁, hC₂, fun z ↦ ?_⟩
  have hz := hbd z
  rwa [norm_sq_chainStateSpace c₀ hc₀ z, shiftBLamOp_norm_sq c₀ hc₀ lam z] at hz

end Equivalence

end Papers.arxiv_2609_14947
