module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C G Krishnanunni, Thomas Scott, Tan
   Bui-Thanh, "An optimal control approach for neural network architecture adaptation with a
   posteriori error estimation", arXiv:2607.07637 (v1), https://arxiv.org/abs/2607.07637v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07637.Discretization

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Non-Vacuity Witnesses for Error Estimation and Refinement

Explicit joint non-vacuity witnesses inhabiting all standing, regularity, optimality, and bounded
second-derivative hypotheses of `theo_one`, `cor_one`, `cor_one_interp_est`, and
`maxErrorInterval` on a non-uniform 3-node mesh with `3` distinct trajectories, nonzero weights,
nonlinear bias outside `ParamFemSpace`, nontrivial time-varying adjoints, and strictly ordered
positive error indicators selecting interval `1`, together with an explicit nonlinear `tanh`
two-level ResNet refinement witness (`K = 4`).

## Main declarations

* `exists_joint_nonvacuous_error_estimation`: existential non-vacuity theorem jointly
  inhabiting `IsFirstOrderOptimalTrue`, `IsFirstOrderOptimalFem`, `b ∉ ParamFemSpace`, `C²`
  boundedness, and `0 < E_0 < E_1` with `maxErrorInterval E = 1`.
* `exists_nonvacuous_nonlinear_twoLevel_refinement`: existential non-vacuity theorem for the
  nonlinear `compAct Real.tanh` two-level ResNet (`K = 4`, `N = 1`, `n₀ = 2`, `n₁ = 2`, `nOut = 1`)
  with non-constant `W, b ∈ ParamTrueSpace`, `0 < omegaW` and `0 < omegaB` on interval `1`,
  `0 < E_0 < E_1` (`maxErrorInterval E = 1`), half-width interval splitting, function-preserving
  interpolation, and invariance of coarse hidden states up to `n* = 1`.

## Source correspondence

* Supports joint consistency and non-vacuity of `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07637

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Joint Non-Vacuity Witness (`theo_one`, `cor_one`, `cor_one_interp_est`) -/

section NonVacuity

private def tWitness : Fin 3 → ℝ := ![0, 1 / 3, 1]

private lemma strictMono_tWitness : StrictMono tWitness := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;> norm_num [tWitness]

private def cWitness : Fin 3 → ℝ := ![2, -1, -1]

private def x₀Witness : Fin 3 → ℝ := ![0, 1, -1]

private def JtildeWitness (y : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * y 0 0 - y 1 0 - y 2 0

private lemma contDiff_JtildeWitness : ContDiff ℝ 1 JtildeWitness := by
  let p0 : (Fin 3 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) 0)
  let p1 : (Fin 3 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) 1)
  let p2 : (Fin 3 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) 2)
  have heq : JtildeWitness = fun y ↦ (2 : ℝ) * p0 y - p1 y - p2 y := by
    ext y; simp [JtildeWitness, p0, p1, p2]
  rw [heq]
  exact ((contDiff_const.mul p0.contDiff).sub p1.contDiff).sub p2.contDiff

private lemma gradAtSlot_JtildeWitness (s : Fin 3)
    (y : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    gradAtSlot s JtildeWitness y = cWitness s • WithLp.toLp 2 ![1, 0] := by
  let L : (Fin 3 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (2 : ℝ) • ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) 0)) -
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) 1)) -
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) 2))
  have hL_eq : JtildeWitness = L := by
    ext u
    simp [JtildeWitness, L]
  have hfderiv : fderiv ℝ JtildeWitness y = L := by
    rw [hL_eq]
    exact L.hasFDerivAt.fderiv
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradAtSlot_eq_fderiv_single, hfderiv]
  simp only [L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, EuclideanSpace.proj,
    PiLp.proj_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.smul_apply]
  fin_cases s <;> simp [cWitness, Fin.sum_univ_two, two_mul, mul_add]

private def W₀Witness : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private def bWitness (r : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r ^ 2, 0]

private def bhWitness : ℝ → EuclideanSpace ℝ (Fin 2) :=
  TauCeti.polygonalInterp tWitness (fun j ↦ bWitness (tWitness j))

private lemma continuous_bhWitness : Continuous bhWitness :=
  TauCeti.continuous_polygonalInterp strictMono_tWitness _

private lemma bWitness_coord1 (r : ℝ) : bWitness r 1 = 0 := by simp [bWitness]

private lemma bhWitness_coord1 (r : ℝ) : bhWitness r 1 = 0 := by
  have hzero : ∀ j : Fin 3, bWitness (tWitness j) 1 = 0 := fun j ↦ bWitness_coord1 _
  by_cases hle0 : r ≤ tWitness 0
  · rw [bhWitness, TauCeti.polygonalInterp_of_le_first _ hle0]
    exact hzero 0
  · by_cases hle2 : tWitness (Fin.last 2) ≤ r
    · rw [bhWitness, TauCeti.polygonalInterp_of_last_le strictMono_tWitness _ hle2]
      exact hzero (Fin.last 2)
    · have hr_icc : r ∈ Icc (tFirst tWitness) (tLast tWitness) := by
        rw [tFirst_def, tLast_def]
        exact ⟨(lt_of_not_ge hle0).le, (lt_of_not_ge hle2).le⟩
      have hsub : Order.IsStrictIntervalSubdivision tWitness (tFirst tWitness) (tLast tWitness) :=
        Order.isStrictIntervalSubdivision_iff.mpr
          ⟨strictMono_tWitness, (tFirst_def tWitness).symm, (tLast_def tWitness).symm⟩
      rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos 1)] at hr_icc
      obtain ⟨k, hk⟩ := mem_iUnion.mp hr_icc
      rw [bhWitness, TauCeti.polygonalInterp_eq_secantAffineMap strictMono_tWitness _ k hk,
        TauCeti.secantAffineMap_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        hzero k.castSucc, hzero k.succ, sub_zero, mul_zero, add_zero]

private lemma bWitness_not_mem_paramFemSpace :
    bWitness ∉ ParamFemSpace tWitness (EuclideanSpace ℝ (Fin 2)) := by
  intro hb
  rw [mem_paramFemSpace_iff] at hb
  obtain ⟨A, hA⟩ := hb.2 0
  have h16 : (1 / 6 : ℝ) ∈ Ioo (tWitness 0) (tWitness 1) := by norm_num [tWitness]
  have h112 : (1 / 12 : ℝ) ∈ Ioo (tWitness 0) (tWitness 1) := by norm_num [tWitness]
  have h14 : (1 / 4 : ℝ) ∈ Ioo (tWitness 0) (tWitness 1) := by norm_num [tWitness]
  have hmid : (1 / 6 : ℝ) = AffineMap.lineMap (1 / 12 : ℝ) (1 / 4 : ℝ) (1 / 2 : ℝ) := by
    simp [AffineMap.lineMap_apply_module]; norm_num
  have hAm :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (A.apply_lineMap (1 / 12) (1 / 4) (1 / 2))
  rw [← hmid, ← hA h16, ← hA h112, ← hA h14] at hAm
  simp [bWitness, AffineMap.lineMap_apply_module] at hAm
  norm_num at hAm

private def BInt (r : ℝ) : EuclideanSpace ℝ (Fin 2) := ∫ u in (0 : ℝ)..r, bhWitness u

private lemma hasDerivAt_BInt (r : ℝ) : HasDerivAt BInt (bhWitness r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_bhWitness.intervalIntegrable 0 r)
    (continuous_bhWitness.stronglyMeasurableAtFilter volume (nhds r))
    continuous_bhWitness.continuousAt

private lemma contDiff_BInt : ContDiff ℝ 1 BInt :=
  contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hasDerivAt_BInt r).differentiableAt,
     by simpa [funext fun r ↦ (hasDerivAt_BInt r).deriv] using continuous_bhWitness⟩

private lemma BInt_coord1 (r : ℝ) : BInt r 1 = 0 := by
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcomm := p1.intervalIntegral_comp_comm (μ := volume)
    (continuous_bhWitness.intervalIntegrable 0 r)
  change p1 (BInt r) = 0
  rw [BInt, ← hcomm]
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans intervalIntegral.integral_zero
  exact bhWitness_coord1 u

private def xWitness (s : Fin 3) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀Witness s + r ^ 3 / 3, 0]

private def xhWitness (s : Fin 3) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀Witness s, 0] + BInt r

private def zWitness (s : Fin 3) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  cWitness s • WithLp.toLp 2 ![-(1 : ℝ), r - 1]

private lemma matMulVec_W₀_of_coord1_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 = 0) :
    Matrix.toEuclideanLin W₀Witness v = 0 := by
  ext i
  fin_cases i
  · simp [W₀Witness, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, hv]
  · simp [W₀Witness, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

private lemma dSigmaDW_W₀_sum_zero (b' : ℝ → EuclideanSpace ℝ (Fin 2))
    {y : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy1 : ∀ s r, y s r 1 = 0)
    (hy0 : ∀ r, ∑ s : Fin 3, cWitness s * y s r 0 = 0) (r : ℝ) :
    ∑ s : Fin 3, dSigmaDWTranspose id W₀Witness (y s r) (b' r) (zWitness s r) = 0 := by
  ext i j
  simp only [dSigmaDWTranspose_def, fderiv_id, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  fin_cases j
  · have h0 := hy0 r
    have hz : ∀ s : Fin 3, zWitness s r i =
        cWitness s * (if i = 0 then -(1 : ℝ) else r - 1) := fun s ↦ by
      fin_cases i <;> simp [zWitness]
    simp_rw [hz]
    calc ∑ s : Fin 3, cWitness s * (if i = 0 then -(1 : ℝ) else r - 1) * y s r 0
        = (if i = 0 then -(1 : ℝ) else r - 1) * ∑ s : Fin 3, cWitness s * y s r 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = 0 := by rw [h0, mul_zero]
  · simp [hy1]

private lemma dSigmaDb_W₀_sum_zero (b' : ℝ → EuclideanSpace ℝ (Fin 2))
    (y : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∑ s : Fin 3, dSigmaDbTranspose id W₀Witness (y s r) (b' r) (zWitness s r) = 0 := by
  ext i
  simp only [dSigmaDbTranspose_def, fderiv_id, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, PiLp.zero_apply]
  change (∑ s : Fin 3, zWitness s r i) = 0
  have hsum : ∑ s : Fin 3, cWitness s = 0 := by
    simp [Fin.sum_univ_three, cWitness]; norm_num
  have hfac : (∑ s : Fin 3, zWitness s r i) =
      (∑ s : Fin 3, cWitness s) *
        (WithLp.toLp 2 ![-(1 : ℝ), r - 1] : EuclideanSpace ℝ (Fin 2)) i := by
    rw [Finset.sum_mul]
    rfl
  rw [hfac, hsum, zero_mul]

private lemma sum_fin3_integral {a b : ℝ} (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ s : Fin 3, ContinuousOn (f s) (Icc a b)) (hab : a ≤ b) :
    ∑ s : Fin 3, ∫ r in a..b, f s r = ∫ r in a..b, ∑ s : Fin 3, f s r := by
  have hi : ∀ s : Fin 3, IntervalIntegrable (f s) volume a b := fun s ↦
    (hf s).intervalIntegrable_of_Icc hab
  simp_rw [Fin.sum_univ_three]
  rw [← intervalIntegral.integral_add (hi 0) (hi 1),
    ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2)]

/-- **Joint non-vacuity witness** inhabiting all hypotheses of `theo_one`, `cor_one`,
`cor_one_interp_est`, and `maxErrorInterval` on a non-uniform 3-node mesh `t = ![0, 1/3, 1]`
with 3 distinct sample trajectories (`x_0 ≠ x_1 ≠ x_2`), nonzero weight `W₀`, nonlinear bias
`b ∈ ParamTrueSpace \ ParamFemSpace`, nontrivial time-varying adjoints `z_s`, and strictly
ordered positive error indicators `0 < E_0 < E_1` selecting `n* = 1` (midpoint `2/3`). -/
theorem exists_joint_nonvacuous_error_estimation :
    ∃ (N S n₁ : ℕ) (t : Fin (N + 2) → ℝ) (_ : StrictMono t)
      (Jtilde : (Fin S → EuclideanSpace ℝ (Fin n₁)) → ℝ)
      (σVec : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
      (x xh z zh : Fin S → ℝ → EuclideanSpace ℝ (Fin n₁))
      (W Wh What : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
      (b bh bhat : ℝ → EuclideanSpace ℝ (Fin n₁)),
      0 < n₁ ∧ 0 < S ∧
      b ∉ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)) ∧
      ContDiff ℝ 1 Jtilde ∧ ContDiff ℝ 1 σVec ∧
      (∀ s, x s ∈ StateSpace t n₁) ∧ (∀ s, xh s ∈ StateSpace t n₁) ∧
      (∀ s, z s ∈ StateSpace t n₁) ∧ (∀ s, zh s ∈ StateSpace t n₁) ∧
      W ∈ ParamTrueSpace t (Matrix (Fin n₁) (Fin n₁) ℝ) ∧
      b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin n₁)) ∧
      Wh ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ) ∧
      bh ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)) ∧
      What ∈ ParamFemSpace t (Matrix (Fin n₁) (Fin n₁) ℝ) ∧
      bhat ∈ ParamFemSpace t (EuclideanSpace ℝ (Fin n₁)) ∧
      (∀ s, x s (tFirst t) = xh s (tFirst t)) ∧
      IsFirstOrderOptimalTrue t Jtilde σVec x W b z ∧
      IsFirstOrderOptimalFem t Jtilde σVec xh Wh bh zh ∧
      (∀ n : Fin (N + 1),
        BddAbove ((fun r ↦ ‖iteratedDeriv 2 W r‖) '' Ioo (t n.castSucc) (t n.succ))) ∧
      (∀ n : Fin (N + 1),
        BddAbove ((fun r ↦ ‖iteratedDeriv 2 b r‖) '' Ioo (t n.castSucc) (t n.succ))) ∧
      0 < errorIndicator t σVec xh Wh bh zh W What b bhat 0 ∧
      errorIndicator t σVec xh Wh bh zh W What b bhat 0 <
        errorIndicator t σVec xh Wh bh zh W What b bhat 1 ∧
      maxErrorInterval (errorIndicator t σVec xh Wh bh zh W What b bhat) = 1 := by
  let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ W₀Witness
  have ht := strictMono_tWitness
  have hJ : ContDiff ℝ 1 JtildeWitness := contDiff_JtildeWitness
  have hσ : ContDiff ℝ 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := contDiff_id
  have hx_cd : ∀ s : Fin 3, ContDiff ℝ 1 (xWitness s) := fun s ↦ by
    let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
    have heq : xWitness s = fun r ↦ e ![x₀Witness s + r ^ 3 / 3, 0] := by
      ext r i; fin_cases i <;> rfl
    rw [heq]
    refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const.add ((contDiff_id.pow 3).div_const 3)
    · exact contDiff_const
  have hx : ∀ s, xWitness s ∈ StateSpace tWitness 2 := fun s ↦
    mem_stateSpace_iff.mpr (hx_cd s).contDiffOn
  have hxh_cd : ∀ s : Fin 3, ContDiff ℝ 1 (xhWitness s) := fun s ↦
    contDiff_const.add contDiff_BInt
  have hxh : ∀ s, xhWitness s ∈ StateSpace tWitness 2 := fun s ↦
    mem_stateSpace_iff.mpr (hxh_cd s).contDiffOn
  have hz_cd : ∀ s : Fin 3, ContDiff ℝ 1 (zWitness s) := fun s ↦ by
    let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
    have heq : zWitness s = fun r ↦ cWitness s • e ![-(1 : ℝ), r - 1] := by
      ext r i; fin_cases i <;> rfl
    rw [heq]
    have hconst : ContDiff ℝ 1 (fun _ : ℝ ↦ cWitness s) := contDiff_const
    refine hconst.smul (e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_))
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id.sub contDiff_const
  have hz : ∀ s, zWitness s ∈ StateSpace tWitness 2 := fun s ↦
    mem_stateSpace_iff.mpr (hz_cd s).contDiffOn
  have hW_fem : W ∈ ParamFemSpace tWitness (Matrix (Fin 2) (Fin 2) ℝ) :=
    mem_paramFemSpace_iff.mpr ⟨continuousOn_const, fun _ ↦ ⟨AffineMap.const _ _ W₀Witness,
      fun _ _ ↦ rfl⟩⟩
  have hW_true : W ∈ ParamTrueSpace tWitness (Matrix (Fin 2) (Fin 2) ℝ) :=
    paramFemSpace_le_paramTrueSpace tWitness _ hW_fem
  have hb_cd : ContDiff ℝ 2 bWitness := by
    let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
    have heq : bWitness = fun r ↦ e ![r ^ 2, 0] := by
      ext r i; fin_cases i <;> rfl
    rw [heq]
    refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_id.pow 2
    · exact contDiff_const
  have hb_true : bWitness ∈ ParamTrueSpace tWitness (EuclideanSpace ℝ (Fin 2)) :=
    mem_paramTrueSpace_iff.mpr ⟨hb_cd.continuous.continuousOn, fun _ ↦ hb_cd.contDiffOn⟩
  have hbh_fem : bhWitness ∈ ParamFemSpace tWitness (EuclideanSpace ℝ (Fin 2)) :=
    polygonalInterp_mem_paramFemSpace ht _
  have hinit : ∀ s, xWitness s (tFirst tWitness) = xhWitness s (tFirst tWitness) := fun s ↦ by
    have h0 : tFirst tWitness = 0 := tFirst_def tWitness
    rw [h0, xWitness, xhWitness, BInt, intervalIntegral.integral_same, add_zero]
    simp
  have hfwd_true : ∀ s, IsForwardSol tWitness id W bWitness (xWitness s) := by
    intro s
    rw [isForwardSol_iff]
    intro r hr
    rw [stateDeriv_eq_deriv_of_contDiff ht (hx_cd s) hr]
    have hx1 : xWitness s r 1 = 0 := by simp [xWitness]
    rw [matMulVec_W₀_of_coord1_zero hx1, zero_add, id_eq]
    have heq : xWitness s =
        fun u : ℝ ↦ (x₀Witness s + u ^ 3 / 3) • WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext u i; fin_cases i <;> simp [xWitness]
    have hd0 : HasDerivAt (fun u : ℝ ↦ x₀Witness s + u ^ 3 / 3) (r ^ 2) r := by
      simpa using (((hasDerivAt_pow 3 r).div_const 3).const_add (x₀Witness s))
    have hd_x : HasDerivAt (xWitness s) (bWitness r) r := by
      rw [heq]
      convert hd0.smul_const (WithLp.toLp 2 ![(1 : ℝ), 0]) using 1
      ext i; fin_cases i <;> simp [bWitness]
    exact hd_x.deriv
  have hfwd_fem : ∀ s, IsForwardSol tWitness id W bhWitness (xhWitness s) := by
    intro s
    rw [isForwardSol_iff]
    intro r hr
    rw [stateDeriv_eq_deriv_of_contDiff ht (hxh_cd s) hr]
    have hx1 : xhWitness s r 1 = 0 := by
      simp [xhWitness, BInt_coord1]
    rw [matMulVec_W₀_of_coord1_zero hx1, zero_add, id_eq]
    have hd : HasDerivAt (xhWitness s) (bhWitness r) r :=
      (hasDerivAt_BInt r).const_add (WithLp.toLp 2 ![x₀Witness s, (0 : ℝ)])
    exact hd.deriv
  have hadj_gen : ∀ (y : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (b' : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ s, IsAdjointSol tWitness JtildeWitness id y W b' zWitness s) := by
    intro y b' s
    rw [isAdjointSol_iff]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rw [stateDeriv_eq_deriv_of_contDiff ht (hz_cd s) hr]
      have heq : zWitness s = fun u : ℝ ↦
          cWitness s • (WithLp.toLp 2 ![-(1 : ℝ), 0] + (u - 1) • WithLp.toLp 2 ![0, 1]) := by
        ext u i; fin_cases i <;> simp [zWitness]
      have hd1 : HasDerivAt (fun u : ℝ ↦ (u - 1) • WithLp.toLp 2 ![(0 : ℝ), 1])
          (WithLp.toLp 2 ![(0 : ℝ), 1]) r := by
        simpa using ((hasDerivAt_id r).sub_const 1).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1])
      have hd_z : HasDerivAt (zWitness s) (cWitness s • WithLp.toLp 2 ![0, 1]) r := by
        rw [heq]
        exact (hd1.const_add (WithLp.toLp 2 ![-(1 : ℝ), 0])).const_smul (cWitness s)
      rw [hd_z.deriv, dSigmaDxTranspose_def, fderiv_id, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply]
      ext i
      fin_cases i
      · simp [W, W₀Witness, zWitness, Matrix.toLpLin_apply]
      · simp [W, W₀Witness, zWitness, Matrix.toLpLin_apply]
    · have hlast : tLast tWitness = 1 := tLast_def tWitness
      rw [hlast, gradAtSlot_JtildeWitness]
      ext i
      fin_cases i <;> simp [zWitness, cWitness]
  have hstatW_true : ∀ δW ∈ ParamTrueSpace tWitness (Matrix (Fin 2) (Fin 2) ℝ),
      ∑ s : Fin 3, ∫ r in tFirst tWitness..tLast tWitness,
        ⟪δW r, dSigmaDWTranspose id (W r) (xWitness s r) (bWitness r) (zWitness s r)⟫_ℝ = 0 := by
    intro δW hδW
    have hcont_s : ∀ s : Fin 3, ContinuousOn
        (fun r ↦ ⟪δW r,
          dSigmaDWTranspose id (W r) (xWitness s r) (bWitness r) (zWitness s r)⟫_ℝ)
        (Icc (tFirst tWitness) (tLast tWitness)) := fun s ↦
      (mem_paramTrueSpace_iff.mp hδW).1.inner
        (continuousOn_dSigmaDWTranspose hσ (mem_paramTrueSpace_iff.mp hW_true).1
          (hx_cd s).continuous.continuousOn hb_cd.continuous.continuousOn
          (hz_cd s).continuous.continuousOn)
    rw [sum_fin3_integral _ hcont_s (tFirst_lt_tLast ht).le]
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans intervalIntegral.integral_zero
    have hlin : ∑ s : Fin 3, ⟪δW r,
        dSigmaDWTranspose id (W r) (xWitness s r) (bWitness r) (zWitness s r)⟫_ℝ =
        ⟪δW r, ∑ s : Fin 3,
          dSigmaDWTranspose id W₀Witness (xWitness s r) (bWitness r) (zWitness s r)⟫_ℝ := by
      dsimp only [W]
      rw [← inner_sum]
    have hx1 : ∀ s r, xWitness s r 1 = 0 := fun s r ↦ by simp [xWitness]
    have hx0 : ∀ r, ∑ s : Fin 3, cWitness s * xWitness s r 0 = 0 := fun r ↦ by
      simp [Fin.sum_univ_three, cWitness, xWitness, x₀Witness]; ring
    rw [hlin, dSigmaDW_W₀_sum_zero bWitness hx1 hx0 r, inner_zero_right]
  have hstatW_fem : ∀ δW ∈ ParamFemSpace tWitness (Matrix (Fin 2) (Fin 2) ℝ),
      ∑ s : Fin 3, ∫ r in tFirst tWitness..tLast tWitness,
        ⟪δW r, dSigmaDWTranspose id (W r) (xhWitness s r) (bhWitness r) (zWitness s r)⟫_ℝ =
          0 := by
    intro δW hδW
    have hcont_s : ∀ s : Fin 3, ContinuousOn
        (fun r ↦ ⟪δW r,
          dSigmaDWTranspose id (W r) (xhWitness s r) (bhWitness r) (zWitness s r)⟫_ℝ)
        (Icc (tFirst tWitness) (tLast tWitness)) := fun s ↦
      (mem_paramFemSpace_iff.mp hδW).1.inner
        (continuousOn_dSigmaDWTranspose hσ (mem_paramFemSpace_iff.mp hW_fem).1
          (hxh_cd s).continuous.continuousOn continuous_bhWitness.continuousOn
          (hz_cd s).continuous.continuousOn)
    rw [sum_fin3_integral _ hcont_s (tFirst_lt_tLast ht).le]
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans intervalIntegral.integral_zero
    have hlin : ∑ s : Fin 3, ⟪δW r,
        dSigmaDWTranspose id (W r) (xhWitness s r) (bhWitness r) (zWitness s r)⟫_ℝ =
        ⟪δW r, ∑ s : Fin 3,
          dSigmaDWTranspose id W₀Witness (xhWitness s r) (bhWitness r) (zWitness s r)⟫_ℝ := by
      dsimp only [W]
      rw [← inner_sum]
    have hxh1 : ∀ s r, xhWitness s r 1 = 0 := fun s r ↦ by simp [xhWitness, BInt_coord1]
    have hxh0 : ∀ r, ∑ s : Fin 3, cWitness s * xhWitness s r 0 = 0 := fun r ↦ by
      simp [Fin.sum_univ_three, cWitness, xhWitness, x₀Witness]; ring
    rw [hlin, dSigmaDW_W₀_sum_zero bhWitness hxh1 hxh0 r, inner_zero_right]
  have hstatb_gen : ∀ (y : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2))
      (b' : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ s, ContinuousOn (y s) (Icc (tFirst tWitness) (tLast tWitness))) →
      ∀ δb : ℝ → EuclideanSpace ℝ (Fin 2),
      ContinuousOn δb (Icc (tFirst tWitness) (tLast tWitness)) →
      ∑ s : Fin 3, ∫ r in tFirst tWitness..tLast tWitness,
        ⟪δb r, dSigmaDbTranspose id (W r) (y s r) (b' r) (zWitness s r)⟫_ℝ = 0 := by
    intro y b' _ δb hδb
    have hcont_s : ∀ s : Fin 3, ContinuousOn (fun r ↦
        ⟪δb r, dSigmaDbTranspose id (W r) (y s r) (b' r) (zWitness s r)⟫_ℝ)
        (Icc (tFirst tWitness) (tLast tWitness)) := fun s ↦ by
      simpa only [dSigmaDbTranspose_def, fderiv_id, ContinuousLinearMap.adjoint_id,
        ContinuousLinearMap.id_apply] using hδb.inner (hz_cd s).continuous.continuousOn
    rw [sum_fin3_integral _ hcont_s (tFirst_lt_tLast ht).le]
    refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans intervalIntegral.integral_zero
    rw [← inner_sum]
    rw [dSigmaDb_W₀_sum_zero b' y r, inner_zero_right]
  have hopt_true : IsFirstOrderOptimalTrue tWitness JtildeWitness id
      xWitness W bWitness zWitness :=
    (first_order_true_iff_opt_system ht JtildeWitness hσ hx hz hW_true hb_true).mpr
      ⟨hfwd_true, hadj_gen xWitness bWitness, hstatW_true, fun δb hδb ↦
        hstatb_gen xWitness bWitness (fun s ↦ (hx_cd s).continuous.continuousOn) δb
          (mem_paramTrueSpace_iff.mp hδb).1⟩
  have hopt_fem : IsFirstOrderOptimalFem tWitness JtildeWitness id
      xhWitness W bhWitness zWitness :=
    (first_order_fem_iff_opt_system ht JtildeWitness hσ hxh hz hW_fem hbh_fem).mpr
      ⟨hfwd_fem, hadj_gen xhWitness bhWitness, hstatW_fem, fun δb hδb ↦
        hstatb_gen xhWitness bhWitness (fun s ↦ (hxh_cd s).continuous.continuousOn) δb
          (mem_paramFemSpace_iff.mp hδb).1⟩
  have hW_c : Continuous (iteratedDeriv 2 W) :=
    ContDiff.continuous_iteratedDeriv 2 (contDiff_const (c := W₀Witness) : ContDiff ℝ 2 W)
      (by norm_num)
  have hW_bdd : ∀ n : Fin 2,
      BddAbove ((fun r ↦ ‖iteratedDeriv 2 W r‖) '' Ioo (tWitness n.castSucc) (tWitness n.succ)) :=
    fun _ ↦ bddAbove_norm_image_Ioo_of_continuousOn hW_c.continuousOn
  have hb_bdd : ∀ n : Fin 2,
      BddAbove ((fun r ↦ ‖iteratedDeriv 2 bWitness r‖) ''
        Ioo (tWitness n.castSucc) (tWitness n.succ)) := fun _ ↦ by
    have h2cont : Continuous (iteratedDeriv 2 bWitness) :=
      ContDiff.continuous_iteratedDeriv 2 hb_cd (by norm_num)
    exact bddAbove_norm_image_Ioo_of_continuousOn h2cont.continuousOn
  have hb_deriv2 : ∀ r : ℝ, ‖iteratedDeriv 2 bWitness r‖ ≤ 2 := fun r ↦ by
    have hb_eq : bWitness = fun u : ℝ ↦ (u ^ 2) • WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext u i; fin_cases i <;> simp [bWitness]
    have hd1 : ∀ u : ℝ, HasDerivAt bWitness ((2 * u) • WithLp.toLp 2 ![(1 : ℝ), 0]) u := fun u ↦ by
      rw [hb_eq]
      simpa using (hasDerivAt_pow 2 u).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])
    have hdrv1 : deriv bWitness = fun u : ℝ ↦ (2 * u) • WithLp.toLp 2 ![(1 : ℝ), 0] :=
      funext fun u ↦ (hd1 u).deriv
    have hd2 : HasDerivAt (deriv bWitness) ((2 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0]) r := by
      rw [hdrv1]
      simpa using ((hasDerivAt_id r).const_mul 2).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0])
    have hiter : iteratedDeriv 2 bWitness r = WithLp.toLp 2 ![2, 0] := by
      change iteratedDeriv (1 + 1) bWitness r = _
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
      ext i; fin_cases i <;> simp
    rw [hiter, PiLp.norm_eq_of_L2]
    norm_num
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hωW0 : omegaW tWitness W W 0 = 0 := by
    rw [omegaW_def]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have hs : supNormOn (fun r ↦ W r - W r) (Ioo (tWitness 0) (tWitness 1)) = 0 := by
      simp only [sub_self, norm_zero, supNormOn_def]
      have hne : (Ioo (tWitness 0) (tWitness 1)).Nonempty := ⟨1 / 6, by norm_num [tWitness]⟩
      rw [hne.image_const, csSup_singleton]
    rw [hs, mul_zero]
  have hωW1 : omegaW tWitness W W 1 = 0 := by
    rw [omegaW_def]
    simp only [Fin.castSucc_one, Fin.succ_one_eq_two]
    have hs : supNormOn (fun r ↦ W r - W r) (Ioo (tWitness 1) (tWitness 2)) = 0 := by
      simp only [sub_self, norm_zero, supNormOn_def]
      have hne : (Ioo (tWitness 1) (tWitness 2)).Nonempty := ⟨2 / 3, by norm_num [tWitness]⟩
      rw [hne.image_const, csSup_singleton]
    rw [hs, mul_zero]
  have hR_eval : ∀ n : Fin 2, resNormB tWitness id xhWitness W bhWitness zWitness n =
      ∑ s : Fin 3,
        supNormOn (fun r ↦ zWitness s r) (Ioo (tWitness n.castSucc) (tWitness n.succ)) := by
    intro n
    rw [resNormB_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [dSigmaDbTranspose_def, fderiv_id, ContinuousLinearMap.adjoint_id]
  have hz_bound : ∀ s : Fin 3, ∀ r ∈ Ioo (tWitness 0) (tWitness 1),
      ‖zWitness s r‖ ≤ |cWitness s| * Real.sqrt 2 := fun s r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := lt_trans hr.2 (by norm_num [tWitness])
    rw [zWitness, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [PiLp.norm_eq_of_L2]
    have hsq : ∑ i : Fin 2, ‖(WithLp.toLp 2 ![-(1 : ℝ), r - 1] :
        EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 ≤ 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith
    exact Real.sqrt_le_sqrt hsq
  have hz_lower : ∀ (s : Fin 3) {r : ℝ}, ‖zWitness s r‖ ≥ |cWitness s| := fun s r ↦ by
    rw [zWitness, norm_smul, Real.norm_eq_abs]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [PiLp.norm_eq_of_L2]
    have hge : 1 ≤ ∑ i : Fin 2, ‖(WithLp.toLp 2 ![-(1 : ℝ), r - 1] :
        EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (r - 1)]
    simpa using Real.sqrt_le_sqrt hge
  have hE0_pos :
      0 < errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness 0 := by
    rw [errorIndicator_def, hωW0, zero_mul, zero_add]
    have h16 : (1 / 6 : ℝ) ∈ Ioo (tWitness 0) (tWitness 1) := by norm_num [tWitness]
    have hbdd_b :
        BddAbove ((fun r ↦ ‖bWitness r - bhWitness r‖) '' Ioo (tWitness 0) (tWitness 1)) :=
      bddAbove_norm_image_Ioo_of_continuousOn
        (hb_cd.continuous.continuousOn.sub continuous_bhWitness.continuousOn)
    have hdiff_pos : 0 < ‖bWitness (1 / 6) - bhWitness (1 / 6)‖ := by
      have hbh_16 : bhWitness (1 / 6) = WithLp.toLp 2 ![1 / 18, 0] := by
        rw [bhWitness, TauCeti.polygonalInterp_eq_secantAffineMap ht _ 0 (Ioo_subset_Icc_self h16),
          TauCeti.secantAffineMap_apply]
        ext i; fin_cases i <;> simp [tWitness, bWitness]; norm_num
      rw [hbh_16, PiLp.norm_eq_of_L2]
      have hpos_sq : 0 < ∑ i : Fin 2, ‖(bWitness (1 / 6) -
          WithLp.toLp 2 ![1 / 18, (0 : ℝ)]) i‖ ^ 2 := by
        simp only [Fin.sum_univ_two, PiLp.sub_apply, bWitness,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      exact Real.sqrt_pos.mpr hpos_sq
    have hωB_pos : 0 < omegaB tWitness bWitness bhWitness 0 := by
      rw [omegaB_def]
      refine mul_pos (stepSize_pos ht 0) ?_
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      exact hdiff_pos.trans_le (norm_le_supNormOn_of_mem_Ioo hbdd_b h16)
    have hR_pos : 0 < resNormB tWitness id xhWitness W bhWitness zWitness 0 := by
      rw [hR_eval 0]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      have h0_lt : 0 < supNormOn (fun r ↦ zWitness 0 r) (Ioo (tWitness 0) (tWitness 1)) := by
        have hbdd_z : BddAbove ((fun r ↦ ‖zWitness 0 r‖) '' Ioo (tWitness 0) (tWitness 1)) :=
          bddAbove_norm_image_Ioo_of_continuousOn (hz_cd 0).continuous.continuousOn
        have hpos_z : 0 < ‖zWitness 0 (1 / 6)‖ := by
          have hz0 := hz_lower 0 (r := 1 / 6)
          have hc0 : (0 : ℝ) < |cWitness 0| := by norm_num [cWitness]
          linarith
        exact hpos_z.trans_le (norm_le_supNormOn_of_mem_Ioo hbdd_z h16)
      have hnn :
          ∀ s : Fin 3, 0 ≤ supNormOn (fun r ↦ zWitness s r) (Ioo (tWitness 0) (tWitness 1)) :=
        fun s ↦ supNormOn_nonneg_of_continuousOn (ht (0 : Fin 2).castSucc_lt_succ)
          (hz_cd s).continuous.continuousOn
      rw [Fin.sum_univ_three]
      linarith [hnn 1, hnn 2]
    positivity
  have hE0_lt : errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness 0 <
      1 / 27 := by
    rw [errorIndicator_def, hωW0, zero_mul, zero_add]
    have hsup_b : supNormOn (fun r ↦ bWitness r - bhWitness r) (Ioo (tWitness 0) (tWitness 1)) ≤
        1 / 36 := by
      have hstep0 : stepSize tWitness 0 = 1 / 3 := by norm_num [stepSize_def, tWitness]
      have hle := supNormOn_sub_polygonalInterp_le ht hb_true 0 (by norm_num : (0 : ℝ) ≤ 2)
        fun r _ ↦ hb_deriv2 r
      rw [hstep0] at hle
      exact hle.trans (by norm_num)
    have hωB_le : omegaB tWitness bWitness bhWitness 0 ≤ 1 / 108 := by
      rw [omegaB_def]
      have hstep0 : stepSize tWitness 0 = 1 / 3 := by norm_num [stepSize_def, tWitness]
      rw [hstep0]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      linarith
    have hRB_le : resNormB tWitness id xhWitness W bhWitness zWitness 0 ≤ 4 * Real.sqrt 2 := by
      rw [hR_eval 0]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      have hs : ∀ s : Fin 3,
          supNormOn (fun r ↦ zWitness s r) (Ioo (tWitness 0) (tWitness 1)) ≤
            |cWitness s| * Real.sqrt 2 := fun s ↦
        supNormOn_le_of_forall_norm_le ⟨1 / 6, by norm_num [tWitness]⟩ (hz_bound s)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun s _ ↦ hs s
      refine hsum.trans_eq ?_
      norm_num [Fin.sum_univ_three, cWitness]
      ring
    have hωB_nn : 0 ≤ omegaB tWitness bWitness bhWitness 0 := by
      rw [omegaB_def]
      exact mul_nonneg (stepSize_pos ht 0).le (supNormOn_nonneg_of_continuousOn
        (ht (0 : Fin 2).castSucc_lt_succ)
        (hb_cd.continuous.continuousOn.sub continuous_bhWitness.continuousOn))
    have hRB_nn : 0 ≤ resNormB tWitness id xhWitness W bhWitness zWitness 0 := by
      rw [hR_eval 0]
      exact Finset.sum_nonneg fun s _ ↦ supNormOn_nonneg_of_continuousOn
        (ht (0 : Fin 2).castSucc_lt_succ) (hz_cd s).continuous.continuousOn
    have hsqrt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hprod : omegaB tWitness bWitness bhWitness 0 *
        resNormB tWitness id xhWitness W bhWitness zWitness 0 ≤ (1 / 108) * (4 * Real.sqrt 2) :=
      mul_le_mul hωB_le hRB_le hRB_nn (by norm_num)
    linarith
  have hE1_ge : (4 / 27 : ℝ) ≤
      errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness 1 := by
    rw [errorIndicator_def, hωW1, zero_mul, zero_add]
    have h23 : (2 / 3 : ℝ) ∈ Ioo (tWitness 1) (tWitness 2) := by norm_num [tWitness]
    have hbdd_b :
        BddAbove ((fun r ↦ ‖bWitness r - bhWitness r‖) '' Ioo (tWitness 1) (tWitness 2)) :=
      bddAbove_norm_image_Ioo_of_continuousOn
        (hb_cd.continuous.continuousOn.sub continuous_bhWitness.continuousOn)
    have hbh_23 : bhWitness (2 / 3) = WithLp.toLp 2 ![5 / 9, 0] := by
      rw [bhWitness, TauCeti.polygonalInterp_eq_secantAffineMap ht _ 1 (Ioo_subset_Icc_self h23),
        TauCeti.secantAffineMap_apply]
      ext i; fin_cases i <;> simp [tWitness, bWitness]; norm_num
    have hdiff_eq : ‖bWitness (2 / 3) - bhWitness (2 / 3)‖ = 1 / 9 := by
      rw [hbh_23, PiLp.norm_eq_of_L2]
      have hsq : ∑ i : Fin 2, ‖(bWitness (2 / 3) -
          WithLp.toLp 2 ![5 / 9, (0 : ℝ)]) i‖ ^ 2 = (1 / 9 : ℝ) ^ 2 := by
        simp only [Fin.sum_univ_two, PiLp.sub_apply, bWitness,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hωB1_ge : (2 / 27 : ℝ) ≤ omegaB tWitness bWitness bhWitness 1 := by
      rw [omegaB_def]
      have hstep1 : stepSize tWitness 1 = 2 / 3 := by norm_num [stepSize_def, tWitness]
      rw [hstep1]
      simp only [Fin.castSucc_one, Fin.succ_one_eq_two]
      have hsup : (1 / 9 : ℝ) ≤ supNormOn (fun r ↦ bWitness r - bhWitness r)
          (Ioo (tWitness 1) (tWitness 2)) :=
        hdiff_eq ▸ norm_le_supNormOn_of_mem_Ioo hbdd_b h23
      linarith
    have hRB1_ge : (4 : ℝ) ≤ resNormB tWitness id xhWitness W bhWitness zWitness 1 := by
      rw [hR_eval 1]
      simp only [Fin.castSucc_one, Fin.succ_one_eq_two]
      have hs : ∀ s : Fin 3,
          |cWitness s| ≤ supNormOn (fun r ↦ zWitness s r) (Ioo (tWitness 1) (tWitness 2)) :=
        fun s ↦ by
          have hbdd_z : BddAbove ((fun r ↦ ‖zWitness s r‖) '' Ioo (tWitness 1) (tWitness 2)) :=
            bddAbove_norm_image_Ioo_of_continuousOn (hz_cd s).continuous.continuousOn
          exact (hz_lower s (r := 2 / 3)).trans (norm_le_supNormOn_of_mem_Ioo hbdd_z h23)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun s _ ↦ hs s
      have hc_sum : (∑ s : Fin 3, |cWitness s|) = 4 := by
        norm_num [Fin.sum_univ_three, cWitness]
      linarith
    have hmul := mul_le_mul hωB1_ge hRB1_ge (by norm_num) (by linarith)
    linarith
  have hmax : maxErrorInterval
      (errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness) = 1 := by
    by_contra hne
    have h0 : maxErrorInterval
        (errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness) = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, m = maxErrorInterval
          (errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness) :=
        ⟨_, rfl⟩
      fin_cases m
      · exact hm.symm
      · exact absurd hm.symm hne
    have hle := le_maxErrorInterval
      (errorIndicator tWitness id xhWitness W bhWitness zWitness W W bWitness bhWitness) 1
    rw [h0] at hle
    linarith
  exact ⟨1, 3, 2, tWitness, ht, JtildeWitness, id, xWitness, xhWitness, zWitness, zWitness,
    W, W, W, bWitness, bhWitness, bhWitness, by norm_num, by norm_num,
    bWitness_not_mem_paramFemSpace, hJ, hσ, hx, hxh, hz, hz, hW_true, hb_true,
    hW_fem, hbh_fem, hW_fem, hbh_fem, hinit, hopt_true, hopt_fem, hW_bdd, hb_bdd,
    hE0_pos, by linarith, hmax⟩

end NonVacuity

/-! ### Nonlinear Two-Level ResNet Refinement Non-Vacuity (`Algo_full`, `K = 4`, `tanh`) -/

section TwoLevelNonlinearNonVacuity

private def WTwoLevelWitness (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r ^ 2, 0; 0, 0]

private def bTwoLevelWitness (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, r ^ 2]

private def ETwoLevelWitness : Fin 2 → ℝ := ![1 / 10, 1 / 2]

private def archTwoLevelWitness : AlgoArchitecture 1 2 2 1 where
  t := tWitness
  ht := strictMono_tWitness
  W₀ := !![1, 0; 0, 1]
  b₀ := WithLp.toLp 2 ![0, 0]
  W := fun j ↦ WTwoLevelWitness (tWitness j)
  b := fun j ↦ bTwoLevelWitness (tWitness j)
  WT := !![1, 1]
  bT := WithLp.toLp 2 ![0]

private lemma contDiff_tanh_one : ContDiff ℝ 1 Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦
      (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  rw [heq]
  refine (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div
    (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)) fun x ↦ ?_
  linarith [Real.exp_pos x, Real.exp_pos (-x)]

private lemma contDiff_WTwoLevelWitness : ContDiff ℝ 2 WTwoLevelWitness := by
  have heq : WTwoLevelWitness =
      fun r : ℝ ↦ (r ^ 2) • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r i j
    fin_cases i <;> fin_cases j <;> simp [WTwoLevelWitness]
  rw [heq]
  exact (contDiff_id.pow 2).smul contDiff_const

private lemma contDiff_bTwoLevelWitness : ContDiff ℝ 2 bTwoLevelWitness := by
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap
  have heq : bTwoLevelWitness = fun r ↦ e ![0, r ^ 2] := by
    ext r i
    fin_cases i <;> rfl
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const
  · exact contDiff_id.pow 2

private lemma omegaW_twoLevelWitness_pos :
    0 < omegaW tWitness WTwoLevelWitness
      (TauCeti.polygonalInterp tWitness (fun j ↦ WTwoLevelWitness (tWitness j))) 1 := by
  let Wh := TauCeti.polygonalInterp tWitness (fun j ↦ WTwoLevelWitness (tWitness j))
  have hWh_cont : Continuous Wh := TauCeti.continuous_polygonalInterp strictMono_tWitness _
  have h23 : (2 / 3 : ℝ) ∈ Ioo (tWitness 1) (tWitness 2) := by norm_num [tWitness]
  have hbdd : BddAbove
      ((fun r ↦ ‖WTwoLevelWitness r - Wh r‖) '' Ioo (tWitness 1) (tWitness 2)) :=
    bddAbove_norm_image_Ioo_of_continuousOn
      (contDiff_WTwoLevelWitness.continuous.continuousOn.sub hWh_cont.continuousOn)
  have hWh_23 : Wh (2 / 3) 0 0 = 5 / 9 := by
    change TauCeti.polygonalInterp tWitness (fun j ↦ WTwoLevelWitness (tWitness j)) (2 / 3) 0 0 = _
    rw [TauCeti.polygonalInterp_eq_secantAffineMap strictMono_tWitness _ 1
      (Ioo_subset_Icc_self h23), TauCeti.secantAffineMap_apply]
    simp only [Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, tWitness, WTwoLevelWitness,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hne : WTwoLevelWitness (2 / 3) - Wh (2 / 3) ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp only [Matrix.sub_apply, Matrix.zero_apply, hWh_23] at h00
    simp only [WTwoLevelWitness] at h00
    norm_num at h00
  rw [omegaW_def]
  refine mul_pos (stepSize_pos strictMono_tWitness 1) ?_
  simp only [Fin.castSucc_one, Fin.succ_one_eq_two]
  exact (norm_pos_iff.mpr hne).trans_le (norm_le_supNormOn_of_mem_Ioo hbdd h23)

private lemma omegaB_twoLevelWitness_pos :
    0 < omegaB tWitness bTwoLevelWitness
      (TauCeti.polygonalInterp tWitness (fun j ↦ bTwoLevelWitness (tWitness j))) 1 := by
  let bh := TauCeti.polygonalInterp tWitness (fun j ↦ bTwoLevelWitness (tWitness j))
  have hbh_cont : Continuous bh := TauCeti.continuous_polygonalInterp strictMono_tWitness _
  have h23 : (2 / 3 : ℝ) ∈ Ioo (tWitness 1) (tWitness 2) := by norm_num [tWitness]
  have hbdd : BddAbove
      ((fun r ↦ ‖bTwoLevelWitness r - bh r‖) '' Ioo (tWitness 1) (tWitness 2)) :=
    bddAbove_norm_image_Ioo_of_continuousOn
      (contDiff_bTwoLevelWitness.continuous.continuousOn.sub hbh_cont.continuousOn)
  have hbh_23 : bh (2 / 3) 1 = 5 / 9 := by
    change TauCeti.polygonalInterp tWitness (fun j ↦ bTwoLevelWitness (tWitness j)) (2 / 3) 1 = _
    rw [TauCeti.polygonalInterp_eq_secantAffineMap strictMono_tWitness _ 1
      (Ioo_subset_Icc_self h23), TauCeti.secantAffineMap_apply]
    simp only [Fin.castSucc_one, Fin.succ_one_eq_two, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, tWitness, bTwoLevelWitness,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  have hne : bTwoLevelWitness (2 / 3) - bh (2 / 3) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [PiLp.sub_apply, PiLp.zero_apply, hbh_23] at h1
    simp only [bTwoLevelWitness, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    norm_num at h1
  rw [omegaB_def]
  refine mul_pos (stepSize_pos strictMono_tWitness 1) ?_
  simp only [Fin.castSucc_one, Fin.succ_one_eq_two]
  exact (norm_pos_iff.mpr hne).trans_le (norm_le_supNormOn_of_mem_Ioo hbdd h23)

private lemma maxErrorInterval_ETwoLevelWitness :
    maxErrorInterval ETwoLevelWitness = 1 := by
  by_contra hne
  have h0 : maxErrorInterval ETwoLevelWitness = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m = maxErrorInterval ETwoLevelWitness := ⟨_, rfl⟩
    fin_cases m
    · exact hm.symm
    · exact absurd hm.symm hne
  have hle := le_maxErrorInterval ETwoLevelWitness 1
  rw [h0] at hle
  norm_num [ETwoLevelWitness] at hle

/-- **Nonlinear two-level ResNet refinement non-vacuity witness** on the non-uniform mesh
`t = ![0, 1/3, 1]` with `compAct Real.tanh` (`K = 4`, `N = 1`, `n₀ = 2`, `n₁ = 2`, `nOut = 1`),
non-constant smooth weights and biases satisfying `0 < omegaW` and `0 < omegaB` on interval `1`,
strictly ordered positive error indicators `0 < E 0 < E 1` selecting `n* = 1`, half-width
splitting of the selected interval under `insertMidpointNodes`, function-preserving nodal
refinement, and exact invariance of all coarse hidden states up to `n* = 1`. -/
theorem exists_nonvacuous_nonlinear_twoLevel_refinement :
    ∃ (t : Fin 3 → ℝ) (_ : StrictMono t)
      (W : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin 2))
      (arch : AlgoArchitecture 1 2 2 1)
      (E : Fin 2 → ℝ),
      stepSize t 0 ≠ stepSize t 1 ∧
      W ∈ ParamTrueSpace t (Matrix (Fin 2) (Fin 2) ℝ) ∧
      b ∈ ParamTrueSpace t (EuclideanSpace ℝ (Fin 2)) ∧
      ContDiff ℝ 1 (compAct Real.tanh (d := 2)) ∧
      arch.t = t ∧
      arch.W = (fun j ↦ W (t j)) ∧
      arch.b = (fun j ↦ b (t j)) ∧
      0 < E 0 ∧ E 0 < E 1 ∧
      0 < omegaW t W (TauCeti.polygonalInterp t (fun j ↦ W (t j))) 1 ∧
      0 < omegaB t b (TauCeti.polygonalInterp t (fun j ↦ b (t j))) 1 ∧
      maxErrorInterval E = 1 ∧
      stepSize (insertMidpointNodes arch.t (maxErrorInterval E)) 1 = stepSize arch.t 1 / 2 ∧
      stepSize (insertMidpointNodes arch.t (maxErrorInterval E)) 2 = stepSize arch.t 1 / 2 ∧
      (∀ r : ℝ,
        TauCeti.polygonalInterp (algoRefineStep arch E).t (algoRefineStep arch E).W r =
          TauCeti.polygonalInterp arch.t arch.W r ∧
        TauCeti.polygonalInterp (algoRefineStep arch E).t (algoRefineStep arch E).b r =
          TauCeti.polygonalInterp arch.t arch.b r) ∧
      (∀ (xIn : EuclideanSpace ℝ (Fin 2)) (k : Fin 3), (k : ℕ) ≤ 1 →
        twoLevelForwardHidden (compAct Real.tanh) (compAct Real.tanh)
          (algoRefineStep arch E).t 4
          (algoRefineStep arch E).W₀ (algoRefineStep arch E).b₀
          (algoRefineStep arch E).W (algoRefineStep arch E).b xIn k.castSucc =
        twoLevelForwardHidden (compAct Real.tanh) (compAct Real.tanh)
          arch.t 4 arch.W₀ arch.b₀ arch.W arch.b xIn k) := by
  have hnonunif : stepSize tWitness 0 ≠ stepSize tWitness 1 := by
    norm_num [stepSize_def, tWitness]
  have hW_true : WTwoLevelWitness ∈ ParamTrueSpace tWitness (Matrix (Fin 2) (Fin 2) ℝ) :=
    mem_paramTrueSpace_iff.mpr
      ⟨contDiff_WTwoLevelWitness.continuous.continuousOn,
       fun _ ↦ contDiff_WTwoLevelWitness.contDiffOn⟩
  have hb_true : bTwoLevelWitness ∈ ParamTrueSpace tWitness (EuclideanSpace ℝ (Fin 2)) :=
    mem_paramTrueSpace_iff.mpr
      ⟨contDiff_bTwoLevelWitness.continuous.continuousOn,
       fun _ ↦ contDiff_bTwoLevelWitness.contDiffOn⟩
  have hσ : ContDiff ℝ 1 (compAct Real.tanh (d := 2)) :=
    contDiff_compAct contDiff_tanh_one
  have hE0 : 0 < ETwoLevelWitness 0 := by norm_num [ETwoLevelWitness]
  have hE01 : ETwoLevelWitness 0 < ETwoLevelWitness 1 := by norm_num [ETwoLevelWitness]
  have hmax : maxErrorInterval ETwoLevelWitness = 1 := maxErrorInterval_ETwoLevelWitness
  have hleft :
      stepSize (insertMidpointNodes archTwoLevelWitness.t
        (maxErrorInterval ETwoLevelWitness)) 1 =
        stepSize archTwoLevelWitness.t 1 / 2 := by
    rw [hmax]
    exact stepSize_insertMidpointNodes_mid_left archTwoLevelWitness.t 1
  have hright :
      stepSize (insertMidpointNodes archTwoLevelWitness.t
        (maxErrorInterval ETwoLevelWitness)) 2 =
        stepSize archTwoLevelWitness.t 1 / 2 := by
    rw [hmax]
    exact stepSize_insertMidpointNodes_mid_right archTwoLevelWitness.t 1
  exact ⟨tWitness, strictMono_tWitness, WTwoLevelWitness, bTwoLevelWitness,
    archTwoLevelWitness, ETwoLevelWitness,
    hnonunif, hW_true, hb_true, hσ, rfl, rfl, rfl, hE0, hE01,
    omegaW_twoLevelWitness_pos, omegaB_twoLevelWitness_pos, hmax, hleft, hright,
    fun r ↦ algoRefineStep_preserves_polygonalInterp archTwoLevelWitness ETwoLevelWitness r,
    fun xIn k hk ↦
      algoRefineStep_preserves_hidden_le (compAct Real.tanh) (compAct Real.tanh)
        archTwoLevelWitness ETwoLevelWitness 4 xIn k (by rw [hmax]; exact hk)⟩

end TwoLevelNonlinearNonVacuity

end Papers.arxiv_2607_07637

end

end
