module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.SemigroupWellPosedness
public import Papers.arxiv_2603_09509.LinearBackwardStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Linear Backward Stability and Well-Posedness Counterexamples

Formalizes Section 2 source-discrepancy counterexamples for `arXiv:2603.09509`:
`poly_eigenfunction_semigroup_apply`, `thmgenni_wrong_interval_counterexample`,
`thm15_nonzero_forcing_counterexample`, and `thmstab_nonzero_forcing_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti.PDE
open scoped ENNReal Topology InnerProductSpace

/-! ### Eigenfunction semigroup orbit -/

/-- Explicit semigroup action on an eigenfunction of $a u_{xx}$ for $a(x) = x(1-x)$:
$S(t)\varphi = e^{-2t}\varphi$ for all $t \ge 0$. -/
theorem poly_eigenfunction_semigroup_apply {φ : H2InvWeight (fun x ↦ x * (1 - x))}
    (hφ : φ.aSecondDeriv = (-2 : ℝ) • φ.toL2Inv) {t : ℝ} (ht : 0 ≤ t) :
    (degenerateSemigroup
        H2InvWeight.nonvacuity_weight_poly).toStronglyContinuousSemigroup.realOperator
        t φ.toL2Inv =
      Real.exp (-2 * t) • φ.toL2Inv := by
  let ha := H2InvWeight.nonvacuity_weight_poly
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  let orb : ℝ → L2InvWeight (fun x ↦ x * (1 - x)) := fun s ↦ Real.exp (-2 * s) • φ.toL2Inv
  have hcl : TauCeti.Semigroups.IsClassicalSolution S.generator φ.toL2Inv orb := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [orb], fun s ↦ (-2 * Real.exp (-2 * s)) • φ.toL2Inv,
      (by fun_prop : Continuous fun s ↦ (-2 * Real.exp (-2 * s)) • φ.toL2Inv).continuousOn,
      fun s _ ↦ ?_⟩
    have hψ_l2 : (Real.exp (-2 * s) • φ).toL2Inv = orb s := by
      rw [← H2InvWeight.toL2InvL_apply, map_smul, H2InvWeight.toL2InvL_apply]
    have hmem_op : orb s ∈ (degenerateOp ha).domain :=
      hψ_l2 ▸ (Real.exp (-2 * s) • φ).toL2Inv_mem_degenerateOp_domain ha
    refine ⟨degenerateSemigroup_generator ha ▸ hmem_op, ((((hasDerivAt_id s).const_mul
      (-2)).exp.congr_deriv (by simp [mul_comm])).smul_const φ.toL2Inv).hasDerivWithinAt, ?_⟩
    rw [(LinearPMap.ext_iff.mp (degenerateSemigroup_generator ha)).2 (x := orb s)
        (hf := degenerateSemigroup_generator ha ▸ hmem_op) (hg := hmem_op),
      show (⟨orb s, hmem_op⟩ : (degenerateOp ha).domain) = ⟨(Real.exp (-2 * s) • φ).toL2Inv,
        (Real.exp (-2 * s) • φ).toL2Inv_mem_degenerateOp_domain ha⟩ from Subtype.ext hψ_l2.symm,
      degenerateOp_apply, ← H2InvWeight.aSecondDerivL_apply, map_smul,
      H2InvWeight.aSecondDerivL_apply, hφ, smul_smul, mul_comm]
  exact (hcl.eq_realOperator ht).symm

/-! ### Private separation-of-variables space-time constructors -/

private theorem memLp_const_Ioo (T : ℝ) {X : Type*} [NormedAddCommGroup X] (x : X) :
    MemLp (fun _ ↦ x) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  let : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩; memLp_const x

private def constLp (T : ℝ) {X : Type*} [NormedAddCommGroup X] (x : X) :
    Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) := (memLp_const_Ioo T x).toLp (fun _ ↦ x)

private theorem constLp_ae (T : ℝ) {X : Type*} [NormedAddCommGroup X] (x : X) :
    (constLp T x : ℝ → X) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun _ ↦ x :=
  (memLp_const_Ioo T x).coeFn_toLp

private theorem compLpL_constLp (T : ℝ) {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (x : X) :
    L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (constLp T x) = constLp T (L x) := by
  apply Lp.ext; filter_upwards [L.coeFn_compLpL (constLp T x), constLp_ae T x,
    constLp_ae T (L x)] with t h1 h2 h3; rw [h1, h2, h3]

private def constBochnerW1p (T : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (x : X) : BochnerW1p T 2 X :=
  bochnerW1pMk (constLp T x) 0 (by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have h0 := ((TauCeti.hasWeakLineDerivOn_const (Ω := ⟨Set.Ioo 0 T, isOpen_Ioo⟩)
      (μ := volume) (v := (1 : ℝ)) x).smul_direction v).congr_ae (constLp_ae T x).symm
    simp only [smul_eq_mul, mul_one] at h0; refine h0.congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (ℝ →L[ℝ] X) 2 _] with t ht
    rw [ht, Pi.zero_apply, zero_apply, Pi.smul_apply, smul_zero])

private def constSpaceTimeH2H1 {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (φ : H2InvWeight a) : SpaceTimeH2H1 ha T :=
  let : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  ⟨constLp T φ, constBochnerW1p T φ.toH1Inv, by
    rw [compLpL_constLp, H2InvWeight.toH1InvL_apply, constBochnerW1p, bochnerW1pValue_mk]⟩

private def spaceTimeOfH2MulContDiff {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (T : ℝ)
    (φ : H2InvWeight a) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) : SpaceTimeH2H1 ha T :=
  (constSpaceTimeH2H1 ha T φ).mulSmooth hη

private theorem atH1_spaceTimeOfH2MulContDiff {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (φ : H2InvWeight a) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (t : Set.Icc (0 : ℝ) T) :
    (spaceTimeOfH2MulContDiff ha T φ hη).atH1 hT t = η t.1 • φ.toH1Inv := by
  let : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have hrep : bochnerRep hT (constBochnerW1p T φ.toH1Inv) = ContinuousMap.const _ φ.toH1Inv := by
    rw [bochnerRep_eq_iff, constBochnerW1p, bochnerW1pValue_mk]; exact constLp_ae _ _
  rw [spaceTimeOfH2MulContDiff, SpaceTimeH2H1.atH1_mulSmooth hT hη, SpaceTimeH2H1.atH1_def]
  change η t.1 • bochnerRep hT (constBochnerW1p T φ.toH1Inv) t = _; rw [hrep]; rfl

private theorem atL2_spaceTimeOfH2MulContDiff {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (φ : H2InvWeight a) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (t : Set.Icc (0 : ℝ) T) :
    (spaceTimeOfH2MulContDiff ha T φ hη).atL2 hT t = η t.1 • φ.toL2Inv := by
  rw [SpaceTimeH2H1.atL2_def, atH1_spaceTimeOfH2MulContDiff ha hT φ hη,
    ← H1InvWeight.toL2InvL_apply, map_smul, H1InvWeight.toL2InvL_apply, φ.toL2Inv_eq]

private theorem bochnerW1pDeriv_mulSmooth_const_ae (T : ℝ) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {η : ℝ → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (x : X) :
    (bochnerW1pDeriv (bochnerW1pMulSmooth T hη (constBochnerW1p T x)) : ℝ → X) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦ deriv η t • x := by
  have h1 := hasWeakLineDerivOn_bochnerW1p (constBochnerW1p T x)
  rw [constBochnerW1p, bochnerW1pValue_mk] at h1
  have hd0 : bochnerW1pDeriv (constBochnerW1p T x) = 0 := Lp.ext <| h1.ae_eq
    (((TauCeti.hasWeakLineDerivOn_const (Ω := ⟨Set.Ioo 0 T, isOpen_Ioo⟩) (μ := volume)
      (v := (1 : ℝ)) x).congr_ae (constLp_ae T x).symm).congr_ae_deriv
        (Lp.coeFn_zero X 2 _).symm)
  have hv : bochnerW1pValue (constBochnerW1p T x) = constLp T x := bochnerW1pValue_mk _ _ _
  filter_upwards [bochnerW1pDeriv_mulSmooth_ae T hη (constBochnerW1p T x), hv ▸ constLp_ae T x,
    hd0 ▸ Lp.coeFn_zero X 2 _] with t h1 h2 h3; rw [h1, h2, h3, Pi.zero_apply, smul_zero, add_zero]

private theorem hasTimeDeriv_spaceTimeOfH2MulContDiff {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) (T : ℝ) (φ : H2InvWeight a) {η η' : ℝ → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη' : ContDiff ℝ (⊤ : ℕ∞) η') (hd : ∀ t, deriv η t = η' t) :
    (spaceTimeOfH2MulContDiff ha T φ hη).HasTimeDeriv (spaceTimeOfH2MulContDiff ha T φ hη') := by
  let : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  simp only [SpaceTimeH2H1.hasTimeDeriv_iff, spaceTimeOfH2MulContDiff,
    SpaceTimeH2H1.mulSmooth_uW1, bochnerW1pValue_mulSmooth, constSpaceTimeH2H1]
  conv_lhs => rw [constBochnerW1p, bochnerW1pValue_mk]
  apply Lp.ext; filter_upwards [lpMulSmooth_ae T hη' (constLp T φ.toH1Inv),
    constLp_ae T φ.toH1Inv, bochnerW1pDeriv_mulSmooth_const_ae T hη φ.toH1Inv]
    with t h1 h2 h3; rw [h1, h2, h3, hd t]

private theorem hasDerivAt_mul_exp (c μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (μ * s)) ((μ * c) * Real.exp (μ * t)) t :=
  ((((hasDerivAt_id t).const_mul μ).exp).const_mul c).congr_deriv (by simp; ring)

private theorem isLinearBackwardSol_exp_eigen {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (T : ℝ) {φ : H2InvWeight a} {μ : ℝ} (hφ : φ.aSecondDeriv = μ • φ.toL2Inv) (c : ℝ) :
    let hη : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ c * Real.exp (μ * t)) := by fun_prop
    IsLinearBackwardSol T (spaceTimeOfH2MulContDiff ha T φ hη) 0 := by
  intro hη; rw [isLinearBackwardSol_iff, sub_eq_zero]; apply Lp.ext
  let : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  have ha2_c : ((constSpaceTimeH2H1 ha T φ).aSecondDerivLp : ℝ → L2InvWeight a) =ᵐ[μT]
      fun _ ↦ φ.aSecondDeriv := by
    rw [SpaceTimeH2H1.aSecondDerivLp_def]
    change (H2InvWeight.aSecondDerivL.compLpL 2 μT (constLp T φ) : ℝ → L2InvWeight a) =ᵐ[_] _
    rw [compLpL_constLp, H2InvWeight.aSecondDerivL_apply]; exact constLp_ae T φ.aSecondDeriv
  rw [SpaceTimeH2H1.timeDerivL2_def, SpaceTimeH2H1.toW1L2_def, bochnerW1pDeriv_mapL,
    spaceTimeOfH2MulContDiff, SpaceTimeH2H1.mulSmooth_uW1]
  let dw := bochnerW1pDeriv (bochnerW1pMulSmooth T hη (constBochnerW1p T φ.toH1Inv))
  change (H1InvWeight.toL2InvL.compLpL 2 μT dw : ℝ → L2InvWeight a) =ᵐ[_] _
  filter_upwards [H1InvWeight.toL2InvL.coeFn_compLpL dw,
    bochnerW1pDeriv_mulSmooth_const_ae T hη φ.toH1Inv,
    (constSpaceTimeH2H1 ha T φ).aSecondDerivLp_mulSmooth_ae hη, ha2_c] with t h1 h2 h3 h4
  rw [h1, h2, map_smul, H1InvWeight.toL2InvL_apply, ← φ.toL2Inv_eq, h3, h4,
    (hasDerivAt_mul_exp c μ t).deriv, hφ, smul_smul]; congr 1; ring

private theorem isWeakLinearForcingSol_of_spaceTimeH2H1 {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T) (u : SpaceTimeH2H1 ha T)
    {G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))} {u₀ : L2InvWeight a}
    (hpde : u.timeDerivL2 - u.aSecondDerivLp = G)
    (hu0 : u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀) :
    IsWeakLinearForcingSol a hT (u.toTestSpaceH1.toWeakSpaceTimeH1 hT) G u₀ := by
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T); let ut := u.toTestSpaceH1
  let uw := ut.toWeakSpaceTimeH1 hT; let ι := H1InvWeight.toL2InvL (a := a)
  refine (isWeakLinearForcingSol_iff a hT uw G u₀).mpr ⟨by
    rw [TestSpaceH1.toWeakSpaceTimeH1_uCont, ← TestSpaceH1.atL2_def,
      SpaceTimeH2H1.toTestSpaceH1_atL2]; exact hu0, fun v ↦ ?_⟩
  have hibp := bochnerRep_inner_sub_bochnerRep_inner hT ut.vW1 v.vW1
    ⟨0, left_mem_Icc.mpr hT.le⟩ ⟨T, right_mem_Icc.mpr hT.le⟩
  have hae : (fun r ↦ ⟪(bochnerW1pDeriv ut.vW1 : ℝ → L2InvWeight a) r,
        (bochnerW1pValue v.vW1 : ℝ → L2InvWeight a) r⟫_ℝ +
      ⟪(bochnerW1pDeriv v.vW1 : ℝ → L2InvWeight a) r,
        (bochnerW1pValue ut.vW1 : ℝ → L2InvWeight a) r⟫_ℝ) =ᵐ[μT]
    fun r ↦ (⟪G r, (ι.compLpL 2 μT v.vH1) r⟫_ℝ - ⟪uw.derivLp r, v.derivLp r⟫_ℝ) +
      ⟪uw.valueL2 r, v.timeDerivL2 r⟫_ℝ := by
    filter_upwards [(by rw [SpaceTimeH2H1.toTestSpaceH1_timeDerivL2, ← hpde,
        sub_add_cancel] : ut.timeDerivL2 = G + u.aSecondDerivLp) ▸
        Lp.coeFn_add G u.aSecondDerivLp, H2InvWeight.aSecondDerivL.coeFn_compLpL u.uH2,
      ι.coeFn_compLpL v.vH1, H1InvWeight.derivL.coeFn_compLpL ut.vH1,
      H1InvWeight.derivL.coeFn_compLpL v.vH1, H2InvWeight.toH1InvL.coeFn_compLpL u.uH2]
      with r htd' ha2 hvl hux hvx hu
    rw [← TestSpaceH1.timeDerivL2_def, ← TestSpaceH1.timeDerivL2_def, v.compat, htd',
      Pi.add_apply, SpaceTimeH2H1.aSecondDerivLp_def, ha2, H2InvWeight.aSecondDerivL_apply, hvl,
      H1InvWeight.toL2InvL_apply, inner_add_left,
      H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha (u.uH2 r) (v.vH1 r),
      TestSpaceH1.toWeakSpaceTimeH1_derivLp, TestSpaceH1.derivLp_def, TestSpaceH1.derivLp_def,
      hux, hvx, SpaceTimeH2H1.toTestSpaceH1_vH1, hu, H2InvWeight.toH1InvL_apply,
      H1InvWeight.derivL_apply, H1InvWeight.derivL_apply, ← H2InvWeight.deriv_eq,
      ← TestSpaceH1.toWeakSpaceTimeH1_valueL2 hT, real_inner_comm (v.timeDerivL2 r)]; ring
  have hG := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) G (ι.compLpL 2 μT v.vH1)
  have hd := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) uw.derivLp v.derivLp
  have hint1 : Integrable (fun r ↦ ⟪G r, (ι.compLpL 2 μT v.vH1) r⟫_ℝ -
      ⟪uw.derivLp r, v.derivLp r⟫_ℝ) μT := hG.sub hd
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hibp
  rw [integral_congr_ae hae, MeasureTheory.integral_add hint1
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) uw.valueL2 v.timeDerivL2),
    integral_sub hG hd] at hibp; dsimp only [μT, ι] at hibp
  rw [TestSpaceH1.toWeakSpaceTimeH1_uCont, TestSpaceH1.atL2_def, TestSpaceH1.atL2_def]
  linarith

private theorem h1_norm_pos {a : ℝ → ℝ} {φ : H2InvWeight a} (h : φ.toL2Inv ≠ 0) :
    0 < ‖φ.toH1Inv‖ :=
  norm_pos_iff.mpr fun h0 ↦ h (by rw [φ.toL2Inv_eq, h0, H1InvWeight.toL2Inv_zero])

/-! ### Section 2 Source-Discrepancy Counterexamples -/

/-- Counterexample to the literal $\int_0^1 \|u\|_{H^1_{1/a}}^2\,dt$ interval typo in
Theorem `thmgenni` (`Identication_HJ.tex:187`), showing both that $(0,1) \not\subseteq (0,T)$ when
$T = 1/2 < 1$ and that $\int_0^1 \|u\|_{H^1_{1/a}}^2\,dt$ vanishes while $\int_0^T$ is strictly
positive when $T = 2 > 1$ for a weak solution with zero initial datum. -/
theorem thmgenni_wrong_interval_counterexample :
    let a : ℝ → ℝ := fun x ↦ x * (1 - x)
    let T₁ : ℝ := 1 / 2
    let hT₁ : 0 < T₁ := by norm_num
    let T₂ : ℝ := 2
    let hT₂ : 0 < T₂ := by norm_num
    (¬ Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) T₁ ∧
      ∃ (u₁ : WeakSpaceTimeH1 a T₁) (vExt : ℝ → H1InvWeight a),
        IsWeakLinearForcingSol a hT₁ u₁ 0 0 ∧
        (vExt =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₁)] fun t ↦ (u₁.uH1 : ℝ → H1InvWeight a) t) ∧
        0 < ∫ t in Set.Ioo (0 : ℝ) 1, ‖vExt t‖ ^ 2 ∧
        ∀ C : ℝ, ¬ (∫ t in Set.Ioo (0 : ℝ) 1, ‖vExt t‖ ^ 2 ≤
          C * (‖(0 : L2InvWeight a)‖ ^ 2 +
            ‖(0 : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T₁)))‖ ^ 2))) ∧
    (∃ (u₂ : WeakSpaceTimeH1 a T₂)
        (G₂ : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T₂))),
      IsWeakLinearForcingSol a hT₂ u₂ G₂ 0 ∧
      (∫ t in Set.Ioo (0 : ℝ) 1, ‖u₂.uH1 t‖ ^ 2 = 0) ∧
      0 < ∫ t in Set.Ioo (0 : ℝ) T₂, ‖u₂.uH1 t‖ ^ 2 ∧
      ∀ C : ℝ, ¬ (∫ t in Set.Ioo (0 : ℝ) T₂, ‖u₂.uH1 t‖ ^ 2 ≤
        C * ∫ t in Set.Ioo (0 : ℝ) 1, ‖u₂.uH1 t‖ ^ 2)) := by
  intro a T₁ hT₁ T₂ hT₂
  let ha := H2InvWeight.nonvacuity_weight_poly
  obtain ⟨φ, hφ_ne, _⟩ := H2InvWeight.exists_nonzero_h2InvWeight_poly
  have hφ_h1_pos : 0 < ‖φ.toH1Inv‖ ^ 2 := sq_pos_of_pos (h1_norm_pos hφ_ne)
  refine ⟨⟨fun hsub ↦ by
    have : (3 / 4 : ℝ) ∈ Set.Ioo 0 T₁ := hsub (by norm_num); norm_num [T₁] at this, ?_⟩, ?_⟩
  · let u₁ := (0 : SpaceTimeH2H1 ha T₁).toTestSpaceH1.toWeakSpaceTimeH1 hT₁
    let vExt : ℝ → H1InvWeight a := fun t ↦ if t < T₁ then 0 else φ.toH1Inv
    have hae : vExt =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₁)]
        fun t ↦ (u₁.uH1 : ℝ → H1InvWeight a) t := by
      simp only [u₁, TestSpaceH1.toWeakSpaceTimeH1_uH1, SpaceTimeH2H1.toTestSpaceH1_vH1,
        SpaceTimeH2H1.zero_uH2, map_zero]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, Lp.coeFn_zero (H1InvWeight a) 2 _]
        with t ht h0; rw [h0]; simp [vExt, ht.2]
    have hint01 : IntegrableOn (fun t ↦ ‖vExt t‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      have hm : Measurable (fun t : ℝ ↦ if t < T₁ then (0 : ℝ) else ‖φ.toH1Inv‖ ^ 2) :=
        Measurable.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const measurable_const
      refine (integrableOn_const (hs := by simp) (C := ‖φ.toH1Inv‖ ^ 2)).mono'
        (hm.aestronglyMeasurable.congr (Eventually.of_forall fun _ ↦ by
          dsimp [vExt]; split_ifs <;> simp))
        (Eventually.of_forall fun _ ↦ by dsimp [vExt]; split_ifs <;> simp)
    have hpos : 0 < ∫ t in Set.Ioo (0 : ℝ) 1, ‖vExt t‖ ^ 2 := lt_of_lt_of_le (by positivity)
      ((by rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ ‖φ.toH1Inv‖ ^ 2)
            fun _ ht ↦ by simp [vExt, not_lt.mpr ht.1.le], setIntegral_const,
          Real.volume_real_Ioo_of_le (by norm_num [T₁]), smul_eq_mul]; norm_num [T₁] :
        ∫ t in Set.Ioo T₁ 1, ‖vExt t‖ ^ 2 = (1 / 2 : ℝ) * ‖φ.toH1Inv‖ ^ 2) ▸
      setIntegral_mono_set hint01 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Set.Ioo_subset_Ioo_left (by norm_num [T₁]))))
    refine ⟨u₁, vExt, isWeakLinearForcingSol_of_spaceTimeH2H1 ha hT₁ 0 (G := 0) (u₀ := 0)
      (by simp) (by simp), hae, hpos, fun C hC ↦ by simp at hC; linarith⟩
  · let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * (t - 1))
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := by fun_prop
    let u_st := spaceTimeOfH2MulContDiff ha T₂ φ hη
    let u₂ := u_st.toTestSpaceH1.toWeakSpaceTimeH1 hT₂
    have hu₂_ae : (u₂.uH1 : ℝ → H1InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₂)]
        fun t ↦ η t • φ.toH1Inv := by
      simp only [u₂, u_st, spaceTimeOfH2MulContDiff, constSpaceTimeH2H1,
        TestSpaceH1.toWeakSpaceTimeH1_uH1, SpaceTimeH2H1.toTestSpaceH1_vH1,
        SpaceTimeH2H1.mulSmooth_uH2, lpMulSmooth_compLpL, compLpL_constLp,
        H2InvWeight.toH1InvL_apply]
      filter_upwards [lpMulSmooth_ae T₂ hη (constLp T₂ φ.toH1Inv), constLp_ae T₂ φ.toH1Inv]
        with t h1 h2; rw [h1, h2]
    have hi01 : ∫ t in Set.Ioo (0 : ℝ) 1, ‖u₂.uH1 t‖ ^ 2 = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ T₂)) hu₂_ae,
        ae_restrict_mem measurableSet_Ioo] with t ht hm; rw [ht]; dsimp only [η]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [hm.2])]; simp
    have hs : Set.Ioo (3 / 2 : ℝ) T₂ ⊆ Set.Ioo (0 : ℝ) T₂ := Set.Ioo_subset_Ioo_left (by norm_num)
    have hlow2 : (1 / 2 : ℝ) * ‖φ.toH1Inv‖ ^ 2 ≤ ∫ t in Set.Ioo (0 : ℝ) T₂, ‖u₂.uH1 t‖ ^ 2 := by
      have hae32 : (fun t ↦ ‖u₂.uH1 t‖ ^ 2) =ᵐ[volume.restrict (Set.Ioo (3 / 2 : ℝ) T₂)]
          fun _ ↦ ‖φ.toH1Inv‖ ^ 2 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hu₂_ae,
          ae_restrict_mem measurableSet_Ioo] with t ht hm; rw [ht]; dsimp only [η]
        rw [Real.smoothTransition.one_of_one_le (by linarith [hm.1]), one_smul]
      exact (by rw [integral_congr_ae hae32, setIntegral_const,
            Real.volume_real_Ioo_of_le (by norm_num [T₂]), smul_eq_mul]; norm_num [T₂] :
          ∫ t in Set.Ioo (3 / 2 : ℝ) T₂, ‖u₂.uH1 t‖ ^ 2 = (1 / 2 : ℝ) * ‖φ.toH1Inv‖ ^ 2) ▸
        setIntegral_mono_set ((Lp.memLp u₂.uH1).integrable_norm_pow two_ne_zero)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hs)
    refine ⟨u₂, _, isWeakLinearForcingSol_of_spaceTimeH2H1 ha hT₂ u_st (u₀ := 0) rfl (by
        rw [atL2_spaceTimeOfH2MulContDiff]; dsimp only [η]
        rw [Real.smoothTransition.zero_of_nonpos (by norm_num), zero_smul]),
      hi01, lt_of_lt_of_le (by positivity) hlow2,
      fun C hC ↦ by rw [hi01, mul_zero] at hC; linarith⟩

/-- Counterexample showing that Theorem `15` (`Identication_HJ.tex:375-383`) fails when the
homogeneous condition $G = 0$ is omitted, even on $a(x) = x(1-x)$, $T = 1$, and $t_0 = 1/2$. -/
theorem thm15_nonzero_forcing_counterexample :
    let a : ℝ → ℝ := fun x ↦ x * (1 - x)
    let ha : IsDegenerateWeight a := H2InvWeight.nonvacuity_weight_poly
    let T : ℝ := 1
    let hT : 0 < T := one_pos
    let t₀ : ℝ := 1 / 2
    let ht₀ : t₀ ∈ Set.Ioo 0 T := ⟨by norm_num, by norm_num⟩
    ∃ (u : SpaceTimeH2H1 ha T)
      (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))),
      IsLinearBackwardSol T u G ∧ ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ≤ 1 ∧
      ∀ C > 0, ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        ¬ (‖u.atL2 hT ⟨t₀, Set.Ioo_subset_Icc_self ht₀⟩‖ ≤
          C * (‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ θ +
            ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖)) := by
  intro a ha T hT t₀ ht₀
  obtain ⟨φ, hφ_ne, _⟩ := H2InvWeight.exists_nonzero_h2InvWeight_poly
  let η : ℝ → ℝ := fun t ↦ t ^ 2 * (1 - t) ^ 2; have hη : ContDiff ℝ (⊤ : ℕ∞) η := by fun_prop
  let u := spaceTimeOfH2MulContDiff ha T φ hη
  refine ⟨u, _, (isLinearBackwardSol_iff T u _).mpr rfl,
    by rw [atH1_spaceTimeOfH2MulContDiff ha hT φ hη]; simp [η], fun C _ θ hθ hbd ↦ ?_⟩
  rw [atH1_spaceTimeOfH2MulContDiff, show η T = 0 by simp [η, T], zero_smul, norm_zero,
    Real.zero_rpow hθ.1.ne', add_zero, mul_zero, atL2_spaceTimeOfH2MulContDiff,
    show η t₀ = 1 / 16 by norm_num [η, t₀], norm_smul, Real.norm_of_nonneg (by norm_num)] at hbd
  have := norm_pos_iff.mpr hφ_ne; linarith

/-- Counterexample showing that Theorem `thmstab` (`Identication_HJ.tex:433-441`) fails without
the homogeneous hypothesis $G = 0$, even on $a(x) = x(1-x)$ and $T = 1$, for every
$M_1 > 0$, $\alpha \in (0, 1)$, $C > 0$, and smallness threshold $\delta > 0$. -/
theorem thmstab_nonzero_forcing_counterexample :
    let a : ℝ → ℝ := fun x ↦ x * (1 - x)
    let ha : IsDegenerateWeight a := H2InvWeight.nonvacuity_weight_poly
    ∀ M₁ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ C > 0, ∀ δ > 0,
      ∃ (u ut utt : SpaceTimeH2H1 ha 1)
        (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))),
        u.HasTimeDeriv ut ∧ ut.HasTimeDeriv utt ∧ IsLinearBackwardSol 1 u G ∧
        ‖utt.atH1 one_pos ⟨0, left_mem_Icc.mpr zero_le_one⟩‖ ≤ M₁ ∧
        let D := ‖u.atH1 one_pos ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ +
            ‖ut.atH1 one_pos ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ +
            ‖utt.atH1 one_pos ⟨1, right_mem_Icc.mpr zero_le_one⟩‖
        0 < D ∧ D < 1 ∧ D < δ ∧ C * (Real.log (1 / D)) ^ (-α) <
          ‖u.atL2 one_pos ⟨0, left_mem_Icc.mpr zero_le_one⟩‖ ^ 2 := by
  intro a ha M₁ hM₁ α hα C hC δ hδ
  obtain ⟨φ, hφ_ne, _⟩ := H2InvWeight.exists_nonzero_h2InvWeight_poly
  have hφ_h1_pos := h1_norm_pos hφ_ne
  let c : ℝ := M₁ / (6 * ‖φ.toH1Inv‖); have hc_pos : 0 < c := by positivity
  let L₀ : ℝ := (c * ‖φ.toL2Inv‖) ^ 2
  have hL₀_pos : 0 < L₀ := sq_pos_of_pos (mul_pos hc_pos (norm_pos_iff.mpr hφ_ne))
  let K : ℝ := max (max 1 ((2 * C / L₀) ^ (1 / α))) (Real.log (1 / δ) + 1)
  have hK_ge1 : 1 ≤ K := (le_max_left 1 _).trans (le_max_left _ _)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hK_alg : (2 * C / L₀) ^ (1 / α) ≤ K := (le_max_right 1 _).trans (le_max_left _ _)
  have hK_del : Real.log (1 / δ) < K :=
    (lt_add_one (Real.log (1 / δ))).trans_le (le_max_right _ _)
  let ε : ℝ := (6 / M₁) * Real.exp (-K); have hε_pos : 0 < ε := by positivity
  let η : ℝ → ℝ := fun t ↦ c * ((1 - t) ^ 3 + ε)
  let η₁ : ℝ → ℝ := fun t ↦ -3 * c * (1 - t) ^ 2; let η₂ : ℝ → ℝ := fun t ↦ 6 * c * (1 - t)
  have ⟨hη, hη₁, hη₂⟩ : ContDiff ℝ (⊤ : ℕ∞) η ∧ ContDiff ℝ (⊤ : ℕ∞) η₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) η₂ := ⟨by fun_prop, by fun_prop, by fun_prop⟩
  let u := spaceTimeOfH2MulContDiff ha 1 φ hη
  refine ⟨u, spaceTimeOfH2MulContDiff ha 1 φ hη₁, spaceTimeOfH2MulContDiff ha 1 φ hη₂, _,
    hasTimeDeriv_spaceTimeOfH2MulContDiff ha 1 φ hη hη₁ (fun t ↦ (((hasDerivAt_const t
      (1 : ℝ)).sub (hasDerivAt_id t)).pow 3 |>.add_const ε |>.const_mul c
      |>.congr_deriv (by simp [η₁]; ring)).deriv),
    hasTimeDeriv_spaceTimeOfH2MulContDiff ha 1 φ hη₁ hη₂ (fun t ↦ (((hasDerivAt_const t
      (1 : ℝ)).sub (hasDerivAt_id t)).pow 2 |>.const_mul (-3 * c)
      |>.congr_deriv (by simp [η₂]; ring)).deriv),
    (isLinearBackwardSol_iff 1 u _).mpr rfl, ?_, ?_⟩
  · rw [atH1_spaceTimeOfH2MulContDiff, show η₂ 0 = 6 * c by norm_num [η₂], norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by dsimp only [c]; field_simp [hφ_h1_pos.ne'])
  · intro D
    have hD_eq : D = Real.exp (-K) := by
      dsimp only [D, u]; simp only [atH1_spaceTimeOfH2MulContDiff,
        show η 1 = c * ε by norm_num [η], show η₁ 1 = 0 by norm_num [η₁],
        show η₂ 1 = 0 by norm_num [η₂], zero_smul, norm_zero, add_zero, norm_smul]
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [c, ε]
      field_simp [hφ_h1_pos.ne', hM₁.ne']
    have hD_lt_del : D < δ := by
      rw [hD_eq]
      calc Real.exp (-K) < Real.exp (-Real.log (1 / δ)) := Real.exp_lt_exp.mpr (neg_lt_neg hK_del)
        _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ), one_div, inv_inv]
    have hrhs_gt : L₀ < ‖u.atL2 one_pos ⟨0, left_mem_Icc.mpr zero_le_one⟩‖ ^ 2 := by
      rw [atL2_spaceTimeOfH2MulContDiff, show η 0 = c * (1 + ε) by norm_num [η], norm_smul,
        Real.norm_of_nonneg (by positivity),
        show c * (1 + ε) * ‖φ.toL2Inv‖ = (1 + ε) * (c * ‖φ.toL2Inv‖) by ring, mul_pow]
      change L₀ < (1 + ε) ^ 2 * L₀; nlinarith [hL₀_pos, show 1 < (1 + ε) ^ 2 by nlinarith]
    have hlhs_le : C * (Real.log (1 / D)) ^ (-α) ≤ L₀ / 2 := by
      have h2 := Real.rpow_le_rpow (by positivity) hK_alg hα.1.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one] at h2
      rw [show Real.log (1 / D) = K by rw [hD_eq, one_div, ← Real.exp_neg, neg_neg, Real.log_exp],
        Real.rpow_neg hK_pos.le]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) hC.le).trans_eq
        (by field_simp [hC.ne', hL₀_pos.ne'])
    exact ⟨hD_eq ▸ Real.exp_pos _, hD_eq ▸ Real.exp_lt_one_iff.mpr (by linarith), hD_lt_del,
      by linarith⟩

end Papers.arxiv_2603_09509
