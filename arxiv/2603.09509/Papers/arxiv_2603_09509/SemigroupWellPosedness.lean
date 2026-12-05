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

public import Papers.arxiv_2603_09509.LinearWellPosedness
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# $H^1$-Regularity, Semigroup Representation, and Weak Adjoint Well-Posedness

Formalizes the $H^1$-regularity and strong energy estimate of Theorem `thmgenni` (Section 2.1),
the existence, uniqueness, and semigroup representation for weak solutions of the homogeneous
linear problem `\eqref{eq1to10}` (Section 4.1), and the existence, uniqueness, and semigroup
representation for weak solutions of the backward adjoint problem `\eqref{eq1to5}` (Section 4.2)
of `arXiv:2603.09509`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace Distributions

/-! ### Private Bochner $W^{1,2}$ and Second Gelfand Triple Helpers -/

section Helpers

open TauCeti.PDE

private def mkBochnerW1p {T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (u : ℝ → X) (d : ℝ → X) 1) :
    BochnerW1p T 2 X :=
  let μT : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) T)
  let D : Lp (ℝ →L[ℝ] X) 2 μT :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ X).toLinearIsometry.toContinuousLinearMap.compLp d
  bochnerW1pMk u D (by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := hd.smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine hv.congr_ae_deriv ?_
    have hlift : (D : ℝ → ℝ →L[ℝ] X) =ᵐ[μT] fun t ↦
        ContinuousLinearMap.toSpanSingleton ℝ ((d : ℝ → X) t) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ X).toLinearIsometry.toContinuousLinearMap
        |>.coeFn_compLp d
    filter_upwards [hlift] with t ht
    change v • (d : ℝ → X) t = (D t) v
    rw [ht, ContinuousLinearMap.toSpanSingleton_apply])

private theorem bochnerW1pValue_mkBochnerW1p {T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (u : ℝ → X) (d : ℝ → X) 1) :
    bochnerW1pValue (mkBochnerW1p u d hd) = u :=
  bochnerW1pValue_mk u _ _

private theorem bochnerW1pDeriv_mkBochnerW1p {T : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (u d : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (u : ℝ → X) (d : ℝ → X) 1) :
    bochnerW1pDeriv (mkBochnerW1p u d hd) = d := by
  apply Lp.ext
  have h1 := hasWeakLineDerivOn_bochnerW1p (mkBochnerW1p u d hd)
  rw [bochnerW1pValue_mkBochnerW1p] at h1
  exact h1.ae_eq hd

private theorem memLp_two_of_continuousOn_Icc {X : Type*}
    [NormedAddCommGroup X] (T : ℝ) {φ : ℝ → X}
    (hφ : ContinuousOn φ (Set.Icc 0 T)) :
    MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
  rcases le_or_gt T 0 with hT0 | _hTpos
  · have hzero : volume.restrict (Set.Ioo (0 : ℝ) T) = 0 := by
      simp [Set.Ioo_eq_empty_of_le hT0]
    simp [hzero]
  · exact (hφ.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self ⊤).mono_exponent le_top

private theorem isWeakLinearForcingSol_of_bochnerH2 {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T) {u : TestSpaceH1 a T}
    {uH2 : Lp (H2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))}
    {G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))} {u₀ : L2InvWeight a}
    (huH1 : u.vH1 = H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) uH2)
    (hpde : u.timeDerivL2 -
        H2InvWeight.aSecondDerivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) uH2 = G)
    (hu0 : u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀) :
    IsWeakLinearForcingSol a hT (u.toWeakSpaceTimeH1 hT) G u₀ := by
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  let ι : H1InvWeight a →L[ℝ] L2InvWeight a := H1InvWeight.toL2InvL
  refine (isWeakLinearForcingSol_iff a hT (u.toWeakSpaceTimeH1 hT) G u₀).mpr ⟨?_, fun v ↦ ?_⟩
  · rw [TestSpaceH1.toWeakSpaceTimeH1_uCont, ← TestSpaceH1.atL2_def]
    exact hu0
  · have hibp := bochnerRep_inner_sub_bochnerRep_inner hT u.vW1 v.vW1
      ⟨0, left_mem_Icc.mpr hT.le⟩ ⟨T, right_mem_Icc.mpr hT.le⟩
    have htd_eq : u.timeDerivL2 = G + H2InvWeight.aSecondDerivL.compLpL 2 μT uH2 := by
      rw [← hpde, sub_add_cancel]
    have hlhs_ae :
        (fun r ↦ ⟪(bochnerW1pDeriv u.vW1 : ℝ → L2InvWeight a) r,
            (bochnerW1pValue v.vW1 : ℝ → L2InvWeight a) r⟫_ℝ) =ᵐ[μT]
          fun r ↦ ⟪G r, (ι.compLpL 2 μT v.vH1) r⟫_ℝ -
            ⟪(u.toWeakSpaceTimeH1 hT).derivLp r, v.derivLp r⟫_ℝ := by
      have hu_ae : (u.vH1 : ℝ → H1InvWeight a) =ᵐ[μT] fun r ↦ (uH2 r).toH1Inv := by
        rw [huH1]
        filter_upwards [H2InvWeight.toH1InvL.coeFn_compLpL uH2] with r hr
        rw [hr, H2InvWeight.toH1InvL_apply]
      filter_upwards [htd_eq ▸ Lp.coeFn_add G (H2InvWeight.aSecondDerivL.compLpL 2 μT uH2),
        H2InvWeight.aSecondDerivL.coeFn_compLpL uH2, ι.coeFn_compLpL v.vH1,
        H1InvWeight.derivL.coeFn_compLpL u.vH1, H1InvWeight.derivL.coeFn_compLpL v.vH1,
        hu_ae] with r hr_td hr_a2 hr_vl2 hr_udx hr_vdx hr_u
      rw [← TestSpaceH1.timeDerivL2_def, v.compat, hr_td, Pi.add_apply, hr_a2,
        H2InvWeight.aSecondDerivL_apply, hr_vl2, H1InvWeight.toL2InvL_apply, inner_add_left,
        H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha (uH2 r) (v.vH1 r),
        TestSpaceH1.toWeakSpaceTimeH1_derivLp, TestSpaceH1.derivLp_def, TestSpaceH1.derivLp_def,
        hr_udx, hr_vdx, hr_u, H1InvWeight.derivL_apply, H1InvWeight.derivL_apply,
        ← H2InvWeight.deriv_eq]
      ring
    have hrhs_ae :
        (fun r ↦ ⟪(bochnerW1pDeriv v.vW1 : ℝ → L2InvWeight a) r,
            (bochnerW1pValue u.vW1 : ℝ → L2InvWeight a) r⟫_ℝ) =ᵐ[μT]
          fun r ↦ ⟪(u.toWeakSpaceTimeH1 hT).valueL2 r, v.timeDerivL2 r⟫_ℝ := by
      filter_upwards with r
      rw [← TestSpaceH1.timeDerivL2_def, ← TestSpaceH1.toWeakSpaceTimeH1_valueL2 hT,
        real_inner_comm]
    have hint1 : Integrable
        (fun r ↦ ⟪G r, (ι.compLpL 2 μT v.vH1) r⟫_ℝ -
          ⟪(u.toWeakSpaceTimeH1 hT).derivLp r, v.derivLp r⟫_ℝ) μT :=
      (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) G (ι.compLpL 2 μT v.vH1)).sub
        (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (u.toWeakSpaceTimeH1 hT).derivLp v.derivLp)
    have hint2 : Integrable
        (fun r ↦ ⟪(u.toWeakSpaceTimeH1 hT).valueL2 r, v.timeDerivL2 r⟫_ℝ) μT :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (u.toWeakSpaceTimeH1 hT).valueL2 v.timeDerivL2
    have hi_sum :
        ∫ r in (0 : ℝ)..T,
            (⟪(bochnerW1pDeriv u.vW1 : ℝ → L2InvWeight a) r,
                (bochnerW1pValue v.vW1 : ℝ → L2InvWeight a) r⟫_ℝ +
              ⟪(bochnerW1pDeriv v.vW1 : ℝ → L2InvWeight a) r,
                (bochnerW1pValue u.vW1 : ℝ → L2InvWeight a) r⟫_ℝ) =
          ((∫ r in Set.Ioo (0 : ℝ) T, ⟪G r, (ι.compLpL 2 μT v.vH1) r⟫_ℝ) -
            ∫ r in Set.Ioo (0 : ℝ) T, ⟪(u.toWeakSpaceTimeH1 hT).derivLp r, v.derivLp r⟫_ℝ) +
            ∫ r in Set.Ioo (0 : ℝ) T, ⟪(u.toWeakSpaceTimeH1 hT).valueL2 r, v.timeDerivL2 r⟫_ℝ := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      change ∫ r in Set.Ioo (0 : ℝ) T, _ = _
      have hae_sum :
          (fun r ↦ ⟪(bochnerW1pDeriv u.vW1 : ℝ → L2InvWeight a) r,
              (bochnerW1pValue v.vW1 : ℝ → L2InvWeight a) r⟫_ℝ +
            ⟪(bochnerW1pDeriv v.vW1 : ℝ → L2InvWeight a) r,
              (bochnerW1pValue u.vW1 : ℝ → L2InvWeight a) r⟫_ℝ) =ᵐ[μT]
          fun r ↦ (⟪G r, (ι.compLpL 2 μT v.vH1) r⟫_ℝ -
              ⟪(u.toWeakSpaceTimeH1 hT).derivLp r, v.derivLp r⟫_ℝ) +
            ⟪(u.toWeakSpaceTimeH1 hT).valueL2 r, v.timeDerivL2 r⟫_ℝ :=
        hlhs_ae.add hrhs_ae
      rw [integral_congr_ae hae_sum, integral_add hint1 hint2,
        integral_sub (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) G (ι.compLpL 2 μT v.vH1))
          (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (u.toWeakSpaceTimeH1 hT).derivLp v.derivLp)]
    rw [hi_sum] at hibp
    rw [TestSpaceH1.toWeakSpaceTimeH1_uCont, TestSpaceH1.atL2_def, TestSpaceH1.atL2_def]
    linarith

private def secondGelfandOp (a : ℝ → ℝ) :
    H2InvWeight a →L[ℝ] StrongDual ℝ (H2InvWeight a) :=
  (H2InvWeight.derivL (a := a)).gelfandDual.comp (H2InvWeight.derivL (a := a)) +
    (H2InvWeight.aSecondDerivL (a := a)).gelfandDual.comp (H2InvWeight.aSecondDerivL (a := a))

private theorem secondGelfandOp_apply (a : ℝ → ℝ) (u v : H2InvWeight a) :
    secondGelfandOp a u v = ⟪u.deriv, v.deriv⟫_ℝ + ⟪u.aSecondDeriv, v.aSecondDeriv⟫_ℝ := by
  dsimp only [secondGelfandOp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    H2InvWeight.derivL_apply, H2InvWeight.aSecondDerivL_apply]

private theorem norm_secondGelfandOp_le (a : ℝ → ℝ) : ‖secondGelfandOp a‖ ≤ 2 := by
  have hderiv : ‖H2InvWeight.derivL (a := a)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simpa [H2InvWeight.derivL_apply] using H2InvWeight.norm_deriv_le u
  have ha2 : ‖H2InvWeight.aSecondDerivL (a := a)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simpa [H2InvWeight.aSecondDerivL_apply] using H2InvWeight.norm_aSecondDeriv_le u
  have h1 : ‖(H2InvWeight.derivL (a := a)).gelfandDual.comp (H2InvWeight.derivL (a := a))‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [ContinuousLinearMap.norm_gelfandDual]
      calc ‖H2InvWeight.derivL (a := a)‖ * ‖H2InvWeight.derivL (a := a)‖ ≤ 1 * 1 :=
            mul_le_mul hderiv hderiv (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have h2 :
      ‖(H2InvWeight.aSecondDerivL (a := a)).gelfandDual.comp
          (H2InvWeight.aSecondDerivL (a := a))‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [ContinuousLinearMap.norm_gelfandDual]
      calc ‖H2InvWeight.aSecondDerivL (a := a)‖ * ‖H2InvWeight.aSecondDerivL (a := a)‖ ≤ 1 * 1 :=
            mul_le_mul ha2 ha2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  dsimp only [secondGelfandOp]
  exact (norm_add_le _ _).trans (by linarith)

private theorem secondGelfandOp_garding (a : ℝ → ℝ) (v : H2InvWeight a) :
    1 * ‖v‖ ^ 2 - 1 * ‖H2InvWeight.toH1InvL v‖ ^ 2 ≤ secondGelfandOp a v v := by
  rw [one_mul, one_mul, H2InvWeight.toH1InvL_apply, H2InvWeight.norm_sq_eq,
    secondGelfandOp_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖v.deriv‖]

private def idSubASecondDerivL (a : ℝ → ℝ) : H2InvWeight a →L[ℝ] L2InvWeight a :=
  H2InvWeight.toL2InvL - H2InvWeight.aSecondDerivL

private theorem idSubASecondDerivL_apply (a : ℝ → ℝ) (φ : H2InvWeight a) :
    idSubASecondDerivL a φ = φ.toL2Inv - φ.aSecondDeriv := by
  dsimp only [idSubASecondDerivL]
  simp only [sub_apply, H2InvWeight.toL2InvL_apply, H2InvWeight.aSecondDerivL_apply]

private theorem norm_idSubASecondDerivL_le (a : ℝ → ℝ) : ‖idSubASecondDerivL a‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  rw [idSubASecondDerivL_apply]
  calc ‖u.toL2Inv - u.aSecondDeriv‖
      ≤ ‖u.toL2Inv‖ + ‖u.aSecondDeriv‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖u‖ := add_le_add u.norm_toL2Inv_le u.norm_aSecondDeriv_le
    _ = 2 * ‖u‖ := by ring

private theorem idSubASecondDerivL_surjective {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Function.Surjective (idSubASecondDerivL a) := by
  intro f
  obtain ⟨x, hx⟩ := degenerateOp_id_sub_surjective ha f
  refine ⟨h2InvWeightOfMemDegenerateOpDomain x, ?_⟩
  rw [idSubASecondDerivL_apply, h2InvWeightOfMemDegenerateOpDomain_toL2Inv,
    ← degenerateOp_apply_domain x]
  exact hx

end Helpers

/-! ### $H^1$-regularity and strong energy estimate (`thmgenni`) -/

section H1Regularity

open TauCeti.PDE

/-- Strong $H^1$-regularity and energy estimate for the inhomogeneous linear problem
`\eqref{eq1to1}` with $u_0 \in H^1_{1/a}(0,1)$ (`thmgenni`, `Identication_HJ.tex:184-188`). -/
theorem weakLinearForcingSol_h1_regularity {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ (u₀ : H1InvWeight a)
      (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))),
      ∃ (u : TestSpaceH1 a T)
        (uH2 : Lp (H2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
        (uContH1 : C(Set.Icc (0 : ℝ) T, H1InvWeight a)),
        u.vH1 = H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) uH2 ∧
        u.timeDerivL2 -
            H2InvWeight.aSecondDerivL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) uH2 = G ∧
        uContH1 ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ ∧
        (∀ t : Set.Icc (0 : ℝ) T, u.atL2 hT t = (uContH1 t).toL2Inv) ∧
        IsWeakLinearForcingSol a hT (u.toWeakSpaceTimeH1 hT) G u₀.toL2Inv ∧
        (∀ t : Set.Icc (0 : ℝ) T,
          ‖uContH1 t‖ ^ 2 + ‖u.timeDerivL2‖ ^ 2 + ‖uH2‖ ^ 2 ≤
            C * (‖u₀‖ ^ 2 + ‖G‖ ^ 2)) := by
  refine ⟨16 * Real.exp (2 * T) + 2, by positivity, fun u₀ G ↦ ?_⟩
  have : CompleteSpace (H2InvWeight a) := H2InvWeight.completeSpace ha
  have : TopologicalSpace.SeparableSpace (H2InvWeight a) := H2InvWeight.separableSpace a
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let μT : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) T)
  let ι₁ : H2InvWeight a →L[ℝ] H1InvWeight a := H2InvWeight.toH1InvL
  let f₁ : ℝ → StrongDual ℝ (H2InvWeight a) := fun t ↦ (idSubASecondDerivL a).gelfandDual (G t)
  have hf₁_mem : MemLp f₁ 2 μT := (idSubASecondDerivL a).gelfandDual.comp_memLp' (Lp.memLp G)
  obtain ⟨u_fn, w_fn, hu_mem, hdu_mem, hdw, hw, hae, hw0⟩ :=
    TauCeti.exists_hasWeakLineDerivOn_gelfandDual (V := H2InvWeight a) (H := H1InvWeight a)
      (ι := ι₁) (A := fun _ ↦ secondGelfandOp a) (Λ := 2) (α := 1) (β := 1)
      (H2InvWeight.denseRange_toH1Inv ha) hT.le
      (fun _ _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ norm_secondGelfandOp_le a)
      one_pos (Eventually.of_forall fun _ ↦ secondGelfandOp_garding a) hf₁_mem u₀
  have hval_id : ∀ (x φ : H2InvWeight a),
      ι₁.gelfandDual (ι₁ x) φ = ⟪x.toL2Inv, idSubASecondDerivL a φ⟫_ℝ := by
    intro x φ
    rw [ContinuousLinearMap.gelfandDual_apply, H2InvWeight.toH1InvL_apply,
      H2InvWeight.toH1InvL_apply, H1InvWeight.inner_eq, ← x.toL2Inv_eq, ← φ.toL2Inv_eq,
      ← x.deriv_eq, ← φ.deriv_eq, idSubASecondDerivL_apply, inner_sub_right]
    have hgreen := H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha φ x.toH1Inv
    rw [← x.toL2Inv_eq, ← x.deriv_eq, real_inner_comm x.toL2Inv φ.aSecondDeriv,
      real_inner_comm x.deriv φ.deriv] at hgreen
    linarith
  have hrhs_id : ∀ (t : ℝ) (x φ : H2InvWeight a),
      (f₁ t - secondGelfandOp a x) φ = ⟪G t + x.aSecondDeriv, idSubASecondDerivL a φ⟫_ℝ := by
    intro t x φ
    rw [sub_apply, ContinuousLinearMap.gelfandDual_apply, secondGelfandOp_apply,
      inner_add_left, idSubASecondDerivL_apply, inner_sub_right, inner_sub_right]
    have hgreen := H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha x φ.toH1Inv
    rw [← φ.toL2Inv_eq, ← φ.deriv_eq] at hgreen
    linarith
  have hval_mem_L2 : MemLp (fun t ↦ (u_fn t).toL2Inv) 2 μT := by
    simpa only [Function.comp_def, H2InvWeight.toL2InvL_apply] using
      H2InvWeight.toL2InvL.comp_memLp' hu_mem
  have hder_mem_L2 : MemLp (fun t ↦ G t + (u_fn t).aSecondDeriv) 2 μT := by
    have ha2_mem : MemLp (fun t ↦ (u_fn t).aSecondDeriv) 2 μT := by
      simpa only [Function.comp_def, H2InvWeight.aSecondDerivL_apply] using
        H2InvWeight.aSecondDerivL.comp_memLp' hu_mem
    exact (Lp.memLp G).add ha2_mem
  have hd_L2 : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ (u_fn t).toL2Inv) (fun t ↦ G t + (u_fn t).aSecondDeriv) 1 := by
    have hfin : IsFiniteMeasure μT := ⟨by simp⟩
    have hloc_val : LocallyIntegrableOn (fun t ↦ (u_fn t).toL2Inv) (Set.Ioo 0 T) volume :=
      IntegrableOn.locallyIntegrableOn (hval_mem_L2.integrable one_le_two)
    have hloc_der :
        LocallyIntegrableOn (fun t ↦ G t + (u_fn t).aSecondDeriv) (Set.Ioo 0 T) volume :=
      IntegrableOn.locallyIntegrableOn (hder_mem_L2.integrable one_le_two)
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hloc_val, hloc_der, fun ψ ↦ ?_⟩
    refine ext_inner_left ℝ fun z ↦ ?_
    obtain ⟨φ, hφ⟩ := idSubASecondDerivL_surjective ha z
    have hcomp := hdw.clm_comp (ContinuousLinearMap.apply ℝ ℝ φ)
    have hweak_φ := hcomp.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hint_l := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc_val ψ 1
    have hint_r : Integrable (fun t ↦ (ψ : ℝ → ℝ) t • (G t + (u_fn t).aSecondDeriv)) volume :=
      TestFunction.integrable_smul ψ hloc_der
    have hlhs :
        (∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • ContinuousLinearMap.apply ℝ ℝ φ
            (ι₁.gelfandDual (ι₁ (u_fn t)))) =
          ⟪z, ∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • (u_fn t).toL2Inv⟫_ℝ := by
      rw [← innerSL_apply_apply ℝ z, ← (innerSL ℝ z).integral_comp_comm hint_l]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [ContinuousLinearMap.apply_apply, hval_id, innerSL_apply_apply, ← hφ,
        real_inner_smul_right, smul_eq_mul, real_inner_comm]
    have hrhs :
        -(∫ t, (ψ : ℝ → ℝ) t • ContinuousLinearMap.apply ℝ ℝ φ
            (f₁ t - secondGelfandOp a (u_fn t))) =
          ⟪z, -∫ t, (ψ : ℝ → ℝ) t • (G t + (u_fn t).aSecondDeriv)⟫_ℝ := by
      rw [inner_neg_right, ← innerSL_apply_apply ℝ z,
        ← (innerSL ℝ z).integral_comp_comm hint_r]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [ContinuousLinearMap.apply_apply, hrhs_id, innerSL_apply_apply, ← hφ,
        real_inner_smul_right, smul_eq_mul, real_inner_comm]
    rw [← hlhs, ← hrhs]
    exact hweak_φ
  let uH2 : Lp (H2InvWeight a) 2 μT := hu_mem.toLp u_fn
  let valLp : Lp (L2InvWeight a) 2 μT := H2InvWeight.toL2InvL.compLpL 2 μT uH2
  let derLp : Lp (L2InvWeight a) 2 μT := G + H2InvWeight.aSecondDerivL.compLpL 2 μT uH2
  have hd_Lp : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (valLp : ℝ → L2InvWeight a) (derLp : ℝ → L2InvWeight a) 1 := by
    have hval_ae : (fun t ↦ (u_fn t).toL2Inv) =ᵐ[μT] valLp := by
      filter_upwards [H2InvWeight.toL2InvL.coeFn_compLpL uH2, hu_mem.coeFn_toLp] with t h1 h2
      rw [h1, h2, H2InvWeight.toL2InvL_apply]
    have hder_ae : (fun t ↦ G t + (u_fn t).aSecondDeriv) =ᵐ[μT] derLp := by
      filter_upwards [Lp.coeFn_add G (H2InvWeight.aSecondDerivL.compLpL 2 μT uH2),
        H2InvWeight.aSecondDerivL.coeFn_compLpL uH2, hu_mem.coeFn_toLp] with t h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, H2InvWeight.aSecondDerivL_apply]
    exact (hd_L2.congr_ae hval_ae).congr_ae_deriv hder_ae
  let uW1 : BochnerW1p T 2 (L2InvWeight a) := mkBochnerW1p valLp derLp hd_Lp
  let uH1 : Lp (H1InvWeight a) 2 μT := H2InvWeight.toH1InvL.compLpL 2 μT uH2
  have hcompat : bochnerW1pValue uW1 = H1InvWeight.toL2InvL.compLpL 2 μT uH1 := by
    apply Lp.ext
    rw [bochnerW1pValue_mkBochnerW1p]
    filter_upwards [H2InvWeight.toL2InvL.coeFn_compLpL uH2,
      H1InvWeight.toL2InvL.coeFn_compLpL uH1, H2InvWeight.toH1InvL.coeFn_compLpL uH2]
      with t h1 h2 h3
    rw [h1, h2, h3, H2InvWeight.toL2InvL_apply, H1InvWeight.toL2InvL_apply,
      H2InvWeight.toH1InvL_apply, H2InvWeight.toL2Inv_eq]
  let u : TestSpaceH1 a T := ⟨uW1, uH1, hcompat⟩
  let uContH1 : C(Set.Icc (0 : ℝ) T, H1InvWeight a) := ⟨fun t ↦ w_fn t.1, hw.domRestrict⟩
  have hu_vH1 : u.vH1 = H2InvWeight.toH1InvL.compLpL 2 μT uH2 := rfl
  have hpde : u.timeDerivL2 - H2InvWeight.aSecondDerivL.compLpL 2 μT uH2 = G := by
    rw [TestSpaceH1.timeDerivL2_def]
    change bochnerW1pDeriv uW1 - H2InvWeight.aSecondDerivL.compLpL 2 μT uH2 = G
    rw [bochnerW1pDeriv_mkBochnerW1p]
    dsimp only [derLp]
    exact add_sub_cancel_right G _
  have huContH1_0 : uContH1 ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀ := hw0
  have hu_atL2 : ∀ t : Set.Icc (0 : ℝ) T, u.atL2 hT t = (uContH1 t).toL2Inv := by
    let wL2 : C(Set.Icc (0 : ℝ) T, L2InvWeight a) :=
      ⟨fun t ↦ (uContH1 t).toL2Inv, by
        have hcont : Continuous fun t : Set.Icc (0 : ℝ) T ↦ H1InvWeight.toL2InvL (uContH1 t) :=
          H1InvWeight.toL2InvL.continuous.comp uContH1.continuous
        simpa only [H1InvWeight.toL2InvL_apply] using hcont⟩
    have hrep : bochnerRep hT u.vW1 = wL2 := by
      rw [bochnerRep_eq_iff]
      change (bochnerW1pValue uW1 : ℝ → L2InvWeight a) =ᵐ[μT] _
      rw [bochnerW1pValue_mkBochnerW1p]
      filter_upwards [H2InvWeight.toL2InvL.coeFn_compLpL uH2, hu_mem.coeFn_toLp, hae,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 hmem
      rw [h1, h2, H2InvWeight.toL2InvL_apply, H2InvWeight.toL2Inv_eq, ← H2InvWeight.toH1InvL_apply,
        h3, projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem)]
      rfl
    intro t
    rw [TestSpaceH1.atL2_def, hrep]
    rfl
  have hsol : IsWeakLinearForcingSol a hT (u.toWeakSpaceTimeH1 hT) G u₀.toL2Inv :=
    isWeakLinearForcingSol_of_bochnerH2 ha hT hu_vH1 hpde
      ((hu_atL2 ⟨0, left_mem_Icc.mpr hT.le⟩).trans (congrArg H1InvWeight.toL2Inv huContH1_0))
  refine ⟨u, uH2, uContH1, hu_vH1, hpde, huContH1_0, hu_atL2, hsol, fun t ↦ ?_⟩
  have hpt : ∀ r : Set.Icc (0 : ℝ) T,
      ‖uContH1 r‖ ^ 2 + ∫ s in (0 : ℝ)..r.1, ‖u_fn s‖ ^ 2 ≤
        Real.exp (2 * T) * (‖u₀‖ ^ 2 + 4 * ‖G‖ ^ 2) := by
    intro r
    have hest := hdw.norm_sq_add_mul_integral_le_of_gelfandDual
      (A := fun _ ↦ secondGelfandOp a) (f := f₁) hu_mem hdu_mem hf₁_mem one_pos zero_le_one
      (Eventually.of_forall fun _ ↦ secondGelfandOp_garding a)
      (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) hw hae r.property
    have hf₁_bound : ∫ s in (0 : ℝ)..r.1, ‖f₁ s‖ ^ 2 ≤ 4 * ‖G‖ ^ 2 := by
      have hG2 : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioo 0 T) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
      have hf2 : IntegrableOn (fun s ↦ ‖f₁ s‖ ^ 2) (Set.Ioo 0 T) :=
        (memLp_two_iff_integrable_sq_norm hf₁_mem.aestronglyMeasurable).1 hf₁_mem
      have hsub1 : ∫ s in (0 : ℝ)..r.1, ‖f₁ s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..r.1, 4 * ‖G s‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on r.2.1
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le r.2.1).mpr
            (hf2.mono_set (Set.Ioo_subset_Ioo_right r.2.2)))
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le r.2.1).mpr
            (hG2.mono_set (Set.Ioo_subset_Ioo_right r.2.2))).const_mul 4) fun s _ ↦ ?_
        have hn : ‖f₁ s‖ ≤ 2 * ‖G s‖ := by
          calc ‖(idSubASecondDerivL a).gelfandDual (G s)‖
              ≤ ‖(idSubASecondDerivL a).gelfandDual‖ * ‖G s‖ :=
                (idSubASecondDerivL a).gelfandDual.le_opNorm (G s)
            _ = ‖idSubASecondDerivL a‖ * ‖G s‖ := by rw [ContinuousLinearMap.norm_gelfandDual]
            _ ≤ 2 * ‖G s‖ :=
                mul_le_mul_of_nonneg_right (norm_idSubASecondDerivL_le a) (norm_nonneg _)
        calc ‖f₁ s‖ ^ 2 ≤ (2 * ‖G s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
          _ = 4 * ‖G s‖ ^ 2 := by ring
      have hG_int_le : ∫ s in (0 : ℝ)..r.1, ‖G s‖ ^ 2 ≤ ‖G‖ ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq G, intervalIntegral.integral_of_le r.2.1,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set hG2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Set.Ioo_subset_Ioo_right r.2.2))
      rw [intervalIntegral.integral_const_mul] at hsub1
      linarith
    rw [one_mul, inv_one, one_mul, sub_zero, hw0] at hest
    have hwr : w_fn r.1 = uContH1 r := rfl
    rw [hwr] at hest
    calc ‖uContH1 r‖ ^ 2 + ∫ s in (0 : ℝ)..r.1, ‖u_fn s‖ ^ 2
        ≤ Real.exp (2 * 1 * r.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..r.1, ‖f₁ s‖ ^ 2) := hest
      _ = Real.exp (2 * r.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..r.1, ‖f₁ s‖ ^ 2) := by ring_nf
      _ ≤ Real.exp (2 * T) * (‖u₀‖ ^ 2 + 4 * ‖G‖ ^ 2) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith [r.2.2]))
            (add_le_add le_rfl hf₁_bound)
            (add_nonneg (sq_nonneg _)
              (intervalIntegral.integral_nonneg r.2.1 fun _ _ ↦ sq_nonneg _))
            (Real.exp_pos _).le
  have hcont_le : ‖uContH1 t‖ ^ 2 ≤ 4 * Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
    have hu_nn : 0 ≤ ∫ s in (0 : ℝ)..t.1, ‖u_fn s‖ ^ 2 :=
      intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _
    have h1 := hpt t
    have h2 : Real.exp (2 * T) * (‖u₀‖ ^ 2 + 4 * ‖G‖ ^ 2) ≤
        4 * Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
      have hexp := (Real.exp_pos (2 * T)).le
      nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖G‖]
    linarith
  have huH2_le : ‖uH2‖ ^ 2 ≤ 4 * Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
    have huH2_eq : ‖uH2‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖u_fn s‖ ^ 2 := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq uH2, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hu_mem.coeFn_toLp]
        with s hs hmem
      rw [hs hmem]
    rw [huH2_eq]
    have hT_pt := hpt ⟨T, right_mem_Icc.mpr hT.le⟩
    have h1 : Real.exp (2 * T) * (‖u₀‖ ^ 2 + 4 * ‖G‖ ^ 2) ≤
        4 * Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
      have hexp := (Real.exp_pos (2 * T)).le
      nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖G‖]
    linarith [sq_nonneg ‖uContH1 ⟨T, right_mem_Icc.mpr hT.le⟩‖]
  have ha2_le : ‖H2InvWeight.aSecondDerivL.compLpL 2 μT uH2‖ ^ 2 ≤ ‖uH2‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq
        (H2InvWeight.aSecondDerivL.compLpL 2 μT uH2),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq uH2]
    refine integral_mono_ae
      ((Lp.memLp (H2InvWeight.aSecondDerivL.compLpL 2 μT uH2)).integrable_norm_pow two_ne_zero)
      ((Lp.memLp uH2).integrable_norm_pow two_ne_zero) ?_
    filter_upwards [H2InvWeight.aSecondDerivL.coeFn_compLpL uH2] with s hs
    rw [hs, H2InvWeight.aSecondDerivL_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (H2InvWeight.norm_aSecondDeriv_le (uH2 s)) 2
  have htd_le : ‖u.timeDerivL2‖ ^ 2 ≤ 2 * ‖G‖ ^ 2 + 2 * ‖uH2‖ ^ 2 := by
    have hutd : u.timeDerivL2 = G + H2InvWeight.aSecondDerivL.compLpL 2 μT uH2 := by
      rw [← hpde, sub_add_cancel]
    have hn : ‖u.timeDerivL2‖ ≤ ‖G‖ + ‖H2InvWeight.aSecondDerivL.compLpL 2 μT uH2‖ := by
      rw [hutd]; exact norm_add_le _ _
    have hsq : ‖u.timeDerivL2‖ ^ 2 ≤
        (‖G‖ + ‖H2InvWeight.aSecondDerivL.compLpL 2 μT uH2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖G‖ - ‖H2InvWeight.aSecondDerivL.compLpL 2 μT uH2‖)]
  nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖G‖]

end H1Regularity

/-! ### Semigroup representation and weak adjoint problem (§4) -/

section SemigroupAndAdjoint

open TauCeti.PDE

private theorem isWeakLinearSol_sub {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {u₁ u₂ : WeakSpaceTimeH1 a T} {f₁ f₂ : L2InvWeight a}
    (h1 : IsWeakLinearSol a hT u₁ f₁) (h2 : IsWeakLinearSol a hT u₂ f₂) :
    IsWeakLinearSol a hT (u₁ - u₂) (f₁ - f₂) := by
  rw [isWeakLinearSol_iff] at h1 h2 ⊢
  refine ⟨by simp [h1.1, h2.1], fun v ↦ ?_⟩
  have hsub := congrArg₂ (· - ·) (h1.2 v) (h2.2 v)
  have hint_td1 : Integrable (fun t ↦ ⟪u₁.valueL2 t, v.timeDerivL2 t⟫_ℝ)
      (volume.restrict (Set.Ioo 0 T)) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u₁.valueL2 v.timeDerivL2
  have hint_td2 : Integrable (fun t ↦ ⟪u₂.valueL2 t, v.timeDerivL2 t⟫_ℝ)
      (volume.restrict (Set.Ioo 0 T)) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u₂.valueL2 v.timeDerivL2
  have hint_dx1 : Integrable (fun t ↦ ⟪u₁.derivLp t, v.derivLp t⟫_ℝ)
      (volume.restrict (Set.Ioo 0 T)) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u₁.derivLp v.derivLp
  have hint_dx2 : Integrable (fun t ↦ ⟪u₂.derivLp t, v.derivLp t⟫_ℝ)
      (volume.restrict (Set.Ioo 0 T)) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u₂.derivLp v.derivLp
  have htd_sub :
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪(u₁ - u₂).valueL2 t, v.timeDerivL2 t⟫_ℝ =
        (∫ t in Set.Ioo (0 : ℝ) T, ⟪u₁.valueL2 t, v.timeDerivL2 t⟫_ℝ) -
          ∫ t in Set.Ioo (0 : ℝ) T, ⟪u₂.valueL2 t, v.timeDerivL2 t⟫_ℝ := by
    rw [← integral_sub hint_td1 hint_td2]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (Lp.coeFn_sub u₁.valueL2 u₂.valueL2)] with t ht hmem
    rw [WeakSpaceTimeH1.valueL2_sub, ht hmem, Pi.sub_apply, inner_sub_left]
  have hdx_sub :
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪(u₁ - u₂).derivLp t, v.derivLp t⟫_ℝ =
        (∫ t in Set.Ioo (0 : ℝ) T, ⟪u₁.derivLp t, v.derivLp t⟫_ℝ) -
          ∫ t in Set.Ioo (0 : ℝ) T, ⟪u₂.derivLp t, v.derivLp t⟫_ℝ := by
    rw [← integral_sub hint_dx1 hint_dx2]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (Lp.coeFn_sub u₁.derivLp u₂.derivLp)] with t ht hmem
    rw [WeakSpaceTimeH1.derivLp_sub, ht hmem, Pi.sub_apply, inner_sub_left]
  simp only [WeakSpaceTimeH1.sub_uCont, ContinuousMap.sub_apply, inner_sub_left, htd_sub, hdx_sub]
  linarith

/-- Existence and uniqueness of weak solutions for the homogeneous linear problem `\eqref{eq1to10}`
(Definition `Identication_HJ.tex:674`). -/
theorem existsUnique_weakLinearSol {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (f : L2InvWeight a) :
    ∃! u : WeakSpaceTimeH1 a T, IsWeakLinearSol a hT u f := by
  simp_rw [isWeakLinearSol_iff_forcing_zero]
  exact existsUnique_weakLinearForcingSol ha hT 0 f

private theorem weakLinearSol_eq_semigroup_of_mem_domain {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T) {u : WeakSpaceTimeH1 a T}
    {f₀ : L2InvWeight a}
    (hf₀ : f₀ ∈ (degenerateSemigroup ha).toStronglyContinuousSemigroup.domain)
    (hu : IsWeakLinearSol a hT u f₀) (t : Set.Icc (0 : ℝ) T) :
    u.uCont t =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t.1 f₀ := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  let μT : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) T)
  let g₀ : L2InvWeight a := S.generator ⟨f₀, by rw [S.generator_domain]; exact hf₀⟩
  let orb : ℝ → L2InvWeight a := fun s ↦ S.realOperator s f₀
  let dorb : ℝ → L2InvWeight a := fun s ↦ S.realOperator s g₀
  let orbH2 : ℝ → H2InvWeight a := fun s ↦
    if hs : 0 ≤ s then
      h2InvWeightOfMemDegenerateOpDomain
        ⟨S.realOperator s f₀, by
          rw [← degenerateSemigroup_generator ha, S.generator_domain]
          exact S.realOperator_mem_domain hf₀⟩
    else 0
  have horbH2_l2 : ∀ {s : ℝ}, 0 ≤ s → (orbH2 s).toL2Inv = orb s := fun {s} hs ↦ by
    dsimp only [orbH2, orb]
    rw [dite_eq_left hs, h2InvWeightOfMemDegenerateOpDomain_toL2Inv]
  have horbH2_a2 : ∀ {s : ℝ}, 0 ≤ s → (orbH2 s).aSecondDeriv = dorb s := fun {s} hs ↦ by
    dsimp only [orbH2, dorb]
    rw [dite_eq_left hs, ← degenerateOp_apply_domain]
    have hmem : S.realOperator s f₀ ∈ (degenerateOp ha).domain := by
      rw [← degenerateSemigroup_generator ha, S.generator_domain]
      exact S.realOperator_mem_domain hf₀
    have hgen_eq := (LinearPMap.ext_iff.mp (degenerateSemigroup_generator ha)).2
      (x := S.realOperator s f₀)
      (hf := by rw [S.generator_domain]; exact S.realOperator_mem_domain hf₀)
      (hg := hmem)
    rw [← hgen_eq]
    exact S.realOperator_generator_map ⟨f₀, hf₀⟩
  have horbH2_cont : ContinuousOn orbH2 (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    have hc1 := ((S.realOperator_continuousOn_Ici f₀).mono Set.Icc_subset_Ici_self) s₀ hs₀
    have hc2 := ((S.realOperator_continuousOn_Ici g₀).mono Set.Icc_subset_Ici_self) s₀ hs₀
    rw [Metric.continuousWithinAt_iff] at hc1 hc2
    obtain ⟨δ₁, hδ₁, h1⟩ := hc1 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := hc2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
    have hd1 : ‖orb s - orb s₀‖ < ε / 2 := by
      simpa only [dist_eq_norm] using h1 hs (lt_of_lt_of_le hdist (min_le_left _ _))
    have hd2 : ‖dorb s - dorb s₀‖ < ε / 2 := by
      simpa only [dist_eq_norm] using h2 hs (lt_of_lt_of_le hdist (min_le_right _ _))
    let Δ : H2InvWeight a := orbH2 s - orbH2 s₀
    have hΔ_l2 : Δ.toL2Inv = orb s - orb s₀ := by
      change (orbH2 s - orbH2 s₀).toL2Inv = _
      rw [H2InvWeight.toL2Inv_sub, horbH2_l2 hs.1, horbH2_l2 hs₀.1]
    have hΔ_a2 : Δ.aSecondDeriv = dorb s - dorb s₀ := by
      change (orbH2 s - orbH2 s₀).aSecondDeriv = _
      rw [H2InvWeight.aSecondDeriv_sub, horbH2_a2 hs.1, horbH2_a2 hs₀.1]
    have hΔ_deriv : ‖Δ.deriv‖ ^ 2 ≤ ‖Δ.aSecondDeriv‖ * ‖Δ.toL2Inv‖ := by
      have hgr := H2InvWeight.inner_aSecondDeriv_self_eq_neg_norm_deriv_sq ha Δ
      have hneg : ‖Δ.deriv‖ ^ 2 = -⟪Δ.aSecondDeriv, Δ.toL2Inv⟫_ℝ := by linarith
      rw [hneg]
      exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hnorm_sq : ‖Δ‖ ^ 2 < ε ^ 2 := by
      rw [H2InvWeight.norm_sq_eq_components]
      have h_l2_sq : ‖Δ.toL2Inv‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [hΔ_l2]; exact pow_lt_pow_left₀ hd1 (norm_nonneg _) two_ne_zero
      have h_a2_sq : ‖Δ.aSecondDeriv‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [hΔ_a2]; exact pow_lt_pow_left₀ hd2 (norm_nonneg _) two_ne_zero
      have h_mul : ‖Δ.aSecondDeriv‖ * ‖Δ.toL2Inv‖ < (ε / 2) * (ε / 2) := by
        rw [hΔ_l2, hΔ_a2]; exact mul_lt_mul'' hd2 hd1 (norm_nonneg _) (norm_nonneg _)
      nlinarith
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg Δ) hε.le).mp hnorm_sq
  have h_orbH2 : MemLp orbH2 2 μT := memLp_two_of_continuousOn_Icc T horbH2_cont
  have h_orb : MemLp orb 2 μT :=
    memLp_two_of_continuousOn_Icc T
      ((S.realOperator_continuousOn_Ici f₀).mono Set.Icc_subset_Ici_self)
  have h_dorb : MemLp dorb 2 μT :=
    memLp_two_of_continuousOn_Icc T
      ((S.realOperator_continuousOn_Ici g₀).mono Set.Icc_subset_Ici_self)
  let uH2 : Lp (H2InvWeight a) 2 μT := h_orbH2.toLp orbH2
  let valLp : Lp (L2InvWeight a) 2 μT := h_orb.toLp orb
  let derLp : Lp (L2InvWeight a) 2 μT := h_dorb.toLp dorb
  have hline : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (valLp : ℝ → L2InvWeight a) (derLp : ℝ → L2InvWeight a) 1 := by
    have : IsFiniteMeasure μT := ⟨by simp⟩
    have hbase : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ orb dorb 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (IntegrableOn.locallyIntegrableOn (h_orb.integrable one_le_two))
        (IntegrableOn.locallyIntegrableOn (h_dorb.integrable one_le_two)) fun s hs ↦ ?_
      have hd := (S.realOperator_hasDerivWithinAt_Ici ⟨f₀, hf₀⟩ hs.1.le).hasDerivAt
        (Ici_mem_nhds hs.1)
      rw [S.realOperator_generator_map ⟨f₀, hf₀⟩] at hd
      simpa using hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    exact (hbase.congr_ae h_orb.coeFn_toLp.symm).congr_ae_deriv h_dorb.coeFn_toLp.symm
  let uW1 : BochnerW1p T 2 (L2InvWeight a) := mkBochnerW1p valLp derLp hline
  let uH1 : Lp (H1InvWeight a) 2 μT := H2InvWeight.toH1InvL.compLpL 2 μT uH2
  have hcompat : bochnerW1pValue uW1 = H1InvWeight.toL2InvL.compLpL 2 μT uH1 := by
    apply Lp.ext
    rw [bochnerW1pValue_mkBochnerW1p]
    filter_upwards [h_orb.coeFn_toLp, H1InvWeight.toL2InvL.coeFn_compLpL uH1,
      H2InvWeight.toH1InvL.coeFn_compLpL uH2, h_orbH2.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with s h1 h2 h3 h4 hmem
    rw [h1, h2, h3, h4, H1InvWeight.toL2InvL_apply, H2InvWeight.toH1InvL_apply,
      ← H2InvWeight.toL2Inv_eq, horbH2_l2 hmem.1.le]
  let u_test : TestSpaceH1 a T := ⟨uW1, uH1, hcompat⟩
  have hpde : u_test.timeDerivL2 - H2InvWeight.aSecondDerivL.compLpL 2 μT uH2 = 0 := by
    rw [sub_eq_zero, TestSpaceH1.timeDerivL2_def]
    change bochnerW1pDeriv uW1 = H2InvWeight.aSecondDerivL.compLpL 2 μT uH2
    rw [bochnerW1pDeriv_mkBochnerW1p]
    apply Lp.ext
    filter_upwards [h_dorb.coeFn_toLp, H2InvWeight.aSecondDerivL.coeFn_compLpL uH2,
      h_orbH2.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s h1 h2 h3 hmem
    rw [h1, h2, h3, H2InvWeight.aSecondDerivL_apply, horbH2_a2 hmem.1.le]
  have hrep : bochnerRep hT u_test.vW1 =
      ⟨fun s : Set.Icc (0 : ℝ) T ↦ orb s.1,
        ((S.realOperator_continuousOn_Ici f₀).mono
          Set.Icc_subset_Ici_self).comp_continuous continuous_subtype_val fun s ↦ s.2⟩ := by
    rw [bochnerRep_eq_iff]
    change (bochnerW1pValue uW1 : ℝ → L2InvWeight a) =ᵐ[μT] _
    rw [bochnerW1pValue_mkBochnerW1p]
    filter_upwards [h_orb.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with s hs hmem
    rw [hs, projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem)]
    rfl
  have hu0 : u_test.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ = f₀ := by
    rw [TestSpaceH1.atL2_def, hrep]
    exact S.realOperator_zero_apply f₀
  have hsol_test : IsWeakLinearSol a hT (u_test.toWeakSpaceTimeH1 hT) f₀ :=
    (isWeakLinearSol_iff_forcing_zero a hT _ f₀).mpr
      (isWeakLinearForcingSol_of_bochnerH2 ha hT rfl hpde hu0)
  have hu_eq : u = u_test.toWeakSpaceTimeH1 hT :=
    (existsUnique_weakLinearSol ha hT f₀).unique hu hsol_test
  rw [hu_eq, TestSpaceH1.toWeakSpaceTimeH1_uCont, hrep]
  rfl

/-- Semigroup representation of weak solutions of `\eqref{eq1to10}`: $u(t) = S(t) f$ for all
$t \in [0, T]$. -/
theorem weakLinearSol_eq_semigroup {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {u : WeakSpaceTimeH1 a T} {f : L2InvWeight a}
    (hu : IsWeakLinearSol a hT u f) (t : Set.Icc (0 : ℝ) T) :
    u.uCont t =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator t.1 f := by
  let S := (degenerateSemigroup ha).toStronglyContinuousSemigroup
  obtain ⟨C, hCpos, hC⟩ := weakLinearForcingSol_energy_le ha hT
  have hzero : ‖u.uCont t - S.realOperator t.1 f‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    have hKpos : 0 < Real.sqrt C + 1 := by positivity
    obtain ⟨f₀, hf₀_mem, hf₀_dist⟩ :=
      Metric.mem_closure_iff.mp (S.dense_domain f) (ε / (Real.sqrt C + 1)) (div_pos hε hKpos)
    obtain ⟨u₀, hu₀_sol, _⟩ := existsUnique_weakLinearSol ha hT f₀
    have hsub_sol : IsWeakLinearForcingSol a hT (u - u₀) 0 (f - f₀) :=
      (isWeakLinearSol_iff_forcing_zero a hT _ _).mp (isWeakLinearSol_sub hT hu hu₀_sol)
    have hE := hC (f - f₀) 0 (u - u₀) hsub_sol t
    have hzero_nn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) T, ‖(u - u₀).uH1 s‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hnorm_u : ‖u.uCont t - u₀.uCont t‖ ≤ Real.sqrt C * ‖f - f₀‖ := by
      have hsq : ‖u.uCont t - u₀.uCont t‖ ^ 2 ≤ (Real.sqrt C * ‖f - f₀‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hCpos.le]
        have h0norm : ‖(0 : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))‖ = 0 :=
          norm_zero
        rw [h0norm] at hE
        change ‖(u - u₀).uCont t‖ ^ 2 ≤ _
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hu₀_sg : u₀.uCont t = S.realOperator t.1 f₀ :=
      weakLinearSol_eq_semigroup_of_mem_domain ha hT hf₀_mem hu₀_sol t
    have hsg : ‖S.realOperator t.1 f₀ - S.realOperator t.1 f‖ ≤ ‖f - f₀‖ := by
      calc ‖S.realOperator t.1 f₀ - S.realOperator t.1 f‖
          = ‖S.realOperator t.1 (f₀ - f)‖ := by rw [← map_sub]
        _ ≤ ‖S.realOperator t.1‖ * ‖f₀ - f‖ := (S.realOperator t.1).le_opNorm _
        _ ≤ 1 * ‖f₀ - f‖ :=
            mul_le_mul_of_nonneg_right ((degenerateSemigroup ha).contracting_real t.1)
              (norm_nonneg _)
        _ = ‖f - f₀‖ := by rw [one_mul, norm_sub_rev]
    calc ‖u.uCont t - S.realOperator t.1 f‖
        ≤ ‖u.uCont t - u₀.uCont t‖ + ‖u₀.uCont t - S.realOperator t.1 f‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖u.uCont t - u₀.uCont t‖ + ‖S.realOperator t.1 f₀ - S.realOperator t.1 f‖ := by
          rw [hu₀_sg]
      _ ≤ Real.sqrt C * ‖f - f₀‖ + ‖f - f₀‖ := add_le_add hnorm_u hsg
      _ = (Real.sqrt C + 1) * ‖f - f₀‖ := by ring
      _ ≤ (Real.sqrt C + 1) * (ε / (Real.sqrt C + 1)) := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left hf₀_dist.le hKpos.le
      _ = ε := mul_div_cancel₀ _ hKpos.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Existence and uniqueness of weak solutions for the backward adjoint problem `\eqref{eq1to5}`
with final datum $\psi(\cdot, T) = \psi_T$. -/
theorem existsUnique_weakAdjointSol {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (ψT : L2InvWeight a) :
    ∃! ψ : WeakSpaceTimeH1 a T, IsWeakAdjointSol a hT ψ ψT := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_weakLinearSol ha hT ψT
  refine ⟨u.timeRev hT, ?_, fun ψ' hψ' ↦ ?_⟩
  · dsimp only
    rw [isWeakAdjointSol_iff_timeRev, WeakSpaceTimeH1.timeRev_timeRev]
    exact hu
  · dsimp only at hψ'
    rw [isWeakAdjointSol_iff_timeRev] at hψ'
    have heq := huniq (ψ'.timeRev hT) hψ'
    rw [← heq, WeakSpaceTimeH1.timeRev_timeRev]

/-- Semigroup representation of weak solutions of the backward adjoint problem `\eqref{eq1to5}`:
$\psi(t) = S(T - t) \psi_T$ for all $t \in [0, T]$. -/
theorem weakAdjointSol_eq_semigroup {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {ψ : WeakSpaceTimeH1 a T} {ψT : L2InvWeight a}
    (hψ : IsWeakAdjointSol a hT ψ ψT) (t : Set.Icc (0 : ℝ) T) :
    ψ.uCont t =
      (degenerateSemigroup ha).toStronglyContinuousSemigroup.realOperator (T - t.1) ψT := by
  have hlin : IsWeakLinearSol a hT (ψ.timeRev hT) ψT :=
    (isWeakAdjointSol_iff_timeRev a hT ψ ψT).mp hψ
  let t' : Set.Icc (0 : ℝ) T := ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩
  have hsg := weakLinearSol_eq_semigroup ha hT hlin t'
  have hrev : (ψ.timeRev hT).uCont t' = ψ.uCont t := by
    rw [WeakSpaceTimeH1.timeRev_uCont_apply]
    congr 1
    ext1
    simp [t']
  exact hrev.symm.trans hsg

end SemigroupAndAdjoint

end Papers.arxiv_2603_09509
