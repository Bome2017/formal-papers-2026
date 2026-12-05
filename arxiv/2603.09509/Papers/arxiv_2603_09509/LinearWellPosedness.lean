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

public import Papers.arxiv_2603_09509.DegenerateSemigroup
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Linear Degenerate Parabolic Well-Posedness and Energy Estimates

Formalizes the first part of Theorem `thmgenni` from Section 2.1 of `arXiv:2603.09509`:

1. Separability of $H^2_{1/a}(0,1)$ and density of $H^2_{1/a}(0,1) \hookrightarrow H^1_{1/a}(0,1)$.
2. Existence, uniqueness, and pointwise/uniform energy estimates for weak solutions of the
   inhomogeneous linear equation $u_t - a u_{xx} = G$ in $C([0,T]; L^2_{1/a}(0,1)) \cap
   L^2(0,T; H^1_{1/a}(0,1))$ (`existsUnique_weakLinearForcingSol`,
   `weakLinearForcingSol_pointwise_energy_le`, `weakLinearForcingSol_energy_le`, repairing
   the interval typo $\int_0^1 \to \int_0^T$ in `thmgenni`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace

/-! ### Separability and density of $H^2_{1/a}(0,1) \hookrightarrow H^1_{1/a}(0,1)$ -/

section H2Density

theorem H2InvWeight.separableSpace (a : ℝ → ℝ) :
    TopologicalSpace.SeparableSpace (H2InvWeight a) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have h1 : SecondCountableTopology (H1InvWeight a) := by
    have := H1InvWeight.separableSpace a
    exact UniformSpace.secondCountable_of_separable _
  have h2 : SecondCountableTopology (L2InvWeight a) := by
    have := L2InvWeight.separableSpace a
    exact UniformSpace.secondCountable_of_separable _
  have hjet : SecondCountableTopology (H2InvJet a) := inferInstance
  let emb : H2InvWeight a → H2InvJet a :=
    fun u ↦ WithLp.toLp 2 (u.toH1Inv, u.aSecondDeriv)
  have hemb : Isometry emb := Isometry.of_dist_eq fun u v ↦ by
    have hsub : emb u - emb v = WithLp.toLp 2 ((u - v).toH1Inv, (u - v).aSecondDeriv) := by
      apply WithLp.ofLp_injective 2
      simp [emb]
    have hnorm_emb : ‖WithLp.toLp 2 ((u - v).toH1Inv, (u - v).aSecondDeriv)‖ ^ 2 =
        ‖(u - v).toH1Inv‖ ^ 2 + ‖(u - v).aSecondDeriv‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [dist_eq_norm, dist_eq_norm, hsub,
      ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 ((u - v).toH1Inv, (u - v).aSecondDeriv))),
      ← Real.sqrt_sq (norm_nonneg (u - v)), hnorm_emb, H2InvWeight.norm_sq_eq]
  have hsc : SecondCountableTopology (H2InvWeight a) :=
    hemb.isEmbedding.isInducing.secondCountableTopology
  infer_instance

theorem H2InvWeight.denseRange_toH1Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    DenseRange (H2InvWeight.toH1InvL (a := a)) := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have hcoe :
      (LinearMap.range (H2InvWeight.toH1InvL (a := a) :
          H2InvWeight a →ₗ[ℝ] H1InvWeight a) : Set (H1InvWeight a)) =
        Set.range (H2InvWeight.toH1InvL (a := a)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  have horth : ∀ u : H2InvWeight a, ⟪u.toL2Inv - u.aSecondDeriv, v.toL2Inv⟫_ℝ = 0 := by
    intro u
    have hu : ⟪u.toH1Inv, v⟫_ℝ = 0 := by
      have hmem : u.toH1Inv ∈
          LinearMap.range (H2InvWeight.toH1InvL (a := a) : H2InvWeight a →ₗ[ℝ] H1InvWeight a) :=
        ⟨u, H2InvWeight.toH1InvL_apply u⟩
      exact hv u.toH1Inv hmem
    rw [H1InvWeight.inner_eq, ← u.toL2Inv_eq, ← u.deriv_eq] at hu
    rw [inner_sub_left, H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha u v]
    linarith
  obtain ⟨x, hx⟩ := degenerateOp_id_sub_surjective ha v.toL2Inv
  let u := h2InvWeightOfMemDegenerateOpDomain x
  have hu_eq : u.toL2Inv - u.aSecondDeriv = v.toL2Inv := by
    change (h2InvWeightOfMemDegenerateOpDomain x).toL2Inv -
        (h2InvWeightOfMemDegenerateOpDomain x).aSecondDeriv = v.toL2Inv
    rw [h2InvWeightOfMemDegenerateOpDomain_toL2Inv, ← degenerateOp_apply_domain x]
    exact hx
  have hv0 : v.toL2Inv = 0 := by
    have hself := horth u
    rw [hu_eq, inner_self_eq_zero] at hself
    exact hself
  exact H1InvWeight.toL2Inv_injective ha (hv0.trans H1InvWeight.toL2Inv_zero.symm)

end H2Density

/-! ### Private Bochner $W^{1,2}$ and Gelfand-triple helpers -/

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

private def firstGelfandOp (a : ℝ → ℝ) :
    H1InvWeight a →L[ℝ] StrongDual ℝ (H1InvWeight a) :=
  (H1InvWeight.derivL (a := a)).gelfandDual.comp (H1InvWeight.derivL (a := a))

private theorem firstGelfandOp_apply (a : ℝ → ℝ) (u v : H1InvWeight a) :
    firstGelfandOp a u v = ⟪u.deriv, v.deriv⟫_ℝ := by
  unfold firstGelfandOp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    H1InvWeight.derivL_apply, H1InvWeight.derivL_apply]

private theorem norm_firstGelfandOp_le (a : ℝ → ℝ) : ‖firstGelfandOp a‖ ≤ 1 := by
  have hderiv : ‖H1InvWeight.derivL (a := a)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simpa [H1InvWeight.derivL_apply] using H1InvWeight.norm_deriv_le u
  calc ‖firstGelfandOp a‖
      ≤ ‖(H1InvWeight.derivL (a := a)).gelfandDual‖ * ‖H1InvWeight.derivL (a := a)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖H1InvWeight.derivL (a := a)‖ * ‖H1InvWeight.derivL (a := a)‖ := by
        rw [ContinuousLinearMap.norm_gelfandDual]
    _ ≤ 1 * 1 := mul_le_mul hderiv hderiv (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem firstGelfandOp_garding (a : ℝ → ℝ) (v : H1InvWeight a) :
    1 * ‖v‖ ^ 2 - 1 * ‖H1InvWeight.toL2InvL v‖ ^ 2 ≤ firstGelfandOp a v v := by
  rw [one_mul, one_mul, H1InvWeight.toL2InvL_apply, H1InvWeight.norm_sq_eq,
    firstGelfandOp_apply, real_inner_self_eq_norm_sq]
  linarith

private theorem norm_toL2InvL_le_one (a : ℝ → ℝ) :
    ‖H1InvWeight.toL2InvL (a := a)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa [H1InvWeight.toL2InvL_apply] using H1InvWeight.norm_toL2Inv_le u

end Helpers

/-! ### Weak well-posedness and energy estimates (`thmgenni`) -/

section WeakWellPosedness

open TauCeti.PDE

private theorem isWeakLinearForcingSol_of_hasWeakLineDerivOn {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T) (u : WeakSpaceTimeH1 a T)
    (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) (u₀ : L2InvWeight a)
    (hu0 : u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩ = u₀)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ H1InvWeight.toL2InvL.gelfandDual (H1InvWeight.toL2InvL (u.uH1 t)))
      (fun t ↦ H1InvWeight.toL2InvL.gelfandDual (G t) - firstGelfandOp a (u.uH1 t)) 1) :
    IsWeakLinearForcingSol a hT u G u₀ := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let ι : H1InvWeight a →L[ℝ] L2InvWeight a := H1InvWeight.toL2InvL
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  let u'fun : ℝ → StrongDual ℝ (H1InvWeight a) :=
    fun t ↦ ι.gelfandDual (G t) - firstGelfandOp a (u.uH1 t)
  have hu'mem : MemLp u'fun 2 μT :=
    (ι.gelfandDual.comp_memLp' (Lp.memLp G)).sub
      ((firstGelfandOp a).comp_memLp' (Lp.memLp u.uH1))
  let u'Lp : Lp (StrongDual ℝ (H1InvWeight a)) 2 μT := hu'mem.toLp u'fun
  have hdu : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u.uH1 t))) (u'Lp : ℝ → StrongDual ℝ (H1InvWeight a)) 1 :=
    hd.congr_ae_deriv hu'mem.coeFn_toLp.symm
  let Uev : TauCeti.EvolutionSpace ι 0 T := TauCeti.EvolutionSpace.mk u.uH1 u'Lp hdu
  have hUcont : TauCeti.EvolutionSpace.toContinuousMap hT Uev = u.uCont := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff, TauCeti.EvolutionSpace.value_mk]
    refine (ι.coeFn_compLpL u.uH1).symm.trans ?_
    exact u.compat hT
  refine (isWeakLinearForcingSol_iff a hT u G u₀).mpr ⟨hu0, fun v ↦ ?_⟩
  let dv : Lp (StrongDual ℝ (H1InvWeight a)) 2 μT := ι.gelfandDual.compLpL 2 μT v.timeDerivL2
  have hdv : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (v.vH1 t))) (dv : ℝ → StrongDual ℝ (H1InvWeight a)) 1 := by
    have hbase := (hasWeakLineDerivOn_bochnerW1p v.vW1).clm_comp ι.gelfandDual
    rw [← TestSpaceH1.timeDerivL2_def] at hbase
    have hvval : (bochnerW1pValue v.vW1 : ℝ → L2InvWeight a) =ᵐ[μT] fun t ↦ ι (v.vH1 t) := by
      rw [v.compat]
      exact ι.coeFn_compLpL v.vH1
    refine (hbase.congr_ae (hvval.fun_comp ι.gelfandDual)).congr_ae_deriv ?_
    exact (ι.gelfandDual.coeFn_compLpL v.timeDerivL2).symm
  let Vev : TauCeti.EvolutionSpace ι 0 T := TauCeti.EvolutionSpace.mk v.vH1 dv hdv
  have hVcont : TauCeti.EvolutionSpace.toContinuousMap hT Vev = bochnerRep hT v.vW1 := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff, TauCeti.EvolutionSpace.value_mk]
    have hvval : (bochnerW1pValue v.vW1 : ℝ → L2InvWeight a) =ᵐ[μT] fun t ↦ ι (v.vH1 t) := by
      rw [v.compat]
      exact ι.coeFn_compLpL v.vH1
    exact hvval.symm.trans (bochnerRep_ae_eq hT v.vW1)
  have hibp := TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hT Uev Vev
    ⟨0, left_mem_Icc.mpr hT.le⟩ ⟨T, right_mem_Icc.mpr hT.le⟩
  rw [hUcont, hVcont] at hibp
  have hlhs_int : ∫ r in (0 : ℝ)..T, TauCeti.EvolutionSpace.timeDeriv Uev r
        (TauCeti.EvolutionSpace.value Vev r) =
      (∫ t in Set.Ioo (0 : ℝ) T,
          ⟪G t, (ι.compLpL 2 μT v.vH1) t⟫_ℝ) -
        ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have hsub : (fun r ↦ TauCeti.EvolutionSpace.timeDeriv Uev r
          (TauCeti.EvolutionSpace.value Vev r)) =ᵐ[μT]
        fun t ↦ ⟪G t, (ι.compLpL 2 μT v.vH1) t⟫_ℝ - ⟪u.derivLp t, v.derivLp t⟫_ℝ := by
      filter_upwards [hu'mem.coeFn_toLp, ι.coeFn_compLpL v.vH1,
        H1InvWeight.derivL.coeFn_compLpL u.uH1, H1InvWeight.derivL.coeFn_compLpL v.vH1]
        with t ht1 ht2 ht3 ht4
      rw [TauCeti.EvolutionSpace.timeDeriv_mk, TauCeti.EvolutionSpace.value_mk, ht1]
      dsimp only [u'fun]
      rw [sub_apply, ContinuousLinearMap.gelfandDual_apply, firstGelfandOp_apply,
        WeakSpaceTimeH1.derivLp_def, TestSpaceH1.derivLp_def, ht2, ht3, ht4,
        H1InvWeight.derivL_apply, H1InvWeight.derivL_apply]
    have hGint : Integrable (fun t ↦ ⟪G t, (ι.compLpL 2 μT v.vH1) t⟫_ℝ) μT :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) G (ι.compLpL 2 μT v.vH1)
    have hdxint : Integrable (fun t ↦ ⟪u.derivLp t, v.derivLp t⟫_ℝ) μT :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u.derivLp v.derivLp
    rw [integral_congr_ae hsub, integral_sub hGint hdxint]
  have hrhs_int : ∫ r in (0 : ℝ)..T, TauCeti.EvolutionSpace.timeDeriv Vev r
        (TauCeti.EvolutionSpace.value Uev r) =
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ι.gelfandDual.coeFn_compLpL v.timeDerivL2, ι.coeFn_compLpL u.uH1]
      with t ht1 ht2
    rw [TauCeti.EvolutionSpace.timeDeriv_mk, TauCeti.EvolutionSpace.value_mk, ht1,
      ContinuousLinearMap.gelfandDual_apply, real_inner_comm, WeakSpaceTimeH1.valueL2_def, ht2]
  rw [hlhs_int, hrhs_int] at hibp
  change ⟪u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
      ⟪u.uCont ⟨0, left_mem_Icc.mpr hT.le⟩, v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ -
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ =
    -(∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ) +
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪G t, (ι.compLpL 2 μT v.vH1) t⟫_ℝ
  rw [TestSpaceH1.atL2_def, TestSpaceH1.atL2_def]
  linarith

private theorem hasWeakLineDerivOn_of_isWeakLinearForcingSol {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T) {u : WeakSpaceTimeH1 a T}
    {G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))} {u₀ : L2InvWeight a}
    (hu : IsWeakLinearForcingSol a hT u G u₀) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ H1InvWeight.toL2InvL.gelfandDual (H1InvWeight.toL2InvL (u.uH1 t)))
      (fun t ↦ H1InvWeight.toL2InvL.gelfandDual (G t) - firstGelfandOp a (u.uH1 t)) 1 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have : TopologicalSpace.SeparableSpace (H1InvWeight a) := H1InvWeight.separableSpace a
  let ι : H1InvWeight a →L[ℝ] L2InvWeight a := H1InvWeight.toL2InvL
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  rw [isWeakLinearForcingSol_iff] at hu
  refine TauCeti.hasWeakLineDerivOn_gelfandDual_of_forall_setIntegral_eq_add_inner
    (V := H1InvWeight a) (H := L2InvWeight a) (ι := ι)
    (A := fun _ ↦ firstGelfandOp a) (Λ := 1) (u₀ := u₀)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (Eventually.of_forall fun _ ↦ norm_firstGelfandOp_le a)
    (ι.gelfandDual.comp_memLp' (Lp.memLp G)) (Lp.memLp u.uH1) ?_
  intro φ hφ hφT
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have h_H1 : MemLp φ 2 μT := memLp_two_of_continuousOn_Icc T hφ.continuous.continuousOn
  have h_val : MemLp (fun t ↦ ι (φ t)) 2 μT :=
    memLp_two_of_continuousOn_Icc T (ι.continuous.comp hφ.continuous).continuousOn
  have h_der : MemLp (fun t ↦ ι (deriv φ t)) 2 μT :=
    memLp_two_of_continuousOn_Icc T (ι.continuous.comp hφ').continuousOn
  let valLp : Lp (L2InvWeight a) 2 μT := h_val.toLp (fun t ↦ ι (φ t))
  let derLp : Lp (L2InvWeight a) 2 μT := h_der.toLp (fun t ↦ ι (deriv φ t))
  have hline : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (valLp : ℝ → L2InvWeight a) (derLp : ℝ → L2InvWeight a) 1 := by
    have : IsFiniteMeasure μT := ⟨by simp⟩
    have hbase : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ι (φ t)) (fun t ↦ ι (deriv φ t)) 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (IntegrableOn.locallyIntegrableOn (h_val.integrable one_le_two))
        (IntegrableOn.locallyIntegrableOn (h_der.integrable one_le_two)) fun t _ ↦ ?_
      have hd_base : HasDerivAt φ (deriv φ t) t := (hφ.differentiable one_ne_zero t).hasDerivAt
      have hd_comp : HasDerivAt (fun s ↦ ι (φ s)) (ι (deriv φ t)) t :=
        ι.hasFDerivAt.comp_hasDerivAt t hd_base
      simpa using hd_comp.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    exact (hbase.congr_ae h_val.coeFn_toLp.symm).congr_ae_deriv h_der.coeFn_toLp.symm
  let vW1 : BochnerW1p T 2 (L2InvWeight a) := mkBochnerW1p valLp derLp hline
  let vH1 : Lp (H1InvWeight a) 2 μT := h_H1.toLp φ
  have hcompat : bochnerW1pValue vW1 = ι.compLpL 2 μT vH1 := by
    apply Lp.ext
    rw [bochnerW1pValue_mkBochnerW1p]
    filter_upwards [h_val.coeFn_toLp, ι.coeFn_compLpL vH1, h_H1.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  let v : TestSpaceH1 a T := ⟨vW1, vH1, hcompat⟩
  have hv_rep : bochnerRep hT v.vW1 =
      ⟨fun t : Set.Icc (0 : ℝ) T ↦ ι (φ t.1),
        (ι.continuous.comp hφ.continuous).comp continuous_subtype_val⟩ := by
    rw [bochnerRep_eq_iff]
    change (bochnerW1pValue vW1 : ℝ → L2InvWeight a) =ᵐ[μT] _
    rw [bochnerW1pValue_mkBochnerW1p]
    filter_upwards [h_val.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem)]
    rfl
  have hv0 : v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩ = ι (φ 0) := by
    rw [TestSpaceH1.atL2_def, hv_rep]; rfl
  have hvT : v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩ = 0 := by
    rw [TestSpaceH1.atL2_def, hv_rep]; change ι (φ T) = 0; rw [hφT, map_zero]
  have hsol := hu.2 v
  rw [hu.1, hv0, hvT, inner_zero_right, zero_sub] at hsol
  have hi_td : ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) T, ⟪ι (u.uH1 t), ι (deriv φ t)⟫_ℝ := by
    refine integral_congr_ae ?_
    have hvd : v.timeDerivL2 = derLp :=
      (TestSpaceH1.timeDerivL2_def v).trans (bochnerW1pDeriv_mkBochnerW1p valLp derLp hline)
    filter_upwards [ι.coeFn_compLpL u.uH1, h_der.coeFn_toLp] with t ht1 ht2
    rw [WeakSpaceTimeH1.valueL2_def, ht1, hvd, ht2]
  have hi_dx : ∫ t in Set.Ioo (0 : ℝ) T, ⟪u.derivLp t, v.derivLp t⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) T, firstGelfandOp a (u.uH1 t) (φ t) := by
    refine integral_congr_ae ?_
    filter_upwards [H1InvWeight.derivL.coeFn_compLpL u.uH1,
      H1InvWeight.derivL.coeFn_compLpL v.vH1, h_H1.coeFn_toLp] with t ht1 ht2 ht3
    rw [WeakSpaceTimeH1.derivLp_def, TestSpaceH1.derivLp_def, ht1, ht2,
      H1InvWeight.derivL_apply, H1InvWeight.derivL_apply, firstGelfandOp_apply,
      show v.vH1 t = φ t from ht3]
  have hi_G : ∫ t in Set.Ioo (0 : ℝ) T, ⟪G t, (ι.compLpL 2 μT v.vH1) t⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) T, ι.gelfandDual (G t) (φ t) := by
    refine integral_congr_ae ?_
    filter_upwards [ι.coeFn_compLpL v.vH1, h_H1.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, ContinuousLinearMap.gelfandDual_apply]
  rw [hi_td, hi_dx, hi_G] at hsol
  have hint_A : Integrable (fun t ↦ firstGelfandOp a (u.uH1 t) (φ t)) μT := by
    have hcongr : (fun t ↦ firstGelfandOp a (u.uH1 t) (φ t)) =ᵐ[μT]
        fun t ↦ ⟪u.derivLp t, v.derivLp t⟫_ℝ := by
      filter_upwards [H1InvWeight.derivL.coeFn_compLpL u.uH1,
        H1InvWeight.derivL.coeFn_compLpL v.vH1, h_H1.coeFn_toLp] with t ht1 ht2 ht3
      rw [WeakSpaceTimeH1.derivLp_def, TestSpaceH1.derivLp_def, ht1, ht2,
        firstGelfandOp_apply, H1InvWeight.derivL_apply, H1InvWeight.derivL_apply,
        show v.vH1 t = φ t from ht3]
    exact (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u.derivLp v.derivLp).congr hcongr.symm
  have hint_td : Integrable (fun t ↦ ⟪ι (u.uH1 t), ι (deriv φ t)⟫_ℝ) μT := by
    have hcongr : (fun t ↦ ⟪ι (u.uH1 t), ι (deriv φ t)⟫_ℝ) =ᵐ[μT]
        fun t ↦ ⟪u.valueL2 t, v.timeDerivL2 t⟫_ℝ := by
      have hvd : v.timeDerivL2 = derLp :=
        (TestSpaceH1.timeDerivL2_def v).trans (bochnerW1pDeriv_mkBochnerW1p valLp derLp hline)
      filter_upwards [ι.coeFn_compLpL u.uH1, h_der.coeFn_toLp] with t ht1 ht2
      rw [WeakSpaceTimeH1.valueL2_def, ht1, hvd, ht2]
    exact (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u.valueL2 v.timeDerivL2).congr hcongr.symm
  rw [integral_sub hint_A hint_td]
  linarith

/-- Existence and uniqueness of weak solutions for the inhomogeneous linear problem
`\eqref{eq1to1}` (`thmgenni`). -/
theorem existsUnique_weakLinearForcingSol {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (u₀ : L2InvWeight a) :
    ∃! u : WeakSpaceTimeH1 a T, IsWeakLinearForcingSol a hT u G u₀ := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have : TopologicalSpace.SeparableSpace (H1InvWeight a) := H1InvWeight.separableSpace a
  let ι : H1InvWeight a →L[ℝ] L2InvWeight a := H1InvWeight.toL2InvL
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  obtain ⟨u_fn, w_fn, hu_mem, _, hdw, hw, hae, hw0⟩ :=
    TauCeti.exists_hasWeakLineDerivOn_gelfandDual (V := H1InvWeight a) (H := L2InvWeight a)
      (ι := ι) (A := fun _ ↦ firstGelfandOp a) (Λ := 1) (α := 1) (β := 1)
      (H1InvWeight.denseRange_toL2Inv ha) hT.le
      (fun _ _ ↦ aestronglyMeasurable_const)
      (Eventually.of_forall fun _ ↦ norm_firstGelfandOp_le a)
      one_pos (Eventually.of_forall fun _ ↦ firstGelfandOp_garding a)
      (ι.gelfandDual.comp_memLp' (Lp.memLp G)) u₀
  let uLp : Lp (H1InvWeight a) 2 μT := hu_mem.toLp u_fn
  let uCont : C(Set.Icc (0 : ℝ) T, L2InvWeight a) := ⟨fun t ↦ w_fn t.1, hw.domRestrict⟩
  have hcompat : ∀ hT' : 0 < T,
      (ι.compLpL 2 μT uLp : ℝ → L2InvWeight a) =ᵐ[μT]
        fun t ↦ uCont (projIcc 0 T hT'.le t) := by
    intro hT'
    filter_upwards [ι.coeFn_compLpL uLp, hu_mem.coeFn_toLp, hae,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 hmem
    rw [h1, h2, h3]
    change w_fn t = w_fn (projIcc 0 T hT'.le t).1
    rw [projIcc_of_mem hT'.le (Set.Ioo_subset_Icc_self hmem)]
  let u : WeakSpaceTimeH1 a T := ⟨uCont, uLp, hcompat⟩
  have hdw_u : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u.uH1 t)))
      (fun t ↦ ι.gelfandDual (G t) - firstGelfandOp a (u.uH1 t)) 1 := by
    have hae_u : (u.uH1 : ℝ → H1InvWeight a) =ᵐ[μT] u_fn := hu_mem.coeFn_toLp
    refine (hdw.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hae_u] with t ht; rw [ht]
    · filter_upwards [hae_u] with t ht; simp only [Function.comp_apply, ht]
  have hu_sol : IsWeakLinearForcingSol a hT u G u₀ :=
    isWeakLinearForcingSol_of_hasWeakLineDerivOn ha hT u G u₀ hw0 hdw_u
  refine ⟨u, hu_sol, fun v hv ↦ ?_⟩
  have hdv := hasWeakLineDerivOn_of_isWeakLinearForcingSol ha hT hv
  dsimp only at hv
  rw [isWeakLinearForcingSol_iff] at hv
  have hu_sol' := (isWeakLinearForcingSol_iff a hT u G u₀).mp hu_sol
  let w₁ : ℝ → L2InvWeight a := fun t ↦ v.uCont (projIcc 0 T hT.le t)
  let w₂ : ℝ → L2InvWeight a := fun t ↦ u.uCont (projIcc 0 T hT.le t)
  have hw₁_cont : ContinuousOn w₁ (Set.Icc 0 T) :=
    (v.uCont.continuous.comp continuous_projIcc).continuousOn
  have hw₂_cont : ContinuousOn w₂ (Set.Icc 0 T) :=
    (u.uCont.continuous.comp continuous_projIcc).continuousOn
  have hae₁ : (fun t ↦ ι (v.uH1 t)) =ᵐ[μT] w₁ := (ι.coeFn_compLpL v.uH1).symm.trans (v.compat hT)
  have hae₂ : (fun t ↦ ι (u.uH1 t)) =ᵐ[μT] w₂ := (ι.coeFn_compLpL u.uH1).symm.trans (u.compat hT)
  have hw0_eq : w₁ 0 = w₂ 0 := by
    dsimp only [w₁, w₂]
    rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le), hv.1, hu_sol'.1]
  have heqOn := TauCeti.HasWeakLineDerivOn.eqOn_of_gelfandDual
    (A := fun _ ↦ firstGelfandOp a)
    (f := fun t ↦ ι.gelfandDual (G t))
    hdv hdw_u (Lp.memLp v.uH1)
    ((ι.gelfandDual.comp_memLp' (Lp.memLp G)).sub ((firstGelfandOp a).comp_memLp' (Lp.memLp v.uH1)))
    (Lp.memLp u.uH1)
    ((ι.gelfandDual.comp_memLp' (Lp.memLp G)).sub ((firstGelfandOp a).comp_memLp' (Lp.memLp u.uH1)))
    one_pos zero_le_one (Eventually.of_forall fun _ ↦ firstGelfandOp_garding a)
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    hw₁_cont hae₁ hw₂_cont hae₂ hw0_eq
  have hae_eq := TauCeti.HasWeakLineDerivOn.ae_eq_of_gelfandDual
    (A := fun _ ↦ firstGelfandOp a)
    (f := fun t ↦ ι.gelfandDual (G t))
    hdv hdw_u (Lp.memLp v.uH1)
    ((ι.gelfandDual.comp_memLp' (Lp.memLp G)).sub ((firstGelfandOp a).comp_memLp' (Lp.memLp v.uH1)))
    (Lp.memLp u.uH1)
    ((ι.gelfandDual.comp_memLp' (Lp.memLp G)).sub ((firstGelfandOp a).comp_memLp' (Lp.memLp u.uH1)))
    one_pos zero_le_one (Eventually.of_forall fun _ ↦ firstGelfandOp_garding a)
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
    hw₁_cont hae₁ hw₂_cont hae₂ hw0_eq
  apply WeakSpaceTimeH1.ext
  · ext1 t
    simpa [w₁, w₂, projIcc_of_mem hT.le t.property] using heqOn t.property
  · exact Lp.ext hae_eq

/-- Pointwise-in-time energy estimate for weak solutions of `\eqref{eq1to1}`. -/
theorem weakLinearForcingSol_pointwise_energy_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) {u : WeakSpaceTimeH1 a T}
    {G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))} {u₀ : L2InvWeight a}
    (hu : IsWeakLinearForcingSol a hT u G u₀) (t : Set.Icc (0 : ℝ) T) :
    ‖u.uCont t‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖u.uH1 s‖ ^ 2 ≤
      Real.exp (2 * t.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖G s‖ ^ 2) := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  let ι : H1InvWeight a →L[ℝ] L2InvWeight a := H1InvWeight.toL2InvL
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  have hdu := hasWeakLineDerivOn_of_isWeakLinearForcingSol ha hT hu
  rw [isWeakLinearForcingSol_iff] at hu
  let w : ℝ → L2InvWeight a := fun s ↦ u.uCont (projIcc 0 T hT.le s)
  have hw : ContinuousOn w (Set.Icc 0 T) :=
    (u.uCont.continuous.comp continuous_projIcc).continuousOn
  have hae : (fun s ↦ ι (u.uH1 s)) =ᵐ[μT] w := (ι.coeFn_compLpL u.uH1).symm.trans (u.compat hT)
  have hest := hdu.norm_sq_add_mul_integral_le_of_gelfandDual
    (A := fun _ ↦ firstGelfandOp a) (f := fun s ↦ ι.gelfandDual (G s))
    (Lp.memLp u.uH1)
    ((ι.gelfandDual.comp_memLp' (Lp.memLp G)).sub ((firstGelfandOp a).comp_memLp' (Lp.memLp u.uH1)))
    (ι.gelfandDual.comp_memLp' (Lp.memLp G))
    one_pos zero_le_one (Eventually.of_forall fun _ ↦ firstGelfandOp_garding a)
    (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) hw hae t.property
  have hwt : w t.1 = u.uCont t := by
    dsimp only [w]; rw [projIcc_of_mem hT.le t.property]
  have hw0 : w 0 = u₀ := by
    dsimp only [w]; rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le), hu.1]
  have hG_bound : ∫ s in (0 : ℝ)..t.1, ‖ι.gelfandDual (G s)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..t.1, ‖G s‖ ^ 2 := by
    have hG2 : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioo 0 T) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
    have hf2 : IntegrableOn (fun s ↦ ‖ι.gelfandDual (G s)‖ ^ 2) (Set.Ioo 0 T) :=
      (memLp_two_iff_integrable_sq_norm
        (ι.gelfandDual.comp_memLp' (Lp.memLp G)).aestronglyMeasurable).1
        (ι.gelfandDual.comp_memLp' (Lp.memLp G))
    refine intervalIntegral.integral_mono_on t.2.1
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr
        (hf2.mono_set (Set.Ioo_subset_Ioo_right t.2.2)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le t.2.1).mpr
        (hG2.mono_set (Set.Ioo_subset_Ioo_right t.2.2))) fun s _ ↦ ?_
    have hn : ‖ι.gelfandDual (G s)‖ ≤ ‖G s‖ := by
      calc ‖ι.gelfandDual (G s)‖ ≤ ‖ι.gelfandDual‖ * ‖G s‖ := ι.gelfandDual.le_opNorm (G s)
        _ = ‖ι‖ * ‖G s‖ := by rw [ContinuousLinearMap.norm_gelfandDual]
        _ ≤ 1 * ‖G s‖ := mul_le_mul_of_nonneg_right (norm_toL2InvL_le_one a) (norm_nonneg _)
        _ = ‖G s‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [hwt, hw0, one_mul, inv_one, one_mul, sub_zero] at hest
  calc ‖u.uCont t‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖u.uH1 s‖ ^ 2
      ≤ Real.exp (2 * 1 * t.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖ι.gelfandDual (G s)‖ ^ 2) :=
        hest
    _ = Real.exp (2 * t.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖ι.gelfandDual (G s)‖ ^ 2) := by
        ring_nf
    _ ≤ Real.exp (2 * t.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖G s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hG_bound) (Real.exp_pos _).le

/-- Uniform energy estimate for weak solutions of `\eqref{eq1to1}` (`thmgenni`, with the
repaired interval $(0, T)$). -/
theorem weakLinearForcingSol_energy_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {T : ℝ} (hT : 0 < T) :
    ∃ C > 0,
      ∀ (u₀ : L2InvWeight a)
        (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
        (u : WeakSpaceTimeH1 a T),
        IsWeakLinearForcingSol a hT u G u₀ →
          ∀ t : Set.Icc (0 : ℝ) T,
            ‖u.uCont t‖ ^ 2 + ∫ s in Set.Ioo (0 : ℝ) T, ‖u.uH1 s‖ ^ 2 ≤
              C * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
  refine ⟨2 * Real.exp (2 * T), by positivity, fun u₀ G u hu t ↦ ?_⟩
  have hG2 : IntegrableOn (fun s ↦ ‖G s‖ ^ 2) (Set.Ioo 0 T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
  have hG_int_le : ∀ r : Set.Icc (0 : ℝ) T, ∫ s in (0 : ℝ)..r.1, ‖G s‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    intro r
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq G, intervalIntegral.integral_of_le r.2.1,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hG2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Ioo_subset_Ioo_right r.2.2))
  have ht_pt := weakLinearForcingSol_pointwise_energy_le ha hT hu t
  have hT_pt := weakLinearForcingSol_pointwise_energy_le ha hT hu ⟨T, right_mem_Icc.mpr hT.le⟩
  have hu_nn : 0 ≤ ∫ s in (0 : ℝ)..t.1, ‖u.uH1 s‖ ^ 2 :=
    intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _
  have hu_cont_le : ‖u.uCont t‖ ^ 2 ≤ Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
    calc ‖u.uCont t‖ ^ 2 ≤ ‖u.uCont t‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖u.uH1 s‖ ^ 2 :=
          le_add_of_nonneg_right hu_nn
      _ ≤ Real.exp (2 * t.1) * (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t.1, ‖G s‖ ^ 2) := ht_pt
      _ ≤ Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith [t.2.2]))
            (add_le_add le_rfl (hG_int_le t))
            (add_nonneg (sq_nonneg _)
              (intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ sq_nonneg _))
            (Real.exp_pos _).le
  have hu_H1_le : ∫ s in Set.Ioo (0 : ℝ) T, ‖u.uH1 s‖ ^ 2 ≤
      Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    calc ∫ s in (0 : ℝ)..T, ‖u.uH1 s‖ ^ 2
        ≤ ‖u.uCont ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖u.uH1 s‖ ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ Real.exp (2 * T) *
            (‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖G s‖ ^ 2) := hT_pt
      _ ≤ Real.exp (2 * T) * (‖u₀‖ ^ 2 + ‖G‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hG_int_le ⟨T, right_mem_Icc.mpr hT.le⟩))
            (Real.exp_pos _).le
  linarith

end WeakWellPosedness

end Papers.arxiv_2603_09509
