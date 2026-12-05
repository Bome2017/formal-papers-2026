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

public import Papers.arxiv_2603_09509.WeightedH2AndGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import TauCeti.Analysis.Sobolev.EvolutionSpace.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bochner Space-Time Calculus for Weighted Evolution Spaces

Proves separability of $L^2_{1/a}(0,1)$ and $H^1_{1/a}(0,1)$ and develops continuous
representatives, fundamental theorem of calculus, smooth time-scaling, time-reversal, and
Hilbert-space integration by parts on `TauCeti.PDE.BochnerW1p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace Distributions

/-! ### Separability of the weighted spatial spaces -/

theorem L2InvWeight.separableSpace (a : ℝ → ℝ) :
    TopologicalSpace.SeparableSpace (L2InvWeight a) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SFinite (invWeightMeasure a) := by
    rw [invWeightMeasure_def]
    infer_instance
  have : SecondCountableTopology (L2InvWeight a) := by
    change SecondCountableTopology (Lp ℝ 2 (invWeightMeasure a))
    infer_instance
  infer_instance

theorem H1InvWeight.separableSpace (a : ℝ → ℝ) :
    TopologicalSpace.SeparableSpace (H1InvWeight a) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hL2 : SecondCountableTopology (L2InvWeight a) := by
    have := L2InvWeight.separableSpace a
    exact UniformSpace.secondCountable_of_separable _
  have hvol : SecondCountableTopology (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    inferInstance
  have hjet : SecondCountableTopology
      (WithLp 2 (L2InvWeight a × Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :=
    inferInstance
  let emb : H1InvWeight a →
      WithLp 2 (L2InvWeight a × Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    fun u ↦ WithLp.toLp 2 (u.toL2Inv, u.deriv)
  have hemb : Isometry emb := Isometry.of_dist_eq fun u v ↦ by
    have hsub : emb u - emb v = WithLp.toLp 2 ((u - v).toL2Inv, (u - v).deriv) := by
      apply WithLp.ofLp_injective 2
      simp [emb]
    have hnorm_emb : ‖WithLp.toLp 2 ((u - v).toL2Inv, (u - v).deriv)‖ ^ 2 =
        ‖(u - v).toL2Inv‖ ^ 2 + ‖(u - v).deriv‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [dist_eq_norm, dist_eq_norm, hsub,
      ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 ((u - v).toL2Inv, (u - v).deriv))),
      ← Real.sqrt_sq (norm_nonneg (u - v)), hnorm_emb, H1InvWeight.norm_sq_eq]
  have hsc : SecondCountableTopology (H1InvWeight a) :=
    hemb.isEmbedding.isInducing.secondCountableTopology
  infer_instance

/-! ### Bochner $W^{1,2}(0,T; X)$ representatives, linear maps, and time calculus -/

section BochnerW1pAPI

open TauCeti.PDE

variable {T : ℝ} {X Y H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

@[simp]
theorem bochnerW1pValue_zero :
    bochnerW1pValue (0 : BochnerW1p T 2 X) = 0 := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_zero]

@[simp]
theorem bochnerW1pValue_add (U V : BochnerW1p T 2 X) :
    bochnerW1pValue (U + V) = bochnerW1pValue U + bochnerW1pValue V := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_add]

@[simp]
theorem bochnerW1pValue_neg (U : BochnerW1p T 2 X) :
    bochnerW1pValue (-U) = -bochnerW1pValue U := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_neg]

@[simp]
theorem bochnerW1pValue_sub (U V : BochnerW1p T 2 X) :
    bochnerW1pValue (U - V) = bochnerW1pValue U - bochnerW1pValue V := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_sub]

@[simp]
theorem bochnerW1pValue_smul (c : ℝ) (U : BochnerW1p T 2 X) :
    bochnerW1pValue (c • U) = c • bochnerW1pValue U := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_smul]

@[simp]
theorem bochnerW1pValue_nsmul (n : ℕ) (U : BochnerW1p T 2 X) :
    bochnerW1pValue (n • U) = n • bochnerW1pValue U := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_nsmul]

@[simp]
theorem bochnerW1pValue_zsmul (z : ℤ) (U : BochnerW1p T 2 X) :
    bochnerW1pValue (z • U) = z • bochnerW1pValue U := by
  simp only [bochnerW1pValue_def, ← TauCeti.WeakDerivStep.prevL_apply, map_zsmul]

@[simp]
theorem bochnerW1pDeriv_zero :
    bochnerW1pDeriv (0 : BochnerW1p T 2 X) = 0 := by
  apply Lp.ext
  have h1 := hasWeakLineDerivOn_bochnerW1p (0 : BochnerW1p T 2 X)
  rw [bochnerW1pValue_zero] at h1
  have h2 : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (bochnerW1pValue (0 : BochnerW1p T 2 X) : ℝ → X)
      ((0 : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) : ℝ → X) 1 := by
    rw [bochnerW1pValue_zero]
    exact (TauCeti.hasWeakLineDerivOn_zero.congr_ae
      (Lp.coeFn_zero X 2 _).symm).congr_ae_deriv (Lp.coeFn_zero X 2 _).symm
  rw [bochnerW1pValue_zero] at h2
  exact h1.ae_eq h2

@[simp]
theorem bochnerW1pDeriv_add (U V : BochnerW1p T 2 X) :
    bochnerW1pDeriv (U + V) = bochnerW1pDeriv U + bochnerW1pDeriv V := by
  apply Lp.ext
  have h1 := hasWeakLineDerivOn_bochnerW1p (U + V)
  have h2 := (hasWeakLineDerivOn_bochnerW1p U).add (hasWeakLineDerivOn_bochnerW1p V)
  rw [bochnerW1pValue_add] at h1
  exact h1.ae_eq
    ((h2.congr_ae (Lp.coeFn_add (bochnerW1pValue U) (bochnerW1pValue V)).symm).congr_ae_deriv
      (Lp.coeFn_add (bochnerW1pDeriv U) (bochnerW1pDeriv V)).symm)

@[simp]
theorem bochnerW1pDeriv_neg (U : BochnerW1p T 2 X) :
    bochnerW1pDeriv (-U) = -bochnerW1pDeriv U := by
  apply Lp.ext
  have h1 := hasWeakLineDerivOn_bochnerW1p (-U)
  have h2 := (hasWeakLineDerivOn_bochnerW1p U).neg
  rw [bochnerW1pValue_neg] at h1
  exact h1.ae_eq
    ((h2.congr_ae (Lp.coeFn_neg (bochnerW1pValue U)).symm).congr_ae_deriv
      (Lp.coeFn_neg (bochnerW1pDeriv U)).symm)

@[simp]
theorem bochnerW1pDeriv_sub (U V : BochnerW1p T 2 X) :
    bochnerW1pDeriv (U - V) = bochnerW1pDeriv U - bochnerW1pDeriv V := by
  apply Lp.ext
  have h1 := hasWeakLineDerivOn_bochnerW1p (U - V)
  have h2 := (hasWeakLineDerivOn_bochnerW1p U).sub (hasWeakLineDerivOn_bochnerW1p V)
  rw [bochnerW1pValue_sub] at h1
  exact h1.ae_eq
    ((h2.congr_ae (Lp.coeFn_sub (bochnerW1pValue U) (bochnerW1pValue V)).symm).congr_ae_deriv
      (Lp.coeFn_sub (bochnerW1pDeriv U) (bochnerW1pDeriv V)).symm)

@[simp]
theorem bochnerW1pDeriv_smul (c : ℝ) (U : BochnerW1p T 2 X) :
    bochnerW1pDeriv (c • U) = c • bochnerW1pDeriv U := by
  apply Lp.ext
  have h1 := hasWeakLineDerivOn_bochnerW1p (c • U)
  have h2 := (hasWeakLineDerivOn_bochnerW1p U).const_smul c
  rw [bochnerW1pValue_smul] at h1
  exact h1.ae_eq
    ((h2.congr_ae (Lp.coeFn_smul c (bochnerW1pValue U)).symm).congr_ae_deriv
      (Lp.coeFn_smul c (bochnerW1pDeriv U)).symm)

private theorem exists_bochnerRepFun (hT : 0 < T) (U : BochnerW1p T 2 X) :
    ∃ w : C(Set.Icc (0 : ℝ) T, X),
      (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ w (projIcc 0 T hT.le t) := by
  obtain ⟨_, htr⟩ := exists_bochnerW1pHasTraceZero hT U
  rw [bochnerW1pHasTraceZero_iff] at htr
  rcases htr with ⟨_, v, hvc, hae, _⟩
  refine ⟨⟨fun t ↦ v t.1, hvc.domRestrict⟩, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [ht, projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem)]
  rfl

private theorem eq_of_bochnerValue_ae_eq (hT : 0 < T) {U : BochnerW1p T 2 X}
    {w z : C(Set.Icc (0 : ℝ) T, X)}
    (hw : (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ w (projIcc 0 T hT.le t))
    (hz : (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ z (projIcc 0 T hT.le t)) : w = z := by
  have h := hw.symm.trans hz
  rw [restrict_Ioo_eq_restrict_Icc] at h
  have heq := Measure.eqOn_Icc_of_ae_eq volume hT.ne h
    (w.continuous.comp continuous_projIcc).continuousOn
    (z.continuous.comp continuous_projIcc).continuousOn
  ext1 t
  simpa only [projIcc_of_mem hT.le t.property] using heq t.property

private def bochnerRepₗ (hT : 0 < T) :
    BochnerW1p T 2 X →ₗ[ℝ] C(Set.Icc (0 : ℝ) T, X) where
  toFun U := (exists_bochnerRepFun hT U).choose
  map_add' U V := by
    apply eq_of_bochnerValue_ae_eq hT (exists_bochnerRepFun hT (U + V)).choose_spec
    have hval : bochnerW1pValue (U + V) = bochnerW1pValue U + bochnerW1pValue V := by
      rw [bochnerW1pValue_def, TauCeti.WeakDerivStep.prev_add, ← bochnerW1pValue_def,
        ← bochnerW1pValue_def]
    rw [hval]
    filter_upwards [Lp.coeFn_add (bochnerW1pValue U) (bochnerW1pValue V),
      (exists_bochnerRepFun hT U).choose_spec,
      (exists_bochnerRepFun hT V).choose_spec] with t hadd hu hv
    rw [hadd, Pi.add_apply, hu, hv, ContinuousMap.add_apply]
  map_smul' c U := by
    apply eq_of_bochnerValue_ae_eq hT (exists_bochnerRepFun hT (c • U)).choose_spec
    have hval : bochnerW1pValue (c • U) = c • bochnerW1pValue U := by
      rw [bochnerW1pValue_def, TauCeti.WeakDerivStep.prev_smul, ← bochnerW1pValue_def]
    rw [hval]
    filter_upwards [Lp.coeFn_smul c (bochnerW1pValue U),
      (exists_bochnerRepFun hT U).choose_spec] with t hsmul hu
    simp only [RingHom.id_apply, ContinuousMap.smul_apply]
    rw [hsmul, Pi.smul_apply, hu]

/-- Canonical continuous time representative in $C([0, T]; X)$ of `U : BochnerW1p T 2 X`. -/
def bochnerRep (hT : 0 < T) (U : BochnerW1p T 2 X) : C(Set.Icc (0 : ℝ) T, X) :=
  bochnerRepₗ hT U

theorem bochnerRep_ae_eq (hT : 0 < T) (U : BochnerW1p T 2 X) :
    (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ bochnerRep hT U (projIcc 0 T hT.le t) :=
  (exists_bochnerRepFun hT U).choose_spec

theorem bochnerRep_eq_iff (hT : 0 < T) (U : BochnerW1p T 2 X)
    (w : C(Set.Icc (0 : ℝ) T, X)) :
    bochnerRep hT U = w ↔
      (bochnerW1pValue U : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun t ↦ w (projIcc 0 T hT.le t) :=
  ⟨fun h ↦ h ▸ bochnerRep_ae_eq hT U, fun h ↦ eq_of_bochnerValue_ae_eq hT (bochnerRep_ae_eq hT U) h⟩

theorem bochnerRep_hasTraceZero (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerW1pHasTraceZero U (bochnerRep hT U ⟨0, left_mem_Icc.mpr hT.le⟩) := by
  refine bochnerW1pHasTraceZero_iff.mpr
    ⟨hT, fun t ↦ bochnerRep hT U (projIcc 0 T hT.le t),
     ((bochnerRep hT U).continuous.comp continuous_projIcc).continuousOn,
     bochnerRep_ae_eq hT U, ?_⟩
  dsimp only
  rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]

@[simp]
theorem bochnerRep_zero (hT : 0 < T) : bochnerRep hT (0 : BochnerW1p T 2 X) = 0 :=
  (bochnerRepₗ hT).map_zero

@[simp]
theorem bochnerRep_add (hT : 0 < T) (U V : BochnerW1p T 2 X) :
    bochnerRep hT (U + V) = bochnerRep hT U + bochnerRep hT V :=
  (bochnerRepₗ hT).map_add U V

@[simp]
theorem bochnerRep_sub (hT : 0 < T) (U V : BochnerW1p T 2 X) :
    bochnerRep hT (U - V) = bochnerRep hT U - bochnerRep hT V :=
  (bochnerRepₗ hT).map_sub U V

@[simp]
theorem bochnerRep_neg (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerRep hT (-U) = -bochnerRep hT U :=
  (bochnerRepₗ hT).map_neg U

@[simp]
theorem bochnerRep_smul (hT : 0 < T) (c : ℝ) (U : BochnerW1p T 2 X) :
    bochnerRep hT (c • U) = c • bochnerRep hT U :=
  (bochnerRepₗ hT).map_smul c U

theorem norm_bochnerRep_apply_le (hT : 0 < T) (U : BochnerW1p T 2 X) (t : Set.Icc (0 : ℝ) T) :
    ‖bochnerRep hT U t‖ ≤
      (1 / Real.sqrt T) * ‖bochnerW1pValue U‖ + Real.sqrt T * ‖bochnerW1pDeriv U‖ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hu' : IntegrableOn (bochnerW1pDeriv U : ℝ → X) (Set.Ioo 0 T) :=
    (Lp.memLp (bochnerW1pDeriv U)).integrable (by norm_num)
  have hbd := (hasWeakLineDerivOn_bochnerW1p U).norm_le_setAverage_add_integral hT hu'
    ((bochnerRep hT U).continuous.comp continuous_projIcc).continuousOn
    (bochnerRep_ae_eq hT U) t.property
  dsimp only [Function.comp_apply] at hbd
  rw [projIcc_of_mem hT.le t.property] at hbd
  have hmeas : ((volume.restrict (Set.Ioo (0 : ℝ) T)) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt T := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      show (1 - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT.le, ← Real.sqrt_eq_rpow]
  have h1 : (⨍ s in Set.Ioo 0 T, ‖(bochnerW1pValue U : ℝ → X) s‖) ≤
      (1 / Real.sqrt T) * ‖bochnerW1pValue U‖ := by
    have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm (bochnerW1pValue U)
    rw [hmeas] at hL1
    rw [setAverage_eq, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le, smul_eq_mul]
    have hTsqrt : T⁻¹ * Real.sqrt T = 1 / Real.sqrt T := by
      have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
      calc T⁻¹ * Real.sqrt T = (Real.sqrt T ^ 2)⁻¹ * Real.sqrt T := by rw [Real.sq_sqrt hT.le]
        _ = 1 / Real.sqrt T := by field_simp [hs.ne']
    calc T⁻¹ * ∫ s in Set.Ioo 0 T, ‖(bochnerW1pValue U : ℝ → X) s‖
        ≤ T⁻¹ * (Real.sqrt T * ‖bochnerW1pValue U‖) := by gcongr
      _ = (1 / Real.sqrt T) * ‖bochnerW1pValue U‖ := by rw [← mul_assoc, hTsqrt]
  have h2 : ∫ s in Set.Ioo 0 T, ‖(bochnerW1pDeriv U : ℝ → X) s‖ ≤
      Real.sqrt T * ‖bochnerW1pDeriv U‖ := by
    have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm (bochnerW1pDeriv U)
    rwa [hmeas] at hL1
  exact hbd.trans (add_le_add h1 h2)

/-- Continuous linear representative map `BochnerW1p T 2 X →L[ℝ] C([0, T], X)`. -/
def bochnerRepL (hT : 0 < T) : BochnerW1p T 2 X →L[ℝ] C(Set.Icc (0 : ℝ) T, X) :=
  (bochnerRepₗ hT).mkContinuous
    (max (1 / Real.sqrt T) (Real.sqrt T) * (1 + 1)) fun U ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro t
      have hv : ‖bochnerW1pValue U‖ ≤ ‖U‖ := by
        rw [bochnerW1pValue_def]
        exact TauCeti.WeakDerivStep.norm_prev_le _ U
      have hd : ‖bochnerW1pDeriv U‖ ≤ ‖U‖ := by
        rw [bochnerW1pDeriv_def]
        have h1 : ‖((ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL 2
            (volume.restrict (Set.Ioo (0 : ℝ) T))) (TauCeti.WeakDerivStep.weakFDeriv _ U)‖ ≤
            ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL 2
              (volume.restrict (Set.Ioo (0 : ℝ) T))‖ *
                ‖TauCeti.WeakDerivStep.weakFDeriv _ U‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h2 : ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL 2
            (volume.restrict (Set.Ioo (0 : ℝ) T))‖ ≤ 1 := by
          refine ((ContinuousLinearMap.apply ℝ X (1 : ℝ)).norm_compLpL_le).trans ?_
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
          simpa using f.le_opNorm 1
        have h3 : ‖TauCeti.WeakDerivStep.weakFDeriv
            (mu := volume) (Omega := (⟨Set.Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ)) (p := 2)
            (ContinuousLinearMap.id ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T)))) U‖ ≤ ‖U‖ :=
          TauCeti.WeakDerivStep.norm_weakFDeriv_le _ U
        calc ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL 2
              (volume.restrict (Set.Ioo (0 : ℝ) T)) (TauCeti.WeakDerivStep.weakFDeriv _ U)‖
            ≤ ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL 2
                (volume.restrict (Set.Ioo (0 : ℝ) T))‖ *
                  ‖TauCeti.WeakDerivStep.weakFDeriv _ U‖ := h1
          _ ≤ 1 * ‖U‖ := mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
          _ = ‖U‖ := one_mul _
      calc ‖bochnerRepₗ hT U t‖
          = ‖bochnerRep hT U t‖ := rfl
        _ ≤ (1 / Real.sqrt T) * ‖bochnerW1pValue U‖ + Real.sqrt T * ‖bochnerW1pDeriv U‖ :=
            norm_bochnerRep_apply_le hT U t
        _ ≤ max (1 / Real.sqrt T) (Real.sqrt T) * ‖U‖ +
              max (1 / Real.sqrt T) (Real.sqrt T) * ‖U‖ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = max (1 / Real.sqrt T) (Real.sqrt T) * (1 + 1) * ‖U‖ := by ring

@[simp]
theorem bochnerRepL_apply (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerRepL hT U = bochnerRep hT U := by
  rw [bochnerRepL, LinearMap.mkContinuous_apply, bochnerRep]

theorem bochnerRep_sub_bochnerRep_eq_integral (hT : 0 < T) (U : BochnerW1p T 2 X)
    (s t : Set.Icc (0 : ℝ) T) :
    bochnerRep hT U t - bochnerRep hT U s =
      ∫ r in (s : ℝ)..(t : ℝ), (bochnerW1pDeriv U : ℝ → X) r := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hu' : IntegrableOn (bochnerW1pDeriv U : ℝ → X) (Set.Ioo 0 T) :=
    (Lp.memLp (bochnerW1pDeriv U)).integrable (by norm_num)
  have hid := (hasWeakLineDerivOn_bochnerW1p U).integral_eq_sub hu'
    ((bochnerRep hT U).continuous.comp continuous_projIcc).continuousOn
    (bochnerRep_ae_eq hT U) s.property t.property
  dsimp only [Function.comp_apply] at hid
  rw [projIcc_of_mem hT.le s.property, projIcc_of_mem hT.le t.property] at hid
  exact hid.symm

private theorem bochnerW1p_clm_weakDeriv (T : ℝ) (L : X →L[ℝ] Y) (U : BochnerW1p T 2 X) :
    TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp Y 2 (volume.restrict (Set.Ioo (0 : ℝ) T))))
        (L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pValue U)))
      (((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL 2
        (volume.restrict (Set.Ioo (0 : ℝ) T))) (TauCeti.WeakDerivStep.weakFDeriv _ U)) := by
  have hbase := (TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev _ U).clm_comp L
  refine (hbase.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [L.coeFn_compLpL (bochnerW1pValue U)] with t ht
    rw [bochnerW1pValue_def] at ht ⊢
    exact ht.symm
  · filter_upwards [(ContinuousLinearMap.compL ℝ ℝ X Y L).coeFn_compLpL
      (TauCeti.WeakDerivStep.weakFDeriv _ U)] with t ht
    exact ht.symm

private def bochnerW1pMapFun (T : ℝ) (L : X →L[ℝ] Y) (U : BochnerW1p T 2 X) :
    BochnerW1p T 2 Y :=
  bochnerW1pMk
    (L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pValue U))
    (((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL 2
      (volume.restrict (Set.Ioo (0 : ℝ) T))) (TauCeti.WeakDerivStep.weakFDeriv _ U))
    (bochnerW1p_clm_weakDeriv T L U)

private def bochnerW1pMapₗ (T : ℝ) (L : X →L[ℝ] Y) :
    BochnerW1p T 2 X →ₗ[ℝ] BochnerW1p T 2 Y where
  toFun := bochnerW1pMapFun T L
  map_add' U V := by
    apply TauCeti.WeakDerivStep.ext
    simp only [← bochnerW1pValue_def]
    rw [bochnerW1pValue_add]
    simp only [bochnerW1pMapFun, bochnerW1pValue_mk, bochnerW1pValue_add, map_add]
  map_smul' c U := by
    apply TauCeti.WeakDerivStep.ext
    simp only [RingHom.id_apply, ← bochnerW1pValue_def]
    rw [bochnerW1pValue_smul]
    simp only [bochnerW1pMapFun, bochnerW1pValue_mk, bochnerW1pValue_smul, map_smul]

/-- Post-composition of `BochnerW1p T 2 X` with a continuous linear map `L : X →L[ℝ] Y`. -/
def bochnerW1pMapL (T : ℝ) (L : X →L[ℝ] Y) : BochnerW1p T 2 X →L[ℝ] BochnerW1p T 2 Y :=
  let DL : Lp (ℝ →L[ℝ] X) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) →L[ℝ]
      Lp (ℝ →L[ℝ] Y) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    (ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))
  (bochnerW1pMapₗ T L).mkContinuous
    (‖L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))‖ + ‖DL‖) fun U ↦ by
      have hnorm := norm_bochnerW1pMk_le
        (L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pValue U))
        (DL (TauCeti.WeakDerivStep.weakFDeriv _ U))
        (bochnerW1p_clm_weakDeriv T L U)
      have h1 : ‖L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pValue U)‖ ≤
          ‖L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))‖ * ‖U‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (by
            rw [bochnerW1pValue_def]
            exact TauCeti.WeakDerivStep.norm_prev_le _ U) (norm_nonneg _))
      have h2 : ‖DL (TauCeti.WeakDerivStep.weakFDeriv _ U)‖ ≤ ‖DL‖ * ‖U‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (TauCeti.WeakDerivStep.norm_weakFDeriv_le _ U)
            (norm_nonneg _))
      calc ‖bochnerW1pMapₗ T L U‖
          = ‖bochnerW1pMapFun T L U‖ := rfl
        _ ≤ ‖L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pValue U)‖ +
              ‖DL (TauCeti.WeakDerivStep.weakFDeriv _ U)‖ := hnorm
        _ ≤ ‖L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))‖ * ‖U‖ + ‖DL‖ * ‖U‖ :=
            add_le_add h1 h2
        _ = (‖L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T))‖ + ‖DL‖) * ‖U‖ := by ring

@[simp]
theorem bochnerW1pValue_mapL (T : ℝ) (L : X →L[ℝ] Y) (U : BochnerW1p T 2 X) :
    bochnerW1pValue (bochnerW1pMapL T L U) =
      L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pValue U) := by
  change bochnerW1pValue (bochnerW1pMapFun T L U) = _
  rw [bochnerW1pMapFun, bochnerW1pValue_mk]

@[simp]
theorem bochnerW1pDeriv_mapL (T : ℝ) (L : X →L[ℝ] Y) (U : BochnerW1p T 2 X) :
    bochnerW1pDeriv (bochnerW1pMapL T L U) =
      L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pDeriv U) := by
  apply Lp.ext
  have h1 := (hasWeakLineDerivOn_bochnerW1p U).clm_comp L
  have h2 := hasWeakLineDerivOn_bochnerW1p (bochnerW1pMapL T L U)
  have h1' : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (bochnerW1pValue (bochnerW1pMapL T L U) : ℝ → Y)
      (L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (bochnerW1pDeriv U) : ℝ → Y) 1 := by
    refine (h1.congr_ae ?_).congr_ae_deriv ?_
    · rw [bochnerW1pValue_mapL]
      exact (L.coeFn_compLpL (bochnerW1pValue U)).symm
    · exact (L.coeFn_compLpL (bochnerW1pDeriv U)).symm
  exact h2.ae_eq h1'

@[simp]
theorem bochnerRep_mapL (hT : 0 < T) (L : X →L[ℝ] Y) (U : BochnerW1p T 2 X)
    (t : Set.Icc (0 : ℝ) T) :
    bochnerRep hT (bochnerW1pMapL T L U) t = L (bochnerRep hT U t) := by
  let w : C(Set.Icc (0 : ℝ) T, Y) :=
    ⟨fun s ↦ L (bochnerRep hT U s), L.continuous.comp (bochnerRep hT U).continuous⟩
  have hcont : bochnerRep hT (bochnerW1pMapL T L U) = w := by
    rw [bochnerRep_eq_iff, bochnerW1pValue_mapL]
    filter_upwards [L.coeFn_compLpL (bochnerW1pValue U), bochnerRep_ae_eq hT U] with s hs1 hs2
    rw [hs1, hs2]
    rfl
  rw [hcont]
  rfl

end BochnerW1pAPI

section LpMulSmooth

variable {T : ℝ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem contDiff_memLp_top_Ioo (T : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f ⊤ (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
  rcases le_or_gt T 0 with hT0 | _hTpos
  · have hzero : volume.restrict (Set.Ioo (0 : ℝ) T) = 0 := by
      simp [Set.Ioo_eq_empty_of_le hT0]
    simp [hzero]
  · exact hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self ⊤

/-- Scalar time-multiplication on $L^2(0, T; X)$ by a smooth scalar function $\eta$. -/
def lpMulSmooth (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (v : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  ((contDiff_memLp_top_Ioo T hη.continuous).smul (Lp.memLp v)).toLp
    (fun t ↦ η t • (v : ℝ → X) t)

theorem lpMulSmooth_ae (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (v : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    (lpMulSmooth T hη v : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ η t • (v : ℝ → X) t :=
  MemLp.coeFn_toLp _

theorem lpMulSmooth_compLpL (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (L : X →L[ℝ] Y) (v : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) (lpMulSmooth T hη v) =
      lpMulSmooth T hη (L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (lpMulSmooth T hη v), lpMulSmooth_ae T hη v,
    lpMulSmooth_ae T hη (L.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) v),
    L.coeFn_compLpL v] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

@[simp]
theorem lpMulSmooth_zero (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    lpMulSmooth T hη (0 : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) = 0 := by
  apply Lp.ext
  filter_upwards [lpMulSmooth_ae T hη (0 : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))),
    Lp.coeFn_zero X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))] with t h1 h2
  rw [h1, h2, Pi.zero_apply, smul_zero]

@[simp]
theorem lpMulSmooth_add (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u v : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    lpMulSmooth T hη (u + v) = lpMulSmooth T hη u + lpMulSmooth T hη v := by
  apply Lp.ext
  filter_upwards [lpMulSmooth_ae T hη (u + v), lpMulSmooth_ae T hη u, lpMulSmooth_ae T hη v,
    Lp.coeFn_add u v, Lp.coeFn_add (lpMulSmooth T hη u) (lpMulSmooth T hη v)]
    with t hsum hu hv huv hlhs
  rw [hsum, huv, Pi.add_apply, smul_add, hlhs, Pi.add_apply, hu, hv]

@[simp]
theorem lpMulSmooth_sub (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (u v : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    lpMulSmooth T hη (u - v) = lpMulSmooth T hη u - lpMulSmooth T hη v := by
  apply Lp.ext
  filter_upwards [lpMulSmooth_ae T hη (u - v), lpMulSmooth_ae T hη u, lpMulSmooth_ae T hη v,
    Lp.coeFn_sub u v, Lp.coeFn_sub (lpMulSmooth T hη u) (lpMulSmooth T hη v)]
    with t hsub hu hv huv hlhs
  rw [hsub, huv, Pi.sub_apply, smul_sub, hlhs, Pi.sub_apply, hu, hv]

@[simp]
theorem lpMulSmooth_smul (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (c : ℝ) (v : Lp X 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    lpMulSmooth T hη (c • v) = c • lpMulSmooth T hη v := by
  apply Lp.ext
  filter_upwards [lpMulSmooth_ae T hη (c • v), lpMulSmooth_ae T hη v,
    Lp.coeFn_smul c v, Lp.coeFn_smul c (lpMulSmooth T hη v)] with t hsm hv hcv hlhs
  rw [hsm, hcv, Pi.smul_apply, smul_comm, hlhs, Pi.smul_apply, hv]

end LpMulSmooth

section BochnerW1pTimeOps

open TauCeti.PDE

variable {T : ℝ} {X Y H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem memLp_mulSmoothDeriv (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U : BochnerW1p T 2 X) :
    MemLp (fun t ↦ deriv η t • (bochnerW1pValue U : ℝ → X) t +
        η t • (bochnerW1pDeriv U : ℝ → X) t) 2 (volume.restrict (Set.Ioo 0 T)) :=
  ((contDiff_memLp_top_Ioo T (hη.continuous_deriv (by simp))).smul
    (Lp.memLp (bochnerW1pValue U))).add
    ((contDiff_memLp_top_Ioo T hη.continuous).smul (Lp.memLp (bochnerW1pDeriv U)))

private theorem hasWeakLineDerivOn_mulSmooth (T : ℝ) {η : ℝ → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (U : BochnerW1p T 2 X) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ η t • (bochnerW1pValue U : ℝ → X) t)
      (fun t ↦ deriv η t • (bochnerW1pValue U : ℝ → X) t +
        η t • (bochnerW1pDeriv U : ℝ → X) t) 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hu_mem : MemLp (fun t ↦ η t • (bochnerW1pValue U : ℝ → X) t) 2
      (volume.restrict (Set.Ioo 0 T)) :=
    (contDiff_memLp_top_Ioo T hη.continuous).smul (Lp.memLp (bochnerW1pValue U))
  have hd_mem := memLp_mulSmoothDeriv T hη U
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance,
    IntegrableOn.locallyIntegrableOn (hu_mem.integrable (by norm_num)),
    IntegrableOn.locallyIntegrableOn (hd_mem.integrable (by norm_num)), fun φ ↦ ?_⟩
  let ΩT : Opens ℝ := ⟨Set.Ioo (0 : ℝ) T, isOpen_Ioo⟩
  let ψ : 𝓓(ΩT, ℝ) := ⟨fun t ↦ η t * (φ : ℝ → ℝ) t, hη.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have hU := (hasWeakLineDerivOn_bochnerW1p U).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hline : ∀ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 =
      deriv η t * (φ : ℝ → ℝ) t + η t * lineDeriv ℝ (φ : ℝ → ℝ) t 1 := fun t ↦ by
    have h1 : HasDerivAt (ψ : ℝ → ℝ)
        (deriv η t * (φ : ℝ → ℝ) t + η t * deriv (φ : ℝ → ℝ) t) t :=
      ((hη.differentiable (by simp)) t).hasDerivAt.mul
        ((φ.contDiff.differentiable (by simp)) t).hasDerivAt
    have h2 : HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) t) t :=
      ((φ.contDiff.differentiable (by simp)) t).hasDerivAt
    have hl1 := (h1.hasFDerivAt.hasLineDerivAt 1).lineDeriv
    have hl2 := (h2.hasFDerivAt.hasLineDerivAt 1).lineDeriv
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hl1 hl2
    rw [hl1, hl2]
  have hloc_u : LocallyIntegrableOn (bochnerW1pValue U : ℝ → X) ΩT volume :=
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn
  have hloc_d : LocallyIntegrableOn (bochnerW1pDeriv U : ℝ → X) ΩT volume :=
    (hasWeakLineDerivOn_bochnerW1p U).locallyIntegrableOn_deriv
  let φ' : 𝓓(ΩT, ℝ) := _root_.TestFunction.lineDerivCLM (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) ℝ 1 φ
  have hφ' : ∀ t, (φ' : ℝ → ℝ) t = lineDeriv ℝ (φ : ℝ → ℝ) t 1 := fun t ↦
    _root_.TestFunction.lineDerivCLM_apply_of_le (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) le_top
      (𝕜 := ℝ) (v := (1 : ℝ)) (f := φ) (x := t)
  have hi1 : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 •
      (η t • (bochnerW1pValue U : ℝ → X) t)) volume := by
    have hsmul : LocallyIntegrableOn (fun t ↦ η t • (bochnerW1pValue U : ℝ → X) t)
        ΩT volume :=
      hloc_u.continuousOn_smul_of_isOpen isOpen_Ioo hη.continuous.continuousOn
    simpa only [hφ'] using
      hsmul.integrable_smul_left_of_hasCompactSupport φ'.continuous φ'.hasCompactSupport
        φ'.tsupport_subset
  have hi2 : Integrable (fun t ↦ (deriv η t * (φ : ℝ → ℝ) t) •
      (bochnerW1pValue U : ℝ → X) t) volume := by
    have hts : tsupport (fun t ↦ deriv η t * (φ : ℝ → ℝ) t) ⊆ ΩT :=
      tsupport_mul_subset_right.trans φ.tsupport_subset
    exact hloc_u.integrable_smul_left_of_hasCompactSupport
      ((hη.continuous_deriv (by simp)).mul φ.continuous)
      φ.hasCompactSupport.mul_left hts
  have hi3 : Integrable (fun t ↦ (φ : ℝ → ℝ) t •
      (deriv η t • (bochnerW1pValue U : ℝ → X) t)) volume := by
    refine hi2.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_smul, mul_comm (deriv η t) ((φ : ℝ → ℝ) t)]
  have hi4 : Integrable (fun t ↦ (φ : ℝ → ℝ) t •
      (η t • (bochnerW1pDeriv U : ℝ → X) t)) volume := by
    have hint := hloc_d.integrable_smul_left_of_hasCompactSupport ψ.continuous
      ψ.hasCompactSupport ψ.tsupport_subset
    refine hint.congr (Eventually.of_forall fun t ↦ ?_)
    change (η t * (φ : ℝ → ℝ) t) • (bochnerW1pDeriv U : ℝ → X) t = _
    rw [mul_comm, ← smul_smul]
  have hlhs : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 •
      (η t • (bochnerW1pValue U : ℝ → X) t) =
      (∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • (bochnerW1pValue U : ℝ → X) t) -
        ∫ t, (φ : ℝ → ℝ) t • (deriv η t • (bochnerW1pValue U : ℝ → X) t) := by
    have heq_f : (fun t ↦ lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • (bochnerW1pValue U : ℝ → X) t) =
        fun t ↦ (deriv η t * (φ : ℝ → ℝ) t) • (bochnerW1pValue U : ℝ → X) t +
          lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (η t • (bochnerW1pValue U : ℝ → X) t) := by
      ext t
      rw [hline t, add_smul, smul_smul, mul_comm (η t)]
    rw [heq_f, MeasureTheory.integral_add hi2 hi1]
    have heq_i3 : ∫ t, (φ : ℝ → ℝ) t • (deriv η t • (bochnerW1pValue U : ℝ → X) t) =
        ∫ t, (deriv η t * (φ : ℝ → ℝ) t) • (bochnerW1pValue U : ℝ → X) t := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [smul_smul, mul_comm]
    rw [heq_i3]
    abel
  have hrhs : -∫ t, (φ : ℝ → ℝ) t • (deriv η t • (bochnerW1pValue U : ℝ → X) t +
      η t • (bochnerW1pDeriv U : ℝ → X) t) =
      (-∫ t, (ψ : ℝ → ℝ) t • (bochnerW1pDeriv U : ℝ → X) t) -
        ∫ t, (φ : ℝ → ℝ) t • (deriv η t • (bochnerW1pValue U : ℝ → X) t) := by
    have heq_s : (fun t ↦ (φ : ℝ → ℝ) t • (deriv η t • (bochnerW1pValue U : ℝ → X) t +
        η t • (bochnerW1pDeriv U : ℝ → X) t)) =
        fun t ↦ (φ : ℝ → ℝ) t • (deriv η t • (bochnerW1pValue U : ℝ → X) t) +
          (φ : ℝ → ℝ) t • (η t • (bochnerW1pDeriv U : ℝ → X) t) := by
      ext t
      rw [smul_add]
    rw [heq_s, MeasureTheory.integral_add hi3 hi4]
    have heq_i4 : ∫ t, (ψ : ℝ → ℝ) t • (bochnerW1pDeriv U : ℝ → X) t =
        ∫ t, (φ : ℝ → ℝ) t • (η t • (bochnerW1pDeriv U : ℝ → X) t) := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      change (η t * (φ : ℝ → ℝ) t) • (bochnerW1pDeriv U : ℝ → X) t = _
      rw [mul_comm, ← smul_smul]
    rw [heq_i4]
    abel
  rw [hlhs, hrhs, hU]

/-- Multiplication of `U : BochnerW1p T 2 X` by a smooth time scalar `η : ℝ → ℝ`. -/
def bochnerW1pMulSmooth (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U : BochnerW1p T 2 X) : BochnerW1p T 2 X :=
  let μT : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) T)
  let hu_lp := lpMulSmooth T hη (bochnerW1pValue U)
  let hd_fun : ℝ → X :=
    fun t ↦ deriv η t • (bochnerW1pValue U : ℝ → X) t + η t • (bochnerW1pDeriv U : ℝ → X) t
  let hd_mem := memLp_mulSmoothDeriv T hη U
  let lift : Lp X 2 μT → Lp (ℝ →L[ℝ] X) 2 μT := fun d ↦
    (ContinuousLinearMap.toSpanSingletonLIE ℝ X).toLinearIsometry.toContinuousLinearMap.compLp d
  let d_lp : Lp X 2 μT := hd_mem.toLp hd_fun
  let D_lp : Lp (ℝ →L[ℝ] X) 2 μT := lift d_lp
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (hu_lp : ℝ → X) hd_fun 1 :=
    (hasWeakLineDerivOn_mulSmooth T hη U).congr_ae (lpMulSmooth_ae T hη (bochnerW1pValue U)).symm
  bochnerW1pMk hu_lp D_lp (by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hweakv := hweak.smul_direction v
    simp only [smul_eq_mul, mul_one] at hweakv
    refine hweakv.congr_ae_deriv ?_
    have hlift : (D_lp : ℝ → ℝ →L[ℝ] X) =ᵐ[μT] fun t ↦
        ContinuousLinearMap.toSpanSingleton ℝ ((d_lp : ℝ → X) t) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ X).toLinearIsometry.toContinuousLinearMap
        |>.coeFn_compLp d_lp
    filter_upwards [hlift, hd_mem.coeFn_toLp] with t ht1 ht2
    change (v • hd_fun t) = (D_lp t) v
    rw [ht1, ContinuousLinearMap.toSpanSingleton_apply, ht2])

@[simp]
theorem bochnerW1pValue_mulSmooth (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U : BochnerW1p T 2 X) :
    bochnerW1pValue (bochnerW1pMulSmooth T hη U) = lpMulSmooth T hη (bochnerW1pValue U) := by
  change bochnerW1pValue (bochnerW1pMk _ _ _) = _
  rw [bochnerW1pValue_mk]

theorem bochnerW1pValue_mulSmooth_ae (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U : BochnerW1p T 2 X) :
    (bochnerW1pValue (bochnerW1pMulSmooth T hη U) : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ η t • (bochnerW1pValue U : ℝ → X) t := by
  rw [bochnerW1pValue_mulSmooth]
  exact lpMulSmooth_ae T hη (bochnerW1pValue U)

theorem bochnerW1pDeriv_mulSmooth_ae (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U : BochnerW1p T 2 X) :
    (bochnerW1pDeriv (bochnerW1pMulSmooth T hη U) : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ deriv η t • (bochnerW1pValue U : ℝ → X) t + η t • (bochnerW1pDeriv U : ℝ → X) t :=
  (hasWeakLineDerivOn_bochnerW1p (bochnerW1pMulSmooth T hη U)).ae_eq
    ((hasWeakLineDerivOn_mulSmooth T hη U).congr_ae (bochnerW1pValue_mulSmooth_ae T hη U).symm)

@[simp]
theorem bochnerRep_mulSmooth (hT : 0 < T) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U : BochnerW1p T 2 X) (t : Set.Icc (0 : ℝ) T) :
    bochnerRep hT (bochnerW1pMulSmooth T hη U) t = η t.1 • bochnerRep hT U t := by
  let w : C(Set.Icc (0 : ℝ) T, X) :=
    ⟨fun s ↦ η s.1 • bochnerRep hT U s,
      (hη.continuous.comp continuous_subtype_val).smul (bochnerRep hT U).continuous⟩
  have hcont : bochnerRep hT (bochnerW1pMulSmooth T hη U) = w := by
    rw [bochnerRep_eq_iff]
    filter_upwards [bochnerW1pValue_mulSmooth_ae T hη U, bochnerRep_ae_eq hT U,
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hmem
    rw [hs1, hs2]
    change η s • bochnerRep hT U (projIcc 0 T hT.le s) =
      η (projIcc 0 T hT.le s).1 • bochnerRep hT U (projIcc 0 T hT.le s)
    rw [projIcc_of_mem hT.le (Set.Ioo_subset_Icc_self hmem)]
  rw [hcont]
  rfl

@[simp]
theorem bochnerW1pMulSmooth_add (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U V : BochnerW1p T 2 X) :
    bochnerW1pMulSmooth T hη (U + V) = bochnerW1pMulSmooth T hη U + bochnerW1pMulSmooth T hη V := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_add]
  apply Lp.ext
  filter_upwards [bochnerW1pValue_mulSmooth_ae T hη (U + V),
    bochnerW1pValue_mulSmooth_ae T hη U, bochnerW1pValue_mulSmooth_ae T hη V,
    Lp.coeFn_add (bochnerW1pValue (bochnerW1pMulSmooth T hη U))
      (bochnerW1pValue (bochnerW1pMulSmooth T hη V)),
    Lp.coeFn_add (bochnerW1pValue U) (bochnerW1pValue V)] with t hsum hu hv hadd haddUV
  rw [hsum, bochnerW1pValue_add, hadd, Pi.add_apply, hu, hv, haddUV, Pi.add_apply, smul_add]

@[simp]
theorem bochnerW1pMulSmooth_sub (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (U V : BochnerW1p T 2 X) :
    bochnerW1pMulSmooth T hη (U - V) = bochnerW1pMulSmooth T hη U - bochnerW1pMulSmooth T hη V := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_sub]
  apply Lp.ext
  filter_upwards [bochnerW1pValue_mulSmooth_ae T hη (U - V),
    bochnerW1pValue_mulSmooth_ae T hη U, bochnerW1pValue_mulSmooth_ae T hη V,
    Lp.coeFn_sub (bochnerW1pValue (bochnerW1pMulSmooth T hη U))
      (bochnerW1pValue (bochnerW1pMulSmooth T hη V)),
    Lp.coeFn_sub (bochnerW1pValue U) (bochnerW1pValue V)] with t hsub hu hv hsubL hsubUV
  rw [hsub, bochnerW1pValue_sub, hsubL, Pi.sub_apply, hu, hv, hsubUV, Pi.sub_apply, smul_sub]

@[simp]
theorem bochnerW1pMulSmooth_smul (T : ℝ) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (c : ℝ) (U : BochnerW1p T 2 X) :
    bochnerW1pMulSmooth T hη (c • U) = c • bochnerW1pMulSmooth T hη U := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_smul]
  apply Lp.ext
  filter_upwards [bochnerW1pValue_mulSmooth_ae T hη (c • U),
    bochnerW1pValue_mulSmooth_ae T hη U,
    Lp.coeFn_smul c (bochnerW1pValue (bochnerW1pMulSmooth T hη U)),
    Lp.coeFn_smul c (bochnerW1pValue U)] with t hs hu hsm hsmU
  rw [hs, bochnerW1pValue_smul, hsm, Pi.smul_apply, hu, hsmU, Pi.smul_apply, smul_comm]

theorem measurePreserving_sub_left_Ioo (T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ T - t)
      (volume.restrict (Set.Ioo 0 T)) (volume.restrict (Set.Ioo 0 T)) := by
  have hpre : (fun t : ℝ ↦ T - t) ⁻¹' Set.Ioo 0 T = Set.Ioo 0 T := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo, sub_pos, sub_lt_self_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
    (s := Set.Ioo (0 : ℝ) T) measurableSet_Ioo
  rwa [hpre] at hmp

private theorem hasWeakLineDerivOn_timeRev (hT : 0 < T) (U : BochnerW1p T 2 X) :
    let valRev := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
      (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pValue U)
    let derivRev := -(MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
      (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pDeriv U))
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (valRev : ℝ → X) (derivRev : ℝ → X) 1 := by
  intro valRev derivRev
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hu' : LocallyIntegrableOn (derivRev : ℝ → X) (Set.Ioo 0 T) :=
    IntegrableOn.locallyIntegrableOn ((Lp.memLp derivRev).integrable (by norm_num))
  have hmid : T / 2 ∈ Set.Ioo (0 : ℝ) T := ⟨by linarith, by linarith⟩
  rw [TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hu' hmid]
  refine ⟨bochnerRep hT U ⟨T / 2, Set.Ioo_subset_Icc_self hmid⟩, ?_⟩
  have hmp := (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving
  have hrep_rev := hmp.ae (bochnerRep_ae_eq hT U)
  have hd_rev : (derivRev : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ -((bochnerW1pDeriv U : ℝ → X) (T - t)) := by
    have h1 := Lp.coeFn_neg
      (MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pDeriv U))
    have h2 : (MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pDeriv U) : ℝ → X)
        =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ (bochnerW1pDeriv U : ℝ → X) (T - t) :=
      MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, Pi.neg_apply, ht2]
  have hval_rev : (valRev : ℝ → X) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ (bochnerW1pValue U : ℝ → X) (T - t) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
  filter_upwards [hval_rev, hrep_rev, ae_restrict_mem measurableSet_Ioo] with t hv hr hmem
  have hTmem_oo : T - t ∈ Set.Ioo (0 : ℝ) T := ⟨sub_pos.mpr hmem.2, sub_lt_self T hmem.1⟩
  have hTmem : T - t ∈ Set.Icc (0 : ℝ) T := Set.Ioo_subset_Icc_self hTmem_oo
  have hftc := bochnerRep_sub_bochnerRep_eq_integral hT U
    ⟨T / 2, Set.Ioo_subset_Icc_self hmid⟩ ⟨T - t, hTmem⟩
  have heq_int : ∫ r in (T / 2)..t, (derivRev : ℝ → X) r =
      ∫ r in (T / 2)..t, -((bochnerW1pDeriv U : ℝ → X) (T - r)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsub_uIoc : Set.uIoc (T / 2) t ⊆ Set.Ioo 0 T :=
      Set.uIoc_subset_uIcc.trans (Set.ordConnected_Ioo.uIcc_subset hmid hmem)
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hd_rev] with r hr_ae hr_mem
    exact hr_ae (hsub_uIoc hr_mem)
  have hcomp : ∫ r in (T / 2)..t, -((bochnerW1pDeriv U : ℝ → X) (T - r)) =
      ∫ s in (T / 2)..(T - t), (bochnerW1pDeriv U : ℝ → X) s := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun s ↦ (bochnerW1pDeriv U : ℝ → X) s) T,
      show T - T / 2 = T / 2 by ring, intervalIntegral.integral_symm, neg_neg]
  have hrep_t : (valRev : ℝ → X) t = bochnerRep hT U ⟨T - t, hTmem⟩ := by
    rw [hv, hr, projIcc_of_mem hT.le hTmem]
  rw [hrep_t, heq_int, hcomp, ← hftc]
  abel

/-- Time-reversal $t \mapsto U(T - t)$ on `BochnerW1p T 2 X`. -/
def bochnerW1pTimeRev (hT : 0 < T) (U : BochnerW1p T 2 X) : BochnerW1p T 2 X :=
  let valRev := MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
    (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pValue U)
  let derivRev := -(MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
    (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pDeriv U))
  let D_lp : Lp (ℝ →L[ℝ] X) 2 (volume.restrict (Set.Ioo 0 T)) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ X).toLinearIsometry.toContinuousLinearMap.compLp
      derivRev
  bochnerW1pMk valRev D_lp (by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := (hasWeakLineDerivOn_timeRev hT U).smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine hv.congr_ae_deriv ?_
    have hlift : (D_lp : ℝ → ℝ →L[ℝ] X) =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦
        ContinuousLinearMap.toSpanSingleton ℝ ((derivRev : ℝ → X) t) :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ X).toLinearIsometry.toContinuousLinearMap
        |>.coeFn_compLp derivRev
    filter_upwards [hlift] with t ht
    change v • (derivRev : ℝ → X) t = (D_lp t) v
    rw [ht, ContinuousLinearMap.toSpanSingleton_apply])

@[simp]
theorem bochnerW1pValue_timeRev (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerW1pValue (bochnerW1pTimeRev hT U) =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pValue U) := by
  change bochnerW1pValue (bochnerW1pMk _ _ _) = _
  rw [bochnerW1pValue_mk]

@[simp]
theorem bochnerW1pDeriv_timeRev (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerW1pDeriv (bochnerW1pTimeRev hT U) =
      -(MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pDeriv U)) :=
  Lp.ext ((hasWeakLineDerivOn_bochnerW1p (bochnerW1pTimeRev hT U)).ae_eq
    ((hasWeakLineDerivOn_timeRev hT U).congr_ae (by rw [bochnerW1pValue_timeRev])))

@[simp]
theorem bochnerRep_timeRev (hT : 0 < T) (U : BochnerW1p T 2 X) (t : Set.Icc (0 : ℝ) T) :
    bochnerRep hT (bochnerW1pTimeRev hT U) t =
      bochnerRep hT U ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩ := by
  let w : C(Set.Icc (0 : ℝ) T, X) :=
    ⟨fun s ↦ bochnerRep hT U ⟨T - s.1, sub_nonneg.mpr s.2.2, sub_le_self T s.2.1⟩,
      (bochnerRep hT U).continuous.comp
        (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _)⟩
  have hcont : bochnerRep hT (bochnerW1pTimeRev hT U) = w := by
    rw [bochnerRep_eq_iff, bochnerW1pValue_timeRev]
    have hmp := (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving
    have hval' : ((MeasureTheory.Lp.compMeasurePreservingₗᵢ (E := X) (p := 2) (𝕜 := ℝ)
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pValue U)) : ℝ → X)
        =ᵐ[volume.restrict (Set.Ioo 0 T)] fun s ↦ (bochnerW1pValue U : ℝ → X) (T - s) :=
      MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
    filter_upwards [hval', hmp.ae (bochnerRep_ae_eq hT U),
      ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hmem
    have hs_cc := Set.Ioo_subset_Icc_self hmem
    have hTs_cc : T - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [hs1, hs2]
    change bochnerRep hT U (projIcc 0 T hT.le (T - s)) =
      bochnerRep hT U ⟨T - (projIcc 0 T hT.le s).1, _⟩
    rw [projIcc_of_mem hT.le hTs_cc, projIcc_of_mem hT.le hs_cc]
  rw [hcont]
  rfl

@[simp]
theorem bochnerW1pTimeRev_add (hT : 0 < T) (U V : BochnerW1p T 2 X) :
    bochnerW1pTimeRev hT (U + V) = bochnerW1pTimeRev hT U + bochnerW1pTimeRev hT V := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_add, bochnerW1pValue_timeRev, bochnerW1pValue_timeRev,
    bochnerW1pValue_timeRev, bochnerW1pValue_add, map_add]

@[simp]
theorem bochnerW1pTimeRev_smul (hT : 0 < T) (c : ℝ) (U : BochnerW1p T 2 X) :
    bochnerW1pTimeRev hT (c • U) = c • bochnerW1pTimeRev hT U := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_smul, bochnerW1pValue_timeRev, bochnerW1pValue_timeRev,
    bochnerW1pValue_smul, map_smul]

@[simp]
theorem bochnerW1pTimeRev_zero (hT : 0 < T) :
    bochnerW1pTimeRev hT (0 : BochnerW1p T 2 X) = 0 := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_timeRev, bochnerW1pValue_zero, map_zero]

@[simp]
theorem bochnerW1pTimeRev_neg (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerW1pTimeRev hT (-U) = -bochnerW1pTimeRev hT U := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_neg, bochnerW1pValue_timeRev, bochnerW1pValue_timeRev,
    bochnerW1pValue_neg, map_neg]

@[simp]
theorem bochnerW1pTimeRev_sub (hT : 0 < T) (U V : BochnerW1p T 2 X) :
    bochnerW1pTimeRev hT (U - V) = bochnerW1pTimeRev hT U - bochnerW1pTimeRev hT V := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_sub, bochnerW1pValue_timeRev, bochnerW1pValue_timeRev,
    bochnerW1pValue_timeRev, bochnerW1pValue_sub, map_sub]

@[simp]
theorem bochnerW1pTimeRev_timeRev (hT : 0 < T) (U : BochnerW1p T 2 X) :
    bochnerW1pTimeRev hT (bochnerW1pTimeRev hT U) = U := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_timeRev, bochnerW1pValue_timeRev]
  apply Lp.ext
  simp only [MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  have hmp := (measurePreserving_sub_left_Ioo T).quasiMeasurePreserving
  have h1 : (MeasureTheory.Lp.compMeasurePreserving
      (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T)
        (MeasureTheory.Lp.compMeasurePreserving
          (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T) (bochnerW1pValue U)) : ℝ → X)
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ (MeasureTheory.Lp.compMeasurePreserving
        (fun t ↦ T - t) (measurePreserving_sub_left_Ioo T)
          (bochnerW1pValue U) : ℝ → X) (T - t) :=
    MeasureTheory.Lp.coeFn_compMeasurePreserving _ _
  have h2 := hmp.ae (MeasureTheory.Lp.coeFn_compMeasurePreserving
    (bochnerW1pValue U) (measurePreserving_sub_left_Ioo T))
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, ht2]
  simp only [Function.comp_apply, sub_sub_cancel]

/-- Canonical embedding of Hilbert-valued `BochnerW1p T 2 H` into `EvolutionSpace id 0 T`. -/
def bochnerToEvolution (U : BochnerW1p T 2 H) :
    TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ H) 0 T :=
  let ι : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let d_dual : Lp (StrongDual ℝ H) 2 (volume.restrict (Set.Ioo 0 T)) :=
    ι.gelfandDual.compLpL 2 (volume.restrict (Set.Ioo 0 T)) (bochnerW1pDeriv U)
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((bochnerW1pValue U : ℝ → H) t))) d_dual 1 := by
    have h1 := (hasWeakLineDerivOn_bochnerW1p U).clm_comp ι.gelfandDual
    refine h1.congr_ae_deriv ?_
    exact (ι.gelfandDual.coeFn_compLpL (bochnerW1pDeriv U)).symm
  TauCeti.EvolutionSpace.mk (bochnerW1pValue U) d_dual hweak

@[simp]
theorem bochnerToEvolution_value (U : BochnerW1p T 2 H) :
    TauCeti.EvolutionSpace.value (bochnerToEvolution U) = bochnerW1pValue U :=
  TauCeti.EvolutionSpace.value_mk _ _ _

@[simp]
theorem bochnerToEvolution_timeDeriv (U : BochnerW1p T 2 H) :
    TauCeti.EvolutionSpace.timeDeriv (bochnerToEvolution U) =
      (ContinuousLinearMap.id ℝ H).gelfandDual.compLpL 2
        (volume.restrict (Set.Ioo 0 T)) (bochnerW1pDeriv U) :=
  TauCeti.EvolutionSpace.timeDeriv_mk _ _ _

@[simp]
theorem bochnerToEvolution_toContinuousMap (hT : 0 < T) (U : BochnerW1p T 2 H) :
    TauCeti.EvolutionSpace.toContinuousMap hT (bochnerToEvolution U) = bochnerRep hT U := by
  rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
  simpa only [bochnerToEvolution_value, ContinuousLinearMap.id_apply] using bochnerRep_ae_eq hT U

private theorem bochnerToEvolution_timeDeriv_value_ae (U V : BochnerW1p T 2 H) :
    (fun r ↦ TauCeti.EvolutionSpace.timeDeriv (bochnerToEvolution U) r
      (TauCeti.EvolutionSpace.value (bochnerToEvolution V) r)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun r ↦ ⟪(bochnerW1pDeriv U : ℝ → H) r, (bochnerW1pValue V : ℝ → H) r⟫_ℝ := by
  let ι : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hd : TauCeti.EvolutionSpace.timeDeriv (bochnerToEvolution U) =
      ι.gelfandDual.compLpL 2 (volume.restrict (Set.Ioo 0 T)) (bochnerW1pDeriv U) :=
    TauCeti.EvolutionSpace.timeDeriv_mk _ _ _
  have hv : TauCeti.EvolutionSpace.value (bochnerToEvolution V) = bochnerW1pValue V :=
    TauCeti.EvolutionSpace.value_mk _ _ _
  filter_upwards [hd ▸ ι.gelfandDual.coeFn_compLpL (bochnerW1pDeriv U)] with r hr
  rw [hv, hr, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply]

private theorem ae_uIoc_timeDeriv_value (U V : BochnerW1p T 2 H) (s t : Set.Icc (0 : ℝ) T) :
    ∀ᵐ r, r ∈ Set.uIoc (s : ℝ) t →
      TauCeti.EvolutionSpace.timeDeriv (bochnerToEvolution U) r
          (TauCeti.EvolutionSpace.value (bochnerToEvolution V) r) =
        ⟪(bochnerW1pDeriv U : ℝ → H) r, (bochnerW1pValue V : ℝ → H) r⟫_ℝ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (bochnerToEvolution_timeDeriv_value_ae U V),
    volume.ae_ne 0, volume.ae_ne T] with r hr hr0 hrT hmem
  have hcc := Set.ordConnected_Icc.uIcc_subset s.property t.property (Set.uIoc_subset_uIcc hmem)
  exact hr ⟨lt_of_le_of_ne hcc.1 hr0.symm, lt_of_le_of_ne hcc.2 hrT⟩

theorem bochnerRep_inner_sub_bochnerRep_inner (hT : 0 < T) (U V : BochnerW1p T 2 H)
    (s t : Set.Icc (0 : ℝ) T) :
    ⟪bochnerRep hT U t, bochnerRep hT V t⟫_ℝ - ⟪bochnerRep hT U s, bochnerRep hT V s⟫_ℝ =
      ∫ r in (s : ℝ)..(t : ℝ),
        (⟪(bochnerW1pDeriv U : ℝ → H) r, (bochnerW1pValue V : ℝ → H) r⟫_ℝ +
          ⟪(bochnerW1pDeriv V : ℝ → H) r, (bochnerW1pValue U : ℝ → H) r⟫_ℝ) := by
  have hibp := TauCeti.EvolutionSpace.integral_timeDeriv_value_eq_sub hT
    (bochnerToEvolution U) (bochnerToEvolution V) s t
  rw [bochnerToEvolution_toContinuousMap, bochnerToEvolution_toContinuousMap] at hibp
  have hi1 : ∫ r in (s : ℝ)..(t : ℝ),
      TauCeti.EvolutionSpace.timeDeriv (bochnerToEvolution U) r
        (TauCeti.EvolutionSpace.value (bochnerToEvolution V) r) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ⟪(bochnerW1pDeriv U : ℝ → H) r, (bochnerW1pValue V : ℝ → H) r⟫_ℝ :=
    intervalIntegral.integral_congr_ae (ae_uIoc_timeDeriv_value U V s t)
  have hi2 : ∫ r in (s : ℝ)..(t : ℝ),
      TauCeti.EvolutionSpace.timeDeriv (bochnerToEvolution V) r
        (TauCeti.EvolutionSpace.value (bochnerToEvolution U) r) =
      ∫ r in (s : ℝ)..(t : ℝ),
        ⟪(bochnerW1pDeriv V : ℝ → H) r, (bochnerW1pValue U : ℝ → H) r⟫_ℝ :=
    intervalIntegral.integral_congr_ae (ae_uIoc_timeDeriv_value V U s t)
  have hint1 : IntervalIntegrable
      (fun r ↦ ⟪(bochnerW1pDeriv U : ℝ → H) r, (bochnerW1pValue V : ℝ → H) r⟫_ℝ)
      volume (s : ℝ) t :=
    (TauCeti.EvolutionSpace.intervalIntegrable_timeDeriv_value
      (bochnerToEvolution U) (bochnerToEvolution V) s t).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_timeDeriv_value U V s t))
  have hint2 : IntervalIntegrable
      (fun r ↦ ⟪(bochnerW1pDeriv V : ℝ → H) r, (bochnerW1pValue U : ℝ → H) r⟫_ℝ)
      volume (s : ℝ) t :=
    (TauCeti.EvolutionSpace.intervalIntegrable_timeDeriv_value
      (bochnerToEvolution V) (bochnerToEvolution U) s t).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_timeDeriv_value V U s t))
  rw [intervalIntegral.integral_add hint1 hint2, ← hi1, ← hi2]
  linarith

theorem norm_bochnerRep_sq_sub (hT : 0 < T) (U : BochnerW1p T 2 H) (s t : Set.Icc (0 : ℝ) T) :
    ‖bochnerRep hT U t‖ ^ 2 - ‖bochnerRep hT U s‖ ^ 2 =
      2 * ∫ r in (s : ℝ)..(t : ℝ),
        ⟪(bochnerW1pDeriv U : ℝ → H) r, (bochnerW1pValue U : ℝ → H) r⟫_ℝ := by
  have hid := TauCeti.EvolutionSpace.norm_sq_sub_norm_sq_eq_integral hT
    (bochnerToEvolution U) s t
  rw [bochnerToEvolution_toContinuousMap] at hid
  rw [hid]
  congr 1
  exact intervalIntegral.integral_congr_ae (ae_uIoc_timeDeriv_value U U s t)

end BochnerW1pTimeOps

end Papers.arxiv_2603_09509
