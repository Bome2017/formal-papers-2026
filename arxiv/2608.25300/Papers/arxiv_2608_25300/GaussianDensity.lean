module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2608_25300.GaussianFeatures

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Periodic Gaussian Universal Approximation and Almost-Sure Infinite-Width Density

This module proves deterministic fixed-width universal approximation of periodized Gaussian
radial basis functions on periodic rectangular tori and cells, together with the almost-sure
infinite-width density theorem for both Euclidean and periodized Gaussian random-feature trial
spaces under full-support i.i.d. parameter sampling from `arXiv:2608.25300v1`.

## Main declarations

- **Periodic $L^2$ Representatives and Torus-Cell Isometry**:
  `periodizedGaussianTorusLp`, `measurePreserving_pi_quotient_Ioc`, `measurePreserving_sec_Ioc`,
  `torusToCellLpEquiv`, `periodizedGaussianCellLp`, `restrict_pi_Ico_eq_restrict_pi_Ioc`,
  `periodizedGaussianCellIcoLp`.
- **Deterministic Periodic Fixed-Width Universal Approximation**:
  `span_periodizedGaussianTorus_closure_eq_top`,
  `span_periodizedGaussianTorusLp_closure_eq_top`,
  `span_periodizedGaussianCellLp_closure_eq_top`,
  `span_periodizedGaussianCellIcoLp_closure_eq_top`.
- **Almost-Sure Infinite-Width Density**:
  `ae_denseRange_of_iIndepFun_isOpenPosMeasure`,
  `iUnion_ge_one_span_eq_iUnion`,
  `ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ`,
  `ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ_of_closure_open`,
  `ae_closure_iUnion_euclideanGaussianLp_eq_univ`,
  `ae_closure_iUnion_euclideanGaussianLp_eq_univ_of_closure_open`,
  `ae_closure_iUnion_periodizedGaussianTorus_eq_univ`,
  `ae_closure_iUnion_periodizedGaussianTorusLp_eq_univ`,
  `ae_closure_iUnion_periodizedGaussianCellLp_eq_univ`,
  `ae_closure_iUnion_periodizedGaussianCellIcoLp_eq_univ`.

## Source correspondence

- **Section 3.1, Eq. (3.2)**:
  `periodizedGaussianTorusLp`, `torusToCellLpEquiv`, `periodizedGaussianCellLp`,
  `periodizedGaussianCellIcoLp`.
- **Section 5, Lemma 5.2 & Appendix D**:
  `span_periodizedGaussianTorus_closure_eq_top`,
  `span_periodizedGaussianTorusLp_closure_eq_top`,
  `span_periodizedGaussianCellLp_closure_eq_top`,
  `span_periodizedGaussianCellIcoLp_closure_eq_top`,
  `ae_denseRange_of_iIndepFun_isOpenPosMeasure`,
  `iUnion_ge_one_span_eq_iUnion`,
  `ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ`,
  `ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ_of_closure_open`,
  `ae_closure_iUnion_euclideanGaussianLp_eq_univ`,
  `ae_closure_iUnion_euclideanGaussianLp_eq_univ_of_closure_open`,
  `ae_closure_iUnion_periodizedGaussianTorus_eq_univ`,
  `ae_closure_iUnion_periodizedGaussianTorusLp_eq_univ`,
  `ae_closure_iUnion_periodizedGaussianCellLp_eq_univ`,
  `ae_closure_iUnion_periodizedGaussianCellIcoLp_eq_univ`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Real Topology ENNReal RealInnerProductSpace FourierTransform
open Set Filter MeasureTheory TopologicalSpace

namespace Papers.arxiv_2608_25300

private lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-a)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      linarith [mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2) ha.le]
  exact Summable.of_nat_of_neg hnat
    (by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat)

private lemma topologicalClosure_span_eq_top_of_denseRange
    {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {L : E →L[ℝ] F} (hL : DenseRange L) {S : Set E}
    (hS : (Submodule.span ℝ S).topologicalClosure = ⊤) {T : Set F} (hT : L '' S = T) :
    (Submodule.span ℝ T).topologicalClosure = ⊤ := by
  have hmap := hL.topologicalClosure_map_submodule hS
  rw [Submodule.map_span] at hmap
  rwa [show (L.toLinearMap : E → F) '' S = T from hT] at hmap

private lemma isFiniteMeasure_restrict_of_isCompact {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private def continuousMapExtendZero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : C(Ω, ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Function.extend Subtype.val (g : Ω → ℝ) (fun _ ↦ 0)

private lemma continuousMapExtendZero_of_mem {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : C(Ω, ℝ)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    continuousMapExtendZero Ω g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply (g : Ω → ℝ) (fun _ ↦ 0) ⟨x, hx⟩

private lemma memLp_continuousMapExtendZero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (g : C(Ω, ℝ)) :
    MemLp (continuousMapExtendZero Ω g) 2 (volume.restrict Ω) := by
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  have _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isCompact hΩ
  have hmeas : Measurable (continuousMapExtendZero Ω g) :=
    (MeasurableEmbedding.subtype_coe hΩ.isClosed.measurableSet).measurable_extend
      g.continuous.measurable measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable ‖g‖ (.of_forall fun x ↦ ?_)
  classical
  by_cases hx : x ∈ Ω
  · rw [continuousMapExtendZero_of_mem Ω g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
  · rw [show continuousMapExtendZero Ω g x = 0 from
      Function.extend_apply' (g : Ω → ℝ) (fun _ ↦ 0) x fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2), norm_zero]
    exact norm_nonneg g

private def continuousToLpRestrict {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) :
    let _ := isCompact_iff_compactSpace.mp hΩ
    C(Ω, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isCompact hΩ
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_continuousMapExtendZero hΩ g).toLp (continuousMapExtendZero Ω g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
        simp [continuousMapExtendZero_of_mem Ω _ hx]
      map_smul' := fun r g ↦ by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
        simp [continuousMapExtendZero_of_mem Ω _ hx] }
    ((volume.restrict Ω Set.univ).toReal ^ (1 / 2 : ℝ)) (fun g ↦ ?_)
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp]
  have heLp : eLpNorm (continuousMapExtendZero Ω g) 2 (volume.restrict Ω) ≤
      (volume.restrict Ω Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖g‖ := by
    refine eLpNorm_le_of_ae_bound (memLp_continuousMapExtendZero hΩ g).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
    rw [continuousMapExtendZero_of_mem Ω g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
  have htop : (volume.restrict Ω Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖g‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  calc
    (eLpNorm (continuousMapExtendZero Ω g) 2 (volume.restrict Ω)).toReal
        ≤ ((volume.restrict Ω Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
            ENNReal.ofReal ‖g‖).toReal := ENNReal.toReal_mono htop heLp
    _ = (volume.restrict Ω Set.univ).toReal ^ (1 / 2 : ℝ) * ‖g‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg g), ← ENNReal.toReal_rpow]
          norm_num

private lemma continuousToLpRestrict_gaussian {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    let _ := isCompact_iff_compactSpace.mp hΩ
    continuousToLpRestrict hΩ (euclideanGaussianContinuousMap Ω c σ) =
      euclideanGaussianLp Ω hΩ c σ := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  apply Lp.ext_iff.mpr
  refine (memLp_continuousMapExtendZero hΩ (euclideanGaussianContinuousMap Ω c σ)).coeFn_toLp.trans
    (Filter.EventuallyEq.trans ?_ (coeFn_euclideanGaussianLp Ω hΩ c σ).symm)
  filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with x hx
  exact continuousMapExtendZero_of_mem Ω (euclideanGaussianContinuousMap Ω c σ) hx

/-! ### Deterministic fixed-width universal approximation (periodic) -/

private def unitGaussianCircle1D (b : ℝ) : C(UnitAddCircle, ℝ) where
  toFun := (periodizedGaussian1D_periodic 1 0 (1 / Real.sqrt (2 * Real.pi * b))).lift
  continuous_toFun := continuous_coinduced_dom.mpr (continuous_periodizedGaussian1D zero_lt_one 0 _)

private lemma unitGaussianCircle1D_coe {b : ℝ} (hb : 0 < b) (x : ℝ) :
    unitGaussianCircle1D b (x : UnitAddCircle) =
      ∑' k : ℤ, Real.exp (-Real.pi * b * (x + (k : ℝ)) ^ 2) := by
  change (periodizedGaussian1D_periodic 1 0 (1 / Real.sqrt (2 * Real.pi * b))).lift
      (x : UnitAddCircle) = _
  rw [(periodizedGaussian1D_periodic 1 0 _).lift_coe, periodizedGaussian1D_def]
  congr 1 with k; congr 1
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb0 : b ≠ 0 := hb.ne'
  field_simp; ring

private def unitGaussianCircleComplex1D (b : ℝ) (c : UnitAddCircle) : C(UnitAddCircle, ℂ) where
  toFun u := (unitGaussianCircle1D b (u - c) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp
    ((unitGaussianCircle1D b).continuous.comp (continuous_id.sub continuous_const))

private def gaussianFourierCoeff (b : ℝ) (n : ℤ) : ℝ :=
  1 / b ^ (1 / 2 : ℝ) * Real.exp (-Real.pi / b * (n : ℝ) ^ 2)

private lemma gaussianFourierCoeff_pos {b : ℝ} (hb : 0 < b) (n : ℤ) :
    0 < gaussianFourierCoeff b n := by unfold gaussianFourierCoeff; positivity

private lemma summable_gaussianFourierCoeff {b : ℝ} (hb : 0 < b) :
    Summable (gaussianFourierCoeff b) := by
  unfold gaussianFourierCoeff
  convert (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos hb)).mul_left
    (1 / b ^ (1 / 2 : ℝ)) using 2 with n
  ring_nf

private lemma summable_weighted_fourier {b : ℝ} (hb : 0 < b) (w : ℤ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    Summable (fun n : ℤ ↦
      ((gaussianFourierCoeff b n : ℂ) * w n) • (fourier n : C(UnitAddCircle, ℂ))) := by
  refine Summable.of_norm_bounded (summable_gaussianFourierCoeff hb) fun n ↦ ?_
  rw [norm_smul, Complex.norm_mul, fourier_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (gaussianFourierCoeff_pos hb n)]
  exact mul_le_of_le_one_right (gaussianFourierCoeff_pos hb n).le (hw n)

private lemma unitGaussianCircleComplex1D_poisson {b : ℝ} (hb : 0 < b) (x : ℝ) :
    unitGaussianCircleComplex1D b 0 (x : UnitAddCircle) =
      ∑' n : ℤ, (gaussianFourierCoeff b n : ℂ) * fourier n (x : UnitAddCircle) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-Real.pi * (b : ℂ) * (t : ℂ) ^ 2)
  have hre : 0 < (b : ℂ).re := by simpa using hb
  have hFf : 𝓕 f = fun t : ℝ ↦
      1 / (b : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi / (b : ℂ) * (t : ℂ) ^ 2) :=
    fourier_gaussian_pi hre
  have h1 : 0 < ((Real.pi : ℂ) * (b : ℂ)).re := by
    rw [Complex.re_ofReal_mul]; exact mul_pos Real.pi_pos hre
  have h2 : 0 < ((Real.pi : ℂ) / (b : ℂ)).re := by
    rw [show ((Real.pi : ℂ) / (b : ℂ)).re = Real.pi / b by norm_cast]
    exact div_pos Real.pi_pos hb
  have hf_bd : f =O[cocompact ℝ] (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) := by
    convert (isLittleO_exp_neg_mul_sq_cocompact h1 (-2)).isBigO using 2 with t
    dsimp [f]; congr 1; ring
  have hFf_bd : 𝓕 f =O[cocompact ℝ] (fun t : ℝ ↦ |t| ^ (-2 : ℝ)) := by
    rw [hFf]
    convert (isLittleO_exp_neg_mul_sq_cocompact h2 (-2)).isBigO.const_mul_left
      (1 / (b : ℂ) ^ (1 / 2 : ℂ)) using 2 with t
    congr 2; ring
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay (f := f) (by fun_prop)
    one_lt_two hf_bd hFf_bd x
  have hlhs : unitGaussianCircleComplex1D b 0 (x : UnitAddCircle) = ∑' k : ℤ, f (x + k) := by
    change ((unitGaussianCircle1D b ((x : UnitAddCircle) - 0) : ℝ) : ℂ) = _
    rw [sub_zero, unitGaussianCircle1D_coe hb, Complex.ofReal_tsum]
    congr 1 with k; simp [f]
  rw [hlhs, hpoisson]; congr 1 with n; congr 1; rw [hFf]
  simp only [gaussianFourierCoeff, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast,
    Complex.ofReal_cpow hb.le]
  norm_num

private lemma unitGaussianCircleComplex1D_eq_tsum {b : ℝ} (hb : 0 < b) (c : UnitAddCircle) :
    unitGaussianCircleComplex1D b c =
      ∑' n : ℤ, ((gaussianFourierCoeff b n : ℂ) * fourier (-n) c) •
        (fourier n : C(UnitAddCircle, ℂ)) := by
  ext u
  rw [← ContinuousMap.tsum_apply (summable_weighted_fourier hb (fun n ↦ fourier (-n) c)
    fun n ↦ by rw [fourier_apply]; exact (Circle.norm_coe _).le)]
  induction u using QuotientAddGroup.induction_on with | H x =>
  induction c using QuotientAddGroup.induction_on with | H y =>
  have hsub : (x : UnitAddCircle) - (y : UnitAddCircle) = ((x - y : ℝ) : UnitAddCircle) :=
    (AddCircle.coe_sub 1 x y).symm
  have hval : unitGaussianCircleComplex1D b (y : UnitAddCircle) (x : UnitAddCircle) =
      unitGaussianCircleComplex1D b 0 ((x - y : ℝ) : UnitAddCircle) := by
    change (unitGaussianCircle1D b ((x : UnitAddCircle) - (y : UnitAddCircle)) : ℂ) =
      (unitGaussianCircle1D b (((x - y : ℝ) : UnitAddCircle) - 0) : ℂ)
    rw [hsub, sub_zero]
  rw [hval, unitGaussianCircleComplex1D_poisson hb (x - y)]
  congr 1 with n; simp only [ContinuousMap.smul_apply, smul_eq_mul]
  rw [show fourier n (((x - y : ℝ) : UnitAddCircle)) =
      fourier (-n) (y : UnitAddCircle) * fourier n (x : UnitAddCircle) by
    rw [← hsub, sub_eq_add_neg, fourier_apply, zsmul_add, AddCircle.toCircle_add,
      Circle.coe_mul, zsmul_neg, fourier_neg', fourier_neg, mul_comm]; rfl]
  ring

private lemma avg_roots_of_unity {N : ℕ} (hN : 0 < N) (d : ℤ) :
    (N : ℂ)⁻¹ * (∑ r : Fin N, fourier d (((r.1 : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)) =
      if (N : ℤ) ∣ d then 1 else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
  simp_rw [show ∀ r : Fin N, fourier d (((r.1 : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle) = ζ ^ r.1 from
    fun r ↦ by
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]; dsimp [ζ]; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring,
    Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ ζ ^ r)]
  have hζ1_iff : ζ = 1 ↔ (N : ℤ) ∣ d := by
    dsimp [ζ]; rw [Complex.exp_eq_one_iff]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q, by rw [hq]; push_cast; field_simp [hN0]⟩⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hq' : (d : ℂ) = (N : ℂ) * (q : ℂ) :=
      mul_left_cancel₀ h2piI (by linear_combination (div_eq_iff hN0).mp hq)
    exact_mod_cast hq'
  split_ifs with hdvd
  · simp [hζ1_iff.mpr hdvd, hN0]
  · rw [geom_sum_eq (mt hζ1_iff.mp hdvd)]
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
        (d : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0]]
      exact Complex.exp_eq_one_iff.mpr ⟨d, rfl⟩
    simp [hζN]

private lemma fourier_mem_span_unitGaussian1D_closure {b : ℝ} (hb : 0 < b) (m : ℤ) :
    (fourier m : C(UnitAddCircle, ℂ)) ∈
      (Submodule.span ℂ
        { g : C(UnitAddCircle, ℂ) |
          ∃ c ∈ Set.Ico (0 : ℝ) 1,
            unitGaussianCircleComplex1D b (c : UnitAddCircle) = g }).topologicalClosure := by
  set W : Submodule ℂ C(UnitAddCircle, ℂ) := Submodule.span ℂ { g : C(UnitAddCircle, ℂ) |
    ∃ c ∈ Set.Ico (0 : ℝ) 1, unitGaussianCircleComplex1D b (c : UnitAddCircle) = g }
  let Wbar : Submodule ℂ C(UnitAddCircle, ℂ) := W.topologicalClosure
  let pt (N : ℕ) (r : Fin N) : UnitAddCircle := (((r.1 : ℝ) / (N : ℝ) : ℝ) : UnitAddCircle)
  let avgMap : ℕ → C(UnitAddCircle, ℂ) := fun N ↦
    if hN : 0 < N then
      (N : ℂ)⁻¹ • ∑ r : Fin N, fourier m (pt N r) • unitGaussianCircleComplex1D b (pt N r)
    else 0
  have havg_mem : ∀ᶠ N in atTop, avgMap N ∈ (Wbar : Set C(UnitAddCircle, ℂ)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [avgMap, hN, ↓reduceDIte]
    refine W.le_topologicalClosure (W.smul_mem _ (sum_mem fun r _ ↦ W.smul_mem _ ?_))
    exact Submodule.subset_span ⟨(r.1 : ℝ) / (N : ℝ),
      ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr r.2)⟩, rfl⟩
  have havg_tendsto : Tendsto avgMap atTop
      (𝓝 ((gaussianFourierCoeff b m : ℂ) • (fourier m : C(UnitAddCircle, ℂ)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨F, hF⟩ := eventually_atTop.mp ((tendsto_order.1
      (tendsto_tsum_compl_atTop_zero (gaussianFourierCoeff b))).2 ε hε)
    refine ⟨F.sup (fun n : ℤ ↦ (m - n).natAbs) + 1, fun N hNB ↦ ?_⟩
    have hN : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) hNB
    let δ : ℤ → ℂ := fun n ↦ if (N : ℤ) ∣ (m - n) then 1 else 0
    have hδ_le : ∀ n, ‖δ n‖ ≤ 1 := fun n ↦ by dsimp [δ]; split_ifs <;> norm_num
    have havg_tsum : avgMap N =
        ∑' n : ℤ, ((gaussianFourierCoeff b n : ℂ) * δ n) • (fourier n : C(UnitAddCircle, ℂ)) := by
      ext u
      simp only [avgMap, hN, ↓reduceDIte, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
        smul_eq_mul]
      rw [← ContinuousMap.tsum_apply (summable_weighted_fourier hb δ hδ_le)]
      have hpt_sum : ∀ r : Fin N, Summable (fun n : ℤ ↦ fourier m (pt N r) *
          ((gaussianFourierCoeff b n : ℂ) * fourier (-n) (pt N r) * fourier n u)) := fun r ↦ by
        refine Summable.of_norm_bounded (summable_gaussianFourierCoeff hb) fun n ↦ ?_
        rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
          fourier_apply, Circle.norm_coe, fourier_apply, Circle.norm_coe,
          fourier_apply, Circle.norm_coe, mul_one, mul_one, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussianFourierCoeff_pos hb n)]
      have hterm_u : ∀ r : Fin N, fourier m (pt N r) * unitGaussianCircleComplex1D b (pt N r) u =
          ∑' n : ℤ, fourier m (pt N r) *
            ((gaussianFourierCoeff b n : ℂ) * fourier (-n) (pt N r) * fourier n u) := fun r ↦ by
        rw [unitGaussianCircleComplex1D_eq_tsum hb,
          ← ContinuousMap.tsum_apply (summable_weighted_fourier hb (fun n ↦ fourier (-n) (pt N r))
            fun n ↦ by rw [fourier_apply]; exact (Circle.norm_coe _).le), ← tsum_mul_left]; rfl
      simp_rw [hterm_u]
      rw [← Summable.tsum_finsetSum (fun r _ ↦ hpt_sum r), ← tsum_mul_left]
      congr 1 with n; simp only [ContinuousMap.smul_apply, smul_eq_mul]
      have h1 : (∑ r : Fin N, fourier m (pt N r) *
            ((gaussianFourierCoeff b n : ℂ) * fourier (-n) (pt N r) * fourier n u)) =
          (gaussianFourierCoeff b n : ℂ) *
            (∑ r : Fin N, fourier (m - n) (pt N r)) * fourier n u := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [sub_eq_add_neg, fourier_add]; ring
      rw [h1, show (N : ℂ)⁻¹ * ((gaussianFourierCoeff b n : ℂ) *
        (∑ r : Fin N, fourier (m - n) (pt N r)) * fourier n u) =
        ((gaussianFourierCoeff b n : ℂ) *
          ((N : ℂ)⁻¹ * ∑ r : Fin N, fourier (m - n) (pt N r))) * fourier n u by ring,
        avg_roots_of_unity hN (m - n)]
    let SN : Finset ℤ := insert m F
    have hsum_vec := summable_weighted_fourier hb δ hδ_le
    have hsum_term : Summable (fun n : ℤ ↦
        ‖((gaussianFourierCoeff b n : ℂ) * δ n) • (fourier n : C(UnitAddCircle, ℂ))‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_gaussianFourierCoeff hb)
      rw [norm_smul, Complex.norm_mul, fourier_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (gaussianFourierCoeff_pos hb n)]
      exact mul_le_of_le_one_right (gaussianFourierCoeff_pos hb n).le (hδ_le n)
    have hfin_eq : (∑ n ∈ SN, ((gaussianFourierCoeff b n : ℂ) * δ n) •
          (fourier n : C(UnitAddCircle, ℂ))) =
        (gaussianFourierCoeff b m : ℂ) • (fourier m : C(UnitAddCircle, ℂ)) := by
      rw [Finset.sum_eq_single m]
      · have hδm : δ m = 1 := by simp [δ]
        simp [hδm]
      · intro n hnSN hnm
        have hnF : n ∈ F := Finset.mem_of_mem_insert_of_ne hnSN hnm
        have hlt : (m - n).natAbs < N := by
          have := Finset.le_sup (f := fun k : ℤ ↦ (m - k).natAbs) hnF; omega
        have hndvd : ¬ ((N : ℤ) ∣ (m - n)) := fun hdvd ↦
          absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero
            (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hnm.symm)))
            (Int.natAbs_dvd_natAbs.mpr hdvd)) (not_le_of_gt hlt)
        have hδn : δ n = 0 := by simp [δ, hndvd]
        ext u; simp [hδn]
      · exact fun hm_not ↦ False.elim (hm_not (Finset.mem_insert_self m F))
    rw [dist_eq_norm, havg_tsum, ← hsum_vec.sum_add_tsum_subtype_compl SN,
      hfin_eq, add_sub_cancel_left]
    refine lt_of_le_of_lt ((norm_tsum_le_tsum_norm (hsum_term.subtype _)).trans ?_)
      (hF SN (Finset.subset_insert m F))
    refine (hsum_term.subtype _).tsum_le_tsum (fun n ↦ ?_)
      ((summable_gaussianFourierCoeff hb).subtype _)
    rw [norm_smul, Complex.norm_mul, fourier_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (gaussianFourierCoeff_pos hb n.1)]
    exact mul_le_of_le_one_right (gaussianFourierCoeff_pos hb n.1).le (hδ_le n.1)
  have hsmul_mem : (gaussianFourierCoeff b m : ℂ) • (fourier m : C(UnitAddCircle, ℂ)) ∈ Wbar :=
    W.isClosed_topologicalClosure.mem_of_tendsto havg_tendsto havg_mem
  have hc_ne : (gaussianFourierCoeff b m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussianFourierCoeff_pos hb m).ne'
  have hmem := Wbar.smul_mem ((gaussianFourierCoeff b m : ℂ))⁻¹ hsmul_mem
  rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem

private def unitGaussianTorusComplex {d : ℕ} (b : Fin d → ℝ)
    (c : Fin d → ℝ) : C(UnitAddTorus (Fin d), ℂ) where
  toFun u := ∏ ℓ : Fin d, unitGaussianCircleComplex1D (b ℓ) (c ℓ : UnitAddCircle) (u ℓ)
  continuous_toFun := by fun_prop

private lemma tensor_mem_unitGaussianTorusComplex {d : ℕ} (b : Fin d → ℝ)
    (p : Fin d → C(UnitAddCircle, ℂ))
    (hp : ∀ ℓ, p ℓ ∈ Submodule.span ℂ
      { g : C(UnitAddCircle, ℂ) |
        ∃ c ∈ Set.Ico (0 : ℝ) 1, unitGaussianCircleComplex1D (b ℓ) (c : UnitAddCircle) = g }) :
    (⟨fun u ↦ ∏ ℓ : Fin d, p ℓ (u ℓ), by fun_prop⟩ : C(UnitAddTorus (Fin d), ℂ)) ∈
      Submodule.span ℂ
        { g : C(UnitAddTorus (Fin d), ℂ) |
          ∃ c : Fin d → ℝ, (∀ ℓ, c ℓ ∈ Set.Ico (0 : ℝ) 1) ∧
            unitGaussianTorusComplex b c = g } := by
  classical
  have hex : ∀ ℓ : Fin d, ∃ (F : Finset C(UnitAddCircle, ℂ)) (β : F → ℂ) (cFun : F → ℝ),
      (∀ g : F, cFun g ∈ Set.Ico (0 : ℝ) 1) ∧
      p ℓ = ∑ g : F, β g • unitGaussianCircleComplex1D (b ℓ) (cFun g : UnitAddCircle) := fun ℓ ↦ by
    obtain ⟨F, hF_sub, hF_mem⟩ := Submodule.mem_span_finite_of_mem_span (hp ℓ)
    obtain ⟨β, -, hβ_eq⟩ := Submodule.mem_span_finset.mp hF_mem
    choose cFun hc_mem hc_eq using fun g : F ↦ hF_sub g.2
    refine ⟨F, fun g ↦ β g.1, cFun, hc_mem, ?_⟩
    rw [← hβ_eq, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [hc_eq g]
  choose F β cFun hc_mem hp_eq using hex
  have htexp : (⟨fun u ↦ ∏ ℓ : Fin d, p ℓ (u ℓ), by fun_prop⟩ : C(UnitAddTorus (Fin d), ℂ)) =
      ∑ γ : (∀ ℓ : Fin d, F ℓ),
        (∏ ℓ : Fin d, β ℓ (γ ℓ)) • unitGaussianTorusComplex b (fun ℓ ↦ cFun ℓ (γ ℓ)) := by
    ext u; change (∏ ℓ : Fin d, p ℓ (u ℓ)) = _
    have hlhs : (∏ ℓ : Fin d, p ℓ (u ℓ)) = ∏ ℓ : Fin d, ∑ g : F ℓ,
        β ℓ g * unitGaussianCircleComplex1D (b ℓ) (cFun ℓ g : UnitAddCircle) (u ℓ) :=
      Finset.prod_congr rfl fun ℓ _ ↦ by rw [hp_eq ℓ]; simp [ContinuousMap.sum_apply, smul_eq_mul]
    rw [hlhs, Fintype.prod_sum]
    simp [ContinuousMap.sum_apply, unitGaussianTorusComplex, Finset.prod_mul_distrib, smul_eq_mul]
  rw [htexp]
  exact sum_mem fun γ _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun ℓ ↦ cFun ℓ (γ ℓ), fun ℓ ↦ hc_mem ℓ (γ ℓ), rfl⟩)

/-- Fixed-width periodized Gaussian features with centers in `∏_ℓ [a ℓ, a ℓ + L ℓ)` span a dense
subspace of `C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ)`. -/
theorem span_periodizedGaussianTorus_closure_eq_top {d : ℕ} (L : Fin d → ℝ)
    [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (Submodule.span ℝ
      { g : C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ) |
        ∃ c : EuclideanSpace ℝ (Fin d),
          (∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ)) ∧
          periodizedGaussianTorus L c σ₀ = g }).topologicalClosure = ⊤ := by
  let b : Fin d → ℝ := fun ℓ ↦ (L ℓ) ^ 2 / (2 * Real.pi * σ₀ ^ 2)
  have hb : ∀ ℓ, 0 < b ℓ := fun ℓ ↦ by have : 0 < L ℓ := Fact.out; dsimp [b]; positivity
  set MC : Submodule ℂ C(UnitAddTorus (Fin d), ℂ) := Submodule.span ℂ
    { g : C(UnitAddTorus (Fin d), ℂ) |
      ∃ c : Fin d → ℝ, (∀ ℓ, c ℓ ∈ Set.Ico (0 : ℝ) 1) ∧ unitGaussianTorusComplex b c = g }
  let W1 : Fin d → Submodule ℂ C(UnitAddCircle, ℂ) := fun ℓ ↦ Submodule.span ℂ
    { g : C(UnitAddCircle, ℂ) |
      ∃ c ∈ Set.Ico (0 : ℝ) 1, unitGaussianCircleComplex1D (b ℓ) (c : UnitAddCircle) = g }
  let tensorMap : (Fin d → C(UnitAddCircle, ℂ)) → C(UnitAddTorus (Fin d), ℂ) :=
    fun p ↦ ⟨fun u ↦ ∏ ℓ : Fin d, p ℓ (u ℓ), by fun_prop⟩
  have htensor_cont : Continuous tensorMap := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have _hcoord : ∀ ℓ : Fin d,
        Continuous (fun q : (Fin d → C(UnitAddCircle, ℂ)) × UnitAddTorus (Fin d) ↦
          q.1 ℓ (q.2 ℓ)) := fun ℓ ↦
      continuous_eval.comp (((continuous_apply ℓ).comp continuous_fst).prodMk
        ((continuous_apply ℓ).comp continuous_snd))
    change Continuous (fun q : (Fin d → C(UnitAddCircle, ℂ)) × UnitAddTorus (Fin d) ↦
      ∏ ℓ : Fin d, q.1 ℓ (q.2 ℓ))
    fun_prop
  have hmFourier_mem : ∀ m : Fin d → ℤ, UnitAddTorus.mFourier m ∈ MC.topologicalClosure := by
    intro m
    let p₀ : Fin d → C(UnitAddCircle, ℂ) := fun ℓ ↦ fourier (m ℓ)
    have hp₀_cl : p₀ ∈ closure (Set.univ.pi fun ℓ : Fin d ↦ (W1 ℓ : Set C(UnitAddCircle, ℂ))) := by
      rw [closure_pi_set]; exact fun ℓ _ ↦ fourier_mem_span_unitGaussian1D_closure (hb ℓ) (m ℓ)
    have hsub : tensorMap '' (Set.univ.pi fun ℓ : Fin d ↦ (W1 ℓ : Set C(UnitAddCircle, ℂ))) ⊆
        (MC : Set C(UnitAddTorus (Fin d), ℂ)) := by
      rintro _ ⟨p, hp, rfl⟩; exact tensor_mem_unitGaussianTorusComplex b p fun ℓ ↦ hp ℓ trivial
    rw [← show tensorMap p₀ = UnitAddTorus.mFourier m by ext u; rfl]
    exact closure_mono hsub (mem_closure_image htensor_cont.continuousAt hp₀_cl)
  have hMC_top : (MC.restrictScalars ℝ).topologicalClosure = ⊤ := by
    have hle : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) ≤
        MC.topologicalClosure := by
      rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact hmFourier_mem m
    have hcl := Submodule.topologicalClosure_minimal _ hle MC.isClosed_topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top] at hcl
    apply SetLike.ext'; change closure (MC : Set C(UnitAddTorus (Fin d), ℂ)) = Set.univ
    rw [← MC.topologicalClosure_coe, top_unique hcl]; rfl
  let Φ : (∀ ℓ : Fin d, AddCircle (L ℓ)) ≃ₜ UnitAddTorus (Fin d) := Homeomorph.piCongrRight fun ℓ ↦
    AddCircle.homeomorphAddCircle (L ℓ) 1 (Fact.out : 0 < L ℓ).ne' one_ne_zero
  let pullRe : C(UnitAddTorus (Fin d), ℂ) →L[ℝ] C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun u ↦ (g (Φ u)).re,
          Complex.continuous_re.comp (g.continuous.comp Φ.continuous)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r g ↦ by ext u; exact Complex.smul_re r (g (Φ u)) }
      1 (fun g ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun u ↦
          (Complex.abs_re_le_norm (g (Φ u))).trans (g.norm_coe_le_norm (Φ u)))
  have hpull_surj : Function.Surjective pullRe := fun h ↦
    ⟨⟨fun v ↦ (h (Φ.symm v) : ℂ),
      Complex.continuous_ofReal.comp (h.continuous.comp Φ.symm.continuous)⟩,
      by ext u; change ((h (Φ.symm (Φ u)) : ℂ)).re = h u; simp⟩
  set ST : Submodule ℝ C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ) := Submodule.span ℝ
    { g : C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ) |
      ∃ c : EuclideanSpace ℝ (Fin d),
        (∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ)) ∧ periodizedGaussianTorus L c σ₀ = g }
  have hpull_le : Submodule.map pullRe.toLinearMap (MC.restrictScalars ℝ) ≤ ST := by
    rw [Submodule.map_le_iff_le_comap]; intro f hf
    suffices hboth : pullRe f ∈ ST ∧ pullRe (Complex.I • f) ∈ ST from hboth.1
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c₀, _, rfl⟩ := hg
      refine ⟨?_, ?_⟩
      · let c : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 (fun ℓ ↦ toIcoMod (Fact.out : 0 < L ℓ) (a ℓ) (L ℓ * c₀ ℓ))
        refine Submodule.subset_span
          ⟨c, fun ℓ ↦ toIcoMod_mem_Ico (Fact.out : 0 < L ℓ) (a ℓ) (L ℓ * c₀ ℓ), ?_⟩
        ext u
        obtain ⟨y, rfl⟩ : ∃ y : Fin d → ℝ, (fun ℓ ↦ (y ℓ : AddCircle (L ℓ))) = u :=
          ⟨fun ℓ ↦ (AddCircle.equivIco (L ℓ) 0 (u ℓ) : ℝ), funext fun ℓ ↦ AddCircle.coe_equivIco⟩
        rw [periodizedGaussianTorus_coe,
          periodizedGaussianFeature_eq_prod (fun ℓ ↦ Fact.out) c hσ₀.ne']
        change (∏ ℓ : Fin d, periodizedGaussian1D (L ℓ) (c.ofLp ℓ) σ₀ (y ℓ)) =
          (∏ ℓ : Fin d,
            ((unitGaussianCircle1D (b ℓ)
              (Φ (fun ℓ ↦ (y ℓ : AddCircle (L ℓ))) ℓ - (c₀ ℓ : UnitAddCircle)) : ℝ) : ℂ)).re
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        have hL_pos : 0 < L ℓ := Fact.out
        have hc_mod : c.ofLp ℓ =
            L ℓ * c₀ ℓ + (-(toIcoDiv hL_pos (a ℓ) (L ℓ * c₀ ℓ)) : ℤ) * L ℓ := by
          have hdef : c.ofLp ℓ = L ℓ * c₀ ℓ - toIcoDiv hL_pos (a ℓ) (L ℓ * c₀ ℓ) • L ℓ := rfl
          rw [hdef, zsmul_eq_mul, Int.cast_neg]; ring
        rw [hc_mod, periodizedGaussian1D_add_int_mul_center]
        have hΦ_coe : Φ (fun ℓ ↦ (y ℓ : AddCircle (L ℓ))) ℓ - (c₀ ℓ : UnitAddCircle) =
            ((y ℓ / L ℓ - c₀ ℓ : ℝ) : UnitAddCircle) := by
          change AddCircle.homeomorphAddCircle (L ℓ) 1 hL_pos.ne' one_ne_zero (y ℓ : ℝ) -
              (c₀ ℓ : UnitAddCircle) = _
          rw [AddCircle.homeomorphAddCircle_apply_mk, ← AddCircle.coe_sub]; congr 1; ring
        rw [hΦ_coe, unitGaussianCircle1D_coe (hb ℓ), periodizedGaussian1D_def]
        congr 1 with k; congr 1; dsimp [b]
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        have hL0 : L ℓ ≠ 0 := hL_pos.ne'
        have hσ0 : σ₀ ≠ 0 := hσ₀.ne'
        field_simp
      · rw [show pullRe (Complex.I • unitGaussianTorusComplex b c₀) = 0 by
          ext u
          change (Complex.I * ∏ ℓ : Fin d,
            ((unitGaussianCircle1D (b ℓ) (Φ u ℓ - (c₀ ℓ : UnitAddCircle)) : ℝ) : ℂ)).re = 0
          rw [← Complex.ofReal_prod Finset.univ
            (fun ℓ ↦ unitGaussianCircle1D (b ℓ) (Φ u ℓ - (c₀ ℓ : UnitAddCircle))),
            Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero]]
        exact ST.zero_mem
    | zero => exact ⟨by simp, by simp⟩
    | add x y _ _ hx hy =>
      refine ⟨by rw [map_add]; exact ST.add_mem hx.1 hy.1, ?_⟩
      rw [smul_add,
        map_add]
      exact ST.add_mem hx.2 hy.2
    | smul z x _ hx =>
      have hmul_re : ∀ w : ℂ, ∀ y : C(UnitAddTorus (Fin d), ℂ),
          pullRe (w • y) = w.re • pullRe y + w.im • pullRe (Complex.I • y) := fun w y ↦ by
        ext u; change (w * y (Φ u)).re = w.re * (y (Φ u)).re + w.im * (Complex.I * y (Φ u)).re
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; ring
      exact ⟨by rw [hmul_re z x]; exact ST.add_mem (ST.smul_mem _ hx.1) (ST.smul_mem _ hx.2),
        by rw [smul_smul, hmul_re (Complex.I * z) x]
           exact ST.add_mem (ST.smul_mem _ hx.1) (ST.smul_mem _ hx.2)⟩
  have hmap_top := hpull_surj.denseRange.topologicalClosure_map_submodule hMC_top
  exact top_unique (hmap_top ▸ Submodule.topologicalClosure_mono hpull_le)

/-- $L^2$ representative of `periodizedGaussianTorus L c σ` on `∀ ℓ : Fin d, AddCircle (L ℓ)`. -/
def periodizedGaussianTorusLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) :=
  ContinuousMap.toLp 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ℝ
    (periodizedGaussianTorus L c σ)

theorem periodizedGaussianTorusLp_def {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    periodizedGaussianTorusLp L c σ =
      ContinuousMap.toLp 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ℝ
        (periodizedGaussianTorus L c σ) := rfl

/-- Almost-everywhere evaluation of `periodizedGaussianTorusLp L c σ`. -/
theorem coeFn_periodizedGaussianTorusLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (periodizedGaussianTorusLp L c σ : (∀ ℓ : Fin d, AddCircle (L ℓ)) → ℝ) =ᵐ[volume]
      periodizedGaussianTorus L c σ :=
  ContinuousMap.coeFn_toLp _ _

/-- Fixed-width periodized Gaussian features with centers in `∏_ℓ [a ℓ, a ℓ + L ℓ)` span a dense
subspace of `Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ)))`. -/
theorem span_periodizedGaussianTorusLp_closure_eq_top {d : ℕ} (L : Fin d → ℝ)
    [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (Submodule.span ℝ
      { g : Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) |
        ∃ c : EuclideanSpace ℝ (Fin d),
          (∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ)) ∧
          periodizedGaussianTorusLp L c σ₀ = g }).topologicalClosure = ⊤ := by
  refine topologicalClosure_span_eq_top_of_denseRange
    (ContinuousMap.toLp_denseRange ℝ (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ℝ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    (span_periodizedGaussianTorus_closure_eq_top L a hσ₀) ?_
  ext g; simp only [Set.mem_image, Set.mem_ofPred_eq, periodizedGaussianTorusLp_def]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦ ⟨c, hc, h⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨periodizedGaussianTorus L c σ₀, ⟨c, hc, rfl⟩, h⟩⟩

/-- Coordinatewise quotient projection from `∏_ℓ (a ℓ, a ℓ + L ℓ]` to `∀ ℓ, AddCircle (L ℓ)` is
measure-preserving. -/
theorem measurePreserving_pi_quotient_Ioc {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) :
    MeasurePreserving (fun y : Fin d → ℝ ↦ fun ℓ ↦ (y ℓ : AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ)))
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) := by
  refine ⟨measurable_pi_iff.mpr fun ℓ ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply ℓ), ?_⟩
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact (measurePreserving_pi _ _ fun ℓ : Fin d ↦ AddCircle.measurePreserving_mk (L ℓ) (a ℓ)).map_eq

/-- Canonical section from `∀ ℓ : Fin d, AddCircle (L ℓ)` into `∏_ℓ (a ℓ, a ℓ + L ℓ]` is
measure-preserving. -/
theorem measurePreserving_sec_Ioc {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) :
    MeasurePreserving
      (fun u : ∀ ℓ : Fin d, AddCircle (L ℓ) ↦
        fun ℓ ↦ (AddCircle.measurableEquivIoc (L ℓ) (a ℓ) (u ℓ)).1)
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ))) := by
  let sec : (∀ ℓ : Fin d, AddCircle (L ℓ)) → (Fin d → ℝ) :=
    fun u ℓ ↦ (AddCircle.measurableEquivIoc (L ℓ) (a ℓ) (u ℓ)).1
  have hsec_meas : Measurable sec := measurable_pi_iff.mpr fun ℓ ↦ measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (L ℓ) (a ℓ)).measurable.comp (measurable_pi_apply ℓ))
  refine ⟨hsec_meas, ?_⟩
  have hproj := measurePreserving_pi_quotient_Ioc L a
  rw [← hproj.map_eq, Measure.map_map hsec_meas hproj.measurable]
  have hae : (sec ∘ fun y : Fin d → ℝ ↦ fun ℓ ↦ (y ℓ : AddCircle (L ℓ))) =ᵐ[volume.restrict
      (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ))] id := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)] with y hy
    ext ℓ; exact AddCircle.equivIoc_coe_of_mem (hy ℓ trivial)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Linear isometric equivalence between $L^2$ on `∀ ℓ : Fin d, AddCircle (L ℓ)` and $L^2$ on the
periodic rectangular cell `∏_ℓ (a ℓ, a ℓ + L ℓ]`. -/
def torusToCellLpEquiv {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) :
    Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ))) :=
  let hproj := measurePreserving_pi_quotient_Ioc L a
  let hsec := measurePreserving_sec_Ioc L a
  let fwd := Lp.compMeasurePreservingₗᵢ ℝ _ hproj
  let inv := Lp.compMeasurePreservingₗᵢ ℝ _ hsec
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := inv
        left_inv := fun g ↦ by
          change Lp.compMeasurePreserving _ hsec (Lp.compMeasurePreserving _ hproj g) = g
          rw [← Lp.compMeasurePreserving_comp_apply g hproj hsec]
          exact Lp.ext_iff.mpr ((Lp.coeFn_compMeasurePreserving g (hproj.comp hsec)).trans
            (.of_forall fun u ↦ congrArg g (funext fun ℓ ↦ AddCircle.coe_equivIoc)))
        right_inv := fun f ↦ by
          change Lp.compMeasurePreserving _ hproj (Lp.compMeasurePreserving _ hsec f) = f
          rw [← Lp.compMeasurePreserving_comp_apply f hsec hproj]
          refine Lp.ext_iff.mpr ((Lp.coeFn_compMeasurePreserving f (hsec.comp hproj)).trans ?_)
          filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
            with y hy
          exact congrArg f (funext fun ℓ ↦ AddCircle.equivIoc_coe_of_mem (hy ℓ trivial)) }
    norm_map' := fwd.norm_map }

@[simp]
theorem torusToCellLpEquiv_apply {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ)
    (g : Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ)))) :
    torusToCellLpEquiv L a g =
      Lp.compMeasurePreserving _ (measurePreserving_pi_quotient_Ioc L a) g := rfl

@[simp]
theorem torusToCellLpEquiv_symm_apply {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ)
    (f : Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ)))) :
    (torusToCellLpEquiv L a).symm f =
      Lp.compMeasurePreserving _ (measurePreserving_sec_Ioc L a) f := rfl

/-- $L^2$ representative of the periodized Gaussian feature on `∏_ℓ (a ℓ, a ℓ + L ℓ]`. -/
def periodizedGaussianCellLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ))) :=
  torusToCellLpEquiv L a (periodizedGaussianTorusLp L c σ)

theorem periodizedGaussianCellLp_def {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    periodizedGaussianCellLp L a c σ =
      torusToCellLpEquiv L a (periodizedGaussianTorusLp L c σ) := rfl

/-- Almost-everywhere evaluation of `periodizedGaussianCellLp L a c σ` on `∏_ℓ (a ℓ, a ℓ + L ℓ]`. -/
theorem coeFn_periodizedGaussianCellLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (periodizedGaussianCellLp L a c σ : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ))]
      fun y ↦ periodizedGaussianFeature L c σ (WithLp.toLp 2 y) := by
  have hproj := measurePreserving_pi_quotient_Ioc L a
  rw [periodizedGaussianCellLp_def, torusToCellLpEquiv_apply]
  exact (Lp.coeFn_compMeasurePreserving (periodizedGaussianTorusLp L c σ) hproj).trans
    ((hproj.quasiMeasurePreserving.ae_eq_comp (coeFn_periodizedGaussianTorusLp L c σ)).trans
      (.of_forall fun y ↦ periodizedGaussianTorus_coe L c σ y))

/-- Fixed-width periodized Gaussian features with centers in `∏_ℓ [a ℓ, a ℓ + L ℓ)` span a dense
subspace of `Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ)))`. -/
theorem span_periodizedGaussianCellLp_closure_eq_top {d : ℕ} (L : Fin d → ℝ)
    [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (Submodule.span ℝ
      { g : Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ))) |
        ∃ c : EuclideanSpace ℝ (Fin d),
          (∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ)) ∧
          periodizedGaussianCellLp L a c σ₀ = g }).topologicalClosure = ⊤ := by
  refine topologicalClosure_span_eq_top_of_denseRange
    (L := (torusToCellLpEquiv L a).toContinuousLinearEquiv.toContinuousLinearMap)
    (torusToCellLpEquiv L a).surjective.denseRange
    (span_periodizedGaussianTorusLp_closure_eq_top L a hσ₀) ?_
  ext g; simp only [Set.mem_image, Set.mem_ofPred_eq, periodizedGaussianCellLp_def,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    torusToCellLpEquiv_apply]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦ ⟨c, hc, h⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨periodizedGaussianTorusLp L c σ₀, ⟨c, hc, rfl⟩, h⟩⟩

/-! ### Almost-sure infinite-width density -/

/-- If `θ : ℕ → Ω_prob → Θ` is an i.i.d. sequence in a second-countable space `Θ` whose common
law `P.map (θ 0)` assigns strictly positive measure to every nonempty open set, then almost surely
the sampled sequence `j ↦ θ j ω` is dense in `Θ`. -/
theorem ae_denseRange_of_iIndepFun_isOpenPosMeasure
    {Θ : Type*} [TopologicalSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Θ} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, DenseRange (fun j ↦ θ j ω) := by
  let B := TopologicalSpace.countableBasis Θ
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis Θ
  have hB_basis : IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis Θ
  have hO_ae : ∀ O ∈ B, ∀ᵐ ω ∂P, ∃ j : ℕ, θ j ω ∈ O := by
    intro O hO
    have hO_open : IsOpen O := TopologicalSpace.isOpen_of_mem_countableBasis hO
    have hO_ne : O.Nonempty := TopologicalSpace.nonempty_of_mem_countableBasis hO
    have hθ0_aem : AEMeasurable (θ 0) P := (h_ident 0).aemeasurable_snd
    have hpos : 0 < P ((θ 0) ⁻¹' O) := by
      rw [← Measure.map_apply_of_aemeasurable hθ0_aem hO_open.measurableSet]
      exact hO_open.measure_pos (P.map (θ 0)) hO_ne
    let q : ℝ≥0∞ := P ((θ 0) ⁻¹' Oᶜ)
    have hq_lt : q < 1 := by
      rw [show q = 1 - P ((θ 0) ⁻¹' O) by
        change P (((θ 0) ⁻¹' O)ᶜ) = _
        rw [measure_compl₀ (hθ0_aem.nullMeasurable hO_open.measurableSet) (measure_ne_top P _),
          measure_univ]]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    have hle_pow : ∀ M : ℕ, P {ω | ¬ ∃ j, θ j ω ∈ O} ≤ q ^ M := fun M ↦ calc
      P {ω | ¬ ∃ j, θ j ω ∈ O}
          ≤ P (⋂ j ∈ Finset.range M, (θ j) ⁻¹' Oᶜ) :=
            measure_mono fun ω hω ↦ Set.mem_iInter₂.mpr fun j _ hj ↦ hω ⟨j, hj⟩
      _ = ∏ j ∈ Finset.range M, P ((θ j) ⁻¹' Oᶜ) :=
            h_indep.meas_biInter fun j _ ↦ ⟨Oᶜ, hO_open.measurableSet.compl, rfl⟩
      _ = ∏ _j ∈ Finset.range M, q :=
            Finset.prod_congr rfl fun j _ ↦ (h_ident j).measure_mem_eq hO_open.measurableSet.compl
      _ = q ^ M := by rw [Finset.prod_const, Finset.card_range]
    exact ae_iff.mpr (nonpos_iff_eq_zero.mp
      (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) hle_pow))
  filter_upwards [(MeasureTheory.ae_ball_iff hB_count).mpr hO_ae] with ω hω
  rw [DenseRange, hB_basis.dense_iff]
  intro O hO _; obtain ⟨j, hj⟩ := hω O hO; exact ⟨θ j ω, hj, ⟨j, rfl⟩⟩

private lemma closure_iUnion_span_eq_univ_of_denseRange
    {Θ E : Type*} [TopologicalSpace Θ] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {Φ : Θ → E} (hΦ : Continuous Φ) {S₀ : Set Θ}
    (hS₀ : (Submodule.span ℝ (Φ '' S₀)).topologicalClosure = ⊤)
    {ϑ : ℕ → Θ} (hϑ : DenseRange ϑ) :
    closure (⋃ M : ℕ,
      (Submodule.span ℝ (Set.range fun j : Fin M ↦ Φ (ϑ j.1)) : Set E)) = Set.univ := by
  classical
  let V : ℕ → Submodule ℝ E := fun M ↦ Submodule.span ℝ (Set.range fun j : Fin M ↦ Φ (ϑ j.1))
  set S_inf : Submodule ℝ E := Submodule.span ℝ (Set.range (Φ ∘ ϑ))
  set W : Submodule ℝ E := S_inf.topologicalClosure
  have hU_eq : (⋃ M : ℕ, (V M : Set E)) = (S_inf : Set E) := by
    apply Subset.antisymm
    · refine Set.iUnion_subset fun M ↦ Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩
    · intro x hx
      obtain ⟨F, hF_sub, hxF⟩ := Submodule.mem_span_finite_of_mem_span hx
      choose idx hidx using fun g : F ↦ hF_sub g.2
      let M : ℕ := (Finset.univ : Finset F).sup idx + 1
      rw [Set.mem_iUnion]; refine ⟨M, Submodule.span_mono (fun g hg ↦ ?_) hxF⟩
      let gF : F := ⟨g, hg⟩
      have hlt : idx gF < M := Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ gF))
      exact show g ∈ Set.range (fun j : Fin M ↦ Φ (ϑ j.1)) from ⟨⟨idx gF, hlt⟩, hidx gF⟩
  rw [hU_eq, ← Submodule.topologicalClosure_coe]
  have himg_sub : Φ '' S₀ ⊆ (W : Set E) := by
    rintro _ ⟨p, _, rfl⟩
    have hΦp : Φ p ∈ closure (Φ '' Set.range ϑ) := mem_closure_image hΦ.continuousAt (hϑ p)
    rw [← Set.range_comp] at hΦp
    exact closure_mono Submodule.subset_span hΦp
  have htop : ⊤ ≤ W := hS₀ ▸
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr himg_sub)
      S_inf.isClosed_topologicalClosure
  change (W : Set E) = Set.univ; rw [top_unique htop]; rfl

/-- Including the trivial `M = 0` span leaves the union of finite-width feature spans unchanged. -/
theorem iUnion_ge_one_span_eq_iUnion {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℕ → E) :
    (⋃ (M : ℕ) (_ : 1 ≤ M),
      (Submodule.span ℝ (Set.range fun j : Fin M ↦ f j.1) : Set E)) =
    ⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦ f j.1) : Set E) := by
  ext x; simp only [Set.mem_iUnion, SetLike.mem_coe]
  refine ⟨fun ⟨M, _, hx⟩ ↦ ⟨M, hx⟩, fun ⟨M, hx⟩ ↦ ?_⟩
  rcases eq_or_ne M 0 with rfl | hM
  · rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx
    exact ⟨1, le_rfl, hx ▸ Submodule.zero_mem _⟩
  · exact ⟨M, Nat.one_le_iff_ne_zero.mpr hM, hx⟩

private lemma ae_closure_iUnion_eq_univ_of_slice
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    (F : EuclideanSpace ℝ (Fin d) → ℝ → E)
    (hF_cont : Continuous (fun p : Ω × Set.Icc σ_min σ_max ↦ F p.1.1 p.2.1))
    {C₀ : Set (EuclideanSpace ℝ (Fin d))} (hC₀ : C₀ ⊆ Ω)
    (hF_dense : ∀ {σ₀ : ℝ}, 0 < σ₀ →
      (Submodule.span ℝ { g : E | ∃ c ∈ C₀, F c σ₀ = g }).topologicalClosure = ⊤)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ,
      (Submodule.span ℝ (Set.range fun j : Fin M ↦ F (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
        Set E)) = Set.univ := by
  let σ₀ : ℝ := (σ_min + σ_max) / 2
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_mem : σ₀ ∈ Set.Icc σ_min σ_max := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₀]; linarith⟩
  let Φ : Ω × Set.Icc σ_min σ_max → E := fun p ↦ F p.1.1 p.2.1
  let S₀ : Set (Ω × Set.Icc σ_min σ_max) := { p | p.1.1 ∈ C₀ ∧ p.2 = ⟨σ₀, hσ₀_mem⟩ }
  have himg : Φ '' S₀ = { g : E | ∃ c ∈ C₀, F c σ₀ = g } := by
    ext g; simp only [S₀, Φ, Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, _, s, _, ⟨hcC₀, hEq⟩, rfl⟩
      have hs_eq : s = σ₀ := congrArg Subtype.val hEq
      exact ⟨c, hcC₀, hs_eq ▸ rfl⟩
    · rintro ⟨c, hcC₀, rfl⟩
      exact ⟨c, hC₀ hcC₀, σ₀, hσ₀_mem, ⟨hcC₀, rfl⟩, rfl⟩
  have hS₀_top : (Submodule.span ℝ (Φ '' S₀)).topologicalClosure = ⊤ := by
    rw [himg]; exact hF_dense hσ₀_pos
  filter_upwards [ae_denseRange_of_iIndepFun_isOpenPosMeasure h_indep h_ident] with ω hω
  have hmain := closure_iUnion_span_eq_univ_of_denseRange (Φ := Φ) hF_cont hS₀_top hω
  exact hmain

/-- Almost-sure uniform density of the infinite-width Euclidean Gaussian random-feature union in
`C(Ω, ℝ)` on a compact domain `Ω` with nonempty interior under i.i.d. full-support parameter
sampling on `Ω × [σ_min, σ_max]` (`0 < σ_min < σ_max`). -/
theorem ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      euclideanGaussianContinuousMap Ω (θ j.1 ω).1.1 (θ j.1 ω).2.1) : Set C(Ω, ℝ))) = Set.univ :=
  ae_closure_iUnion_eq_univ_of_slice hσ_min hσ_lt (euclideanGaussianContinuousMap Ω)
    (continuous_euclideanGaussianContinuousMap Ω hσ_min) Subset.rfl
    (fun hσ₀ ↦ span_euclideanGaussianContinuousMap_closure_eq_top hΩ_compact hΩ_int hσ₀)
    h_indep h_ident

/-- Closure-of-open-domain specialization of
`ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ`. -/
theorem ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ_of_closure_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_ne : U.Nonempty) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → ↥(closure U) × Set.Icc σ_min σ_max}
    (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      euclideanGaussianContinuousMap (closure U) (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set C(closure U, ℝ))) = Set.univ :=
  ae_closure_iUnion_euclideanGaussianContinuousMap_eq_univ
    hU_bdd.isCompact_closure (hU_ne.mono (interior_maximal subset_closure hU_open))
    hσ_min hσ_lt h_indep h_ident

/-- Almost-sure $L^2(\Omega)$ density of the infinite-width Euclidean Gaussian random-feature
union on a compact domain `Ω` with nonempty interior under i.i.d. full-support parameter
sampling on `Ω × [σ_min, σ_max]` (`0 < σ_min < σ_max`). -/
theorem ae_closure_iUnion_euclideanGaussianLp_eq_univ {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_compact : IsCompact Ω)
    (hΩ_int : (interior Ω).Nonempty) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      euclideanGaussianLp Ω hΩ_compact (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set (Lp ℝ 2 (volume.restrict Ω)))) = Set.univ := by
  let _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_compact
  have hcont : Continuous (fun p : Ω × Set.Icc σ_min σ_max ↦
      euclideanGaussianLp Ω hΩ_compact p.1.1 p.2.1) := by
    rw [show (fun p : Ω × Set.Icc σ_min σ_max ↦ euclideanGaussianLp Ω hΩ_compact p.1.1 p.2.1) =
        (continuousToLpRestrict hΩ_compact) ∘
          fun p : Ω × Set.Icc σ_min σ_max ↦ euclideanGaussianContinuousMap Ω p.1.1 p.2.1 from
      funext fun p ↦ (continuousToLpRestrict_gaussian hΩ_compact p.1.1 p.2.1).symm]
    exact (continuousToLpRestrict hΩ_compact).continuous.comp
      (continuous_euclideanGaussianContinuousMap Ω hσ_min)
  exact ae_closure_iUnion_eq_univ_of_slice hσ_min hσ_lt (euclideanGaussianLp Ω hΩ_compact)
    hcont Subset.rfl (fun hσ₀ ↦ span_euclideanGaussianLp_closure_eq_top hΩ_compact hΩ_int hσ₀)
    h_indep h_ident

/-- Closure-of-open-domain specialization of `ae_closure_iUnion_euclideanGaussianLp_eq_univ`. -/
theorem ae_closure_iUnion_euclideanGaussianLp_eq_univ_of_closure_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_ne : U.Nonempty) {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → ↥(closure U) × Set.Icc σ_min σ_max}
    (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      euclideanGaussianLp (closure U) hU_bdd.isCompact_closure (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set (Lp ℝ 2 (volume.restrict (closure U))))) = Set.univ :=
  ae_closure_iUnion_euclideanGaussianLp_eq_univ
    hU_bdd.isCompact_closure (hU_ne.mono (interior_maximal subset_closure hU_open))
    hσ_min hσ_lt h_indep h_ident

/-- Almost-sure uniform density of the infinite-width periodized Gaussian random-feature union in
`C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ)` when `Ω` contains `∏_ℓ [a ℓ, a ℓ + L ℓ)` and feature
parameters are i.i.d. with full support on `Ω × [σ_min, σ_max]` (`0 < σ_min < σ_max`). -/
theorem ae_closure_iUnion_periodizedGaussianTorus_eq_univ {d : ℕ}
    (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_cell : { c : EuclideanSpace ℝ (Fin d) | ∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ) } ⊆ Ω)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      periodizedGaussianTorus L (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set C(∀ ℓ : Fin d, AddCircle (L ℓ), ℝ))) = Set.univ :=
  ae_closure_iUnion_eq_univ_of_slice hσ_min hσ_lt (periodizedGaussianTorus L)
    (continuous_periodizedGaussianTorus L Ω hσ_min) hΩ_cell
    (fun hσ₀ ↦ span_periodizedGaussianTorus_closure_eq_top L a hσ₀) h_indep h_ident

/-- Almost-sure $L^2$ density on `∀ ℓ : Fin d, AddCircle (L ℓ)` of the infinite-width periodized
Gaussian random-feature union under i.i.d. full-support parameter sampling on
`Ω × [σ_min, σ_max]` (`0 < σ_min < σ_max`). -/
theorem ae_closure_iUnion_periodizedGaussianTorusLp_eq_univ {d : ℕ}
    (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_cell : { c : EuclideanSpace ℝ (Fin d) | ∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ) } ⊆ Ω)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      periodizedGaussianTorusLp L (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set (Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ)))))) = Set.univ :=
  ae_closure_iUnion_eq_univ_of_slice hσ_min hσ_lt (periodizedGaussianTorusLp L)
    ((ContinuousMap.toLp 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ℝ).continuous.comp
      (continuous_periodizedGaussianTorus L Ω hσ_min))
    hΩ_cell (fun hσ₀ ↦ span_periodizedGaussianTorusLp_closure_eq_top L a hσ₀) h_indep h_ident

/-- Almost-sure $L^2$ density on `∏_ℓ (a ℓ, a ℓ + L ℓ]` of the infinite-width periodized Gaussian
random-feature union under i.i.d. full-support parameter sampling on `Ω × [σ_min, σ_max]`
(`0 < σ_min < σ_max`). -/
theorem ae_closure_iUnion_periodizedGaussianCellLp_eq_univ {d : ℕ}
    (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_cell : { c : EuclideanSpace ℝ (Fin d) | ∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ) } ⊆ Ω)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      periodizedGaussianCellLp L a (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set (Lp ℝ 2 (volume.restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ)))))) = Set.univ := by
  have hcont : Continuous (fun p : Ω × Set.Icc σ_min σ_max ↦
      periodizedGaussianCellLp L a p.1.1 p.2.1) :=
    (torusToCellLpEquiv L a).continuous.comp <|
      (ContinuousMap.toLp 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ℝ).continuous.comp
        (continuous_periodizedGaussianTorus L Ω hσ_min)
  exact ae_closure_iUnion_eq_univ_of_slice hσ_min hσ_lt (periodizedGaussianCellLp L a) hcont
    hΩ_cell (fun hσ₀ ↦ span_periodizedGaussianCellLp_closure_eq_top L a hσ₀) h_indep h_ident

/-- Lebesgue measure restricted to the half-open rectangular cell `∏_ℓ [a ℓ, a ℓ + L ℓ)` coincides
with Lebesgue measure restricted to `∏_ℓ (a ℓ, a ℓ + L ℓ]`. -/
theorem restrict_pi_Ico_eq_restrict_pi_Ioc {d : ℕ} (L a : Fin d → ℝ) :
    (volume : Measure (Fin d → ℝ)).restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)) =
      (volume : Measure (Fin d → ℝ)).restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ)) := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  congr 1; funext ℓ
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

/-- $L^2$ representative of the periodized Gaussian feature on the half-open periodic cell
`∏_ℓ [a ℓ, a ℓ + L ℓ)`. -/
def periodizedGaussianCellIcoLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ))) :=
  let hproj : MeasurePreserving (fun y : Fin d → ℝ ↦ fun ℓ ↦ (y ℓ : AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) := by
    rw [restrict_pi_Ico_eq_restrict_pi_Ioc L a]
    exact measurePreserving_pi_quotient_Ioc L a
  Lp.compMeasurePreserving _ hproj (periodizedGaussianTorusLp L c σ)

/-- Almost-everywhere evaluation of `periodizedGaussianCellIcoLp L a c σ` on
`∏_ℓ [a ℓ, a ℓ + L ℓ)`. -/
theorem coeFn_periodizedGaussianCellIcoLp {d : ℕ} (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)]
    (a : Fin d → ℝ) (c : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (periodizedGaussianCellIcoLp L a c σ : (Fin d → ℝ) → ℝ) =ᵐ[volume.restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ))]
      fun y ↦ periodizedGaussianFeature L c σ (WithLp.toLp 2 y) := by
  have hproj : MeasurePreserving (fun y : Fin d → ℝ ↦ fun ℓ ↦ (y ℓ : AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) := by
    rw [restrict_pi_Ico_eq_restrict_pi_Ioc L a]
    exact measurePreserving_pi_quotient_Ioc L a
  exact (Lp.coeFn_compMeasurePreserving (periodizedGaussianTorusLp L c σ) hproj).trans
    ((hproj.quasiMeasurePreserving.ae_eq_comp (coeFn_periodizedGaussianTorusLp L c σ)).trans
      (.of_forall fun y ↦ periodizedGaussianTorus_coe L c σ y))

/-- Fixed-width periodized Gaussian features with centers in `∏_ℓ [a ℓ, a ℓ + L ℓ)` span a dense
subspace of `Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))`. -/
theorem span_periodizedGaussianCellIcoLp_closure_eq_top {d : ℕ} (L : Fin d → ℝ)
    [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    (Submodule.span ℝ
      { g : Lp ℝ 2 (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ))) |
        ∃ c : EuclideanSpace ℝ (Fin d),
          (∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ)) ∧
          periodizedGaussianCellIcoLp L a c σ₀ = g }).topologicalClosure = ⊤ := by
  have hproj : MeasurePreserving (fun y : Fin d → ℝ ↦ fun ℓ ↦ (y ℓ : AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) := by
    rw [restrict_pi_Ico_eq_restrict_pi_Ioc L a]; exact measurePreserving_pi_quotient_Ioc L a
  have hsec : MeasurePreserving
      (fun u : ∀ ℓ : Fin d, AddCircle (L ℓ) ↦
        fun ℓ ↦ (AddCircle.measurableEquivIoc (L ℓ) (a ℓ) (u ℓ)).1)
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ))) := by
    rw [restrict_pi_Ico_eq_restrict_pi_Ioc L a]; exact measurePreserving_sec_Ioc L a
  have hsurj : Function.Surjective
      (Lp.compMeasurePreservingₗᵢ ℝ _ hproj :
        Lp ℝ 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) →ₗᵢ[ℝ]
          Lp ℝ 2 (volume.restrict
            (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))) := fun f ↦ by
    refine ⟨Lp.compMeasurePreserving _ hsec f, ?_⟩
    change Lp.compMeasurePreserving _ hproj (Lp.compMeasurePreserving _ hsec f) = f
    rw [← Lp.compMeasurePreserving_comp_apply f hsec hproj]
    refine Lp.ext_iff.mpr ((Lp.coeFn_compMeasurePreserving f (hsec.comp hproj)).trans ?_)
    have hae : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)).restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)),
        y ∈ Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ioc (a ℓ) (a ℓ + L ℓ) := by
      rw [restrict_pi_Ico_eq_restrict_pi_Ioc L a]
      exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    filter_upwards [hae] with y hy
    exact congrArg f (funext fun ℓ ↦ AddCircle.equivIoc_coe_of_mem (hy ℓ trivial))
  refine topologicalClosure_span_eq_top_of_denseRange
    (L := (Lp.compMeasurePreservingₗᵢ ℝ _ hproj).toContinuousLinearMap)
    hsurj.denseRange (span_periodizedGaussianTorusLp_closure_eq_top L a hσ₀) ?_
  ext g; simp only [Set.mem_image, Set.mem_ofPred_eq, LinearIsometry.coe_toContinuousLinearMap]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ ↦ ⟨c, hc, h⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨periodizedGaussianTorusLp L c σ₀, ⟨c, hc, rfl⟩, h⟩⟩

/-- Almost-sure $L^2$ density on the half-open periodic cell `∏_ℓ [a ℓ, a ℓ + L ℓ)` of the
infinite-width periodized Gaussian random-feature union under i.i.d. full-support parameter
sampling on `Ω × [σ_min, σ_max]` (`0 < σ_min < σ_max`). -/
theorem ae_closure_iUnion_periodizedGaussianCellIcoLp_eq_univ {d : ℕ}
    (L : Fin d → ℝ) [∀ ℓ, Fact (0 < L ℓ)] (a : Fin d → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_cell : { c : EuclideanSpace ℝ (Fin d) | ∀ ℓ, c.ofLp ℓ ∈ Set.Ico (a ℓ) (a ℓ + L ℓ) } ⊆ Ω)
    {σ_min σ_max : ℝ} (hσ_min : 0 < σ_min) (hσ_lt : σ_min < σ_max)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {θ : ℕ → Ω_prob → Ω × Set.Icc σ_min σ_max} (h_indep : ProbabilityTheory.iIndepFun θ P)
    (h_ident : ∀ j, ProbabilityTheory.IdentDistrib (θ j) (θ 0) P P)
    [Measure.IsOpenPosMeasure (P.map (θ 0))] :
    ∀ᵐ ω ∂P, closure (⋃ M : ℕ, (Submodule.span ℝ (Set.range fun j : Fin M ↦
      periodizedGaussianCellIcoLp L a (θ j.1 ω).1.1 (θ j.1 ω).2.1) :
      Set (Lp ℝ 2 (volume.restrict
        (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))))) = Set.univ := by
  have hproj : MeasurePreserving (fun y : Fin d → ℝ ↦ fun ℓ ↦ (y ℓ : AddCircle (L ℓ)))
      (volume.restrict (Set.pi Set.univ fun ℓ : Fin d ↦ Set.Ico (a ℓ) (a ℓ + L ℓ)))
      (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) := by
    rw [restrict_pi_Ico_eq_restrict_pi_Ioc L a]; exact measurePreserving_pi_quotient_Ioc L a
  have hcont : Continuous (fun p : Ω × Set.Icc σ_min σ_max ↦
      periodizedGaussianCellIcoLp L a p.1.1 p.2.1) :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ hproj).continuous.comp <|
      (ContinuousMap.toLp 2 (volume : Measure (∀ ℓ : Fin d, AddCircle (L ℓ))) ℝ).continuous.comp
        (continuous_periodizedGaussianTorus L Ω hσ_min)
  exact ae_closure_iUnion_eq_univ_of_slice hσ_min hσ_lt (periodizedGaussianCellIcoLp L a) hcont
    hΩ_cell (fun hσ₀ ↦ span_periodizedGaussianCellIcoLp_closure_eq_top L a hσ₀) h_indep h_ident

end Papers.arxiv_2608_25300
