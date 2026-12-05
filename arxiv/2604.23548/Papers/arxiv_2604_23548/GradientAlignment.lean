module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiebao Zhang, Haoyu Yan, Zhichao Sheng,
   Hongwen Yu, Shuang Ye, Haoyu Wang, Ye Shi, "Unsupervised Learning for AC Optimal Power Flow
   with Fast Physics-Aware Layer", arXiv:2604.23548 (v2), https://arxiv.org/abs/2604.23548v2, DOI:
   https://doi.org/10.1145/3744255.3811718. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2604_23548.OneStepDiff

/-!
# Gradient Directional Alignment and Asymptotic Bounds (`arXiv:2604.23548v2`)

This module formalizes the main theoretical results of Sections 4.3, 4.4.2, 5.3, and Appendix A of
Zhang et al., *Unsupervised Learning for AC Optimal Power Flow with Fast Physics-Aware Layer*
(`arXiv:2604.23548v2`, `eenergy26-28-arxiv.tex`), under standard Lean axioms:

1. Intermediate covector and parameter gradient error estimates from Appendix A
   (`eenergy26-28-arxiv.tex`, lines 1269--1400).
2. **Theorem 4.1** (`thm:gradient_direction_align`, lines 720--735; Appendix A
   `app:proof_gradient_direction_align`, lines 1252--1267, proof lines 1269--1400):
   finite-iteration cosine similarity lower bound and strict descent guarantee.
3. A concrete counterexample demonstrating that the unnormalized inner-product display
   (`thm:gradient_direction_align` display lines 726--734; `app:proof_gradient_direction_align`
   display lines 1258--1266) fails when `‖g⋆‖` is small, while the cosine-similarity bound proved
   in Appendix A (lines 1378--1399) and stated in the surrounding prose (lines 725, 1257) holds.
4. **Remark 4.1** (lines 741--755): geometric decay of `Δε_k`, convergence `ε_k → ε_∞`, and the
   asymptotic `liminf` alignment lower bound.
5. Composite-operator (`T^[K]`) asymptotic alignment guarantees, both parametric and constructive,
   together with a concrete non-vacuity witness (Section 4.3 line 777, Section 4.4.2 line 789,
   Section 5.3 line 1129 & Table 7).
-/

namespace Papers.arxiv_2604_23548

public section

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

/-! ## Section 1: Appendix A Intermediate Gradient Error Bounds -/

section AppendixABounds

variable {Ez Ex Eφ : Type*}
  [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
  [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
  {T : Ez → Ex → Ez} {x : Ex}
  {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}

/-- Norm of the exact parameter gradient equals the operator norm of `v⋆ ∘ A`. -/
theorem norm_trueGrad_eq (ha : GradientAlignmentAssumptions Eφ hc ho) :
    ‖trueGrad ha‖ = ‖(vStarCov ha).comp ha.netJac‖ := by
  rw [trueGrad_def, LinearIsometryEquiv.norm_map]

/-- Norm of the one-step approximate parameter gradient equals the operator norm of
`v^{k+1} ∘ A`. -/
theorem norm_approxGrad_eq (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) :
    ‖approxGrad ha z0 k‖ = ‖(vApproxCov ha z0 k).comp ha.netJac‖ := by
  rw [approxGrad_def, LinearIsometryEquiv.norm_map]

/-- Lower bound `C_g ≤ ‖g⋆‖` on the exact parameter gradient
(Assumption 4.3 `ass:non_vanish_grad`, lines 687--696; Appendix A proof lines 1345--1351). -/
theorem norm_trueGrad_ge_Cg (ha : GradientAlignmentAssumptions Eφ hc ho) :
    ha.Cg ≤ ‖trueGrad ha‖ := by
  rw [norm_trueGrad_eq, vStarCov_def]
  exact ha.hNonVanish

/-- The exact parameter gradient `g⋆` is nonzero (from `0 < C_g ≤ ‖g⋆‖`). -/
theorem trueGrad_ne_zero (ha : GradientAlignmentAssumptions Eφ hc ho) :
    trueGrad ha ≠ 0 := by
  intro h0
  have hCg : ha.Cg ≤ 0 := by
    have h := norm_trueGrad_ge_Cg ha
    simpa [h0] using h
  linarith [ha.hCg_pos]

/-- Gradient error representation `ĝ^{k+1} - g⋆ = toDual⁻¹ ((v^{k+1} - v⋆) ∘ A)`
(Appendix A, lines 1296--1300). -/
theorem approxGrad_sub_trueGrad (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) :
    approxGrad ha z0 k - trueGrad ha =
      (InnerProductSpace.toDual ℝ Eφ).symm
        ((vApproxCov ha z0 k - vStarCov ha).comp ha.netJac) := by
  rw [approxGrad_def, trueGrad_def, ← map_sub, ContinuousLinearMap.sub_comp]

private theorem norm_approxGrad_sub_trueGrad_le_mul (ha : GradientAlignmentAssumptions Eφ hc ho)
    (z0 : Ez) (k : ℕ) :
    ‖approxGrad ha z0 k - trueGrad ha‖ ≤ ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ := by
  rw [approxGrad_sub_trueGrad, LinearIsometryEquiv.norm_map]
  calc
    ‖(vApproxCov ha z0 k - vStarCov ha).comp ha.netJac‖
        ≤ ‖vApproxCov ha z0 k - vStarCov ha‖ * ‖ha.netJac‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖vApproxCov ha z0 k - vStarCov ha‖ * ha.σA :=
      mul_le_mul_of_nonneg_left ha.hBoundA (norm_nonneg _)
    _ = ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ := mul_comm _ _

/-- Intermediate covector error bound `‖v^{k+1} - v⋆‖ ≤ ρ L_T C_z / (1 - ρ) + ρ^k d_0 C_1`
(Appendix A, lines 1302--1336). -/
theorem norm_vApproxCov_sub_vStarCov_le (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    ‖vApproxCov ha z0 k - vStarCov ha‖ ≤
      hc.ρ * ho.LT * ha.Cz / (1 - hc.ρ) +
        hc.ρ ^ k * initialDist z0 hc.zStar *
          alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ := by
  set zk1 : Ez := fpIterate T x z0 (k + 1)
  have hzk1 : zk1 ∈ hc.Z := fpIterate_mem hc hz0 (k + 1)
  have hSplit :
      vApproxCov ha z0 k - vStarCov ha =
        (ha.aPart zk1 - ha.aPart hc.zStar) +
          (ha.bTotal zk1).comp (oneStepJacobian ho z0 k - exactImplicitJacobian hc ho) +
          (ha.bTotal zk1 - ha.bTotal hc.zStar).comp (exactImplicitJacobian hc ho) := by
    rw [vApproxCov_def, vStarCov_def]
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_add, Pi.add_apply, map_sub]
    ring
  have hDist : ‖zk1 - hc.zStar‖ ≤ hc.ρ ^ (k + 1) * initialDist z0 hc.zStar :=
    norm_fpIterate_sub_zStar_le hc hz0 (k + 1)
  have hd0 : 0 ≤ initialDist z0 hc.zStar := by
    rw [initialDist_def]
    exact norm_nonneg _
  have hTermA :
      ‖ha.aPart zk1 - ha.aPart hc.zStar‖ ≤ ha.Lx * (hc.ρ ^ (k + 1) * initialDist z0 hc.zStar) :=
    le_trans (ha.hLipA zk1 hzk1 hc.zStar hc.hzStar_mem)
      (mul_le_mul_of_nonneg_left hDist ha.hLx_nonneg)
  have hTermB1 :
      ‖(ha.bTotal zk1).comp (oneStepJacobian ho z0 k - exactImplicitJacobian hc ho)‖ ≤
        ha.Cz * (hc.ρ * ho.LT / (1 - hc.ρ) + ho.LJ * hc.ρ ^ k * initialDist z0 hc.zStar) :=
    calc
      ‖(ha.bTotal zk1).comp (oneStepJacobian ho z0 k - exactImplicitJacobian hc ho)‖
          ≤ ‖ha.bTotal zk1‖ * ‖oneStepJacobian ho z0 k - exactImplicitJacobian hc ho‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ha.Cz * (hc.ρ * ho.LT / (1 - hc.ρ) + ho.LJ * hc.ρ ^ k * initialDist z0 hc.zStar) :=
        mul_le_mul (ha.hBoundB zk1 hzk1)
          (one_step_jacobian_approx_error_geom hc ho hz0 k)
          (norm_nonneg _) ha.hCz_pos.le
  have hTermB2 :
      ‖(ha.bTotal zk1 - ha.bTotal hc.zStar).comp (exactImplicitJacobian hc ho)‖ ≤
        ha.Lz * (hc.ρ ^ (k + 1) * initialDist z0 hc.zStar) * ha.σJ :=
    calc
      ‖(ha.bTotal zk1 - ha.bTotal hc.zStar).comp (exactImplicitJacobian hc ho)‖
          ≤ ‖ha.bTotal zk1 - ha.bTotal hc.zStar‖ * ‖exactImplicitJacobian hc ho‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (ha.Lz * (hc.ρ ^ (k + 1) * initialDist z0 hc.zStar)) * ha.σJ :=
        mul_le_mul
          (le_trans (ha.hLipB zk1 hzk1 hc.zStar hc.hzStar_mem)
            (mul_le_mul_of_nonneg_left hDist ha.hLz_nonneg))
          ha.hBoundJ (norm_nonneg _)
          (mul_nonneg ha.hLz_nonneg (mul_nonneg (pow_nonneg hc.hρ_nonneg _) hd0))
  have hTri :
      ‖vApproxCov ha z0 k - vStarCov ha‖ ≤
        ‖ha.aPart zk1 - ha.aPart hc.zStar‖ +
          ‖(ha.bTotal zk1).comp (oneStepJacobian ho z0 k - exactImplicitJacobian hc ho)‖ +
          ‖(ha.bTotal zk1 - ha.bTotal hc.zStar).comp (exactImplicitJacobian hc ho)‖ := by
    rw [hSplit]
    exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  have hAlg :
      ha.Lx * (hc.ρ ^ (k + 1) * initialDist z0 hc.zStar) +
        ha.Cz * (hc.ρ * ho.LT / (1 - hc.ρ) + ho.LJ * hc.ρ ^ k * initialDist z0 hc.zStar) +
        ha.Lz * (hc.ρ ^ (k + 1) * initialDist z0 hc.zStar) * ha.σJ =
      hc.ρ * ho.LT * ha.Cz / (1 - hc.ρ) +
        hc.ρ ^ k * initialDist z0 hc.zStar * alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ := by
    rw [alignC1_def, pow_succ']
    ring
  linarith

/-- Parameter gradient error bound `‖ĝ^{k+1} - g⋆‖ ≤ σ_A (ρ L_T C_z / (1 - ρ) + ρ^k d_0 C_1)`
(Appendix A, lines 1337--1344). -/
theorem norm_approxGrad_sub_trueGrad_le (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    ‖approxGrad ha z0 k - trueGrad ha‖ ≤
      ha.σA * (hc.ρ * ho.LT * ha.Cz / (1 - hc.ρ) +
        hc.ρ ^ k * initialDist z0 hc.zStar *
          alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) :=
  le_trans (norm_approxGrad_sub_trueGrad_le_mul ha z0 k)
    (mul_le_mul_of_nonneg_left (norm_vApproxCov_sub_vStarCov_le ha hz0 k) ha.hσA_pos.le)

/-- Parameter gradient error bound expressed via `ε_k`: `‖ĝ^{k+1} - g⋆‖ ≤ ε_k * C_g`
(Appendix A, lines 1337--1344; Theorem 4.1 `thm:gradient_direction_align`, line 724). -/
theorem norm_approxGrad_sub_trueGrad_le_epsK (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) (k : ℕ) :
    ‖approxGrad ha z0 k - trueGrad ha‖ ≤
      epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
        (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k * ha.Cg := by
  have hEq :
      epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
          (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k * ha.Cg =
        ha.σA * (hc.ρ * ho.LT * ha.Cz / (1 - hc.ρ) +
          hc.ρ ^ k * initialDist z0 hc.zStar *
            alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) := by
    rw [epsK_def]
    have hCg : ha.Cg ≠ 0 := ne_of_gt ha.hCg_pos
    field_simp [hCg]
  rw [hEq]
  exact norm_approxGrad_sub_trueGrad_le ha hz0 k

/-- Inner-product lower bound `‖g⋆‖ (‖g⋆‖ - σ_A ‖Δv‖) ≤ ⟪g⋆, ĝ^{k+1}⟫`
(Appendix A, lines 1352--1368). -/
theorem inner_trueGrad_approxGrad_ge (ha : GradientAlignmentAssumptions Eφ hc ho)
    (z0 : Ez) (k : ℕ) :
    ‖trueGrad ha‖ * (‖trueGrad ha‖ - ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖) ≤
      ⟪trueGrad ha, approxGrad ha z0 k⟫ := by
  have hDecomp : approxGrad ha z0 k = trueGrad ha + (approxGrad ha z0 k - trueGrad ha) := by
    abel
  have hInner :
      ⟪trueGrad ha, approxGrad ha z0 k⟫ =
        ‖trueGrad ha‖ ^ 2 + ⟪trueGrad ha, approxGrad ha z0 k - trueGrad ha⟫ := by
    conv_lhs => rw [hDecomp]
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hCS :
      -(‖trueGrad ha‖ * ‖approxGrad ha z0 k - trueGrad ha‖) ≤
        ⟪trueGrad ha, approxGrad ha z0 k - trueGrad ha⟫ := by
    have habs := abs_real_inner_le_norm (trueGrad ha) (approxGrad ha z0 k - trueGrad ha)
    linarith [neg_abs_le ⟪trueGrad ha, approxGrad ha z0 k - trueGrad ha⟫]
  have hMul :
      ‖trueGrad ha‖ * ‖approxGrad ha z0 k - trueGrad ha‖ ≤
        ‖trueGrad ha‖ * (ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖) :=
    mul_le_mul_of_nonneg_left (norm_approxGrad_sub_trueGrad_le_mul ha z0 k) (norm_nonneg _)
  rw [hInner]
  nlinarith

/-- Approximate gradient norm upper bound `‖ĝ^{k+1}‖ ≤ ‖g⋆‖ + σ_A ‖Δv‖`
(Appendix A, lines 1369--1376). -/
theorem norm_approxGrad_le (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) :
    ‖approxGrad ha z0 k‖ ≤ ‖trueGrad ha‖ + ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ := by
  have hDecomp : approxGrad ha z0 k = trueGrad ha + (approxGrad ha z0 k - trueGrad ha) := by
    abel
  calc
    ‖approxGrad ha z0 k‖
        ≤ ‖trueGrad ha‖ + ‖approxGrad ha z0 k - trueGrad ha‖ := by
      conv_lhs => rw [hDecomp]
      exact norm_add_le _ _
    _ ≤ ‖trueGrad ha‖ + ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ :=
      add_le_add le_rfl (norm_approxGrad_sub_trueGrad_le_mul ha z0 k)

private theorem alignC1_nonneg (ha : GradientAlignmentAssumptions Eφ hc ho) :
    0 ≤ alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ := by
  rw [alignC1_def]
  have h1 : 0 ≤ ha.Lx + ha.Lz * ha.σJ :=
    add_nonneg ha.hLx_nonneg (mul_nonneg ha.hLz_nonneg ha.hσJ_pos.le)
  exact add_nonneg (mul_nonneg hc.hρ_nonneg h1) (mul_nonneg ha.hCz_pos.le ho.hLJ_nonneg)

private theorem epsInf_nonneg (ha : GradientAlignmentAssumptions Eφ hc ho) :
    0 ≤ epsInf ha.σA ha.Cg hc.ρ ho.LT ha.Cz := by
  rw [epsInf_def]
  exact mul_nonneg (div_nonneg ha.hσA_pos.le ha.hCg_pos.le)
    (div_nonneg (mul_nonneg (mul_nonneg hc.hρ_nonneg ho.hLT_nonneg) ha.hCz_pos.le)
      (sub_nonneg.mpr hc.hρ_lt_one.le))

private theorem epsK_nonneg (ha : GradientAlignmentAssumptions Eφ hc ho) (z0 : Ez) (k : ℕ) :
    0 ≤ epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
      (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k := by
  rw [epsK_def]
  have h1 : 0 ≤ hc.ρ * ho.LT * ha.Cz / (1 - hc.ρ) :=
    div_nonneg (mul_nonneg (mul_nonneg hc.hρ_nonneg ho.hLT_nonneg) ha.hCz_pos.le)
      (sub_nonneg.mpr hc.hρ_lt_one.le)
  have hd0 : 0 ≤ initialDist z0 hc.zStar := by
    rw [initialDist_def]
    exact norm_nonneg _
  have h2 : 0 ≤ hc.ρ ^ k * initialDist z0 hc.zStar *
      alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ :=
    mul_nonneg (mul_nonneg (pow_nonneg hc.hρ_nonneg k) hd0) (alignC1_nonneg ha)
  exact mul_nonneg (div_nonneg ha.hσA_pos.le ha.hCg_pos.le) (add_nonneg h1 h2)

/-- Strict positivity of `‖ĝ^{k+1}‖` when `ε_k < 1`
(totalization guard for cosine similarity). -/
theorem norm_approxGrad_pos_of_epsK_lt_one (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) {k : ℕ}
    (heps : epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
      (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k < 1) :
    0 < ‖approxGrad ha z0 k‖ := by
  set εk := epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
    (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k
  have hErr : ‖approxGrad ha z0 k - trueGrad ha‖ ≤ εk * ha.Cg :=
    norm_approxGrad_sub_trueGrad_le_epsK ha hz0 k
  have hCgLe : ha.Cg ≤ ‖trueGrad ha‖ := norm_trueGrad_ge_Cg ha
  have hε0 : 0 ≤ εk := epsK_nonneg ha z0 k
  have hErrG : ‖approxGrad ha z0 k - trueGrad ha‖ ≤ εk * ‖trueGrad ha‖ :=
    le_trans hErr (mul_le_mul_of_nonneg_left hCgLe hε0)
  have hRev : ‖trueGrad ha‖ - ‖approxGrad ha z0 k - trueGrad ha‖ ≤ ‖approxGrad ha z0 k‖ := by
    have h := norm_sub_norm_le (trueGrad ha) (approxGrad ha z0 k)
    rw [norm_sub_rev] at h
    linarith
  have hGpos : 0 < ‖trueGrad ha‖ := lt_of_lt_of_le ha.hCg_pos hCgLe
  nlinarith

/-- Nonvanishing of `ĝ^{k+1}` when `ε_k < 1`. -/
theorem approxGrad_ne_zero_of_epsK_lt_one (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) {k : ℕ}
    (heps : epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
      (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k < 1) :
    approxGrad ha z0 k ≠ 0 :=
  norm_pos_iff.mp (norm_approxGrad_pos_of_epsK_lt_one ha hz0 heps)

/-! ## Section 2: Theorem 4.1 (Gradient Directional Alignment) -/

/-- **Theorem 4.1 / Appendix A Theorem A.1** (`thm:gradient_direction_align` lines 720--735,
`app:proof_gradient_direction_align` lines 1252--1267, Appendix A proof lines 1269--1400):
whenever `ε_k < 1`, the cosine similarity between the exact parameter gradient `g⋆` and its
one-step approximation `ĝ^{k+1}` satisfies `cos(g⋆, ĝ^{k+1}) ≥ (1 - ε_k) / (1 + ε_k) > 0`. -/
theorem gradient_directional_alignment (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) {k : ℕ}
    (heps : epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
      (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k < 1) :
    let d0 := initialDist z0 hc.zStar
    let C1 := alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ
    let εk := epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k
    (1 - εk) / (1 + εk) ≤ cosineSimilarity (trueGrad ha) (approxGrad ha z0 k) ∧
      0 < (1 - εk) / (1 + εk) := by
  intro d0 C1 εk
  have hε0 : 0 ≤ εk := epsK_nonneg ha z0 k
  have hSubPos : 0 < 1 - εk := sub_pos.mpr heps
  have hAddPos : 0 < 1 + εk := by linarith
  have hFracPos : 0 < (1 - εk) / (1 + εk) := div_pos hSubPos hAddPos
  have hCgLe : ha.Cg ≤ ‖trueGrad ha‖ := norm_trueGrad_ge_Cg ha
  have hGpos : 0 < ‖trueGrad ha‖ := lt_of_lt_of_le ha.hCg_pos hCgLe
  have hApproxPos : 0 < ‖approxGrad ha z0 k‖ := norm_approxGrad_pos_of_epsK_lt_one ha hz0 heps
  have hΔv :
      ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ ≤ εk * ‖trueGrad ha‖ := by
    have h1 : ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ ≤ εk * ha.Cg := by
      have hEq :
          εk * ha.Cg = ha.σA * (hc.ρ * ho.LT * ha.Cz / (1 - hc.ρ) + hc.ρ ^ k * d0 * C1) := by
        dsimp only [εk]
        rw [epsK_def]
        have hCg : ha.Cg ≠ 0 := ne_of_gt ha.hCg_pos
        field_simp [hCg]
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (norm_vApproxCov_sub_vStarCov_le ha hz0 k) ha.hσA_pos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left hCgLe hε0)
  have hInner :
      ‖trueGrad ha‖ * ((1 - εk) * ‖trueGrad ha‖) ≤ ⟪trueGrad ha, approxGrad ha z0 k⟫ := by
    have hGe := inner_trueGrad_approxGrad_ge ha z0 k
    have hSub : (1 - εk) * ‖trueGrad ha‖ ≤
        ‖trueGrad ha‖ - ha.σA * ‖vApproxCov ha z0 k - vStarCov ha‖ := by
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hSub hGpos.le) hGe
  have hNormUpper : ‖approxGrad ha z0 k‖ ≤ (1 + εk) * ‖trueGrad ha‖ := by
    have hLe := norm_approxGrad_le ha z0 k
    linarith
  refine ⟨?_, hFracPos⟩
  rw [cosineSimilarity_eq_inner_div, div_le_div_iff₀ hAddPos (mul_pos hGpos hApproxPos)]
  calc
    (1 - εk) * (‖trueGrad ha‖ * ‖approxGrad ha z0 k‖)
        ≤ (1 - εk) * (‖trueGrad ha‖ * ((1 + εk) * ‖trueGrad ha‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNormUpper hGpos.le) hSubPos.le
    _ = (‖trueGrad ha‖ * ((1 - εk) * ‖trueGrad ha‖)) * (1 + εk) := by ring
    _ ≤ ⟪trueGrad ha, approxGrad ha z0 k⟫ * (1 + εk) :=
      mul_le_mul_of_nonneg_right hInner hAddPos.le

/-- Descent-direction corollary of Theorem 4.1 (`thm:gradient_direction_align` lines 720--735,
`app:proof_gradient_direction_align` lines 1252--1267, Appendix A proof line 1399): when
`ε_k < 1`, the inner product `⟪g⋆, ĝ^{k+1}⟫` is strictly positive. -/
theorem inner_trueGrad_approxGrad_pos (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z) {k : ℕ}
    (heps : epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz (initialDist z0 hc.zStar)
      (alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ) k < 1) :
    0 < ⟪trueGrad ha, approxGrad ha z0 k⟫ := by
  have hAlign := gradient_directional_alignment ha hz0 heps
  have hCosPos : 0 < cosineSimilarity (trueGrad ha) (approxGrad ha z0 k) :=
    lt_of_lt_of_le hAlign.2 hAlign.1
  rw [cosineSimilarity_eq_inner_div] at hCosPos
  have hGpos : 0 < ‖trueGrad ha‖ := lt_of_lt_of_le ha.hCg_pos (norm_trueGrad_ge_Cg ha)
  have hApos : 0 < ‖approxGrad ha z0 k‖ := norm_approxGrad_pos_of_epsK_lt_one ha hz0 heps
  exact (div_pos_iff_of_pos_right (mul_pos hGpos hApos)).mp hCosPos

end AppendixABounds

/-! ## Section 3: Display-Typo Counterexample for Unnormalized Inner Product -/

section Counterexample

private def ceT (z x : ℝ) : ℝ := (1 / 4 : ℝ) * z + (1 / 2 : ℝ) * x

private def ceHC : LocalContractionData ceT (0 : ℝ) where
  zStar := 0
  Z := Set.univ
  JzT := fun _ => (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  ρ := 1 / 4
  hρ_nonneg := by norm_num
  hρ_lt_one := by norm_num
  hZ_convex := convex_univ
  hzStar_mem := Set.mem_univ 0
  hFixed := by simp [ceT]
  hMapsTo := fun _ _ => Set.mem_univ _
  hHasFDeriv := fun z _ => by
    have h1 : HasFDerivAt (fun z' : ℝ => (1 / 4 : ℝ) * z')
        ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) z :=
      (hasFDerivAt_id z).const_mul (1 / 4 : ℝ)
    simpa [ceT] using h1
  hOpNorm := fun _ _ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    simp

private def ceHO : OneStepJacobianAssumptions ceT (0 : ℝ) ceHC where
  JxT := fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  LT := 1 / 2
  LJ := 0
  hLT_nonneg := by norm_num
  hLJ_nonneg := by norm_num
  hHasFDerivX := fun z _ => by
    have hconst : HasFDerivAt (fun _ : ℝ => (1 / 4 : ℝ) * z) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) :=
      hasFDerivAt_const ((1 / 4 : ℝ) * z) (0 : ℝ)
    have hlin : HasFDerivAt (fun x' : ℝ => (1 / 2 : ℝ) * x')
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
      (hasFDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have hsum : HasFDerivAt (fun x' : ℝ => ceT z x')
        ((0 : ℝ →L[ℝ] ℝ) + (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
      hconst.add hlin
    simpa only [zero_add] using hsum
  hLipschitzX := fun z _ => by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 / 2 : ℝ) (by norm_num)]
    have hsub : ceT z x₁ - ceT z x₂ = (1 / 2 : ℝ) * (x₁ - x₂) := by
      dsimp only [ceT]
      ring
    rw [hsub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  hLipschitzJx := fun _ _ _ _ => by simp

private theorem ce_exactImplicitJacobian :
    exactImplicitJacobian ceHC ceHO = (2 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  have hNormLt : ‖ceHC.JzT ceHC.zStar‖ < 1 :=
    lt_of_le_of_lt (ceHC.hOpNorm ceHC.zStar ceHC.hzStar_mem) ceHC.hρ_lt_one
  let u : (ℝ →L[ℝ] ℝ)ˣ := Units.oneSub (ceHC.JzT ceHC.zStar) hNormLt
  have huEq : u.val = (3 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    change (1 : ℝ →L[ℝ] ℝ) - (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ = _
    ext
    simp
    norm_num
  have hInvEq : u⁻¹.val = (4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    have hMul : u.val.comp ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = 1 := by
      rw [huEq]
      ext
      simp
    calc
      u⁻¹.val = u⁻¹.val * 1 := (mul_one _).symm
      _ = u⁻¹.val * (u.val * ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) := by rw [← hMul]; rfl
      _ = (u⁻¹.val * u.val) * ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := (mul_assoc _ _ _).symm
      _ = 1 * ((4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by rw [u.inv_mul]
      _ = (4 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := one_mul _
  rw [exactImplicitJacobian_def]
  change u⁻¹.val.comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) = _
  rw [hInvEq]
  ext
  simp
  norm_num

private def ceHA : GradientAlignmentAssumptions ℝ ceHC ceHO where
  aPart := fun _ => 0
  bTotal := fun _ => ContinuousLinearMap.id ℝ ℝ
  netJac := (3 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  Lx := 0
  Lz := 0
  Cz := 1
  Cg := 1 / 4
  σA := 3 / 8
  σJ := 2 / 3
  hLx_nonneg := by norm_num
  hLz_nonneg := by norm_num
  hCz_pos := by norm_num
  hCg_pos := by norm_num
  hσA_pos := by norm_num
  hσJ_pos := by norm_num
  hLipA := fun _ _ _ _ => by simp
  hLipB := fun _ _ _ _ => by simp
  hBoundB := fun _ _ => ContinuousLinearMap.norm_id_le
  hNonVanish := by
    rw [ce_exactImplicitJacobian]
    have hEq :
        ((0 : ℝ →L[ℝ] ℝ) +
          (ContinuousLinearMap.id ℝ ℝ).comp ((2 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).comp
            ((3 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℝ) =
          (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp
      norm_num
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ContinuousLinearMap.norm_id]
    norm_num
  hBoundA := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8),
      ContinuousLinearMap.norm_id]
    norm_num
  hBoundJ := by
    rw [ce_exactImplicitJacobian, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), ContinuousLinearMap.norm_id]
    norm_num

/-- Counterexample to the literal unnormalized inner-product display in Theorem 4.1
(`thm:gradient_direction_align` lines 720--735, display lines 726--734) and Appendix A
Theorem A.1 (`app:proof_gradient_direction_align` lines 1252--1267, display lines 1258--1266):
on a non-degenerate contraction `T(z, x) = (1/4) z + (1/2) x` with `ε_0 = 1/4 < 1`, all
assumptions hold and `cos(g⋆, ĝ^1) = 1 ≥ 3/5 = (1 - ε_0)/(1 + ε_0)`, whereas
`⟪g⋆, ĝ^1⟫ = 3/64 < 3/5`. -/
theorem unnormalized_inner_product_display_counterexample :
    ∃ (T : ℝ → ℝ → ℝ) (x : ℝ) (hc : LocalContractionData T x)
      (ho : OneStepJacobianAssumptions T x hc)
      (ha : GradientAlignmentAssumptions ℝ hc ho) (z0 : ℝ) (k : ℕ),
      z0 ∈ hc.Z ∧
      let d0 := initialDist z0 hc.zStar
      let C1 := alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ
      let εk := epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k
      εk < 1 ∧
      ⟪trueGrad ha, approxGrad ha z0 k⟫ < (1 - εk) / (1 + εk) ∧
      (1 - εk) / (1 + εk) ≤ cosineSimilarity (trueGrad ha) (approxGrad ha z0 k) ∧
      0 < (1 - εk) / (1 + εk) := by
  refine ⟨ceT, 0, ceHC, ceHO, ceHA, 0, 0, Set.mem_univ 0, ?_⟩
  dsimp only
  have hε :
      epsK ceHA.σA ceHA.Cg ceHC.ρ ceHO.LT ceHA.Cz (initialDist (0 : ℝ) ceHC.zStar)
        (alignC1 ceHC.ρ ceHA.Lx ceHA.Lz ceHA.σJ ceHA.Cz ceHO.LJ) 0 = 1 / 4 := by
    rw [epsK_def, initialDist_def, alignC1_def]
    change ((3 / 8 : ℝ) / (1 / 4 : ℝ)) *
      ((1 / 4 : ℝ) * (1 / 2 : ℝ) * 1 / (1 - 1 / 4) +
        (1 / 4 : ℝ) ^ 0 * ‖(0 : ℝ) - 0‖ * ((1 / 4 : ℝ) * (0 + 0 * (2 / 3)) + 1 * 0)) = 1 / 4
    norm_num
  have hεLt :
      epsK ceHA.σA ceHA.Cg ceHC.ρ ceHO.LT ceHA.Cz (initialDist (0 : ℝ) ceHC.zStar)
        (alignC1 ceHC.ρ ceHA.Lx ceHA.Lz ceHA.σJ ceHA.Cz ceHO.LJ) 0 < 1 := by
    rw [hε]
    norm_num
  have hTrue : trueGrad ceHA = (1 / 4 : ℝ) := by
    have hInner1 : ⟪trueGrad ceHA, (1 : ℝ)⟫ = (1 / 4 : ℝ) := by
      rw [trueGrad_def, InnerProductSpace.toDual_symm_apply, vStarCov_def]
      change ((0 : ℝ →L[ℝ] ℝ) + (ContinuousLinearMap.id ℝ ℝ).comp
        (exactImplicitJacobian ceHC ceHO)).comp
        ((3 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 1 / 4
      rw [ce_exactImplicitJacobian]
      simp
      norm_num
    simpa [RCLike.inner_apply] using hInner1
  have hApprox : approxGrad ceHA 0 0 = (3 / 16 : ℝ) := by
    have hInner1 : ⟪approxGrad ceHA 0 0, (1 : ℝ)⟫ = (3 / 16 : ℝ) := by
      rw [approxGrad_def, InnerProductSpace.toDual_symm_apply, vApproxCov_def,
        oneStepJacobian_def]
      change ((0 : ℝ →L[ℝ] ℝ) + (ContinuousLinearMap.id ℝ ℝ).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).comp
        ((3 / 8 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 3 / 16
      simp
      norm_num
    simpa [RCLike.inner_apply] using hInner1
  have hAlign := gradient_directional_alignment ceHA (Set.mem_univ (0 : ℝ)) hεLt
  refine ⟨hεLt, ?_, hAlign.1, hAlign.2⟩
  rw [hε, hTrue, hApprox, RCLike.inner_apply]
  norm_num

end Counterexample

/-! ## Section 4: Remark 4.1 (Asymptotic Alignment Lower Bound) -/

section Remark41

/-- The transient forward-pass error `Δε_k = (σ_A / C_g) * ρ^k * d_0 * C_1` decays
geometrically to `0` as `k → ∞` (Remark 4.1, lines 741--755). -/
theorem tendsto_deltaEpsK_zero (σA Cg ρ d0 C1 : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (deltaEpsK σA Cg ρ d0 C1) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ => ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hmul :
      Tendsto (fun k : ℕ => (σA / Cg) * (ρ ^ k * d0 * C1)) atTop (𝓝 0) := by
    simpa [zero_mul, mul_zero] using ((hpow.mul_const d0).mul_const C1).const_mul (σA / Cg)
  have hEq : deltaEpsK σA Cg ρ d0 C1 = fun k => (σA / Cg) * (ρ ^ k * d0 * C1) :=
    funext fun k => deltaEpsK_def σA Cg ρ d0 C1 k
  rwa [hEq]

/-- The total relative gradient error bound `ε_k` converges to `ε_∞` as `k → ∞`
(Remark 4.1, lines 741--755). -/
theorem tendsto_epsK_epsInf (σA Cg ρ LT Cz d0 C1 : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (epsK σA Cg ρ LT Cz d0 C1) atTop (𝓝 (epsInf σA Cg ρ LT Cz)) := by
  have hEq : epsK σA Cg ρ LT Cz d0 C1 =
      fun k => epsInf σA Cg ρ LT Cz + deltaEpsK σA Cg ρ d0 C1 k :=
    funext fun k => epsK_eq_epsInf_add_deltaEpsK σA Cg ρ LT Cz d0 C1 k
  rw [hEq]
  simpa [add_zero] using tendsto_const_nhds.add (tendsto_deltaEpsK_zero σA Cg ρ d0 C1 hρ0 hρ1)

/-- Whenever `ε_∞ < 1`, the condition `ε_k < 1` holds for all sufficiently large `k`
(Remark 4.1, lines 741--755). -/
theorem eventually_epsK_lt_one (σA Cg ρ LT Cz d0 C1 : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hInf : epsInf σA Cg ρ LT Cz < 1) :
    ∀ᶠ k : ℕ in atTop, epsK σA Cg ρ LT Cz d0 C1 k < 1 :=
  (tendsto_epsK_epsInf σA Cg ρ LT Cz d0 C1 hρ0 hρ1).eventually (Iio_mem_nhds hInf)

/-- **Remark 4.1** (*Asymptotic Alignment Lower Bound*, lines 741--755): provided `ε_∞ < 1`, the
asymptotic cosine similarity satisfies
`liminf_{k → ∞} cos(g⋆, ĝ^{k+1}) ≥ (1 - ε_∞) / (1 + ε_∞) > 0`. -/
theorem asymptotic_alignment_lower_bound
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    {z0 : Ez} (hz0 : z0 ∈ hc.Z)
    (hInf : epsInf ha.σA ha.Cg hc.ρ ho.LT ha.Cz < 1) :
    let εInf := epsInf ha.σA ha.Cg hc.ρ ho.LT ha.Cz
    (1 - εInf) / (1 + εInf) ≤
      Filter.liminf (fun k => cosineSimilarity (trueGrad ha) (approxGrad ha z0 k)) atTop ∧
      0 < (1 - εInf) / (1 + εInf) := by
  intro εInf
  set d0 := initialDist z0 hc.zStar
  set C1 := alignC1 hc.ρ ha.Lx ha.Lz ha.σJ ha.Cz ho.LJ
  have hεInf0 : 0 ≤ εInf := epsInf_nonneg ha
  have hSubPos : 0 < 1 - εInf := sub_pos.mpr hInf
  have hAddPos : 0 < 1 + εInf := by linarith
  have hFracPos : 0 < (1 - εInf) / (1 + εInf) := div_pos hSubPos hAddPos
  refine ⟨?_, hFracPos⟩
  let u : ℕ → ℝ := fun k =>
    (1 - epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k) /
      (1 + epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k)
  let v : ℕ → ℝ := fun k => cosineSimilarity (trueGrad ha) (approxGrad ha z0 k)
  have hLimEps :
      Tendsto (epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1) atTop (𝓝 εInf) :=
    tendsto_epsK_epsInf ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 hc.hρ_nonneg hc.hρ_lt_one
  have hLimU : Tendsto u atTop (𝓝 ((1 - εInf) / (1 + εInf))) := by
    have hNum : Tendsto (fun k => 1 - epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k)
        atTop (𝓝 (1 - εInf)) := tendsto_const_nhds.sub hLimEps
    have hDen : Tendsto (fun k => 1 + epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k)
        atTop (𝓝 (1 + εInf)) := tendsto_const_nhds.add hLimEps
    exact (hNum.div hDen (ne_of_gt hAddPos)).congr (fun k => Pi.div_apply _ _ k)
  have hEvLt : ∀ᶠ k : ℕ in atTop, epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k < 1 :=
    eventually_epsK_lt_one ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 hc.hρ_nonneg hc.hρ_lt_one hInf
  have hEvLe : ∀ᶠ k : ℕ in atTop, u k ≤ v k := by
    filter_upwards [hEvLt] with k hk
    exact (gradient_directional_alignment ha hz0 hk).1
  have huBdd : IsBoundedUnder (· ≥ ·) atTop u := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hEvLt] with k hk
    have h0 : 0 ≤ epsK ha.σA ha.Cg hc.ρ ho.LT ha.Cz d0 C1 k := epsK_nonneg ha z0 k
    exact div_nonneg (sub_nonneg.mpr hk.le) (by linarith)
  have hvCobdd : IsCoboundedUnder (· ≥ ·) atTop v := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨1, Filter.eventually_map.mpr ?_⟩
    filter_upwards with k
    exact InnerProductSpace.cosineSimilarity_le_one (trueGrad ha) (approxGrad ha z0 k)
  rw [← hLimU.liminf_eq]
  exact Filter.liminf_le_liminf hEvLe huBdd hvCobdd

end Remark41

/-! ## Section 5: Composite Operator `T^[K]` Asymptotic Alignment Guarantee -/

section CompositeAlignment

/-- For any contracting fixed-point operator `T` with `0 ≤ ρ < 1` and uniform parameter
bounds `(σ_A, C_g, L_T, C_z)`, there exists a block length `K ≥ 1` such that the composite
asymptotic error satisfies `ε_∞(T^[K]) < 1`, guaranteeing strictly positive asymptotic
cosine-similarity alignment for any `K`-step composite block satisfying those bounds
(Section 4.3 line 777, Section 4.4.2 line 789, Section 5.3 line 1129 & Table 7,
Remark 4.1 lines 741--755). -/
theorem exists_composite_asymptotic_alignment
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex} (hc : LocalContractionData T x)
    {σA Cg LT Cz : ℝ} (hσA : 0 < σA) (hCg : 0 < Cg) (hLT : 0 ≤ LT) :
    ∃ (K : ℕ) (hK : 1 ≤ K),
      epsInf σA Cg (hc.ρ ^ K) (LT / (1 - hc.ρ)) Cz < 1 ∧
      ∀ (hoK : OneStepJacobianAssumptions (compositeOp T K) x
          (compositeOp_localContractionData hc K hK))
        (haK : GradientAlignmentAssumptions Eφ
          (compositeOp_localContractionData hc K hK) hoK),
        hoK.LT ≤ LT / (1 - hc.ρ) →
        haK.σA ≤ σA →
        Cg ≤ haK.Cg →
        haK.Cz ≤ Cz →
        ∀ {z0 : Ez}, z0 ∈ hc.Z →
          let εInfK := epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz
          (1 - εInfK) / (1 + εInfK) ≤
            Filter.liminf
              (fun k => cosineSimilarity (trueGrad haK) (approxGrad haK z0 k)) atTop ∧
            0 < (1 - εInfK) / (1 + εInfK) := by
  rcases exists_composite_epsInf_lt_one σA Cg hc.ρ LT Cz hc.hρ_nonneg hc.hρ_lt_one with
    ⟨K, hK, hEpsLt⟩
  refine ⟨K, hK, hEpsLt, ?_⟩
  intro hoK haK hLTK hσAK hCgK hCzK z0 hz0
  have hρK0 : 0 ≤ hc.ρ ^ K := pow_nonneg hc.hρ_nonneg K
  have hρK1 : hc.ρ ^ K < 1 := pow_lt_one₀ hc.hρ_nonneg hc.hρ_lt_one (by omega)
  have hDenPos : 0 < 1 - hc.ρ ^ K := sub_pos.mpr hρK1
  have hFrac1 : haK.σA / haK.Cg ≤ σA / Cg := by
    calc
      haK.σA / haK.Cg ≤ σA / haK.Cg := div_le_div_of_nonneg_right hσAK haK.hCg_pos.le
      _ ≤ σA / Cg := div_le_div_of_nonneg_left hσA.le hCg hCgK
  have hFrac2 :
      hc.ρ ^ K * hoK.LT * haK.Cz / (1 - hc.ρ ^ K) ≤
        hc.ρ ^ K * (LT / (1 - hc.ρ)) * Cz / (1 - hc.ρ ^ K) := by
    have hNum :
        hc.ρ ^ K * hoK.LT * haK.Cz ≤ hc.ρ ^ K * (LT / (1 - hc.ρ)) * Cz :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLTK hρK0) hCzK haK.hCz_pos.le
        (mul_nonneg hρK0 (div_nonneg hLT (sub_nonneg.mpr hc.hρ_lt_one.le)))
    exact div_le_div_of_nonneg_right hNum hDenPos.le
  have hInfK : epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz < 1 := by
    have hLe :
        epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz ≤
          epsInf σA Cg (hc.ρ ^ K) (LT / (1 - hc.ρ)) Cz := by
      rw [epsInf_def, epsInf_def]
      exact mul_le_mul hFrac1 hFrac2
        (div_nonneg (mul_nonneg (mul_nonneg hρK0 hoK.hLT_nonneg) haK.hCz_pos.le) hDenPos.le)
        (div_nonneg hσA.le hCg.le)
    exact lt_of_le_of_lt hLe hEpsLt
  have hInfK' :
      epsInf haK.σA haK.Cg (compositeOp_localContractionData hc K hK).ρ hoK.LT haK.Cz < 1 := by
    simpa [compositeOp_localContractionData_ρ] using hInfK
  have hz0' : z0 ∈ (compositeOp_localContractionData hc K hK).Z := by
    simpa [compositeOp_localContractionData_Z] using hz0
  simpa [compositeOp_localContractionData_ρ] using
    asymptotic_alignment_lower_bound haK hz0' hInfK'

/-- Constructive `GradientAlignmentAssumptions` package for the `K`-fold composite operator
`T^[K]` (`K ≥ 1`): given `hoK` satisfying `hoK.JxT z⋆ = compositeJxT hc ho K z⋆`, the exact
implicit sensitivity Jacobian `J^{ID}_x z⋆(T^[K])` equals `J^{ID}_x z⋆(T)` by
`exactImplicitJacobian_compositeOp`, so all loss-gradient assumptions and bounds `(L_x, L_z, C_z,
C_g, σ_A, σ_J)` transfer unchanged (Section 4.3 line 777, Section 4.4.2 line 789,
Section 5.3 line 1129 & Table 7). -/
def compositeOp_gradientAlignmentAssumptions
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    GradientAlignmentAssumptions Eφ (compositeOp_localContractionData hc K hK) hoK where
  aPart := ha.aPart
  bTotal := ha.bTotal
  netJac := ha.netJac
  Lx := ha.Lx
  Lz := ha.Lz
  Cz := ha.Cz
  Cg := ha.Cg
  σA := ha.σA
  σJ := ha.σJ
  hLx_nonneg := ha.hLx_nonneg
  hLz_nonneg := ha.hLz_nonneg
  hCz_pos := ha.hCz_pos
  hCg_pos := ha.hCg_pos
  hσA_pos := ha.hσA_pos
  hσJ_pos := ha.hσJ_pos
  hLipA := fun z₁ hz₁ z₂ hz₂ => by
    rw [compositeOp_localContractionData_Z] at hz₁ hz₂
    exact ha.hLipA z₁ hz₁ z₂ hz₂
  hLipB := fun z₁ hz₁ z₂ hz₂ => by
    rw [compositeOp_localContractionData_Z] at hz₁ hz₂
    exact ha.hLipB z₁ hz₁ z₂ hz₂
  hBoundB := fun z hz => by
    rw [compositeOp_localContractionData_Z] at hz
    exact ha.hBoundB z hz
  hNonVanish := by
    rw [compositeOp_localContractionData_zStar,
      exactImplicitJacobian_compositeOp hc ho hK hoK hJxStar]
    exact ha.hNonVanish
  hBoundA := ha.hBoundA
  hBoundJ := by
    rw [exactImplicitJacobian_compositeOp hc ho hK hoK hJxStar]
    exact ha.hBoundJ

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_aPart
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).aPart = ha.aPart := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_bTotal
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).bTotal = ha.bTotal := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_netJac
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).netJac = ha.netJac := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_Lx
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).Lx = ha.Lx := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_Lz
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).Lz = ha.Lz := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_Cz
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).Cz = ha.Cz := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_Cg
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).Cg = ha.Cg := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_σA
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).σA = ha.σA := by
  rfl

@[simp]
theorem compositeOp_gradientAlignmentAssumptions_σJ
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar).σJ = ha.σJ := by
  rfl

@[simp]
theorem vStarCov_compositeOp_gradientAlignmentAssumptions
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    vStarCov (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar) = vStarCov ha := by
  rw [vStarCov_def, vStarCov_def,
    compositeOp_gradientAlignmentAssumptions_aPart,
    compositeOp_gradientAlignmentAssumptions_bTotal,
    compositeOp_localContractionData_zStar,
    exactImplicitJacobian_compositeOp hc ho hK hoK hJxStar]

@[simp]
theorem trueGrad_compositeOp_gradientAlignmentAssumptions
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    {hc : LocalContractionData T x} {ho : OneStepJacobianAssumptions T x hc}
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    (K : ℕ) (hK : 1 ≤ K)
    (hoK : OneStepJacobianAssumptions (compositeOp T K) x
      (compositeOp_localContractionData hc K hK))
    (hJxStar : hoK.JxT hc.zStar = compositeJxT hc ho K hc.zStar) :
    trueGrad (compositeOp_gradientAlignmentAssumptions ha K hK hoK hJxStar) = trueGrad ha := by
  rw [trueGrad_def, trueGrad_def,
    vStarCov_compositeOp_gradientAlignmentAssumptions,
    compositeOp_gradientAlignmentAssumptions_netJac]

/-- Constructive composite-operator asymptotic alignment guarantee: under joint Fréchet
differentiability along `Z × {x}`, uniform `Z`-invariance and `z`-contraction across inputs `x'`,
uniform `L_T`-Lipschitz continuity in `x'`, and `L_{zz}`-Lipschitz continuity of `J_z T(·, x)`
on `Z`, there exists a block depth `K ≥ 1` whose constructively built packages
`hoK = compositeOp_oneStepJacobianAssumptions ...` and
`haK = compositeOp_gradientAlignmentAssumptions ...` satisfy `ε_∞(T^[K]) < 1` and
`liminf_{k → ∞} cos(g⋆, ĝ^{k+1}(T^[K])) ≥ (1 - ε_∞(T^[K])) / (1 + ε_∞(T^[K])) > 0` for every
`z_0 ∈ Z` (Section 4.3 line 777, Section 4.4.2 line 789, Section 5.3 line 1129 & Table 7,
Remark 4.1 lines 741--755). -/
theorem exists_composite_asymptotic_alignment_constructive
    {Ez Ex Eφ : Type*}
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [CompleteSpace Ez]
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Eφ] [InnerProductSpace ℝ Eφ] [CompleteSpace Eφ]
    {T : Ez → Ex → Ez} {x : Ex}
    (hc : LocalContractionData T x) (ho : OneStepJacobianAssumptions T x hc)
    (ha : GradientAlignmentAssumptions Eφ hc ho)
    {Lzz : ℝ} (hLzz : 0 ≤ Lzz)
    (hJoint : ∀ w ∈ hc.Z,
      HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
    (hMapsAll : ∀ x', ∀ w ∈ hc.Z, T w x' ∈ hc.Z)
    (hLipZAll : ∀ x', ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖T z₁ x' - T z₂ x'‖ ≤ hc.ρ * ‖z₁ - z₂‖)
    (hLipXAll : ∀ w ∈ hc.Z, LipschitzWith (Real.toNNReal ho.LT) (fun x' => T w x'))
    (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z, ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖) :
    ∃ (K : ℕ) (hK : 1 ≤ K),
      let hoK := compositeOp_oneStepJacobianAssumptions hc ho hLzz hJoint hMapsAll hLipZAll
        hLipXAll hLipJz K hK
      let haK := compositeOp_gradientAlignmentAssumptions ha K hK hoK
        (congrFun (compositeOp_oneStepJacobianAssumptions_JxT hc ho hLzz hJoint hMapsAll hLipZAll
          hLipXAll hLipJz K hK) hc.zStar)
      epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz < 1 ∧
      ∀ {z0 : Ez}, z0 ∈ hc.Z →
        let εInfK := epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz
        (1 - εInfK) / (1 + εInfK) ≤
          Filter.liminf
            (fun k => cosineSimilarity (trueGrad haK) (approxGrad haK z0 k)) atTop ∧
          0 < (1 - εInfK) / (1 + εInfK) := by
  rcases exists_composite_asymptotic_alignment (Eφ := Eφ) hc ha.hσA_pos ha.hCg_pos ho.hLT_nonneg
    (Cz := ha.Cz) with ⟨K, hK, hEpsLt, hAlign⟩
  refine ⟨K, hK, ?_, ?_⟩
  · simpa only [compositeOp_gradientAlignmentAssumptions_σA,
      compositeOp_gradientAlignmentAssumptions_Cg,
      compositeOp_oneStepJacobianAssumptions_LT,
      compositeOp_gradientAlignmentAssumptions_Cz] using hEpsLt
  · intro z0 hz0
    dsimp only
    exact hAlign
      (compositeOp_oneStepJacobianAssumptions hc ho hLzz hJoint hMapsAll hLipZAll
        hLipXAll hLipJz K hK)
      (compositeOp_gradientAlignmentAssumptions ha K hK _
        (congrFun (compositeOp_oneStepJacobianAssumptions_JxT hc ho hLzz hJoint hMapsAll hLipZAll
          hLipXAll hLipJz K hK) hc.zStar))
      (le_of_eq (compositeOp_oneStepJacobianAssumptions_LT hc ho hLzz hJoint hMapsAll hLipZAll
        hLipXAll hLipJz K hK))
      (le_of_eq (compositeOp_gradientAlignmentAssumptions_σA ha K hK _ _))
      (le_of_eq (compositeOp_gradientAlignmentAssumptions_Cg ha K hK _ _).symm)
      (le_of_eq (compositeOp_gradientAlignmentAssumptions_Cz ha K hK _ _))
      hz0

/-- Non-vacuity witness for `exists_composite_asymptotic_alignment_constructive`: on the
non-degenerate contraction `T(z, x) = (1/4) z + (1/2) x` with `ρ = 1/4`, `L_T = 1/2`,
`L_{zz} = 0`, and `z_0 = 0 ∈ Z`, all hypotheses of
`exists_composite_asymptotic_alignment_constructive` hold simultaneously and yield a composite
depth `K ≥ 1` with `ε_∞(T^[K]) < 1` and strictly positive asymptotic cosine-similarity
alignment under standard Lean axioms (Section 4.3 line 777, Section 4.4.2 line 789,
Section 5.3 line 1129 & Table 7). -/
theorem composite_asymptotic_alignment_nonvacuity :
    ∃ (T : ℝ → ℝ → ℝ) (x : ℝ) (hc : LocalContractionData T x)
      (ho : OneStepJacobianAssumptions T x hc)
      (ha : GradientAlignmentAssumptions ℝ hc ho) (Lzz : ℝ) (z0 : ℝ),
      0 < hc.ρ ∧ 0 < ho.LT ∧ z0 ∈ hc.Z ∧ (∃ z' ∈ hc.Z, z' ≠ hc.zStar) ∧
      ∃ (hLzz : 0 ≤ Lzz)
        (hJoint : ∀ w ∈ hc.Z,
          HasFDerivAt (Function.uncurry T) ((hc.JzT w).coprod (ho.JxT w)) (w, x))
        (hMapsAll : ∀ x', ∀ w ∈ hc.Z, T w x' ∈ hc.Z)
        (hLipZAll : ∀ x', ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z,
          ‖T z₁ x' - T z₂ x'‖ ≤ hc.ρ * ‖z₁ - z₂‖)
        (hLipXAll : ∀ w ∈ hc.Z, LipschitzWith (Real.toNNReal ho.LT) (fun x' => T w x'))
        (hLipJz : ∀ z₁ ∈ hc.Z, ∀ z₂ ∈ hc.Z,
          ‖hc.JzT z₁ - hc.JzT z₂‖ ≤ Lzz * ‖z₁ - z₂‖),
        ∃ (K : ℕ) (hK : 1 ≤ K),
          let hoK := compositeOp_oneStepJacobianAssumptions hc ho hLzz hJoint hMapsAll hLipZAll
            hLipXAll hLipJz K hK
          let haK := compositeOp_gradientAlignmentAssumptions ha K hK hoK
            (congrFun (compositeOp_oneStepJacobianAssumptions_JxT hc ho hLzz hJoint hMapsAll
              hLipZAll hLipXAll hLipJz K hK) hc.zStar)
          epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz < 1 ∧
          let εInfK := epsInf haK.σA haK.Cg (hc.ρ ^ K) hoK.LT haK.Cz
          (1 - εInfK) / (1 + εInfK) ≤
            Filter.liminf
              (fun k => cosineSimilarity (trueGrad haK) (approxGrad haK z0 k)) atTop ∧
            0 < (1 - εInfK) / (1 + εInfK) := by
  have hJoint : ∀ w ∈ ceHC.Z,
      HasFDerivAt (Function.uncurry ceT) ((ceHC.JzT w).coprod (ceHO.JxT w)) (w, (0 : ℝ)) := by
    intro w _
    have hFun : Function.uncurry ceT = ⇑((ceHC.JzT w).coprod (ceHO.JxT w)) := by
      funext ⟨z', x'⟩
      simp [ceT, ceHC, ceHO]
    rw [hFun]
    exact ((ceHC.JzT w).coprod (ceHO.JxT w)).hasFDerivAt
  have hMapsAll : ∀ x', ∀ w ∈ ceHC.Z, ceT w x' ∈ ceHC.Z := fun _ _ _ => Set.mem_univ _
  have hLipZAll : ∀ x', ∀ z₁ ∈ ceHC.Z, ∀ z₂ ∈ ceHC.Z,
      ‖ceT z₁ x' - ceT z₂ x'‖ ≤ ceHC.ρ * ‖z₁ - z₂‖ := by
    intro x' z₁ _ z₂ _
    have hsub : ceT z₁ x' - ceT z₂ x' = (1 / 4 : ℝ) * (z₁ - z₂) := by
      dsimp only [ceT]
      ring
    rw [hsub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rfl
  have hLipJz : ∀ z₁ ∈ ceHC.Z, ∀ z₂ ∈ ceHC.Z,
      ‖ceHC.JzT z₁ - ceHC.JzT z₂‖ ≤ (0 : ℝ) * ‖z₁ - z₂‖ := by
    intro _ _ _ _
    simp [ceHC]
  rcases exists_composite_asymptotic_alignment_constructive ceHC ceHO ceHA
    (le_rfl : (0 : ℝ) ≤ 0) hJoint hMapsAll hLipZAll ceHO.hLipschitzX hLipJz with
    ⟨K, hK, hEpsLt, hAlign⟩
  refine ⟨ceT, 0, ceHC, ceHO, ceHA, 0, 0, by simp [ceHC], by simp [ceHO], Set.mem_univ 0,
    ⟨1, Set.mem_univ 1, one_ne_zero⟩, (le_rfl : (0 : ℝ) ≤ 0), hJoint, hMapsAll, hLipZAll,
    ceHO.hLipschitzX, hLipJz, K, hK, hEpsLt, hAlign (Set.mem_univ 0)⟩

end CompositeAlignment

end

end

end Papers.arxiv_2604_23548
