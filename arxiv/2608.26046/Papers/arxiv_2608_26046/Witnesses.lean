module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26046.ClassicalStability
public import Papers.arxiv_2608_26046.WeakStability

import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Intended-Domain Joint Non-Vacuity Witnesses on `B(0, 1) ⊆ ℝ³`

Formalizes intended-domain joint non-vacuity witnesses on the 3D open unit ball
$B(0, 1) \subseteq \mathbb{R}^3$ for:

- `IsClassicalCHNS` (steady off-well equilibrium with strictly positive physical energy,
  phase mass conservation, and energy dissipation law);
- `IsChnsSchemeClassical` and `unconditional_stability_classical` (using Section 4.1 parameters
  with `u 0 ≠ 0`, non-constant `φ 0, q 0, μ 0`, strictly positive spatial energy, and strictly
  positive numerical dissipation);
- `IsChnsSchemeWeak` and `unconditional_stability_weak` (using Section 4.1 parameters on
  `unitBallOpen3` with `u 0 ≠ 0`, `W1p.gradient (φ 0) ≠ 0`, `W1p.gradient (μ 0) ≠ 0`,
  non-constant `q 0 ≠ 0`, strictly positive spatial energy, and strictly positive numerical
  dissipation).

## Main declarations

- `unitBallOpen3`, `unitBallOpen3_def`, `coe_unitBallOpen3`.
- `nonvacuous_IsClassicalCHNS`, `exists_nondegenerate_classical_scheme`,
  `exists_nondegenerate_weak_scheme`, `exists_nontrivial_solenoidal_velocity`,
  `nonvacuous_unconditional_stability_classical`, `nonvacuous_unconditional_stability_weak`.

## Source correspondence

- `CHNS_final.tex`:
  - Sections `\label{model}` & `\label{uncon_stab}`: intended-domain joint non-vacuity of
    `IsClassicalCHNS`, `IsChnsSchemeClassical`, `IsChnsSchemeWeak`,
    `unconditional_stability_classical`, and `unconditional_stability_weak` on
    $B(0, 1) \subseteq \mathbb{R}^3$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace

section NonVacuityWitnesses

/-- The open unit ball $B(0, 1) \subseteq \mathbb{R}^3$ as an element of `Opens`. -/
def unitBallOpen3 : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional unfolding of `unitBallOpen3`. -/
theorem unitBallOpen3_def :
    unitBallOpen3 = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_unitBallOpen3 :
    (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1 := by rfl

private lemma volume_real_unitBall3_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne

lemma isBoundedLipschitzDomain_unitBallOpen3 :
    IsBoundedLipschitzDomain (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  coe_unitBallOpen3.symm ▸
    MeasureTheory.isBoundedLipschitzDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one

/-- Exact annihilating weight sequence for `(bdfDiff 0.8, interpOp 0.8 1 1e-5)` at `n = 1`
with `c 0 = 1` and `c 2 - 2 * c 1 + c 0 = 125000 / 192499 ≠ 0`. -/
private def witnessCoeff (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => 29999 / 192499
  | 2 => -7501 / 192499
  | _ => 0

private lemma witnessCoeff_bdf :
    bdfDiff (0.8 : ℝ) (witnessCoeff 0) (witnessCoeff 1) (witnessCoeff 2) = 0 := by
  rw [bdfDiff_def, witnessCoeff, witnessCoeff, witnessCoeff]
  norm_num

private lemma witnessCoeff_interp :
    interpOp (0.8 : ℝ) 1 1e-5 (witnessCoeff 0) (witnessCoeff 1) (witnessCoeff 2) = 0 := by
  rw [interpOp_def, witnessCoeff, witnessCoeff, witnessCoeff]
  norm_num

private lemma witnessCoeff_secondDiff_ne :
    witnessCoeff 2 - 2 * witnessCoeff 1 + witnessCoeff 0 ≠ 0 := by
  rw [witnessCoeff, witnessCoeff, witnessCoeff]
  norm_num

private lemma bdfDiffSeq_scaleVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) (c : ℕ → ℝ) (v : V) (n : ℕ) :
    bdfDiffSeq θ (fun k ↦ c k • v) n = bdfDiff θ (c (n - 1)) (c n) (c (n + 1)) • v := by
  rw [bdfDiffSeq_apply, bdfDiff_def, bdfDiff_def]
  simp only [smul_eq_mul, smul_smul, ← sub_smul, ← add_smul]

private lemma interpOpSeq_scaleVec {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ α β : ℝ) (c : ℕ → ℝ) (v : V) (n : ℕ) :
    interpOpSeq θ α β (fun k ↦ c k • v) n =
      interpOp θ α β (c (n - 1)) (c n) (c (n + 1)) • v := by
  rw [interpOpSeq_apply, interpOp_def, interpOp_def]
  simp only [smul_eq_mul, smul_smul, ← add_smul]

private lemma bdfDiffSeq_witnessCoeff {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    bdfDiffSeq (0.8 : ℝ) (fun k ↦ witnessCoeff k • v) 1 = 0 := by
  rw [bdfDiffSeq_scaleVec, show (1 - 1 : ℕ) = 0 from rfl,
    show (1 + 1 : ℕ) = 2 from rfl, witnessCoeff_bdf, zero_smul]

private lemma interpOpSeq_witnessCoeff {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    interpOpSeq (0.8 : ℝ) 1 1e-5 (fun k ↦ witnessCoeff k • v) 1 = 0 := by
  rw [interpOpSeq_scaleVec, show (1 - 1 : ℕ) = 0 from rfl,
    show (1 + 1 : ℕ) = 2 from rfl, witnessCoeff_interp, zero_smul]

private lemma extrapOpSeq_witnessMu {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    extrapOpSeq (0.8 : ℝ) (fun k ↦ match k with
      | 0 => v
      | 1 => (0.8 / 1.8 : ℝ) • v
      | _ => 0) 1 = 0 := by
  rw [extrapOpSeq_apply, extrapOp_def]
  change (0.8 + 1 : ℝ) • ((0.8 / 1.8 : ℝ) • v) - (0.8 : ℝ) • v = 0
  rw [smul_smul, ← sub_smul,
    show (0.8 + 1 : ℝ) * (0.8 / 1.8 : ℝ) - (0.8 : ℝ) = 0 by norm_num, zero_smul]

private lemma secondDiff_witnessCoeff {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    witnessCoeff (1 + 1) • v - (2 : ℝ) • (witnessCoeff 1 • v) + witnessCoeff (1 - 1) • v =
      (witnessCoeff 2 - 2 * witnessCoeff 1 + witnessCoeff 0) • v := by
  rw [show (1 + 1 : ℕ) = 2 from rfl, show (1 - 1 : ℕ) = 0 from rfl, smul_smul,
    ← sub_smul, ← add_smul]

private def rotVec3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 1 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 0 1)

private lemma rotVec3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    rotVec3 x = x 0 • EuclideanSpace.single 1 1 - x 1 • EuclideanSpace.single 0 1 := by
  rfl

private lemma rotVec3_coord0 (x : EuclideanSpace ℝ (Fin 3)) : rotVec3 x 0 = -x 1 := by
  simp [rotVec3_apply]

private lemma rotVec3_coord1 (x : EuclideanSpace ℝ (Fin 3)) : rotVec3 x 1 = x 0 := by
  simp [rotVec3_apply]

private lemma rotVec3_coord2 (x : EuclideanSpace ℝ (Fin 3)) : rotVec3 x 2 = 0 := by
  simp [rotVec3_apply]

/-- Divergence-free smooth velocity profile `w(x) = (1 - ‖x‖^2) • (-x₁, x₀, 0)` vanishing on the
unit sphere `S² = frontier B(0, 1)`. -/
private def witnessVelField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 - ⟪x, x⟫_ℝ) • rotVec3 x

private lemma contDiff_witnessVelField : ContDiff ℝ ∞ witnessVelField := by
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - ⟪x, x⟫_ℝ) • rotVec3 x
  exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).smul rotVec3.contDiff

private lemma hasFDerivAt_one_sub_inner_self (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - ⟪y, y⟫_ℝ)
      (-((2 : ℝ) • innerSL ℝ x)) x :=
  ((hasFDerivAt_const (1 : ℝ) x).sub ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x))).congr_fderiv
    (by ext h; simp [two_smul, real_inner_comm])

private lemma hasFDerivAt_witnessVelField (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt witnessVelField
      ((1 - ⟪x, x⟫_ℝ) • rotVec3 +
        (-((2 : ℝ) • innerSL ℝ x)).smulRight (rotVec3 x)) x :=
  (hasFDerivAt_one_sub_inner_self x).smul rotVec3.hasFDerivAt

private lemma fderivDivergence_witnessVelField (x : EuclideanSpace ℝ (Fin 3)) :
    fderivDivergence witnessVelField x = 0 := by
  have hfd := (hasFDerivAt_witnessVelField x).fderiv
  rw [fderivDivergence_apply]
  have hcomp : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ witnessVelField y i) x (EuclideanSpace.single i 1) =
        fderiv ℝ witnessVelField x (EuclideanSpace.single i 1) i := fun i ↦ by
    have hfd_w := (hasFDerivAt_witnessVelField x).differentiableAt
    change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ witnessVelField) x
      (EuclideanSpace.single i 1) = _
    rw [((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hfd_w.hasFDerivAt).fderiv]
    rfl
  simp_rw [hcomp, hfd]
  simp [Fin.sum_univ_three, rotVec3_coord0, rotVec3_coord1, rotVec3_coord2,
    EuclideanSpace.inner_single_right]
  ring

private lemma witnessVelField_bdy0 {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    witnessVelField y = 0 := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm] at hy
  simp [witnessVelField, hy]

private lemma witnessVelField_x0_ne_zero :
    witnessVelField (WithLp.toLp 2 ![1 / 2, 0, 0]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  have hn : ⟪WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0], WithLp.toLp 2 ![1 / 2, 0, 0]⟫_ℝ = 1 / 4 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    norm_num
  rw [witnessVelField, PiLp.smul_apply, smul_eq_mul, hn, rotVec3_coord1] at h1
  simp at h1
  norm_num at h1

/-- Radial $C^\infty$ scalar profile `ψ(x) = (1 - ‖x‖^2)^2` satisfying homogeneous Neumann BCs
`∇ψ = 0` on `S² = frontier B(0, 1)`. -/
private def witnessPhaseField (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - ⟪x, x⟫_ℝ) ^ 2

private lemma contDiff_witnessPhaseField : ContDiff ℝ ∞ witnessPhaseField := by
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - ⟪x, x⟫_ℝ) ^ 2
  exact (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).pow 2

private lemma gradient_witnessPhaseField (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ witnessPhaseField x = (-4 * (1 - ⟪x, x⟫_ℝ)) • x := by
  have h2 : HasFDerivAt witnessPhaseField _ x :=
    (hasFDerivAt_one_sub_inner_self x).pow 2
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
  rw [toDual_gradient, h2.fderiv]
  ext h
  simp [InnerProductSpace.toDual_apply_apply, two_smul]
  ring

private lemma gradient_witnessPhaseField_bdy0 {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∇ witnessPhaseField y = 0 := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere_zero_iff_norm] at hy
  simp [gradient_witnessPhaseField, hy]

private lemma witnessPhaseField_nonconst_at_x0 :
    witnessPhaseField 0 ≠ witnessPhaseField (WithLp.toLp 2 ![1 / 2, 0, 0]) := by
  have h0 : witnessPhaseField 0 = 1 := by simp [witnessPhaseField]
  have hn : ⟪WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0], WithLp.toLp 2 ![1 / 2, 0, 0]⟫_ℝ = 1 / 4 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hx : witnessPhaseField (WithLp.toLp 2 ![1 / 2, 0, 0]) = 9 / 16 := by
    rw [witnessPhaseField, hn]
    norm_num
  rw [h0, hx]
  norm_num

private lemma setIntegral_sq_pos_of_cont_ne_zero {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin 3) → F} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hgx₀ : g x₀ ≠ 0) :
    0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖g x‖ ^ 2 := by
  let s := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hf_cont : Continuous (fun x ↦ ‖g x‖ ^ 2) := (hg.norm).pow 2
  have hf_int : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) s volume :=
    (hf_cont.continuousOn.integrableOn_compact Metric.isBounded_ball.isCompact_closure).mono_set
      subset_closure
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg (‖g x‖)) hf_int]
  have hopen_supp : IsOpen (Function.support fun x ↦ ‖g x‖ ^ 2) :=
    isOpen_ne_fun hf_cont continuous_const
  have hx_mem : x₀ ∈ Function.support (fun x ↦ ‖g x‖ ^ 2) ∩ s := by
    refine ⟨?_, hx₀⟩
    simp [Function.mem_support, hgx₀]
  exact (hopen_supp.inter Metric.isOpen_ball).measure_pos volume ⟨x₀, hx_mem⟩

private lemma setIntegral_sq_real_pos_of_cont_ne_zero
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hgx₀ : g x₀ ≠ 0) :
    0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (g x) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using setIntegral_sq_pos_of_cont_ne_zero hg hx₀ hgx₀

private noncomputable def cwPhi (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  witnessCoeff k * witnessPhaseField x

private noncomputable def cwQ (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  witnessCoeff k * witnessPhaseField x

private noncomputable def cwU (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  witnessCoeff k • witnessVelField x

private noncomputable def cwMu (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match k with
  | 0 => witnessPhaseField x
  | 1 => (0.8 / 1.8 : ℝ) * witnessPhaseField x
  | _ => 0

private lemma isChnsSchemeClassical_witness :
    IsChnsSchemeClassical (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
      (MeasureTheory.ballGaussGreenBundle3 0 1) 0.01 0.8 1 1e-5 1 0.1 1
      cwPhi cwQ cwMu (fun _ _ ↦ 0) cwU 2 ∧
    cwU 0 ≠ 0 ∧
    (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      cwPhi 0 x ≠ cwPhi 0 0) ∧
    (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      cwQ 0 x ≠ cwQ 0 0) ∧
    (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      cwMu 0 x ≠ cwMu 0 0) ∧
    0 < classicalSpatialEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      0.1 1 (cwPhi 0) (cwQ 0) (cwU 0) ∧
    0 < (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖∇ (cwPhi (n + 1)) x - (2 : ℝ) • ∇ (cwPhi n) x + ∇ (cwPhi (n - 1)) x‖ ^ 2) +
      (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖cwQ (n + 1) x - (2 : ℝ) • cwQ n x + cwQ (n - 1) x‖ ^ 2) +
      (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖cwU (n + 1) x - (2 : ℝ) • cwU n x + cwU (n - 1) x‖ ^ 2) := by
  have hx0_mem : WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0] ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have hcwPhi0 : cwPhi 0 = witnessPhaseField := by
    ext x; simp [cwPhi, witnessCoeff]
  have hcwQ0 : cwQ 0 = witnessPhaseField := by
    ext x; simp [cwQ, witnessCoeff]
  have hcwU0 : cwU 0 = witnessVelField := by
    ext x; simp [cwU, witnessCoeff]
  have hcwMu0 : cwMu 0 = witnessPhaseField := rfl
  have hlap_zero : ∀ y : EuclideanSpace ℝ (Fin 3),
      Δ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 := fun y ↦ by
    simp [TauCeti.laplacian_eq_traceL]
  have hlap_vzero : ∀ y : EuclideanSpace ℝ (Fin 3),
      Δ (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y = 0 := fun y ↦ by
    simp [TauCeti.laplacian_eq_traceL]
  have hgrad_zero : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∇ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) y = 0 := fun y ↦ by
    change ∇ (Function.const _ (0 : ℝ)) y = 0
    rw [gradient_const]
  have hdiv_zero : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderivDivergence (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y = 0 :=
    fun y ↦ by simp [fderivDivergence_apply]
  have hcd_φ : ∀ k : ℕ, ContDiffOn ℝ 2 (cwPhi k) Set.univ := fun k ↦
    (contDiff_const.mul contDiff_witnessPhaseField).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_q : ∀ k : ℕ, ContDiffOn ℝ 1 (cwQ k) Set.univ := fun k ↦
    (contDiff_const.mul contDiff_witnessPhaseField).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_μ : ∀ k : ℕ, ContDiffOn ℝ 2 (cwMu k) Set.univ := fun k ↦ by
    cases k with
    | zero => exact contDiff_witnessPhaseField.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
    | succ k => cases k with
      | zero =>
        exact (contDiff_const.mul contDiff_witnessPhaseField).contDiffOn.of_le
          (WithTop.coe_le_coe.mpr le_top)
      | succ _ => exact contDiffOn_const
  have hcd_u : ∀ k : ℕ, ContDiffOn ℝ 2 (cwU k) Set.univ := fun k ↦ by
    change ContDiffOn ℝ 2 (fun x ↦ witnessCoeff k • witnessVelField x) Set.univ
    exact (contDiff_witnessVelField.const_smul (witnessCoeff k)).contDiffOn.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hu_div0 : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 3), fderivDivergence (cwU k) x = 0 :=
    fun k x ↦ by
      have hd := (contDiff_witnessVelField.differentiable (by simp)) x
      change fderivDivergence (fun y ↦ witnessCoeff k • witnessVelField y) x = 0
      rw [fderivDivergence_fun_const_smul _ hd, fderivDivergence_witnessVelField, mul_zero]
  have hu_bdy0 : ∀ k : ℕ, ∀ y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      cwU k y = 0 := fun k y hy ↦ by
    simp [cwU, witnessVelField_bdy0 hy]
  have hφ_bdy0 : ∀ k : ℕ, ∀ y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ⟪∇ (cwPhi k) y, (MeasureTheory.ballGaussGreenBundle3 0 1).outwardNormal y⟫_ℝ = 0 :=
    fun k y hy ↦ by
      have hgr : ∇ (cwPhi k) y = witnessCoeff k • ∇ witnessPhaseField y :=
        gradient_fun_const_mul (witnessCoeff k) witnessPhaseField y
      rw [hgr, gradient_witnessPhaseField_bdy0 hy, smul_zero, inner_zero_left]
  have hμ_bdy0 : ∀ k : ℕ, ∀ y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ⟪∇ (cwMu k) y, (MeasureTheory.ballGaussGreenBundle3 0 1).outwardNormal y⟫_ℝ = 0 :=
    fun k y hy ↦ by
      cases k with
      | zero => rw [hcwMu0, gradient_witnessPhaseField_bdy0 hy, inner_zero_left]
      | succ k => cases k with
        | zero =>
          have hgr : ∇ (cwMu 1) y = (0.8 / 1.8 : ℝ) • ∇ witnessPhaseField y :=
            gradient_fun_const_mul (0.8 / 1.8 : ℝ) witnessPhaseField y
          rw [hgr, gradient_witnessPhaseField_bdy0 hy, smul_zero, inner_zero_left]
        | succ k =>
          rw [show cwMu (k + 1 + 1) = (0 : EuclideanSpace ℝ (Fin 3) → ℝ) from rfl,
            hgrad_zero, inner_zero_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsChnsSchemeClassical_def]
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, isOpen_univ, subset_univ _,
      MeasureTheory.isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one,
      fun k _ ↦ hcd_φ k, fun k _ ↦ hcd_q k, fun k _ ↦ hcd_μ k,
      fun _ _ ↦ contDiffOn_const, fun k _ ↦ hcd_u k,
      fun k _ x _ ↦ hu_div0 k x, fun k _ y hy ↦ hu_bdy0 k y hy,
      fun k _ y hy ↦ hφ_bdy0 k y hy, fun y hy ↦ hμ_bdy0 0 y hy, fun n hn ↦ ?_⟩
    have hn_eq : n = 1 := by
      rw [Finset.mem_Ico] at hn
      omega
    subst n
    have hbdf_φ : bdfDiffSeq (0.8 : ℝ) cwPhi 1 = 0 := by
      rw [bdfDiffSeq_apply, bdfDiff_def]
      ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cwPhi]
      have h0 := witnessCoeff_bdf
      rw [bdfDiff_def] at h0
      simp only [smul_eq_mul] at h0
      linear_combination (witnessPhaseField x) * h0
    have hbdf_q : bdfDiffSeq (0.8 : ℝ) cwQ 1 = 0 := by
      rw [bdfDiffSeq_apply, bdfDiff_def]
      ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cwQ]
      have h0 := witnessCoeff_bdf
      rw [bdfDiff_def] at h0
      simp only [smul_eq_mul] at h0
      linear_combination (witnessPhaseField x) * h0
    have hbdf_u : bdfDiffSeq (0.8 : ℝ) cwU 1 = 0 := by
      rw [bdfDiffSeq_apply, bdfDiff_def]
      ext x i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, cwU, smul_eq_mul,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply]
      have h0 := witnessCoeff_bdf
      rw [bdfDiff_def] at h0
      simp only [smul_eq_mul] at h0
      linear_combination (witnessVelField x i) * h0
    have hint_φ : interpOpSeq (0.8 : ℝ) 1 1e-5 cwPhi 1 = 0 := by
      rw [interpOpSeq_apply, interpOp_def]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cwPhi]
      have h0 := witnessCoeff_interp
      rw [interpOp_def] at h0
      simp only [smul_eq_mul] at h0
      linear_combination (witnessPhaseField x) * h0
    have hint_q : interpOpSeq (0.8 : ℝ) 1 1e-5 cwQ 1 = 0 := by
      rw [interpOpSeq_apply, interpOp_def]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cwQ]
      have h0 := witnessCoeff_interp
      rw [interpOp_def] at h0
      simp only [smul_eq_mul] at h0
      linear_combination (witnessPhaseField x) * h0
    have hint_u : interpOpSeq (0.8 : ℝ) 1 1e-5 cwU 1 = 0 := by
      rw [interpOpSeq_apply, interpOp_def]
      ext x i
      simp only [Pi.add_apply, Pi.smul_apply, cwU, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply, Pi.zero_apply, PiLp.zero_apply]
      have h0 := witnessCoeff_interp
      rw [interpOp_def] at h0
      simp only [smul_eq_mul] at h0
      linear_combination (witnessVelField x i) * h0
    have hint_p : interpOpSeq (0.8 : ℝ) 1 1e-5
        (fun (_ : ℕ) (_ : EuclideanSpace ℝ (Fin 3)) ↦ (0 : ℝ)) 1 = 0 := by
      rw [interpOpSeq_apply]; exact interpOp_const 0.8 1 1e-5 _
    have hext_μ : extrapOpSeq (0.8 : ℝ) cwMu 1 = 0 := by
      ext x
      rw [extrapOpSeq_apply, extrapOp_def]
      simp only [cwMu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    rw [IsChnsSchemeStepClassical_def]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_, fun x _ ↦ ?_,
      fun x _ ↦ hu_div0 2 x, fun y hy ↦ hu_bdy0 2 y hy,
      fun y hy ↦ hφ_bdy0 2 y hy, fun y hy ↦ hμ_bdy0 1 y hy⟩
    · rw [hbdf_φ, hint_u, hext_μ]
      simp [hlap_zero, fderivDivergence_apply]
    · rw [hext_μ, hint_φ, hint_q]
      simp [hlap_zero]
    · rw [hbdf_q, hbdf_φ]
      simp
    · rw [hbdf_u, hint_u, hint_p, hext_μ]
      simp [hlap_vzero, TauCeti.PDE.directionalConvection_apply]
  · intro h
    rw [hcwU0] at h
    exact witnessVelField_x0_ne_zero (congrFun h _)
  · exact ⟨WithLp.toLp 2 ![1 / 2, 0, 0], hx0_mem, by
      rw [hcwPhi0]; exact witnessPhaseField_nonconst_at_x0.symm⟩
  · exact ⟨WithLp.toLp 2 ![1 / 2, 0, 0], hx0_mem, by
      rw [hcwQ0]; exact witnessPhaseField_nonconst_at_x0.symm⟩
  · exact ⟨WithLp.toLp 2 ![1 / 2, 0, 0], hx0_mem, by
      rw [hcwMu0]; exact witnessPhaseField_nonconst_at_x0.symm⟩
  · rw [classicalSpatialEnergy_def, hcwPhi0, hcwQ0, hcwU0]
    have h1 : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖∇ witnessPhaseField x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (witnessPhaseField x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have h3 : 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖witnessVelField x‖ ^ 2 :=
      setIntegral_sq_pos_of_cont_ne_zero contDiff_witnessVelField.continuous hx0_mem
        witnessVelField_x0_ne_zero
    nlinarith [show (0 : ℝ) < 0.1 by norm_num, show (0 : ℝ) < 0.1 * 1 ^ 2 / 2 by norm_num]
  · rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) by rfl]
    simp only [Finset.sum_singleton]
    have hcF : 0 < coeffF 0.8 1 1e-5 := coeffF_pos (by norm_num) (by norm_num) (by norm_num)
    have h_u_diff :
        (fun x ↦ ‖cwU 2 x - (2 : ℝ) • cwU 1 x + cwU 0 x‖ ^ 2) =
          fun x ↦ (witnessCoeff 2 - 2 * witnessCoeff 1 + witnessCoeff 0) ^ 2 *
            ‖witnessVelField x‖ ^ 2 := by
      ext x
      have hvec : cwU 2 x - (2 : ℝ) • cwU 1 x + cwU 0 x =
          (witnessCoeff 2 - 2 * witnessCoeff 1 + witnessCoeff 0) • witnessVelField x := by
        simp only [cwU]
        module
      rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h_u_pos : 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖cwU (1 + 1) x - (2 : ℝ) • cwU 1 x + cwU (1 - 1) x‖ ^ 2 := by
      change 0 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖cwU 2 x - (2 : ℝ) • cwU 1 x + cwU 0 x‖ ^ 2
      rw [h_u_diff, integral_const_mul]
      exact mul_pos (sq_pos_of_ne_zero witnessCoeff_secondDiff_ne)
        (setIntegral_sq_pos_of_cont_ne_zero contDiff_witnessVelField.continuous hx0_mem
          witnessVelField_x0_ne_zero)
    have h_phi_nn : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖∇ (cwPhi (1 + 1)) x - (2 : ℝ) • ∇ (cwPhi 1) x + ∇ (cwPhi (1 - 1)) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h_q_nn : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖cwQ (1 + 1) x - (2 : ℝ) • cwQ 1 x + cwQ (1 - 1) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1_nn : 0 ≤ (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖∇ (cwPhi (1 + 1)) x - (2 : ℝ) • ∇ (cwPhi 1) x + ∇ (cwPhi (1 - 1)) x‖ ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg hcF.le h_phi_nn)
    have h2_nn : 0 ≤ (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖cwQ (1 + 1) x - (2 : ℝ) • cwQ 1 x + cwQ (1 - 1) x‖ ^ 2) :=
      mul_nonneg (by norm_num) (mul_nonneg hcF.le h_q_nn)
    have h3_pos : 0 < (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖cwU (1 + 1) x - (2 : ℝ) • cwU 1 x + cwU (1 - 1) x‖ ^ 2) :=
      mul_pos (by norm_num) (mul_pos hcF h_u_pos)
    linarith

/-- **Intended-domain joint non-vacuity of `IsChnsSchemeClassical`**: on the 3D open unit ball
$\Omega = B(0, 1) \subseteq \mathbb{R}^3$ with `MeasureTheory.ballGaussGreenBundle3 0 1` and
Section 4.1 parameters ($\theta = 0.8$, $\nu = 1$, $\lambda = 0.1$, $\eta = 1$, $M = 1$,
$\varepsilon = 10^{-5}$, $\Delta t = 0.01$, $N = 2$), there exists a classical trajectory with
non-zero velocity `u 0 ≠ 0`, non-constant `φ 0`, `q 0`, `μ 0`, and strictly positive initial
spatial energy `0 < classicalSpatialEnergy Ω 0.1 1 (φ 0) (q 0) (u 0)`. -/
theorem exists_nondegenerate_classical_scheme :
    ∃ (φ q μ p : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsChnsSchemeClassical (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
        (MeasureTheory.ballGaussGreenBundle3 0 1) 0.01 0.8 1 1e-5 1 0.1 1 φ q μ p u 2 ∧
      u 0 ≠ 0 ∧
      (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, φ 0 x ≠ φ 0 0) ∧
      (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, q 0 x ≠ q 0 0) ∧
      (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, μ 0 x ≠ μ 0 0) ∧
      0 < classicalSpatialEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        0.1 1 (φ 0) (q 0) (u 0) :=
  ⟨cwPhi, cwQ, cwMu, fun _ _ ↦ 0, cwU,
    isChnsSchemeClassical_witness.1,
    isChnsSchemeClassical_witness.2.1,
    isChnsSchemeClassical_witness.2.2.1,
    isChnsSchemeClassical_witness.2.2.2.1,
    isChnsSchemeClassical_witness.2.2.2.2.1,
    isChnsSchemeClassical_witness.2.2.2.2.2.1⟩

/-- **Joint non-vacuity of `unconditional_stability_classical`**: there exists an intended-domain
classical trajectory on $B(0, 1) \subseteq \mathbb{R}^3$ with `u 0 ≠ 0` and non-constant
`φ 0, q 0, μ 0`, strictly positive initial spatial energy, and strictly positive numerical
dissipation for which the stability inequality of `unconditional_stability_classical` holds. -/
theorem nonvacuous_unconditional_stability_classical :
    ∃ (φ q μ p : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsChnsSchemeClassical (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
        (MeasureTheory.ballGaussGreenBundle3 0 1) 0.01 0.8 1 1e-5 1 0.1 1 φ q μ p u 2 ∧
      u 0 ≠ 0 ∧
      0 < classicalSpatialEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        0.1 1 (φ 0) (q 0) (u 0) ∧
      0 < (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
        (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
        (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) ∧
      classicalSpatialEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        0.1 1 (φ 2) (q 2) (u 2) +
        (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
        (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
        (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
        (4 * 0.01 * 1 / (2 * 0.8 + 1)) * ∑ n ∈ Finset.Ico 1 2,
          vecGradL2NormSq (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
            (interpOpSeq 0.8 1 1e-5 u n) +
        (4 * 0.01 * 1 / (2 * 0.8 + 1)) * ∑ n ∈ Finset.Ico 1 2,
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖∇ (extrapOpSeq 0.8 μ n) x‖ ^ 2) ≤
        ((2 * 0.8 - 1) / (2 * 0.8 + 1)) ^ 2 *
          classicalSpatialEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
            0.1 1 (φ 0) (q 0) (u 0) +
        2 * (1 - ((2 * 0.8 - 1) / (2 * 0.8 + 1)) ^ 2) *
          classicalInitialPairEnergyG (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
            0.8 1 1e-5 0.1 1 (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
  refine ⟨cwPhi, cwQ, cwMu, fun _ _ ↦ 0, cwU,
    isChnsSchemeClassical_witness.1,
    isChnsSchemeClassical_witness.2.1,
    isChnsSchemeClassical_witness.2.2.2.2.2.1,
    isChnsSchemeClassical_witness.2.2.2.2.2.2, ?_⟩
  exact unconditional_stability_classical isChnsSchemeClassical_witness.1
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Non-triviality of the weak solenoidal velocity space on the 3D unit ball**:
`TauCeti.PDE.solenoidalH10Submodule unitBallOpen3` contains a non-zero divergence-free
$H^1_0(B(0, 1); \mathbb{R}^3)$ velocity field. -/
theorem exists_nontrivial_solenoidal_velocity :
    ∃ u : TauCeti.PDE.solenoidalH10Submodule unitBallOpen3, u ≠ 0 := by
  have h := TauCeti.PDE.exists_ne_zero_mem_solenoidalH10Submodule
    (Ω := unitBallOpen3) (by norm_num : 2 ≤ 3) ⟨0, Metric.mem_ball_self zero_lt_one⟩
  cases h with
  | intro u hu => exact ⟨⟨u, hu.2⟩, fun e ↦ hu.1 (congrArg Subtype.val e)⟩

private lemma exists_nonconstant_w1p_unitBall3 :
    ∃ v : W1p volume unitBallOpen3 2,
      W1p.gradient v ≠ 0 ∧ W1p.value v ≠ 0 ∧
      ∀ a : ℝ, v ≠ TauCeti.PDE.constW1p (coe_unitBallOpen3 ▸ measure_ball_lt_top) a := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  obtain ⟨v, hv_val, hv_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (p := 2) (mu := volume)
      (Omega := unitBallOpen3) Metric.isBounded_ball ℓ
  have hgrad_ne : W1p.gradient v ≠ 0 := by
    intro h0
    have hzero_ae :
        (W1p.gradient v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
          volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
      rw [h0]
      exact Lp.coeFn_zero _ _ _
    have hpt_ae :
        ∀ᵐ x ∂volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
          (0 : EuclideanSpace ℝ (Fin 3)) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm ℓ :=
      (hzero_ae.symm).trans hv_grad
    have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm ℓ := by
      intro heq
      have h1 : ℓ (EuclideanSpace.single 0 1) =
          ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm ℓ,
            EuclideanSpace.single 0 1⟫_ℝ := by
        rw [InnerProductSpace.toDual_symm_apply]
      rw [← heq, inner_zero_left] at h1
      simp [ℓ] at h1
    have hball_ne :
        (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))) Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ, coe_unitBallOpen3]
      exact (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    have hne_bot : (MeasureTheory.ae
        (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))).NeBot :=
      MeasureTheory.ae_neBot.mpr (mt MeasureTheory.Measure.measure_univ_eq_zero.mpr hball_ne)
    obtain ⟨_, hx⟩ :=
      @Filter.Eventually.exists _ _ _ hne_bot (hpt_ae.and (Filter.Eventually.of_forall fun _ ↦ hne))
    exact hx.2 hx.1
  have hval_ne : W1p.value v ≠ 0 := by
    intro h0
    have hzero_ae :
        (W1p.value v : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
          volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
      rw [h0]
      exact Lp.coeFn_zero _ _ _
    have hpt_ae : ∀ᵐ x ∂volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
        (0 : ℝ) = ℓ x :=
      (hzero_ae.symm).trans hv_val
    have hball_pos : 0 < volume ((unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        {x | ℓ x ≠ 0}) := by
      have hopen : IsOpen ((unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ {x | ℓ x ≠ 0}) :=
        unitBallOpen3.isOpen.inter (isOpen_ne_fun ℓ.continuous continuous_const)
      refine hopen.measure_pos volume ⟨WithLp.toLp 2 ![1 / 2, 0, 0], ?_, ?_⟩
      · rw [coe_unitBallOpen3, mem_ball_zero_iff, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]
        norm_num
      · simp [ℓ]
    have hsub : {x | ¬((0 : ℝ) = ℓ x)} ⊇
        (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ {x | ℓ x ≠ 0} := fun x hx ↦ by
      simpa [eq_comm] using hx.2
    have hmeas0 : (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))
        {x | ¬((0 : ℝ) = ℓ x)} = 0 := by
      simpa [ae_iff] using hpt_ae
    have hpos2 : 0 < (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))
        ((unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ {x | ℓ x ≠ 0}) := by
      rw [Measure.restrict_apply' unitBallOpen3.isOpen.measurableSet, inter_assoc,
        inter_comm {x | ℓ x ≠ 0}, ← inter_assoc, inter_self]
      exact hball_pos
    exact hpos2.ne' (le_antisymm (hmeas0 ▸ measure_mono hsub) bot_le)
  refine ⟨v, hgrad_ne, hval_ne, fun a ha ↦ hgrad_ne ?_⟩
  rw [ha, TauCeti.PDE.gradient_constW1p (coe_unitBallOpen3 ▸ measure_ball_lt_top) a]

private lemma w1p_value_zero_unitBall3 :
    W1p.value (0 : W1p volume unitBallOpen3 2) = 0 := by
  rw [← W1p.valueL_apply, map_zero]

private lemma w1p_gradient_zero_unitBall3 :
    W1p.gradient (0 : W1p volume unitBallOpen3 2) = 0 := by
  rw [← W1p.gradientL_apply, map_zero]

private lemma isChnsSchemeWeak_witness_eq1
    (φ μ : ℕ → W1p volume unitBallOpen3 2)
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule unitBallOpen3)
    (hbdf_φ : bdfDiffSeq (0.8 : ℝ) φ 1 = 0)
    (hint_u : interpOpSeq (0.8 : ℝ) 1 1e-5
      (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1 = 0)
    (hext_μ : extrapOpSeq (0.8 : ℝ) μ 1 = 0)
    (ψ : W1p volume unitBallOpen3 2) :
    ⟪(1 / 0.01 : ℝ) • W1p.value (bdfDiffSeq 0.8 φ 1), W1p.value ψ⟫_ℝ -
      (∫ x in (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (extrapOpSeq (0.8 : ℝ) φ 1) x *
          ⟪TauCeti.PDE.velocityValFun
            (interpOpSeq 0.8 1 1e-5
              (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1) x,
            W1p.gradient ψ x⟫_ℝ) +
      1 * ⟪W1p.gradient (extrapOpSeq (0.8 : ℝ) μ 1), W1p.gradient ψ⟫_ℝ = 0 := by
  rw [hbdf_φ, hint_u, hext_μ, w1p_value_zero_unitBall3, w1p_gradient_zero_unitBall3]
  have hadv0 :
      (∫ x in (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (extrapOpSeq (0.8 : ℝ) φ 1) x *
          ⟪TauCeti.PDE.velocityValFun (0 : TauCeti.PDE.SobolevH10Vec unitBallOpen3) x,
            W1p.gradient ψ x⟫_ℝ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.velocityValFun_zero_ae (Ω := unitBallOpen3)] with x hx
    simp [hx]
  rw [hadv0, smul_zero, inner_zero_left, inner_zero_left, sub_zero, mul_zero, add_zero]

private lemma isChnsSchemeWeak_witness_eq2
    (φ μ : ℕ → W1p volume unitBallOpen3 2)
    (q : ℕ → Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))))
    (hint_φ : interpOpSeq (0.8 : ℝ) 1 1e-5 φ 1 = 0)
    (hint_q : interpOpSeq (0.8 : ℝ) 1 1e-5 q 1 = 0)
    (hext_μ : extrapOpSeq (0.8 : ℝ) μ 1 = 0)
    (χ : W1p volume unitBallOpen3 2) :
    ⟪W1p.value (extrapOpSeq (0.8 : ℝ) μ 1), W1p.value χ⟫_ℝ =
      0.1 * (⟪W1p.gradient (interpOpSeq 0.8 1 1e-5 φ 1), W1p.gradient χ⟫_ℝ +
        ∫ x in (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
          W1p.value (extrapOpSeq (0.8 : ℝ) φ 1) x *
            ((interpOpSeq (0.8 : ℝ) 1 1e-5 q 1 :
              Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))) :
              EuclideanSpace ℝ (Fin 3) → ℝ) x *
            W1p.value χ x) := by
  rw [hext_μ, hint_φ, hint_q, w1p_value_zero_unitBall3, w1p_gradient_zero_unitBall3,
    inner_zero_left, inner_zero_left]
  suffices hint0 :
      (∫ x in (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
        W1p.value (extrapOpSeq (0.8 : ℝ) φ 1) x *
          (0 : Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))) x *
          W1p.value χ x) = 0 by
    rw [hint0, add_zero, mul_zero]
  refine integral_eq_zero_of_ae ?_
  have hq0_ae := Lp.coeFn_zero ℝ 2
    (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))
  filter_upwards [hq0_ae] with x hx
  rw [hx, Pi.zero_apply, mul_zero, zero_mul]

private lemma isChnsSchemeWeak_witness_eq3
    (φ : ℕ → W1p volume unitBallOpen3 2)
    (q : ℕ → Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))))
    (hbdf_φ : bdfDiffSeq (0.8 : ℝ) φ 1 = 0)
    (hbdf_q : bdfDiffSeq (0.8 : ℝ) q 1 = 0) :
    ∀ᵐ x ∂volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
      ((1 / 0.01 : ℝ) • bdfDiffSeq 0.8 q 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        (2 / 1 ^ 2 : ℝ) * W1p.value (extrapOpSeq (0.8 : ℝ) φ 1) x *
          ((1 / 0.01 : ℝ) * W1p.value (bdfDiffSeq 0.8 φ 1) x) := by
  rw [hbdf_q, hbdf_φ, w1p_value_zero_unitBall3]
  have h1 := Lp.coeFn_zero ℝ 2
    (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))))
  filter_upwards [h1] with x hx
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx, Pi.zero_apply, mul_zero, mul_zero]

private lemma add_four_eq_zero {a b c d : ℝ}
    (ha : a = 0) (hb : b = 0) (hc : c = 0) (hd : d = 0) :
    a + b + c + d = 0 := by
  rw [ha, hb, hc, hd]
  norm_num

private lemma isChnsSchemeWeak_witness_eq4
    (φ μ : ℕ → W1p volume unitBallOpen3 2)
    (u : ℕ → TauCeti.PDE.solenoidalH10Submodule unitBallOpen3)
    (hbdf_u : bdfDiffSeq (0.8 : ℝ)
      (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1 = 0)
    (hint_u : interpOpSeq (0.8 : ℝ) 1 1e-5
      (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1 = 0)
    (hext_μ : extrapOpSeq (0.8 : ℝ) μ 1 = 0)
    (v : TauCeti.PDE.solenoidalH10Submodule unitBallOpen3) :
    TauCeti.PDE.velocityL2Form unitBallOpen3
        ((1 / 0.01 : ℝ) • bdfDiffSeq 0.8
          (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1)
        (v : TauCeti.PDE.SobolevH10Vec unitBallOpen3) +
      TauCeti.PDE.temamTrilinearForm
        (isBoundedLipschitzDomain_iff.mp isBoundedLipschitzDomain_unitBallOpen3).1
        (by norm_num) (by norm_num)
        (extrapOpSeq 0.8 (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1)
        (interpOpSeq 0.8 1 1e-5
          (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1)
        (v : TauCeti.PDE.SobolevH10Vec unitBallOpen3) +
      1 * TauCeti.PDE.velocityGradForm unitBallOpen3
        (interpOpSeq 0.8 1 1e-5
          (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1)
        (v : TauCeti.PDE.SobolevH10Vec unitBallOpen3) +
      (∫ x in (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪W1p.value (extrapOpSeq (0.8 : ℝ) φ 1) x •
            W1p.gradient (extrapOpSeq (0.8 : ℝ) μ 1) x,
          TauCeti.PDE.velocityValFun
            (v : TauCeti.PDE.SobolevH10Vec unitBallOpen3) x⟫_ℝ) = 0 := by
  refine add_four_eq_zero ?_ ?_ ?_ ?_
  · exact (congrArg (fun z ↦ TauCeti.PDE.velocityL2Form unitBallOpen3
      ((1 / 0.01 : ℝ) • z) _) hbdf_u).trans
      (by simp only [smul_zero, map_zero, LinearMap.zero_apply])
  · exact (congrArg (fun z ↦ TauCeti.PDE.temamTrilinearForm
      (isBoundedLipschitzDomain_iff.mp isBoundedLipschitzDomain_unitBallOpen3).1
      (by norm_num) (by norm_num) _ z _) hint_u).trans
      (by simp only [map_zero, LinearMap.zero_apply])
  · exact (congrArg (fun z ↦ 1 * TauCeti.PDE.velocityGradForm unitBallOpen3 z _) hint_u).trans
      (by simp only [map_zero, LinearMap.zero_apply, mul_zero])
  · have hgrad_μ : W1p.gradient (extrapOpSeq (0.8 : ℝ) μ 1) = 0 := by
      rw [hext_μ, w1p_gradient_zero_unitBall3]
    have hgrad_μ0 :
        (W1p.gradient (extrapOpSeq (0.8 : ℝ) μ 1) :
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
          volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
      rw [hgrad_μ]
      exact Lp.coeFn_zero _ _ _
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgrad_μ0] with x hx
    simp only [hx, Pi.zero_apply, smul_zero, inner_zero_left]

private lemma isChnsSchemeWeak_witness_from_basis
    (uBasis : TauCeti.PDE.solenoidalH10Submodule unitBallOpen3)
    (φBasis : W1p volume unitBallOpen3 2) :
    IsChnsSchemeWeak (by norm_num) (by norm_num) isBoundedLipschitzDomain_unitBallOpen3
        0.01 0.8 1 1e-5 1 0.1 1
        (fun k ↦ witnessCoeff k • φBasis)
        (fun k ↦ match k with
          | 0 => φBasis
          | 1 => (0.8 / 1.8 : ℝ) • φBasis
          | _ => 0)
        (fun k ↦ witnessCoeff k • W1p.value φBasis)
        (fun k ↦ witnessCoeff k • uBasis) 2 := by
  let φ : ℕ → W1p volume unitBallOpen3 2 := fun k ↦ witnessCoeff k • φBasis
  let q : ℕ → Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
    fun k ↦ witnessCoeff k • W1p.value φBasis
  let u : ℕ → TauCeti.PDE.solenoidalH10Submodule unitBallOpen3 := fun k ↦ witnessCoeff k • uBasis
  let μ : ℕ → W1p volume unitBallOpen3 2 := fun k ↦
    match k with
    | 0 => φBasis
    | 1 => (0.8 / 1.8 : ℝ) • φBasis
    | _ => 0
  let uB : TauCeti.PDE.SobolevH10Vec unitBallOpen3 := uBasis
  have hu_coe : (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) =
      fun k ↦ witnessCoeff k • uB :=
    funext fun k ↦ SetLike.val_smul (TauCeti.PDE.solenoidalH10Submodule unitBallOpen3)
      (witnessCoeff k) uBasis
  have hbdf_φ : bdfDiffSeq (0.8 : ℝ) φ 1 = 0 := bdfDiffSeq_witnessCoeff φBasis
  have hint_φ : interpOpSeq (0.8 : ℝ) 1 1e-5 φ 1 = 0 := interpOpSeq_witnessCoeff φBasis
  have hbdf_q : bdfDiffSeq (0.8 : ℝ) q 1 = 0 := bdfDiffSeq_witnessCoeff (W1p.value φBasis)
  have hint_q : interpOpSeq (0.8 : ℝ) 1 1e-5 q 1 = 0 :=
    interpOpSeq_witnessCoeff (W1p.value φBasis)
  have hbdf_u : bdfDiffSeq (0.8 : ℝ)
      (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1 = 0 :=
    (congrArg (fun seq ↦ bdfDiffSeq (0.8 : ℝ) seq 1) hu_coe).trans
      (bdfDiffSeq_witnessCoeff uB)
  have hint_u : interpOpSeq (0.8 : ℝ) 1 1e-5
      (fun k ↦ (u k : TauCeti.PDE.SobolevH10Vec unitBallOpen3)) 1 = 0 :=
    (congrArg (fun seq ↦ interpOpSeq (0.8 : ℝ) 1 1e-5 seq 1) hu_coe).trans
      (interpOpSeq_witnessCoeff uB)
  have hext_μ : extrapOpSeq (0.8 : ℝ) μ 1 = 0 := extrapOpSeq_witnessMu φBasis
  rw [IsChnsSchemeWeak_def]
  intro n hn
  have hn_eq : n = 1 := by rw [Finset.mem_Ico] at hn; omega
  subst n
  rw [IsChnsSchemeStepWeak_def]
  exact ⟨isChnsSchemeWeak_witness_eq1 φ μ u hbdf_φ hint_u hext_μ,
    isChnsSchemeWeak_witness_eq2 φ μ q hint_φ hint_q hext_μ,
    isChnsSchemeWeak_witness_eq3 φ q hbdf_φ hbdf_q,
    isChnsSchemeWeak_witness_eq4 φ μ u hbdf_u hint_u hext_μ⟩

private lemma isChnsSchemeWeak_witness_energy_pos
    (uBasis : TauCeti.PDE.solenoidalH10Submodule unitBallOpen3) (huBasis_ne : uBasis ≠ 0)
    (φBasis : W1p volume unitBallOpen3 2)
    (hgrad_ne : W1p.gradient φBasis ≠ 0) (hval_ne : W1p.value φBasis ≠ 0) :
    0 < weakSpatialEnergy 0.1 1
      (witnessCoeff 0 • φBasis) (witnessCoeff 0 • W1p.value φBasis)
      (witnessCoeff 0 • uBasis) := by
  have hwc0 : witnessCoeff 0 = 1 := rfl
  simp only [hwc0, one_smul]
  rw [weakSpatialEnergy_def]
  have hgrad_pos : 0 < ‖W1p.gradient φBasis‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad_ne)
  have hq_pos : 0 < ‖W1p.value φBasis‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval_ne)
  have hu_val_ne :
      TauCeti.PDE.sobolevH10VecValueL (uBasis : TauCeti.PDE.SobolevH10Vec unitBallOpen3) ≠ 0 := by
    intro h
    exact huBasis_ne (Subtype.ext (TauCeti.PDE.sobolevH10VecValueL_injective
      (h.trans (map_zero _).symm)))
  have hu_pos :
      0 < ‖TauCeti.PDE.sobolevH10VecValueL
        (uBasis : TauCeti.PDE.SobolevH10Vec unitBallOpen3)‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_val_ne)
  nlinarith [show (0 : ℝ) < 0.1 by norm_num, show (0 : ℝ) < 0.1 * 1 ^ 2 / 2 by norm_num]

private lemma isChnsSchemeWeak_witness_diss_pos
    (uBasis : TauCeti.PDE.solenoidalH10Submodule unitBallOpen3)
    (φBasis : W1p volume unitBallOpen3 2) (hgrad_ne : W1p.gradient φBasis ≠ 0) :
    0 < (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
        ‖W1p.gradient (witnessCoeff (n + 1) • φBasis) -
          (2 : ℝ) • W1p.gradient (witnessCoeff n • φBasis) +
          W1p.gradient (witnessCoeff (n - 1) • φBasis)‖ ^ 2) +
      (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
        ‖witnessCoeff (n + 1) • W1p.value φBasis -
          (2 : ℝ) • (witnessCoeff n • W1p.value φBasis) +
          witnessCoeff (n - 1) • W1p.value φBasis‖ ^ 2) +
      (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
        weakVelocitySecondDiffNormSq
          (witnessCoeff (n - 1) • uBasis) (witnessCoeff n • uBasis)
          (witnessCoeff (n + 1) • uBasis)) := by
  have hico : Finset.Ico 1 2 = ({1} : Finset ℕ) := rfl
  simp only [hico, Finset.sum_singleton]
  have hcF : 0 < coeffF 0.8 1 1e-5 := coeffF_pos (by norm_num) (by norm_num) (by norm_num)
  have hgrad_diff : W1p.gradient (witnessCoeff (1 + 1) • φBasis) -
      (2 : ℝ) • W1p.gradient (witnessCoeff 1 • φBasis) +
      W1p.gradient (witnessCoeff (1 - 1) • φBasis) =
      (witnessCoeff 2 - 2 * witnessCoeff 1 + witnessCoeff 0) • W1p.gradient φBasis := by
    have hgs (c : ℝ) : W1p.gradient (c • φBasis) = c • W1p.gradient φBasis := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    rw [hgs, hgs, hgs]
    exact secondDiff_witnessCoeff (W1p.gradient φBasis)
  have h1_pos : 0 < (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 *
      ‖W1p.gradient (witnessCoeff (1 + 1) • φBasis) -
        (2 : ℝ) • W1p.gradient (witnessCoeff 1 • φBasis) +
        W1p.gradient (witnessCoeff (1 - 1) • φBasis)‖ ^ 2) := by
    rw [hgrad_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hs1 : 0 < (witnessCoeff 2 - 2 * witnessCoeff 1 + witnessCoeff 0) ^ 2 :=
      sq_pos_of_ne_zero witnessCoeff_secondDiff_ne
    have hs2 : 0 < ‖W1p.gradient φBasis‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hgrad_ne)
    positivity
  have h2_nn : 0 ≤ (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 *
      ‖witnessCoeff (1 + 1) • W1p.value φBasis -
        (2 : ℝ) • (witnessCoeff 1 • W1p.value φBasis) +
        witnessCoeff (1 - 1) • W1p.value φBasis‖ ^ 2) := by positivity
  have h3_nn : 0 ≤ (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 *
      weakVelocitySecondDiffNormSq (witnessCoeff (1 - 1) • uBasis)
        (witnessCoeff 1 • uBasis) (witnessCoeff (1 + 1) • uBasis)) := by
    rw [weakVelocitySecondDiffNormSq_def]
    positivity
  linarith

private lemma isChnsSchemeWeak_witness :
    ∃ (φ μ : ℕ → W1p volume unitBallOpen3 2)
      (q : ℕ → Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))))
      (u : ℕ → TauCeti.PDE.solenoidalH10Submodule unitBallOpen3),
      IsChnsSchemeWeak (by norm_num) (by norm_num) isBoundedLipschitzDomain_unitBallOpen3
        0.01 0.8 1 1e-5 1 0.1 1 φ μ q u 2 ∧
      u 0 ≠ 0 ∧
      W1p.gradient (φ 0) ≠ 0 ∧
      W1p.gradient (μ 0) ≠ 0 ∧
      q 0 ≠ 0 ∧
      (∀ a : ℝ, φ 0 ≠ TauCeti.PDE.constW1p (coe_unitBallOpen3 ▸ measure_ball_lt_top) a) ∧
      0 < weakSpatialEnergy 0.1 1 (φ 0) (q 0) (u 0) ∧
      0 < (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2) +
        (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
        (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) := by
  have hu_ex := exists_nontrivial_solenoidal_velocity
  cases hu_ex with
  | intro uBasis huBasis_ne =>
  have hφ_ex := exists_nonconstant_w1p_unitBall3
  cases hφ_ex with
  | intro φBasis hφ_rest =>
  have hgrad_ne := hφ_rest.1
  have hval_ne := hφ_rest.2.1
  have hnonconst := hφ_rest.2.2
  have h1 : witnessCoeff 0 • uBasis ≠ 0 := by simpa [witnessCoeff] using huBasis_ne
  have h2 : W1p.gradient (witnessCoeff 0 • φBasis) ≠ 0 := by
    simpa [witnessCoeff] using hgrad_ne
  have h3 : witnessCoeff 0 • W1p.value φBasis ≠ 0 := by
    simpa [witnessCoeff] using hval_ne
  have h4 : ∀ a : ℝ, witnessCoeff 0 • φBasis ≠
      TauCeti.PDE.constW1p (coe_unitBallOpen3 ▸ measure_ball_lt_top) a := by
    simpa [witnessCoeff] using hnonconst
  exact ⟨fun k ↦ witnessCoeff k • φBasis,
    fun k ↦ match k with
      | 0 => φBasis
      | 1 => (0.8 / 1.8 : ℝ) • φBasis
      | _ => 0,
    fun k ↦ witnessCoeff k • W1p.value φBasis,
    fun k ↦ witnessCoeff k • uBasis,
    isChnsSchemeWeak_witness_from_basis uBasis φBasis,
    h1, h2, hgrad_ne, h3, h4,
    isChnsSchemeWeak_witness_energy_pos uBasis huBasis_ne φBasis hgrad_ne hval_ne,
    isChnsSchemeWeak_witness_diss_pos uBasis φBasis hgrad_ne⟩

/-- **Intended-domain joint non-vacuity of `IsChnsSchemeWeak`**: on the 3D open unit ball
`unitBallOpen3`, with Section 4.1 parameters ($\theta = 0.8$, $\nu = 1$, $\lambda = 0.1$,
$\eta = 1$, $M = 1$, $\varepsilon = 10^{-5}$, $\Delta t = 0.01$, $N = 2$), there exists a weak
Sobolev trajectory with `u 0 ≠ 0`, `W1p.gradient (φ 0) ≠ 0`, `W1p.gradient (μ 0) ≠ 0`,
`q 0 ≠ 0`, non-constant `φ 0`, and strictly positive initial spatial energy. -/
theorem exists_nondegenerate_weak_scheme :
    ∃ (φ μ : ℕ → W1p volume unitBallOpen3 2)
      (q : ℕ → Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))))
      (u : ℕ → TauCeti.PDE.solenoidalH10Submodule unitBallOpen3),
      IsChnsSchemeWeak (by norm_num) (by norm_num) isBoundedLipschitzDomain_unitBallOpen3
        0.01 0.8 1 1e-5 1 0.1 1 φ μ q u 2 ∧
      u 0 ≠ 0 ∧
      W1p.gradient (φ 0) ≠ 0 ∧
      W1p.gradient (μ 0) ≠ 0 ∧
      q 0 ≠ 0 ∧
      (∀ a : ℝ, φ 0 ≠ TauCeti.PDE.constW1p (coe_unitBallOpen3 ▸ measure_ball_lt_top) a) ∧
      0 < weakSpatialEnergy 0.1 1 (φ 0) (q 0) (u 0) := by
  have hw := isChnsSchemeWeak_witness
  cases hw with
  | intro φ hw => cases hw with
  | intro μ hw => cases hw with
  | intro q hw => cases hw with
  | intro u h =>
    exact ⟨φ, μ, q, u, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **Joint non-vacuity of `unconditional_stability_weak`**: there exists an intended-domain
weak Sobolev trajectory on `unitBallOpen3` with `u 0 ≠ 0`, non-zero gradients and auxiliary field,
strictly positive initial energy, and strictly positive numerical dissipation for which the
stability inequality of `unconditional_stability_weak` holds. -/
theorem nonvacuous_unconditional_stability_weak :
    ∃ (φ μ : ℕ → W1p volume unitBallOpen3 2)
      (q : ℕ → Lp ℝ 2 (volume.restrict (unitBallOpen3 : Set (EuclideanSpace ℝ (Fin 3)))))
      (u : ℕ → TauCeti.PDE.solenoidalH10Submodule unitBallOpen3),
      IsChnsSchemeWeak (by norm_num) (by norm_num) isBoundedLipschitzDomain_unitBallOpen3
        0.01 0.8 1 1e-5 1 0.1 1 φ μ q u 2 ∧
      u 0 ≠ 0 ∧
      W1p.gradient (φ 0) ≠ 0 ∧
      0 < weakSpatialEnergy 0.1 1 (φ 0) (q 0) (u 0) ∧
      0 < (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2) +
        (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
        (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) ∧
      weakSpatialEnergy 0.1 1 (φ 2) (q 2) (u 2) +
        (0.1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ‖W1p.gradient (φ (n + 1)) - (2 : ℝ) • W1p.gradient (φ n) +
            W1p.gradient (φ (n - 1))‖ ^ 2) +
        (0.1 * 1 ^ 2 / (2 * (2 * 0.8 + 1))) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          ‖q (n + 1) - (2 : ℝ) • q n + q (n - 1)‖ ^ 2) +
        (1 / (2 * 0.8 + 1)) * (coeffF 0.8 1 1e-5 * ∑ n ∈ Finset.Ico 1 2,
          weakVelocitySecondDiffNormSq (u (n - 1)) (u n) (u (n + 1))) +
        (4 * 0.01 * 1 / (2 * 0.8 + 1)) * ∑ n ∈ Finset.Ico 1 2,
          weakVelocityInterpGradNormSq 0.8 1 1e-5 u n +
        (4 * 0.01 * 1 / (2 * 0.8 + 1)) * ∑ n ∈ Finset.Ico 1 2,
          ‖W1p.gradient (extrapOpSeq 0.8 μ n)‖ ^ 2 ≤
        ((2 * 0.8 - 1) / (2 * 0.8 + 1)) ^ 2 *
          weakSpatialEnergy 0.1 1 (φ 0) (q 0) (u 0) +
        2 * (1 - ((2 * 0.8 - 1) / (2 * 0.8 + 1)) ^ 2) *
          weakInitialPairEnergyG 0.8 1 1e-5 0.1 1 (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
  have hw := isChnsSchemeWeak_witness
  cases hw with
  | intro φ hw => cases hw with
  | intro μ hw => cases hw with
  | intro q hw => cases hw with
  | intro u h =>
    refine ⟨φ, μ, q, u, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_⟩
    exact unconditional_stability_weak h.1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Joint non-vacuity of the continuous CHNS model `IsClassicalCHNS`**: on
$\Omega = B(0, 1) \subseteq \mathbb{R}^3$ and $I = \mathbb{R}$ with physical parameters
$M = 1, \lambda = 0.1, \eta = 1, \nu = 1$, the steady off-well state
$\phi \equiv 2$, $\mu \equiv \lambda f(2)$, $p \equiv 0$, $u \equiv 0$ satisfies `IsClassicalCHNS`,
continuous phase mass conservation (`HasDerivAt`), the continuous energy dissipation law
(`HasDerivAt`), and strictly positive total physical energy `0 < totalPhysicalEnergy`. -/
theorem nonvacuous_IsClassicalCHNS :
    ∃ (φ μ p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsClassicalCHNS (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
        (MeasureTheory.ballGaussGreenBundle3 0 1) Set.univ 1 0.1 1 1 φ μ p u ∧
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, φ s x) 0 t) ∧
      (∀ t : ℝ, HasDerivAt
        (fun s ↦ totalPhysicalEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
          0.1 1 (u s) (φ s))
        (-(1 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖∇ (μ t) x‖ ^ 2) -
          1 * vecGradL2NormSq (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (u t)) t) ∧
      (∀ t : ℝ, 0 < totalPhysicalEnergy (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
        0.1 1 (u t) (φ t)) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 2
  let μ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 0.1 * bulkChemicalDeriv 1 2
  let p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
  have hgrad_const : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      ∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) y = 0 := fun c y ↦ by
    change ∇ (Function.const _ c) y = 0
    rw [gradient_const]
  have hlap_const : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) y = 0 := fun c y ↦ by
    simp [TauCeti.laplacian_eq_traceL]
  have hlap_v0 : ∀ y : EuclideanSpace ℝ (Fin 3),
      Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3))) y = 0 := fun y ↦ by
    simp [TauCeti.laplacian_eq_traceL]
  have hdiv_v0 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderivDivergence (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        (0 : EuclideanSpace ℝ (Fin 3))) y = 0 := fun y ↦ by
    simp [fderivDivergence_apply]
  have hchns : IsClassicalCHNS (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Set.univ
      (MeasureTheory.ballGaussGreenBundle3 0 1) Set.univ 1 0.1 1 1 φ μ p u := by
    rw [IsClassicalCHNS_def]
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, isOpen_univ, subset_univ _,
      MeasureTheory.isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one,
      isOpen_univ, contDiffOn_const, fun _ _ ↦ contDiffOn_const, fun _ _ ↦ contDiffOn_const,
      contDiffOn_const, fun _ _ ↦ contDiffOn_const,
      fun _ _ x _ ↦ ?_, fun _ _ x _ ↦ ?_, fun _ _ x _ ↦ ?_,
      fun _ _ x _ ↦ hdiv_v0 x, fun _ _ _ _ ↦ rfl,
      fun _ _ y _ ↦ by dsimp only [φ]; rw [hgrad_const, inner_zero_left],
      fun _ _ y _ ↦ by dsimp only [μ]; rw [hgrad_const, inner_zero_left]⟩
    · dsimp only [φ, u, μ]
      rw [hlap_const _ x]
      simp [deriv_const, hdiv_v0]
    · dsimp only [μ, φ]
      rw [hlap_const _ x]
      simp
    · dsimp only [φ, u, p, μ]
      rw [hgrad_const, hgrad_const, hlap_v0]
      simp [TauCeti.PDE.directionalConvection_apply, deriv_const]
  refine ⟨φ, μ, p, u, hchns,
    fun t ↦ hchns.hasDerivAt_integral_phase_eq_zero (Set.mem_univ t),
    fun t ↦ hchns.energy_dissipation_law (Set.mem_univ t), fun t ↦ ?_⟩
  rw [totalPhysicalEnergy_def, ginzburgLandauEnergy_def]
  have hgrad0 : ∀ x : EuclideanSpace ℝ (Fin 3), ∇ (φ t) x = 0 := fun x ↦ hgrad_const 2 x
  have hdw : bulkDoubleWell 1 2 = (9 / 4 : ℝ) := by
    rw [bulkDoubleWell_def]; norm_num
  have hvol := volume_real_unitBall3_pos
  have hint1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (0.1 : ℝ) * ((1 / 2 : ℝ) * ‖∇ (φ t) x‖ ^ 2 + bulkDoubleWell 1 (φ t x)) =
      (0.1 * (9 / 4)) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have heq : (fun x ↦ (0.1 : ℝ) * ((1 / 2 : ℝ) * ‖∇ (φ t) x‖ ^ 2 + bulkDoubleWell 1 (φ t x))) =
        fun _ ↦ 0.1 * (9 / 4 : ℝ) := by
      ext x; simp [φ, hgrad0 x, hdw]
    rw [heq, setIntegral_const, smul_eq_mul, mul_comm]
  have hint2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (1 / 2 : ℝ) * ‖u t x‖ ^ 2 = 0 := by
    simp [u]
  rw [hint1, hint2, add_zero]
  positivity

end NonVacuityWitnesses

end Papers.arxiv_2608_26046

end
