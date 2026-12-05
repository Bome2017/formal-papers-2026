module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.TakenakaMalmquist
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2610_28224.ModelSpace
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Disk Hardy Space `H_2(𝔻)`, Discrete-Time LTI Systems, and `H_2(𝔻)|_{(-1,1)}`

Formalization of the discrete-time `H_2(𝔻)` and interval restriction `H_{2,ℝ}` portions of
Section 3.2 of *Norm-optimal model order reduction in reproducing kernel Hilbert spaces*
(`arXiv:2610.28224`):
the Hardy–Hilbert space `DiskHardy` on `Metric.ball (0 : ℂ) 1` equipped with its Szegő kernel
`ρ(z, λ) = (1 - conj λ * z)⁻¹` (`eq:kerh2d`), boundary circle integrals (`eq:H2D`), discrete-time
LTI transfer functions `eq:disctransfun`, the equilibrium function `F_G` (`def:equibFunH2`) and its
Toeplitz inner-product representation, the analytic restriction `DiskHardyOnInterval` (`eq:realH2`),
and the real-coefficient Hardy RKHS `RealDiskHardy` on `(-1, 1)`.

## Main declarations

- `DiskHardy`, `DiskHardy.instRKHS`, `szegoKer`, `scalarKer_diskHardy_eq`,
  `scalarKer_diskHardy_apply`, `szegoKer_linearIndependent`, `diskHardy_isStrictlyPosDefKernel`.
- `DiskHardy.inner_eq_haarCircleIntegral`, `DiskHardy.norm_sq_tendsto_circleAverage`.
- `discreteLtiTransferFn`, `discreteLtiTransferFn_diagonal`,
  `discreteLtiTransferFn_eq_sum_szegoKer`, `sum_szegoKer_mem_genModelSpace`.
- `diskEquibFun`, `diskEquibFun_eq_inner_toeplitz`.
- `intervalDiskSet`, `DiskHardyOnInterval`, `DiskHardyOnInterval.instRKHS`,
  `scalarKer_diskHardyOnInterval_apply`, `RealDiskHardy`, `RealDiskHardy.instRKHS`,
  `scalarKer_realDiskHardy_apply`, `realRational_mem_realDiskHardy`.

## Source correspondence

From `sections/preliminaries.tex` (`§3.2`, lines 251–324):
- `eq:disctransfun`, `eq:H2D`, `eq:kerh2d`, `def:equibFunH2`, `eq:realH2`.
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section DiskCarrier

/-- Discrete-time Hardy–Hilbert space `H_2(𝔻)` wrapping `TauCeti.HardySpace` (`§3.2`). -/
@[ext]
structure DiskHardy where
  /-- Boundary `H²(𝕋)` representative in `TauCeti.HardySpace`. -/
  val : TauCeti.HardySpace

namespace DiskHardy

instance instNormedAddCommGroup : NormedAddCommGroup DiskHardy where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul k u := ⟨k • u.val⟩
  zsmul k u := ⟨k • u.val⟩
  add_assoc u v w := DiskHardy.ext (add_assoc u.val v.val w.val)
  zero_add u := DiskHardy.ext (zero_add u.val)
  add_zero u := DiskHardy.ext (add_zero u.val)
  nsmul_zero u := DiskHardy.ext (zero_nsmul u.val)
  nsmul_succ k u := DiskHardy.ext (succ_nsmul u.val k)
  zsmul_zero' u := DiskHardy.ext (zero_zsmul u.val)
  zsmul_succ' k u := DiskHardy.ext (SubNegMonoid.zsmul_succ' k u.val)
  zsmul_neg' k u := DiskHardy.ext (SubNegMonoid.zsmul_neg' k u.val)
  sub_eq_add_neg u v := DiskHardy.ext (sub_eq_add_neg u.val v.val)
  neg_add_cancel u := DiskHardy.ext (neg_add_cancel u.val)
  add_comm u v := DiskHardy.ext (add_comm u.val v.val)
  norm u := ‖u.val‖
  dist u v := dist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  eq_of_dist_eq_zero {u v} h := DiskHardy.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.val v.val = ‖-u.val + v.val‖
    rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instSMul : SMul ℂ DiskHardy where
  smul c u := ⟨c • u.val⟩

instance instNormedSpace : NormedSpace ℂ DiskHardy where
  one_smul u := DiskHardy.ext (one_smul ℂ u.val)
  mul_smul a b u := DiskHardy.ext (mul_smul a b u.val)
  smul_zero a := DiskHardy.ext (smul_zero a)
  smul_add a u v := DiskHardy.ext (smul_add a u.val v.val)
  add_smul a b u := DiskHardy.ext (add_smul a b u.val)
  zero_smul u := DiskHardy.ext (zero_smul ℂ u.val)
  norm_smul_le a u := norm_smul_le a u.val

instance instInner : Inner ℂ DiskHardy where
  inner u v := ⟪u.val, v.val⟫_ℂ

instance instInnerProductSpace : InnerProductSpace ℂ DiskHardy where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.val
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.val v.val
  add_left u v w := InnerProductSpace.add_left u.val v.val w.val
  smul_left u v a := InnerProductSpace.smul_left u.val v.val a

/-- Linear isometric equivalence between `DiskHardy` and `TauCeti.HardySpace`. -/
def toHardyEquiv : DiskHardy ≃ₗᵢ[ℂ] TauCeti.HardySpace where
  toFun u := u.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace DiskHardy :=
  toHardyEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Holomorphic disk function evaluation on `𝔻 = Metric.ball (0 : ℂ) 1`. -/
def eval (G : DiskHardy) (z : ℂ) : ℂ :=
  G.val.diskFunction z

@[simp]
theorem eval_zero (z : ℂ) : (0 : DiskHardy).eval z = 0 :=
  TauCeti.HardySpace.diskFunction_zero z

theorem eval_add (F G : DiskHardy) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (F + G).eval z = F.eval z + G.eval z :=
  TauCeti.HardySpace.diskFunction_add F.val G.val (mem_ball_zero_iff.mp hz)

theorem eval_smul (c : ℂ) (G : DiskHardy) (z : ℂ) :
    (c • G).eval z = c * G.eval z :=
  TauCeti.HardySpace.diskFunction_smul G.val c

theorem eval_neg (G : DiskHardy) (z : ℂ) :
    (-G).eval z = -G.eval z := by
  have hneg : (-G : DiskHardy) = (-1 : ℂ) • G := by ext1; simp
  rw [hneg, eval_smul]
  ring

theorem eval_sub (F G : DiskHardy) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (F - G).eval z = F.eval z - G.eval z := by
  rw [sub_eq_add_neg, eval_add F (-G) hz, eval_neg, ← sub_eq_add_neg]

theorem differentiableOn_eval (G : DiskHardy) :
    DifferentiableOn ℂ G.eval (Metric.ball 0 1) :=
  G.val.differentiableOn_diskFunction

theorem analyticOnNhd_eval (G : DiskHardy) :
    AnalyticOnNhd ℂ G.eval (Metric.ball 0 1) :=
  G.val.analyticOnNhd_diskFunction

theorem norm_eval_le (G : DiskHardy) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖G.eval z‖ ≤ ‖G‖ / Real.sqrt (1 - ‖z‖ ^ 2) :=
  G.val.norm_diskFunction_le (mem_ball_zero_iff.mp hz)

/-- Circle `L²` inner product on `UnitAddCircle` (`eq:H2D`). -/
theorem inner_eq_haarCircleIntegral (F G : DiskHardy) :
    ⟪F, G⟫_ℂ =
      ∫ t : UnitAddCircle,
        star ((F.val : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) *
          ((G.val : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        ∂AddCircle.haarAddCircle := by
  change ⟪(F.val : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    (G.val : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))⟫_ℂ = _
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Radial `L²` circle average convergence to `‖G‖^2` on `(-π, π)` (`eq:H2D`). -/
theorem norm_sq_tendsto_circleAverage (G : DiskHardy) :
    Tendsto
      (fun r : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, ‖G.eval (circleMap 0 r θ)‖ ^ 2)
      (𝓝[<] 1) (𝓝 (‖G‖ ^ 2)) := by
  have hlim := G.val.tendsto_circleAverage_norm_sq_diskFunction
  refine hlim.congr fun r ↦ ?_
  rw [Real.circleAverage_def, smul_eq_mul]
  congr 1
  have hper : (fun θ : ℝ ↦ ‖G.eval (circleMap 0 r θ)‖ ^ 2).Periodic (2 * Real.pi) :=
    fun θ ↦ congrArg (fun z ↦ ‖G.eval z‖ ^ 2) (periodic_circleMap 0 r θ)
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add] at hshift
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa [eval, hpi] using hshift

instance instRKHS : RKHS ℂ DiskHardy ↥(Metric.ball (0 : ℂ) 1) ℂ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun G z ↦ G.eval z.1
          map_add' := fun F G ↦ by
            ext z
            exact eval_add F G z.2
          map_smul' := fun c G ↦ by
            ext z
            exact eval_smul c G z.1 }
      cont := by
        refine continuous_pi fun z ↦ ?_
        let evalZ : DiskHardy →L[ℂ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun G ↦ G.eval z.1
              map_add' := fun F G ↦ eval_add F G z.2
              map_smul' := fun c G ↦ eval_smul c G z.1 }
            (Real.sqrt (1 - ‖z.1‖ ^ 2))⁻¹ fun G ↦ by
              simpa [div_eq_mul_inv, mul_comm] using G.norm_eval_le z.2
        exact evalZ.continuous }
  coeCLM_injective := by
    intro F G hFG
    ext1
    rw [← sub_eq_zero]
    apply (TauCeti.HardySpace.eqOn_diskFunction_zero_iff (F.val - G.val)).mp
    intro z hz
    have hpt := congrFun hFG ⟨z, hz⟩
    change F.eval z = G.eval z at hpt
    have hsub : (F - G).eval z = 0 := by rw [eval_sub F G hz, hpt, sub_self]
    exact hsub

@[simp]
theorem coe_apply (G : DiskHardy) (z : ↥(Metric.ball (0 : ℂ) 1)) :
    (G : ↥(Metric.ball (0 : ℂ) 1) → ℂ) z = G.eval z.1 := rfl

end DiskHardy

section SzegoKernel

/-- Szegő kernel slice `ρ_w(z) = (1 - conj w * z)⁻¹` in `DiskHardy` (`eq:kerh2d`). -/
def szegoKer (w : ↥(Metric.ball (0 : ℂ) 1)) : DiskHardy :=
  ⟨TauCeti.HardySpace.reproducingKernel w⟩

theorem inner_szegoKer (w : ↥(Metric.ball (0 : ℂ) 1)) (G : DiskHardy) :
    ⟪szegoKer w, G⟫_ℂ = G.eval w.1 :=
  TauCeti.HardySpace.inner_reproducingKernel w G.val

theorem scalarKer_diskHardy_eq (w : ↥(Metric.ball (0 : ℂ) 1)) :
    RKHS.scalarKer DiskHardy w = szegoKer w := by
  refine ext_inner_right ℂ fun G ↦ ?_
  rw [RKHS.inner_scalarKer_left, DiskHardy.coe_apply, inner_szegoKer]

/-- Explicit Szegő reproducing kernel formula `ρ(z, w) = (1 - conj w * z)⁻¹` (`eq:kerh2d`). -/
theorem scalarKer_diskHardy_apply (w z : ↥(Metric.ball (0 : ℂ) 1)) :
    RKHS.scalarKer DiskHardy w z = (1 - star w.1 * z.1)⁻¹ := by
  rw [scalarKer_diskHardy_eq, DiskHardy.coe_apply, DiskHardy.eval, szegoKer]
  exact TauCeti.HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp z.2)

theorem eval_szegoKer (w : ↥(Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (szegoKer w).eval z = (1 - star w.1 * z)⁻¹ :=
  TauCeti.HardySpace.diskFunction_reproducingKernel w (mem_ball_zero_iff.mp hz)

/-- Pairwise distinct centers in `𝔻` yield linearly independent Szegő kernel slices. -/
theorem szegoKer_linearIndependent {n : ℕ} {w : Fin n → ↥(Metric.ball (0 : ℂ) 1)}
    (hw : Function.Injective w) :
    LinearIndependent ℂ (fun j : Fin n ↦ szegoKer (w j)) := by
  have hli_hardy :
      LinearIndependent ℂ (fun j : Fin n ↦ TauCeti.HardySpace.reproducingKernel (w j)) := by
    have hcard : Module.finrank ℂ
        (Submodule.span ℂ (Set.range fun j : Fin n ↦ TauCeti.HardySpace.reproducingKernel (w j))) =
        Fintype.card (Fin n) := by
      rw [← TauCeti.takenakaMalmquistSpan_eq_span_reproducingKernel_of_injective hw,
        TauCeti.takenakaMalmquistSpan_def,
        finrank_span_eq_card (TauCeti.orthonormal_takenakaMalmquist w).linearIndependent]
    exact linearIndependent_iff_card_eq_finrank_span.mpr hcard.symm
  rw [Fintype.linearIndependent_iff] at hli_hardy ⊢
  intro c hc
  apply hli_hardy c
  have hval : (∑ j : Fin n, c j • szegoKer (w j)).val =
      ∑ j : Fin n, c j • TauCeti.HardySpace.reproducingKernel (w j) := by
    change DiskHardy.toHardyEquiv (∑ j : Fin n, c j • szegoKer (w j)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    rfl
  rw [← hval, hc]
  rfl

/-- The Szegő kernel `ρ(z, w) = (1 - conj w * z)⁻¹` is strictly positive definite on `𝔻`. -/
theorem diskHardy_isStrictlyPosDefKernel :
    IsStrictlyPosDefKernel (fun z w : ↥(Metric.ball (0 : ℂ) 1) ↦
      RKHS.scalarKer DiskHardy w z) := by
  intro n x hx c hc
  have hli := szegoKer_linearIndependent hx
  let v : DiskHardy := ∑ j : Fin n, c j • szegoKer (x j)
  have hv_ne : v ≠ 0 := by
    intro hv0
    exact hc (funext (Fintype.linearIndependent_iff.mp hli c hv0))
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hnorm_eq : (‖v‖ ^ 2 : ℝ) =
      (∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j *
        RKHS.scalarKer DiskHardy (x j) (x i)).re := by
    have hre : (‖v‖ ^ 2 : ℝ) = (⟪v, v⟫_ℂ).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v
    have hinn : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, starRingEnd ℂ (c i) * c j *
        RKHS.scalarKer DiskHardy (x j) (x i) := by
      dsimp only [v]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, ← scalarKer_diskHardy_eq (x i),
        RKHS.inner_scalarKer_left, ← scalarKer_diskHardy_eq (x j)]
      ring
    rw [hre, hinn]
  exact hnorm_eq ▸ hpos

end SzegoKernel

section DiscreteLTI

/-- Discrete-time SISO LTI transfer function `G(z) = cᵀ (I - z A)⁻¹ b` (`eq:disctransfun`). -/
def discreteLtiTransferFn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    (z : ℂ) : ℂ :=
  dotProduct c ((1 - z • A)⁻¹ *ᵥ b)

theorem discreteLtiTransferFn_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (b c : Fin n → ℂ)
    (z : ℂ) :
    discreteLtiTransferFn A b c z = dotProduct c ((1 - z • A)⁻¹ *ᵥ b) := rfl

/-- Partial-fraction expansion of the discrete-time transfer function for diagonalizable
`A = P diag(μ) P⁻¹` (`eq:disctransfun`). -/
theorem discreteLtiTransferFn_diagonal {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det)
    {μ : Fin n → ℂ} (hA : A = P * Matrix.diagonal μ * P⁻¹) (b c : Fin n → ℂ)
    {z : ℂ} (hz : ∀ k : Fin n, 1 - z * μ k ≠ 0) :
    discreteLtiTransferFn A b c z =
      ∑ k : Fin n, ((Pᵀ *ᵥ c) k * (P⁻¹ *ᵥ b) k) * (1 - μ k * z)⁻¹ := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ 1 - z * μ k)
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ (1 - z * μ k)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      exact mul_inv_cancel₀ (hz i)
    · rfl
  have hP_mul : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hmul_P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hfac : (1 : Matrix (Fin n) (Fin n) ℂ) - z • A = P * D * P⁻¹ := by
    rw [hA]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = P * Matrix.diagonal (fun _ ↦ 1) * P⁻¹ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hP_mul]
    have hsm : z • (P * Matrix.diagonal μ * P⁻¹) =
        P * Matrix.diagonal (fun k ↦ z * μ k) * P⁻¹ := by
      have hdiag : z • Matrix.diagonal μ = Matrix.diagonal (fun k ↦ z * μ k) := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
        split_ifs <;> simp
      calc z • (P * Matrix.diagonal μ * P⁻¹)
          = (z • (P * Matrix.diagonal μ)) * P⁻¹ := (Matrix.smul_mul z _ P⁻¹).symm
        _ = (P * (z • Matrix.diagonal μ)) * P⁻¹ := by rw [← Matrix.mul_smul]
        _ = P * Matrix.diagonal (fun k ↦ z * μ k) * P⁻¹ := by rw [hdiag]
    rw [h1, hsm, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, D]
    split_ifs <;> ring
  have hrinv : (P * D * P⁻¹) * (P * Dinv * P⁻¹) = 1 := by
    calc (P * D * P⁻¹) * (P * Dinv * P⁻¹)
        = P * (D * (P⁻¹ * P) * Dinv) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (D * 1 * Dinv) * P⁻¹ := by rw [hmul_P]
      _ = P * (D * Dinv) * P⁻¹ := by rw [Matrix.mul_one]
      _ = P * 1 * P⁻¹ := by rw [hDDinv]
      _ = 1 := by rw [Matrix.mul_one, hP_mul]
  have hinv : ((1 : Matrix (Fin n) (Fin n) ℂ) - z • A)⁻¹ = P * Dinv * P⁻¹ := by
    rw [hfac]
    exact Matrix.inv_eq_right_inv hrinv
  rw [discreteLtiTransferFn_def, hinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (c ᵥ* P) k = (Pᵀ *ᵥ c) k := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [hvec, Matrix.mulVec_diagonal]
  ring

/-- Szegő-kernel realization in `DiskHardy` for a discrete-time Schur-stable LTI system with
eigenvalues `μ k ∈ 𝔻`, using poles `λ_k = conj μ_k ∈ 𝔻` (`eq:disctransfun`). -/
theorem discreteLtiTransferFn_eq_sum_szegoKer {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) {μ : Fin n → ℂ} (hA : A = P * Matrix.diagonal μ * P⁻¹)
    (hμ : ∀ k : Fin n, μ k ∈ Metric.ball (0 : ℂ) 1) (b c : Fin n → ℂ) :
    let lam : Fin n → ↥(Metric.ball (0 : ℂ) 1) :=
      fun k ↦ ⟨star (μ k), by simpa [mem_ball_zero_iff] using hμ k⟩
    let γ : Fin n → ℂ := fun k ↦ (Pᵀ *ᵥ c) k * (P⁻¹ *ᵥ b) k
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      discreteLtiTransferFn A b c z = (∑ k : Fin n, γ k • szegoKer (lam k)).eval z := by
  intro lam γ z hz
  have hne : ∀ k : Fin n, 1 - z * μ k ≠ 0 := fun k h0 ↦ by
    have hlt : ‖z * μ k‖ < 1 := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hμ1 : ‖μ k‖ < 1 := mem_ball_zero_iff.mp (hμ k)
      rw [norm_mul]
      nlinarith [norm_nonneg z, norm_nonneg (μ k)]
    have hzμ : (1 : ℂ) = z * μ k := eq_of_sub_eq_zero h0
    have h1 : ‖z * μ k‖ = 1 := by rw [← hzμ, norm_one]
    linarith
  rw [discreteLtiTransferFn_diagonal hP hA b c hne]
  have hev : ∀ (S : Finset (Fin n)), (∑ k ∈ S, γ k • szegoKer (lam k)).eval z =
      ∑ k ∈ S, γ k * (1 - star (lam k).1 * z)⁻¹ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, DiskHardy.eval_add _ _ hz,
        DiskHardy.eval_smul, eval_szegoKer (lam a) hz, ih]
  rw [hev Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [lam, γ]
  rw [star_star]

/-- When the eigenvalues `μ` are pairwise distinct inside `𝔻`, the Szegő-kernel model lies in
`genModelSpace DiskHardy (Metric.ball 0 1) n` (`§3.2`). -/
theorem sum_szegoKer_mem_genModelSpace {n : ℕ} {μ : Fin n → ℂ} (hμ_inj : Function.Injective μ)
    (hμ : ∀ k : Fin n, μ k ∈ Metric.ball (0 : ℂ) 1) (γ : Fin n → ℂ) :
    (∑ k : Fin n, γ k • szegoKer ⟨star (μ k), by simpa [mem_ball_zero_iff] using hμ k⟩) ∈
      genModelSpace DiskHardy (Metric.ball (0 : ℂ) 1) n := by
  let lam : Fin n → ↥(Metric.ball (0 : ℂ) 1) :=
    fun k ↦ ⟨star (μ k), by simpa [mem_ball_zero_iff] using hμ k⟩
  refine ⟨lam, fun i j hij ↦ hμ_inj ?_, ?_⟩
  · exact star_injective (congrArg Subtype.val hij)
  · refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [← scalarKer_diskHardy_eq (lam k)]
    exact Submodule.subset_span ⟨k, rfl⟩

end DiscreteLTI

section EquilibriumFunction

/-- Discrete-time equilibrium function `F_G : 𝔻^r → ℂ^r` (`def:equibFunH2`):
`[F_G(z)]_j = ∑_k γ_k ρ_{λ_k}(z_j) ∏_{i=0}^{r-1} (conj λ_k - conj z_i) / (1 - z_i conj λ_k)`. -/
def diskEquibFun {n : ℕ} (γ : Fin n → ℂ) (lam : Fin n → ↥(Metric.ball (0 : ℂ) 1))
    {r : ℕ} (z : Fin r → ↥(Metric.ball (0 : ℂ) 1)) (j : Fin r) : ℂ :=
  ∑ k : Fin n, γ k * (1 - star (lam k).1 * (z j).1)⁻¹ *
    ∏ i : Fin r, (star (lam k).1 - star (z i).1) / (1 - (z i).1 * star (lam k).1)

theorem diskEquibFun_def {n : ℕ} (γ : Fin n → ℂ) (lam : Fin n → ↥(Metric.ball (0 : ℂ) 1))
    {r : ℕ} (z : Fin r → ↥(Metric.ball (0 : ℂ) 1)) (j : Fin r) :
    diskEquibFun γ lam z j =
      ∑ k : Fin n, γ k * (1 - star (lam k).1 * (z j).1)⁻¹ *
        ∏ i : Fin r, (star (lam k).1 - star (z i).1) / (1 - (z i).1 * star (lam k).1) := rfl

private lemma inner_toeplitz_eq_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (x y : TauCeti.HardySpace) :
    ⟪TauCeti.toeplitz θ x, TauCeti.toeplitz θ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := (TauCeti.toeplitz θ).toLinearMap
     norm_map' := TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ } :
    TauCeti.HardySpace →ₗᵢ[ℂ] TauCeti.HardySpace).inner_map_map x y

/-- Toeplitz inner-product identity for `diskEquibFun` (`def:equibFunH2` / `thm:equib` bridge):
`[F_G(z)]_j = ⟪T_{B_z} ρ_{z_j}, G⟫_ℂ`. -/
theorem diskEquibFun_eq_inner_toeplitz {n : ℕ} (γ : Fin n → ℂ)
    (lam : Fin n → ↥(Metric.ball (0 : ℂ) 1))
    {r : ℕ} (z : Fin r → ↥(Metric.ball (0 : ℂ) 1)) (j : Fin r) :
    diskEquibFun γ lam z j =
      ⟪TauCeti.toeplitz (TauCeti.finiteBlaschkeLp z) (TauCeti.HardySpace.reproducingKernel (z j)),
        (∑ k : Fin n, γ k • szegoKer (lam k)).val⟫_ℂ := by
  have hval : (∑ k : Fin n, γ k • szegoKer (lam k)).val =
      ∑ k : Fin n, γ k • TauCeti.HardySpace.reproducingKernel (lam k) := by
    change DiskHardy.toHardyEquiv (∑ k : Fin n, γ k • szegoKer (lam k)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    rfl
  rw [hval, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
    TauCeti.diskFunction_toeplitz_finiteBlaschkeLp z _ (mem_ball_zero_iff.mp (lam k).2),
    TauCeti.HardySpace.diskFunction_reproducingKernel (z j) (mem_ball_zero_iff.mp (lam k).2)]
  rw [map_mul, map_inv₀, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, TauCeti.finiteBlaschkeDisk_def, map_prod]
  have hprod : ∏ i : Fin r, starRingEnd ℂ (TauCeti.blaschkeFactorDisk (z i).1 (lam k).1) =
      ∏ i : Fin r, (star (lam k).1 - star (z i).1) / (1 - (z i).1 * star (lam k).1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.blaschkeFactorDisk_def, map_div₀, map_sub, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    simp only [Complex.star_def]
  rw [hprod]
  have hker : (1 - (z j).1 * starRingEnd ℂ (lam k).1)⁻¹ =
      (1 - star (lam k).1 * (z j).1)⁻¹ := by
    rw [Complex.star_def, mul_comm (z j).1]
  rw [hker]
  simp only [Complex.star_def]
  ring

end EquilibriumFunction

section IntervalRestriction

/-- Real open interval `(-1, 1)` embedded in `ℂ` (`eq:realH2`). -/
def intervalDiskSet : Set ℂ :=
  (fun x : ℝ ↦ (x : ℂ)) '' Set.Ioo (-1 : ℝ) 1

theorem intervalDiskSet_subset_ball : intervalDiskSet ⊆ Metric.ball (0 : ℂ) 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

/-- Canonical equivalence between `Set.Ioo (-1 : ℝ) 1` and `intervalDiskSet`. -/
def intervalDiskEquiv : ↥(Set.Ioo (-1 : ℝ) 1) ≃ ↥intervalDiskSet where
  toFun x := ⟨(x.1 : ℂ), x.1, x.2, rfl⟩
  invFun z := ⟨z.1.re, by
    rcases z.2 with ⟨x, hx, hzx⟩
    have hre : x = z.1.re := by rw [← hzx]; simp
    exact hre ▸ hx⟩
  left_inv x := by ext; simp
  right_inv z := by
    ext
    rcases z.2 with ⟨x, hx, hzx⟩
    change ((z.1.re : ℂ)) = z.1
    rw [← hzx]
    simp

/-- Complex Hardy restriction space `H_2(𝔻)|_{(-1,1)}` on `intervalDiskSet` (`eq:realH2`). -/
@[ext]
structure DiskHardyOnInterval where
  /-- Underlying Hardy vector in `TauCeti.HardySpace`. -/
  val : TauCeti.HardySpace

namespace DiskHardyOnInterval

instance instNormedAddCommGroup : NormedAddCommGroup DiskHardyOnInterval where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul k u := ⟨k • u.val⟩
  zsmul k u := ⟨k • u.val⟩
  add_assoc u v w := DiskHardyOnInterval.ext (add_assoc u.val v.val w.val)
  zero_add u := DiskHardyOnInterval.ext (zero_add u.val)
  add_zero u := DiskHardyOnInterval.ext (add_zero u.val)
  nsmul_zero u := DiskHardyOnInterval.ext (zero_nsmul u.val)
  nsmul_succ k u := DiskHardyOnInterval.ext (succ_nsmul u.val k)
  zsmul_zero' u := DiskHardyOnInterval.ext (zero_zsmul u.val)
  zsmul_succ' k u := DiskHardyOnInterval.ext (SubNegMonoid.zsmul_succ' k u.val)
  zsmul_neg' k u := DiskHardyOnInterval.ext (SubNegMonoid.zsmul_neg' k u.val)
  sub_eq_add_neg u v := DiskHardyOnInterval.ext (sub_eq_add_neg u.val v.val)
  neg_add_cancel u := DiskHardyOnInterval.ext (neg_add_cancel u.val)
  add_comm u v := DiskHardyOnInterval.ext (add_comm u.val v.val)
  norm u := ‖u.val‖
  dist u v := dist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  eq_of_dist_eq_zero {u v} h := DiskHardyOnInterval.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.val v.val = ‖-u.val + v.val‖
    rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instSMul : SMul ℂ DiskHardyOnInterval where
  smul c u := ⟨c • u.val⟩

instance instNormedSpace : NormedSpace ℂ DiskHardyOnInterval where
  one_smul u := DiskHardyOnInterval.ext (one_smul ℂ u.val)
  mul_smul a b u := DiskHardyOnInterval.ext (mul_smul a b u.val)
  smul_zero a := DiskHardyOnInterval.ext (smul_zero a)
  smul_add a u v := DiskHardyOnInterval.ext (smul_add a u.val v.val)
  add_smul a b u := DiskHardyOnInterval.ext (add_smul a b u.val)
  zero_smul u := DiskHardyOnInterval.ext (zero_smul ℂ u.val)
  norm_smul_le a u := norm_smul_le a u.val

instance instInner : Inner ℂ DiskHardyOnInterval where
  inner u v := ⟪u.val, v.val⟫_ℂ

instance instInnerProductSpace : InnerProductSpace ℂ DiskHardyOnInterval where
  norm_sq_eq_re_inner u := InnerProductSpace.norm_sq_eq_re_inner u.val
  conj_inner_symm u v := InnerProductSpace.conj_inner_symm u.val v.val
  add_left u v w := InnerProductSpace.add_left u.val v.val w.val
  smul_left u v a := InnerProductSpace.smul_left u.val v.val a

/-- Isometric equivalence between `DiskHardyOnInterval` and `DiskHardy`. -/
def toDiskHardyEquiv : DiskHardyOnInterval ≃ₗᵢ[ℂ] DiskHardy where
  toFun u := ⟨u.val⟩
  invFun u := ⟨u.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace DiskHardyOnInterval :=
  toDiskHardyEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

private lemma diskFunction_eq_zero_of_eqOn_interval {f : TauCeti.HardySpace}
    (hf : ∀ x ∈ intervalDiskSet, f.diskFunction x = 0) : f = 0 := by
  apply (TauCeti.HardySpace.eqOn_diskFunction_zero_iff f).mp
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected
  let a : ℕ → ℂ := fun n ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ)
  have ha_mem : ∀ n : ℕ, a n ∈ intervalDiskSet := fun n ↦
    ⟨(n + 2 : ℝ)⁻¹, ⟨by linarith [show (0 : ℝ) < (n + 2 : ℝ)⁻¹ by positivity],
      inv_lt_one_of_one_lt₀ (by linarith)⟩, rfl⟩
  have ha_ne : ∀ n : ℕ, a n ≠ 0 := fun n ↦ by
    dsimp [a]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
  have htend_r : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_c : Tendsto a atTop (𝓝 (0 : ℂ)) := by
    simpa [a, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp htend_r
  have htend : Tendsto a atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a htend_c (Eventually.of_forall ha_ne)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f.diskFunction z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn⟩ := (htend.eventually hU).exists
    exact ⟨a n, hn, hf (a n) (ha_mem n)⟩
  exact f.analyticOnNhd_diskFunction.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hpre (by simp) hfreq

instance instRKHS : RKHS ℂ DiskHardyOnInterval ↥intervalDiskSet ℂ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun G x ↦ G.val.diskFunction x.1
          map_add' := fun F G ↦ by
            ext x
            exact F.val.diskFunction_add G.val
              (mem_ball_zero_iff.mp (intervalDiskSet_subset_ball x.2))
          map_smul' := fun c G ↦ by
            ext x
            exact G.val.diskFunction_smul c }
      cont := by
        refine continuous_pi fun x ↦ ?_
        let evalX : DiskHardyOnInterval →L[ℂ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun G ↦ G.val.diskFunction x.1
              map_add' := fun F G ↦ F.val.diskFunction_add G.val
                (mem_ball_zero_iff.mp (intervalDiskSet_subset_ball x.2))
              map_smul' := fun c G ↦ G.val.diskFunction_smul c }
            (Real.sqrt (1 - ‖x.1‖ ^ 2))⁻¹ fun G ↦ by
              have hle := G.val.norm_diskFunction_le
                (mem_ball_zero_iff.mp (intervalDiskSet_subset_ball x.2))
              rw [div_eq_mul_inv, mul_comm] at hle
              exact hle
        exact evalX.continuous }
  coeCLM_injective := by
    intro F G hFG
    ext1
    rw [← sub_eq_zero]
    refine diskFunction_eq_zero_of_eqOn_interval fun x hx ↦ ?_
    have hx_ball := mem_ball_zero_iff.mp (intervalDiskSet_subset_ball hx)
    have hpt := congrFun hFG ⟨x, hx⟩
    change F.val.diskFunction x = G.val.diskFunction x at hpt
    have hsub : (F.val - G.val).diskFunction x = F.val.diskFunction x - G.val.diskFunction x := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ G.val, TauCeti.HardySpace.diskFunction_add _ _ hx_ball,
        TauCeti.HardySpace.diskFunction_smul]
      ring
    rw [hsub, hpt, sub_self]

@[simp]
theorem coe_apply (G : DiskHardyOnInterval) (x : ↥intervalDiskSet) :
    (G : ↥intervalDiskSet → ℂ) x = G.val.diskFunction x.1 := rfl

end DiskHardyOnInterval

/-- Reproducing Szegő kernel of `DiskHardyOnInterval` (`eq:realH2`):
`ρ(x, λ) = (1 - x * λ)⁻¹` on `(-1, 1) ⊂ ℂ`. -/
theorem scalarKer_diskHardyOnInterval_apply (w x : ↥intervalDiskSet) :
    RKHS.scalarKer DiskHardyOnInterval w x = (1 - w.1 * x.1)⁻¹ := by
  let wBall : ↥(Metric.ball (0 : ℂ) 1) := ⟨w.1, intervalDiskSet_subset_ball w.2⟩
  let kw : DiskHardyOnInterval := ⟨TauCeti.HardySpace.reproducingKernel wBall⟩
  have hker : RKHS.scalarKer DiskHardyOnInterval w = kw := by
    refine ext_inner_right ℂ fun G ↦ ?_
    rw [RKHS.inner_scalarKer_left, DiskHardyOnInterval.coe_apply]
    exact (TauCeti.HardySpace.inner_reproducingKernel wBall G.val).symm
  rw [hker, DiskHardyOnInterval.coe_apply]
  rw [TauCeti.HardySpace.diskFunction_reproducingKernel wBall
    (mem_ball_zero_iff.mp (intervalDiskSet_subset_ball x.2))]
  rcases w.2 with ⟨w₀, _, hw₀⟩
  have hstar : star w.1 = w.1 := by rw [← hw₀]; simp
  dsimp only [wBall]
  rw [Complex.star_def] at hstar
  rw [hstar]

/-- Real-coefficient Hardy space `H_{2,ℝ}` on `(-1, 1)` (`§3.2`, Remark after Alg. 1):
functions in `H_2(𝔻)` with real Taylor coefficients, forming a real RKHS over `(-1, 1)`. -/
@[ext]
structure RealDiskHardy where
  /-- Underlying vector in `TauCeti.HardySpace`. -/
  val : TauCeti.HardySpace
  /-- All Taylor/Fourier coefficients are real. -/
  im_coeff_zero : ∀ n : ℕ, (TauCeti.hardyBasis.repr val n).im = 0

namespace RealDiskHardy

instance instNormedAddCommGroup : NormedAddCommGroup RealDiskHardy where
  add u v := ⟨u.val + v.val, fun n ↦ by simp [map_add, u.im_coeff_zero n, v.im_coeff_zero n]⟩
  zero := ⟨0, fun n ↦ by simp⟩
  neg u := ⟨-u.val, fun n ↦ by simp [map_neg, u.im_coeff_zero n]⟩
  sub u v := ⟨u.val - v.val, fun n ↦ by simp [map_sub, u.im_coeff_zero n, v.im_coeff_zero n]⟩
  nsmul k u := ⟨k • u.val, fun n ↦ by
    have h : TauCeti.hardyBasis.repr (k • u.val) =
        (k : ℂ) • TauCeti.hardyBasis.repr u.val := by
      rw [← Nat.cast_smul_eq_nsmul ℂ k u.val, map_smul]
    rw [h, lp.coeFn_smul]
    simp [u.im_coeff_zero n]⟩
  zsmul k u := ⟨k • u.val, fun n ↦ by
    have h : TauCeti.hardyBasis.repr (k • u.val) =
        (k : ℂ) • TauCeti.hardyBasis.repr u.val := by
      rw [← Int.cast_smul_eq_zsmul ℂ k u.val, map_smul]
    rw [h, lp.coeFn_smul]
    simp [u.im_coeff_zero n]⟩
  add_assoc u v w := RealDiskHardy.ext (add_assoc u.val v.val w.val)
  zero_add u := RealDiskHardy.ext (zero_add u.val)
  add_zero u := RealDiskHardy.ext (add_zero u.val)
  nsmul_zero u := RealDiskHardy.ext (zero_nsmul u.val)
  nsmul_succ k u := RealDiskHardy.ext (succ_nsmul u.val k)
  zsmul_zero' u := RealDiskHardy.ext (zero_zsmul u.val)
  zsmul_succ' k u := RealDiskHardy.ext (SubNegMonoid.zsmul_succ' k u.val)
  zsmul_neg' k u := RealDiskHardy.ext (SubNegMonoid.zsmul_neg' k u.val)
  sub_eq_add_neg u v := RealDiskHardy.ext (sub_eq_add_neg u.val v.val)
  neg_add_cancel u := RealDiskHardy.ext (neg_add_cancel u.val)
  add_comm u v := RealDiskHardy.ext (add_comm u.val v.val)
  norm u := ‖u.val‖
  dist u v := dist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  eq_of_dist_eq_zero {u v} h := RealDiskHardy.ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.val v.val = ‖-u.val + v.val‖
    rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instSMul : SMul ℝ RealDiskHardy where
  smul r u := ⟨(r : ℂ) • u.val, fun n ↦ by
    have h : TauCeti.hardyBasis.repr ((r : ℂ) • u.val) =
        (r : ℂ) • TauCeti.hardyBasis.repr u.val :=
      TauCeti.hardyBasis.repr.map_smul (r : ℂ) u.val
    rw [h, lp.coeFn_smul]
    simp [u.im_coeff_zero n]⟩

instance instNormedSpace : NormedSpace ℝ RealDiskHardy where
  one_smul u := RealDiskHardy.ext (by change (1 : ℂ) • u.val = u.val; simp)
  mul_smul a b u := RealDiskHardy.ext (by
    change ((a * b : ℝ) : ℂ) • u.val = (a : ℂ) • ((b : ℂ) • u.val)
    rw [Complex.ofReal_mul, mul_smul])
  smul_zero a := RealDiskHardy.ext (by change (a : ℂ) • (0 : TauCeti.HardySpace) = 0; simp)
  smul_add a u v := RealDiskHardy.ext (smul_add (a : ℂ) u.val v.val)
  add_smul a b u := RealDiskHardy.ext (by
    change ((a + b : ℝ) : ℂ) • u.val = (a : ℂ) • u.val + (b : ℂ) • u.val
    rw [Complex.ofReal_add, add_smul])
  zero_smul u := RealDiskHardy.ext (by change (0 : ℂ) • u.val = 0; simp)
  norm_smul_le a u := by
    change ‖(a : ℂ) • u.val‖ ≤ ‖a‖ * ‖u.val‖
    simpa [Complex.norm_real] using norm_smul_le (a : ℂ) u.val

instance instInner : Inner ℝ RealDiskHardy where
  inner u v := (⟪u.val, v.val⟫_ℂ).re

instance instInnerProductSpace : InnerProductSpace ℝ RealDiskHardy where
  norm_sq_eq_re_inner u := by
    have h := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u.val
    simpa [norm, inner] using h
  conj_inner_symm u v := by
    have hre := congrArg Complex.re (InnerProductSpace.conj_inner_symm (𝕜 := ℂ) u.val v.val)
    rw [Complex.conj_re] at hre
    change starRingEnd ℝ (⟪v.val, u.val⟫_ℂ).re = (⟪u.val, v.val⟫_ℂ).re
    rw [starRingEnd_apply, star_trivial]
    exact hre
  add_left u v w := by
    change (⟪u.val + v.val, w.val⟫_ℂ).re = (⟪u.val, w.val⟫_ℂ).re + (⟪v.val, w.val⟫_ℂ).re
    rw [inner_add_left, Complex.add_re]
  smul_left u v r := by
    change (⟪(r : ℂ) • u.val, v.val⟫_ℂ).re = r * (⟪u.val, v.val⟫_ℂ).re
    rw [inner_smul_left]
    simp

/-- Closed real subspace of `TauCeti.HardySpace` consisting of real-coefficient functions. -/
def realSubmodule : Submodule ℝ TauCeti.HardySpace where
  carrier := {f : TauCeti.HardySpace | ∀ n : ℕ, (TauCeti.hardyBasis.repr f n).im = 0}
  add_mem' {f g} hf hg n := by simp [map_add, hf n, hg n]
  zero_mem' n := by simp
  smul_mem' r f hf n := by
    have hsm : (r • f : TauCeti.HardySpace) = (r : ℂ) • f := rfl
    have h : TauCeti.hardyBasis.repr ((r : ℂ) • f) =
        (r : ℂ) • TauCeti.hardyBasis.repr f :=
      TauCeti.hardyBasis.repr.map_smul (r : ℂ) f
    change (TauCeti.hardyBasis.repr (r • f) n).im = 0
    rw [hsm, h, lp.coeFn_smul]
    simp [hf n]

private lemma continuous_im_hardyCoeff (n : ℕ) :
    Continuous fun f : TauCeti.HardySpace ↦ (TauCeti.hardyBasis.repr f n).im := by
  let coeffIm : TauCeti.HardySpace →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (TauCeti.hardyBasis.repr f n).im
        map_add' := fun f g ↦ by simp [map_add]
        map_smul' := fun r f ↦ by
          have hsm : (r • f : TauCeti.HardySpace) = (r : ℂ) • f := rfl
          have h : TauCeti.hardyBasis.repr ((r : ℂ) • f) =
              (r : ℂ) • TauCeti.hardyBasis.repr f :=
            TauCeti.hardyBasis.repr.map_smul (r : ℂ) f
          change (TauCeti.hardyBasis.repr (r • f) n).im = _
          rw [hsm, h, lp.coeFn_smul]
          simp }
      1 fun f ↦ by
        rw [one_mul]
        calc ‖(TauCeti.hardyBasis.repr f n).im‖
            ≤ ‖TauCeti.hardyBasis.repr f n‖ := Complex.abs_im_le_norm _
          _ ≤ ‖TauCeti.hardyBasis.repr f‖ := lp.norm_apply_le_norm (by norm_num) _ n
          _ = ‖f‖ := TauCeti.hardyBasis.repr.norm_map f
  exact coeffIm.continuous

private lemma isClosed_realSubmodule : IsClosed (realSubmodule : Set TauCeti.HardySpace) := by
  have heq : (realSubmodule : Set TauCeti.HardySpace) =
      ⋂ n : ℕ, {f : TauCeti.HardySpace | (TauCeti.hardyBasis.repr f n).im = 0} := by
    ext f
    simp [realSubmodule]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_eq (continuous_im_hardyCoeff n) continuous_const

/-- Isometric equivalence between `RealDiskHardy` and the closed real subspace of `HardySpace`. -/
def toRealSubmoduleEquiv : RealDiskHardy ≃ₗᵢ[ℝ] ↥realSubmodule where
  toFun u := ⟨u.val, u.im_coeff_zero⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace RealDiskHardy :=
  have _ : CompleteSpace ↥realSubmodule := isClosed_realSubmodule.completeSpace_coe
  toRealSubmoduleEquiv.toIsometryEquiv.completeSpace_iff.mpr inferInstance

private lemma diskFunction_im_eq_zero_ofReal (u : RealDiskHardy) (x : ℝ)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (u.val.diskFunction (x : ℂ)).im = 0 := by
  have hx1 : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hx
  have hsum := u.val.hasSum_diskFunction hx1
  have him := Complex.imCLM.hasSum hsum
  have h0 : (fun n : ℕ ↦ Complex.imCLM
      (fourierCoeff (u.val : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n * (x : ℂ) ^ n)) = 0 := by
    ext n
    rw [Complex.imCLM_apply, Complex.mul_im, ← TauCeti.hardyBasis_repr, u.im_coeff_zero n,
      zero_mul, add_zero, ← Complex.ofReal_pow, Complex.ofReal_im, mul_zero]
    rfl
  rw [h0] at him
  exact him.unique hasSum_zero

instance instRKHS : RKHS ℝ RealDiskHardy ↥(Set.Ioo (-1 : ℝ) 1) ℝ where
  coeCLM :=
    { toLinearMap :=
        { toFun := fun u x ↦ (u.val.diskFunction (x.1 : ℂ)).re
          map_add' := fun u v ↦ by
            ext x
            have hx : ‖(x.1 : ℂ)‖ < 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
              exact x.2
            change ((u.val + v.val).diskFunction (x.1 : ℂ)).re =
              (u.val.diskFunction (x.1 : ℂ)).re + (v.val.diskFunction (x.1 : ℂ)).re
            rw [u.val.diskFunction_add v.val hx, Complex.add_re]
          map_smul' := fun r u ↦ by
            ext x
            have hval : (r • u).val = (r : ℂ) • u.val := rfl
            dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            rw [hval, u.val.diskFunction_smul (r : ℂ), Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] }
      cont := by
        refine continuous_pi fun x ↦ ?_
        have hx : ‖(x.1 : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact x.2
        let evalX : RealDiskHardy →L[ℝ] ℝ :=
          LinearMap.mkContinuous
            { toFun := fun u ↦ (u.val.diskFunction (x.1 : ℂ)).re
              map_add' := fun u v ↦ by
                change ((u.val + v.val).diskFunction (x.1 : ℂ)).re =
                  (u.val.diskFunction (x.1 : ℂ)).re + (v.val.diskFunction (x.1 : ℂ)).re
                rw [u.val.diskFunction_add v.val hx, Complex.add_re]
              map_smul' := fun r u ↦ by
                have hval : (r • u).val = (r : ℂ) • u.val := rfl
                dsimp only [RingHom.id_apply, smul_eq_mul]
                rw [hval, u.val.diskFunction_smul (r : ℂ), Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero] }
            (Real.sqrt (1 - ‖(x.1 : ℂ)‖ ^ 2))⁻¹ fun u ↦ by
              have hre : ‖(u.val.diskFunction (x.1 : ℂ)).re‖ ≤
                  ‖u.val.diskFunction (x.1 : ℂ)‖ := by
                simpa using Complex.abs_re_le_norm (u.val.diskFunction (x.1 : ℂ))
              have hle := u.val.norm_diskFunction_le hx
              rw [div_eq_mul_inv, mul_comm] at hle
              exact hre.trans hle
        exact evalX.continuous }
  coeCLM_injective := by
    intro u v huv
    ext1
    rw [← sub_eq_zero]
    refine DiskHardyOnInterval.diskFunction_eq_zero_of_eqOn_interval ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hx
    have hpt := congrFun huv ⟨x, hx⟩
    change (u.val.diskFunction (x : ℂ)).re = (v.val.diskFunction (x : ℂ)).re at hpt
    have hre : ((u.val - v.val).diskFunction (x : ℂ)).re = 0 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ v.val, TauCeti.HardySpace.diskFunction_add _ _ hx1,
        TauCeti.HardySpace.diskFunction_smul, Complex.add_re]
      simp [hpt]
    have him : ((u.val - v.val).diskFunction (x : ℂ)).im = 0 :=
      diskFunction_im_eq_zero_ofReal (u - v) x hx
    exact Complex.ext hre him

@[simp]
theorem coe_apply (u : RealDiskHardy) (x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    (u : ↥(Set.Ioo (-1 : ℝ) 1) → ℝ) x = (u.val.diskFunction (x.1 : ℂ)).re := rfl

end RealDiskHardy

/-- Real Szegő reproducing kernel `(1 - w * x)⁻¹` on `(-1, 1)` (`eq:realH2`). -/
theorem scalarKer_realDiskHardy_apply (w x : ↥(Set.Ioo (-1 : ℝ) 1)) :
    RKHS.scalarKer RealDiskHardy w x = (1 - w.1 * x.1)⁻¹ := by
  let wBall : ↥(Metric.ball (0 : ℂ) 1) :=
    ⟨(w.1 : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact w.2⟩
  let kw : RealDiskHardy := ⟨TauCeti.HardySpace.reproducingKernel wBall, fun n ↦ by
    rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
    simp [wBall, ← Complex.ofReal_pow]⟩
  have hker : RKHS.scalarKer RealDiskHardy w = kw := by
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [RKHS.inner_scalarKer_left, RealDiskHardy.coe_apply]
    change (u.val.diskFunction (w.1 : ℂ)).re = (⟪kw.val, u.val⟫_ℂ).re
    rw [TauCeti.HardySpace.inner_reproducingKernel wBall u.val]
  rw [hker, RealDiskHardy.coe_apply]
  have hx : ‖(x.1 : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact x.2
  rw [TauCeti.HardySpace.diskFunction_reproducingKernel wBall hx]
  have hinv : ((1 - starRingEnd ℂ (w.1 : ℂ) * (x.1 : ℂ))⁻¹ : ℂ) =
      (((1 - w.1 * x.1)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hinv, Complex.ofReal_re]

/-- Every rational model in `H_2(𝔻)` with real centers in `(-1, 1)` and real coefficients
belongs to `RealDiskHardy` (`§3.2`, Remark after Alg. 1). -/
theorem realRational_mem_realDiskHardy {n : ℕ} (γ : Fin n → ℝ)
    (lam : Fin n → ↥(Set.Ioo (-1 : ℝ) 1)) :
    let w : Fin n → ↥(Metric.ball (0 : ℂ) 1) := fun k ↦
      ⟨((lam k).1 : ℂ), by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact (lam k).2⟩
    ∀ k_idx : ℕ,
      (TauCeti.hardyBasis.repr (∑ j : Fin n, (γ j : ℂ) • szegoKer (w j)).val k_idx).im = 0 := by
  intro w k_idx
  have hval : (∑ j : Fin n, (γ j : ℂ) • szegoKer (w j)).val =
      ∑ j : Fin n, (γ j : ℂ) • TauCeti.HardySpace.reproducingKernel (w j) := by
    change DiskHardy.toHardyEquiv (∑ j : Fin n, (γ j : ℂ) • szegoKer (w j)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
    rfl
  rw [hval, map_sum, lp.coeFn_sum, Finset.sum_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
  simp [w, ← Complex.ofReal_pow, ← Complex.ofReal_mul]

end IntervalRestriction

section Witness

/-- Non-vacuity witness: the origin Szegő slice `ρ_0(z) = 1` has unit norm in `DiskHardy`. -/
theorem norm_szegoKer_zero :
    ‖szegoKer ⟨0, by simp⟩‖ = 1 := by
  have h1 := TauCeti.HardySpace.norm_reproducingKernel_sq ⟨0, by simp⟩
  have hnorm : ‖szegoKer ⟨0, by simp⟩‖ ^ 2 = 1 := by
    change ‖TauCeti.HardySpace.reproducingKernel ⟨0, by simp⟩‖ ^ 2 = 1
    simpa using h1
  nlinarith [norm_nonneg (szegoKer ⟨0, by simp⟩)]

end Witness

end DiskCarrier

end Papers.arxiv_2610_28224
