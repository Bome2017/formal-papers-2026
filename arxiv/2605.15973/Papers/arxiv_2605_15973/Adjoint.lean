module

/- Source paper attribution (adapted work):
Authors/Creators: Joaquín Menacho, Marta Pellicer, J. Solà-Morales
Title: On the rate of convergence to steady state in a linear chromatography model
Source: arXiv:2605.15973, https://arxiv.org/abs/2605.15973
Copyright (c) 2026 Joaquín Menacho, Marta Pellicer, J. Solà-Morales
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of Warranties: Provided without warranties (CC BY 4.0 Section 5).
Modifications: Adapted into a Lean 4 formalization from the source preprint;
  no endorsement by the original authors is implied. -/

public import Papers.arxiv_2605_15973.Energy
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Adjoint Operator and Adjoint `8 × 8` Modal Eigenfunction System

Complex adjoint domain `D(A*)` and differential operator `A*`, exact Hilbert-space adjoint identity
`⟪A u, w⟫_ℂ = ⟪u, A* w⟫_ℂ` on `D(A) × D(A*)`, and the adjoint modal expansion and `8 × 8` linear
boundary system `M*(λ̄) C* = 0` (`arXiv:2605.15973`, Section 5 and Appendix A.2).

## Main declarations

* `tmbAdjointDomainComplex`, `cAdjTraceLeftComplex`, `cAdjTraceRightComplex`,
  `qAdjTraceLeftComplex`, `qAdjTraceRightComplex`.
* `tmbAdjointOperatorComplex`, `inner_tmbOperatorComplex_eq_adjoint`,
  `eigenvalue_adjoint_orthogonality`.
* `adjointZoneNu`, `adjointZonePhi`, `adjointModalC`, `adjointModalQ`, `adjointModalState`,
  `adjointModalMatrix`, `mem_tmbAdjointDomainComplex_adjointModalState_iff`,
  `tmbAdjointOperatorComplex_adjointModalState`.

## Source correspondence

* Section 5, `\eqref{Aadj}`, `\eqref{D(Aadj)}`: `tmbAdjointDomainComplex`,
  `tmbAdjointOperatorComplex`, `inner_tmbOperatorComplex_eq_adjoint`.
* Appendix A.2 (adjoint system), `\eqref{eq:sistCijadj}`: `adjointModalState`,
  `adjointModalMatrix`, `mem_tmbAdjointDomainComplex_adjointModalState_iff`,
  `tmbAdjointOperatorComplex_adjointModalState`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### 1. Complex Adjoint Domain `D(A*)` and Endpoint Trace API -/

/-- Complex adjoint domain `D(A*) ⊆ TMBComplexSpace` consisting of zonewise `H¹` pairs `(c*, q*)`
satisfying continuity of `c*` at `x = 0` and `x = ±2`, the velocity-weighted jump conditions
`v₁ c*(-1⁻) = v₂ c*(-1⁺)` and `v₃ c*(1⁻) = v₄ c*(1⁺)`, and continuity/periodicity of `q*` at
all four zone interfaces. -/
noncomputable def tmbAdjointDomainComplex (v : Fin 4 → ℝ) : Submodule ℂ TMBComplexSpace where
  carrier := {w | ∃ (hc : w.fst ∈ piecewiseH1SubmoduleComplex)
    (hq : w.snd ∈ piecewiseH1SubmoduleComplex),
    traceRightComplex ⟨w.fst, hc⟩ 1 = traceLeftComplex ⟨w.fst, hc⟩ 2 ∧
    traceRightComplex ⟨w.fst, hc⟩ 3 = traceLeftComplex ⟨w.fst, hc⟩ 0 ∧
    (v 0 : ℂ) * traceRightComplex ⟨w.fst, hc⟩ 0 = (v 1 : ℂ) * traceLeftComplex ⟨w.fst, hc⟩ 1 ∧
    (v 2 : ℂ) * traceRightComplex ⟨w.fst, hc⟩ 2 = (v 3 : ℂ) * traceLeftComplex ⟨w.fst, hc⟩ 3 ∧
    ∀ i : Fin 4, traceRightComplex ⟨w.snd, hq⟩ i = traceLeftComplex ⟨w.snd, hq⟩ (i + 1)}
  zero_mem' := ⟨piecewiseH1SubmoduleComplex.zero_mem, piecewiseH1SubmoduleComplex.zero_mem,
    by change traceRightComplex 0 1 = traceLeftComplex 0 2; simp,
    by change traceRightComplex 0 3 = traceLeftComplex 0 0; simp,
    by change (v 0 : ℂ) * traceRightComplex 0 0 = (v 1 : ℂ) * traceLeftComplex 0 1; simp,
    by change (v 2 : ℂ) * traceRightComplex 0 2 = (v 3 : ℂ) * traceLeftComplex 0 3; simp,
    fun i ↦ by change traceRightComplex 0 i = traceLeftComplex 0 (i + 1); simp⟩
  add_mem' := by
    rintro u w ⟨hcu, hqu, h1, h2, h3, h4, h5⟩ ⟨hcw, hqw, k1, k2, k3, k4, k5⟩
    refine ⟨piecewiseH1SubmoduleComplex.add_mem hcu hcw,
      piecewiseH1SubmoduleComplex.add_mem hqu hqw,
      (traceRightComplex_add ⟨u.fst, hcu⟩ ⟨w.fst, hcw⟩ 1).trans
        (by rw [h1, k1]; exact (traceLeftComplex_add ⟨u.fst, hcu⟩ ⟨w.fst, hcw⟩ 2).symm),
      (traceRightComplex_add ⟨u.fst, hcu⟩ ⟨w.fst, hcw⟩ 3).trans
        (by rw [h2, k2]; exact (traceLeftComplex_add ⟨u.fst, hcu⟩ ⟨w.fst, hcw⟩ 0).symm),
      by change (v 0 : ℂ) * traceRightComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 0 =
          (v 1 : ℂ) * traceLeftComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 1
         simp only [traceLeftComplex_add, traceRightComplex_add]; linear_combination h3 + k3,
      by change (v 2 : ℂ) * traceRightComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 2 =
          (v 3 : ℂ) * traceLeftComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 3
         simp only [traceLeftComplex_add, traceRightComplex_add]; linear_combination h4 + k4,
      fun i ↦ (traceRightComplex_add ⟨u.snd, hqu⟩ ⟨w.snd, hqw⟩ i).trans
        (by rw [h5 i, k5 i]; exact (traceLeftComplex_add ⟨u.snd, hqu⟩ ⟨w.snd, hqw⟩ (i + 1)).symm)⟩
  smul_mem' := by
    rintro c w ⟨hc, hq, h1, h2, h3, h4, h5⟩
    refine ⟨piecewiseH1SubmoduleComplex.smul_mem c hc, piecewiseH1SubmoduleComplex.smul_mem c hq,
      (traceRightComplex_smul c ⟨w.fst, hc⟩ 1).trans
        (by rw [h1]; exact (traceLeftComplex_smul c ⟨w.fst, hc⟩ 2).symm),
      (traceRightComplex_smul c ⟨w.fst, hc⟩ 3).trans
        (by rw [h2]; exact (traceLeftComplex_smul c ⟨w.fst, hc⟩ 0).symm),
      by change (v 0 : ℂ) * traceRightComplex (c • ⟨w.fst, hc⟩) 0 =
          (v 1 : ℂ) * traceLeftComplex (c • ⟨w.fst, hc⟩) 1
         simp only [traceLeftComplex_smul, traceRightComplex_smul]; linear_combination c * h3,
      by change (v 2 : ℂ) * traceRightComplex (c • ⟨w.fst, hc⟩) 2 =
          (v 3 : ℂ) * traceLeftComplex (c • ⟨w.fst, hc⟩) 3
         simp only [traceLeftComplex_smul, traceRightComplex_smul]; linear_combination c * h4,
      fun i ↦ (traceRightComplex_smul c ⟨w.snd, hq⟩ i).trans
        (by rw [h5 i]; exact (traceLeftComplex_smul c ⟨w.snd, hq⟩ (i + 1)).symm)⟩

theorem tmbAdjointDomainComplex_def (v : Fin 4 → ℝ) :
    (tmbAdjointDomainComplex v : Set TMBComplexSpace) =
      {w | ∃ (hc : w.fst ∈ piecewiseH1SubmoduleComplex) (hq : w.snd ∈ piecewiseH1SubmoduleComplex),
        traceRightComplex ⟨w.fst, hc⟩ 1 = traceLeftComplex ⟨w.fst, hc⟩ 2 ∧
        traceRightComplex ⟨w.fst, hc⟩ 3 = traceLeftComplex ⟨w.fst, hc⟩ 0 ∧
        (v 0 : ℂ) * traceRightComplex ⟨w.fst, hc⟩ 0 =
          (v 1 : ℂ) * traceLeftComplex ⟨w.fst, hc⟩ 1 ∧
        (v 2 : ℂ) * traceRightComplex ⟨w.fst, hc⟩ 2 =
          (v 3 : ℂ) * traceLeftComplex ⟨w.fst, hc⟩ 3 ∧
        ∀ i : Fin 4, traceRightComplex ⟨w.snd, hq⟩ i = traceLeftComplex ⟨w.snd, hq⟩ (i + 1)} := rfl

@[simp, grind =]
theorem mem_tmbAdjointDomainComplex_iff {v : Fin 4 → ℝ} {w : TMBComplexSpace} :
    w ∈ tmbAdjointDomainComplex v ↔
      ∃ (hc : w.fst ∈ piecewiseH1SubmoduleComplex) (hq : w.snd ∈ piecewiseH1SubmoduleComplex),
        traceRightComplex ⟨w.fst, hc⟩ 1 = traceLeftComplex ⟨w.fst, hc⟩ 2 ∧
        traceRightComplex ⟨w.fst, hc⟩ 3 = traceLeftComplex ⟨w.fst, hc⟩ 0 ∧
        (v 0 : ℂ) * traceRightComplex ⟨w.fst, hc⟩ 0 =
          (v 1 : ℂ) * traceLeftComplex ⟨w.fst, hc⟩ 1 ∧
        (v 2 : ℂ) * traceRightComplex ⟨w.fst, hc⟩ 2 =
          (v 3 : ℂ) * traceLeftComplex ⟨w.fst, hc⟩ 3 ∧
        ∀ i : Fin 4, traceRightComplex ⟨w.snd, hq⟩ i = traceLeftComplex ⟨w.snd, hq⟩ (i + 1) :=
  Iff.rfl

/-- Piecewise `H¹(ℂ)` liquid-phase component `c*` of an adjoint domain element. -/
def cAdjPieceComplex {v : Fin 4 → ℝ} (w : tmbAdjointDomainComplex v) :
    piecewiseH1SubmoduleComplex := ⟨w.val.fst, (mem_tmbAdjointDomainComplex_iff.mp w.2).1⟩
@[simp] theorem cAdjPieceComplex_coe {v : Fin 4 → ℝ} (w : tmbAdjointDomainComplex v) :
    (cAdjPieceComplex w : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) =
      (w : TMBComplexSpace).fst := rfl
/-- Piecewise `H¹(ℂ)` solid-phase component `q*` of an adjoint domain element. -/
def qAdjPieceComplex {v : Fin 4 → ℝ} (w : tmbAdjointDomainComplex v) :
    piecewiseH1SubmoduleComplex := ⟨w.val.snd, (mem_tmbAdjointDomainComplex_iff.mp w.2).2.1⟩
@[simp] theorem qAdjPieceComplex_coe {v : Fin 4 → ℝ} (w : tmbAdjointDomainComplex v) :
    (qAdjPieceComplex w : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) =
      (w : TMBComplexSpace).snd := rfl
/-- Left endpoint trace of `c*` on zone `i` for `w ∈ tmbAdjointDomainComplex v`. -/
noncomputable def cAdjTraceLeftComplex (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v)
    (i : Fin 4) : ℂ := traceLeftComplex (cAdjPieceComplex w) i
/-- Right endpoint trace of `c*` on zone `i` for `w ∈ tmbAdjointDomainComplex v`. -/
noncomputable def cAdjTraceRightComplex (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v)
    (i : Fin 4) : ℂ := traceRightComplex (cAdjPieceComplex w) i
/-- Left endpoint trace of `q*` on zone `i` for `w ∈ tmbAdjointDomainComplex v`. -/
noncomputable def qAdjTraceLeftComplex (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v)
    (i : Fin 4) : ℂ := traceLeftComplex (qAdjPieceComplex w) i
/-- Right endpoint trace of `q*` on zone `i` for `w ∈ tmbAdjointDomainComplex v`. -/
noncomputable def qAdjTraceRightComplex (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v)
    (i : Fin 4) : ℂ := traceRightComplex (qAdjPieceComplex w) i

theorem cAdjTraceRightComplex_one_eq (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v) :
    cAdjTraceRightComplex v w 1 = cAdjTraceLeftComplex v w 2 :=
  (mem_tmbAdjointDomainComplex_iff.mp w.2).2.2.1
theorem cAdjTraceRightComplex_three_eq (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v) :
    cAdjTraceRightComplex v w 3 = cAdjTraceLeftComplex v w 0 :=
  (mem_tmbAdjointDomainComplex_iff.mp w.2).2.2.2.1
theorem v_zero_mul_cAdjTraceRightComplex_zero (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v) :
    (v 0 : ℂ) * cAdjTraceRightComplex v w 0 = (v 1 : ℂ) * cAdjTraceLeftComplex v w 1 :=
  (mem_tmbAdjointDomainComplex_iff.mp w.2).2.2.2.2.1
theorem v_two_mul_cAdjTraceRightComplex_two (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v) :
    (v 2 : ℂ) * cAdjTraceRightComplex v w 2 = (v 3 : ℂ) * cAdjTraceLeftComplex v w 3 :=
  (mem_tmbAdjointDomainComplex_iff.mp w.2).2.2.2.2.2.1
theorem qAdjTraceRightComplex_eq_succ (v : Fin 4 → ℝ) (w : tmbAdjointDomainComplex v) (i : Fin 4) :
    qAdjTraceRightComplex v w i = qAdjTraceLeftComplex v w (i + 1) :=
  (mem_tmbAdjointDomainComplex_iff.mp w.2).2.2.2.2.2.2 i

/-! ### 2. Adjoint Differential Operator `A*` and Hilbert Adjoint Identity -/

/-- The complex adjoint TMB differential operator `A* : D(A*) ⊂ TMBComplexSpace → TMBComplexSpace`,
given on zone `i` by `(v_i d/dx - R P²) c* + R P q*` and `R P c* + (-d/dx - R) q*`. -/
noncomputable def tmbAdjointOperatorComplex (v : Fin 4 → ℝ) (R P : ℝ) :
    TMBComplexSpace →ₗ.[ℂ] TMBComplexSpace where
  domain := tmbAdjointDomainComplex v
  toFun :=
    { toFun := fun w ↦ WithLp.toLp 2
        (glueZoneLp ℂ (fun i ↦ (v i : ℂ) • zoneGradComplex (cAdjPieceComplex w) i) -
          ((R * P ^ 2 : ℝ) : ℂ) • w.val.fst + ((R * P : ℝ) : ℂ) • w.val.snd,
         glueZoneLp ℂ (fun i ↦ -zoneGradComplex (qAdjPieceComplex w) i) +
          ((R * P : ℝ) : ℂ) • w.val.fst - (R : ℂ) • w.val.snd)
      map_add' := fun u w ↦ by
        apply WithLp.ofLp_injective 2; ext1
        · have hg : glueZoneLp ℂ (fun i ↦
                (v i : ℂ) • zoneGradComplex (cAdjPieceComplex (u + w)) i) =
              glueZoneLp ℂ (fun i ↦ (v i : ℂ) • zoneGradComplex (cAdjPieceComplex u) i) +
              glueZoneLp ℂ (fun i ↦ (v i : ℂ) • zoneGradComplex (cAdjPieceComplex w) i) := by
            rw [← map_add]; congr 1; ext1 i
            rw [show cAdjPieceComplex (u + w) = cAdjPieceComplex u + cAdjPieceComplex w from rfl,
              zoneGradComplex_add, smul_add]; rfl
          simp only [WithLp.ofLp_add, Prod.fst_add, hg, Submodule.coe_add, WithLp.add_fst,
            WithLp.add_snd]; module
        · have hg : glueZoneLp ℂ (fun i ↦ -zoneGradComplex (qAdjPieceComplex (u + w)) i) =
              glueZoneLp ℂ (fun i ↦ -zoneGradComplex (qAdjPieceComplex u) i) +
              glueZoneLp ℂ (fun i ↦ -zoneGradComplex (qAdjPieceComplex w) i) := by
            rw [← map_add]; congr 1; ext1 i
            rw [show qAdjPieceComplex (u + w) = qAdjPieceComplex u + qAdjPieceComplex w from rfl,
              zoneGradComplex_add, neg_add]; rfl
          simp only [WithLp.ofLp_add, Prod.snd_add, hg, Submodule.coe_add, WithLp.add_fst,
            WithLp.add_snd]; module
      map_smul' := fun c w ↦ by
        apply WithLp.ofLp_injective 2; ext1
        · have hg : glueZoneLp ℂ (fun i ↦
                (v i : ℂ) • zoneGradComplex (cAdjPieceComplex (c • w)) i) =
              c • glueZoneLp ℂ (fun i ↦ (v i : ℂ) • zoneGradComplex (cAdjPieceComplex w) i) := by
            rw [← map_smul]; congr 1; ext1 i
            rw [show cAdjPieceComplex (c • w) = c • cAdjPieceComplex w from rfl,
              zoneGradComplex_smul, smul_comm]; rfl
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, hg, SetLike.val_smul,
            WithLp.smul_fst, WithLp.smul_snd]; module
        · have hg : glueZoneLp ℂ (fun i ↦ -zoneGradComplex (qAdjPieceComplex (c • w)) i) =
              c • glueZoneLp ℂ (fun i ↦ -zoneGradComplex (qAdjPieceComplex w) i) := by
            rw [← map_smul]; congr 1; ext1 i
            rw [show qAdjPieceComplex (c • w) = c • qAdjPieceComplex w from rfl,
              zoneGradComplex_smul, Pi.smul_apply, smul_neg]
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_snd, hg, SetLike.val_smul,
            WithLp.smul_fst, WithLp.smul_snd]; module }

@[simp] theorem tmbAdjointOperatorComplex_domain (v : Fin 4 → ℝ) (R P : ℝ) :
    (tmbAdjointOperatorComplex v R P).domain = tmbAdjointDomainComplex v := rfl

theorem tmbAdjointOperatorComplex_apply_fst_ae_zone (v : Fin 4 → ℝ) (R P : ℝ)
    (w : (tmbAdjointOperatorComplex v R P).domain) (i : Fin 4) :
    ((tmbAdjointOperatorComplex v R P w).fst : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ (v i : ℂ) * deriv (zonePieceComplex (cAdjPieceComplex w) i) x -
        ((R * P ^ 2 : ℝ) : ℂ) * zonePieceComplex (cAdjPieceComplex w) i x +
        ((R * P : ℝ) : ℂ) * zonePieceComplex (qAdjPieceComplex w) i x := by
  let g := glueZoneLp ℂ (fun j ↦ (v j : ℂ) • zoneGradComplex (cAdjPieceComplex w) j)
  let c1 := ((R * P ^ 2 : ℝ) : ℂ) • (w : TMBComplexSpace).fst
  let q1 := ((R * P : ℝ) : ℂ) • (w : TMBComplexSpace).snd
  change ((g - c1 + q1 : Lp ℂ 2 _) : ℝ → ℂ) =ᵐ[_] _
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_add (g - c1) q1),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_sub g c1),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul ((R * P ^ 2 : ℝ) : ℂ) (w : TMBComplexSpace).fst),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul ((R * P : ℝ) : ℂ) (w : TMBComplexSpace).snd),
    glueZoneLp_ae_zone ℂ (fun j ↦ (v j : ℂ) • zoneGradComplex (cAdjPieceComplex w) j) i,
    Lp.coeFn_smul (v i : ℂ) (zoneGradComplex (cAdjPieceComplex w) i),
    zoneGradComplex_ae (cAdjPieceComplex w) i,
    zonePieceComplex_ae (cAdjPieceComplex w) i, zonePieceComplex_ae (qAdjPieceComplex w) i]
    with x hx1 hx2 hx3 hx4 hxg hxs hgd hca hqa
  rw [hx1, Pi.add_apply, hx2, Pi.sub_apply, hx3, hx4, hxg, hxs]
  simp only [Pi.smul_apply, smul_eq_mul, hgd]
  exact congrArg₂ (fun a b ↦ (v i : ℂ) * deriv (zonePieceComplex (cAdjPieceComplex w) i) x -
    ((R * P ^ 2 : ℝ) : ℂ) * a + ((R * P : ℝ) : ℂ) * b) hca hqa

theorem tmbAdjointOperatorComplex_apply_snd_ae_zone (v : Fin 4 → ℝ) (R P : ℝ)
    (w : (tmbAdjointOperatorComplex v R P).domain) (i : Fin 4) :
    ((tmbAdjointOperatorComplex v R P w).snd : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ -deriv (zonePieceComplex (qAdjPieceComplex w) i) x +
        ((R * P : ℝ) : ℂ) * zonePieceComplex (cAdjPieceComplex w) i x -
        (R : ℂ) * zonePieceComplex (qAdjPieceComplex w) i x := by
  let g := glueZoneLp ℂ (fun j ↦ -zoneGradComplex (qAdjPieceComplex w) j)
  let c1 := ((R * P : ℝ) : ℂ) • (w : TMBComplexSpace).fst
  let q1 := (R : ℂ) • (w : TMBComplexSpace).snd
  change ((g + c1 - q1 : Lp ℂ 2 _) : ℝ → ℂ) =ᵐ[_] _
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_sub (g + c1) q1),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_add g c1),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul ((R * P : ℝ) : ℂ) (w : TMBComplexSpace).fst),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul (R : ℂ) (w : TMBComplexSpace).snd),
    glueZoneLp_ae_zone ℂ (fun j ↦ -zoneGradComplex (qAdjPieceComplex w) j) i,
    Lp.coeFn_neg (zoneGradComplex (qAdjPieceComplex w) i),
    zoneGradComplex_ae (qAdjPieceComplex w) i,
    zonePieceComplex_ae (cAdjPieceComplex w) i, zonePieceComplex_ae (qAdjPieceComplex w) i]
    with x hx1 hx2 hx3 hx4 hxg hxn hgd hca hqa
  rw [hx1, Pi.sub_apply, hx2, Pi.add_apply, hx3, hx4, hxg, hxn]
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hgd]
  exact congrArg₂ (fun a b ↦ -deriv (zonePieceComplex (qAdjPieceComplex w) i) x +
    ((R * P : ℝ) : ℂ) * a - (R : ℂ) * b) hca hqa

private lemma inner_TMBComplexSpace_eq_integral (u w : TMBComplexSpace) :
    ⟪u, w⟫_ℂ = ∫ x in Set.Ioo (-2 : ℝ) 2,
      (w.fst x * star (u.fst x) + w.snd x * star (u.snd x)) := by
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    ← MeasureTheory.integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    change ⟪u.fst x, w.fst x⟫_ℂ + ⟪u.snd x, w.snd x⟫_ℂ = _; simp [RCLike.inner_apply])

private lemma integrableOn_and_integral_bilinear (a b c d : ℂ) (u w : TMBComplexSpace) :
    IntegrableOn (fun x ↦ ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + d * u.snd x) * star (w.snd x))) (Set.Ioo (-2 : ℝ) 2) volume ∧
    (∫ x in Set.Ioo (-2 : ℝ) 2, ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + d * u.snd x) * star (w.snd x))) =
      a * ⟪w.fst, u.fst⟫_ℂ + b * ⟪w.fst, u.snd⟫_ℂ +
        c * ⟪w.snd, u.fst⟫_ℂ + d * ⟪w.snd, u.snd⟫_ℂ := by
  have hi1 := (L2.integrable_inner w.fst u.fst).const_mul a
  have hi2 := (L2.integrable_inner w.fst u.snd).const_mul b
  have hi3 := (L2.integrable_inner w.snd u.fst).const_mul c
  have hi4 := (L2.integrable_inner w.snd u.snd).const_mul d
  have hcongr : (fun x ↦ a * ⟪w.fst x, u.fst x⟫_ℂ + b * ⟪w.fst x, u.snd x⟫_ℂ +
        c * ⟪w.snd x, u.fst x⟫_ℂ + d * ⟪w.snd x, u.snd x⟫_ℂ) =
      fun x ↦ ((a * u.fst x + b * u.snd x) * star (w.fst x) +
        (c * u.fst x + d * u.snd x) * star (w.snd x)) := by
    ext x; simp only [RCLike.inner_apply, Complex.star_def]; ring
  refine ⟨hcongr ▸ (((hi1.add hi2).add hi3).add hi4), ?_⟩
  rw [← hcongr, MeasureTheory.integral_add (f := fun x ↦ a * ⟪w.fst x, u.fst x⟫_ℂ +
        b * ⟪w.fst x, u.snd x⟫_ℂ + c * ⟪w.snd x, u.fst x⟫_ℂ) ((hi1.add hi2).add hi3) hi4,
    MeasureTheory.integral_add (f := fun x ↦ a * ⟪w.fst x, u.fst x⟫_ℂ + b * ⟪w.fst x, u.snd x⟫_ℂ)
      (hi1.add hi2) hi3, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def]

private lemma zone_inner_sub_adjoint (v v₀ : Fin 4 → ℝ) (R P R₀ P₀ : ℝ)
    (u : (tmbOperatorComplex v R P).domain)
    (w₀ : (tmbAdjointOperatorComplex v₀ R₀ P₀).domain) (i : Fin 4) :
    let uD : tmbDomainComplex v := u; let wD : tmbAdjointDomainComplex v₀ := w₀
    (∫ x in zoneLeft i..zoneRight i,
      ((tmbOperatorComplex v R P u).fst x * star ((w₀ : TMBComplexSpace).fst x) +
       (tmbOperatorComplex v R P u).snd x * star ((w₀ : TMBComplexSpace).snd x) -
       ((u : TMBComplexSpace).fst x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).fst x) +
        (u : TMBComplexSpace).snd x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).snd x)))) =
    (v₀ i : ℂ) * (cTraceLeftComplex v uD i * star (cAdjTraceLeftComplex v₀ wD i) -
        cTraceRightComplex v uD i * star (cAdjTraceRightComplex v₀ wD i)) +
      (qTraceRightComplex v uD i * star (qAdjTraceRightComplex v₀ wD i) -
        qTraceLeftComplex v uD i * star (qAdjTraceLeftComplex v₀ wD i)) -
      ((v i - v₀ i : ℝ) : ℂ) * (∫ x in zoneLeft i..zoneRight i,
        deriv (zonePieceComplex (cPieceComplex uD) i) x *
          star (zonePieceComplex (cAdjPieceComplex wD) i x)) +
      (∫ x in zoneLeft i..zoneRight i,
        (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * (u : TMBComplexSpace).fst x +
            ((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
              star ((w₀ : TMBComplexSpace).fst x)) +
         ((((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).fst x -
            ((R - R₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
              star ((w₀ : TMBComplexSpace).snd x)))) := by
  intro uD wD
  let c := zonePieceComplex (cPieceComplex uD) i; let q := zonePieceComplex (qPieceComplex uD) i
  let cs := zonePieceComplex (cAdjPieceComplex wD) i
  let qs := zonePieceComplex (qAdjPieceComplex wD) i
  have hc := zonePieceComplex_isInH1 (cPieceComplex uD) i
  have hq := zonePieceComplex_isInH1 (qPieceComplex uD) i
  have hcs := zonePieceComplex_isInH1 (cAdjPieceComplex wD) i
  have hqs := zonePieceComplex_isInH1 (qAdjPieceComplex wD) i
  have hca : ((u : TMBComplexSpace).fst : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] c :=
    zonePieceComplex_ae (cPieceComplex uD) i
  have hqa : ((u : TMBComplexSpace).snd : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] q :=
    zonePieceComplex_ae (qPieceComplex uD) i
  have hcsa : ((w₀ : TMBComplexSpace).fst : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] cs :=
    zonePieceComplex_ae (cAdjPieceComplex wD) i
  have hqsa : ((w₀ : TMBComplexSpace).snd : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] qs :=
    zonePieceComplex_ae (qAdjPieceComplex wD) i
  have hle := (zoneLeft_lt_zoneRight i).le
  have hcd_cs := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hle
    (TauCeti.isInL2Interval_iff.mpr hc.memLp_deriv) hcs.isInL2Interval
  have hc_csd := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hle
    hc.isInL2Interval (TauCeti.isInL2Interval_iff.mpr hcs.memLp_deriv)
  have hqd_qs := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hle
    (TauCeti.isInL2Interval_iff.mpr hq.memLp_deriv) hqs.isInL2Interval
  have hq_qsd := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval hle
    hq.isInL2Interval (TauCeti.isInL2Interval_iff.mpr hqs.memLp_deriv)
  have hint_rem : IntervalIntegrable (fun x ↦
      (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * c x +
          ((R * P - R₀ * P₀ : ℝ) : ℂ) * q x) * star (cs x)) +
       ((((R * P - R₀ * P₀ : ℝ) : ℂ) * c x -
          ((R - R₀ : ℝ) : ℂ) * q x) * star (qs x)))) volume (zoneLeft i) (zoneRight i) :=
    ContinuousOn.intervalIntegrable_of_Icc hle <| by
      have hc0 := hc.continuousOn; have hq0 := hq.continuousOn
      have hcs0 := hcs.continuousOn; have hqs0 := hqs.continuousOn; fun_prop
  have hlhs : (∫ x in zoneLeft i..zoneRight i,
      ((tmbOperatorComplex v R P u).fst x * star ((w₀ : TMBComplexSpace).fst x) +
       (tmbOperatorComplex v R P u).snd x * star ((w₀ : TMBComplexSpace).snd x) -
       ((u : TMBComplexSpace).fst x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).fst x) +
        (u : TMBComplexSpace).snd x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).snd x)))) =
      ∫ x in zoneLeft i..zoneRight i,
        ((-(v₀ i : ℂ) * (deriv c x * star (cs x) + c x * star (deriv cs x)) +
          (deriv q x * star (qs x) + q x * star (deriv qs x))) -
          ((v i - v₀ i : ℝ) : ℂ) * (deriv c x * star (cs x)) +
          (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * c x +
              ((R * P - R₀ * P₀ : ℝ) : ℂ) * q x) * star (cs x)) +
           ((((R * P - R₀ * P₀ : ℝ) : ℂ) * c x -
              ((R - R₀ : ℝ) : ℂ) * q x) * star (qs x)))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
        (tmbOperatorComplex_apply_fst_ae_zone v R P u i),
      (ae_restrict_iff' measurableSet_Ioo).1 (tmbOperatorComplex_apply_snd_ae_zone v R P u i),
      (ae_restrict_iff' measurableSet_Ioo).1
        (tmbAdjointOperatorComplex_apply_fst_ae_zone v₀ R₀ P₀ w₀ i),
      (ae_restrict_iff' measurableSet_Ioo).1
        (tmbAdjointOperatorComplex_apply_snd_ae_zone v₀ R₀ P₀ w₀ i),
      (ae_restrict_iff' measurableSet_Ioo).1 hca, (ae_restrict_iff' measurableSet_Ioo).1 hqa,
      (ae_restrict_iff' measurableSet_Ioo).1 hcsa, (ae_restrict_iff' measurableSet_Ioo).1 hqsa,
      volume.ae_ne (zoneRight i)] with x p1 p2 p3 p4 p5 p6 p7 p8 hne hxu
    rw [Set.uIoc_of_le hle] at hxu
    have hx : x ∈ Set.Ioo (zoneLeft i) (zoneRight i) := ⟨hxu.1, lt_of_le_of_ne hxu.2 hne⟩
    rw [p1 hx, p2 hx, p3 hx, p4 hx, p5 hx, p6 hx, p7 hx, p8 hx]
    change ((-(v i : ℂ) * deriv c x - ((R * P ^ 2 : ℝ) : ℂ) * c x +
          ((R * P : ℝ) : ℂ) * q x) * star (cs x) +
        (deriv q x + ((R * P : ℝ) : ℂ) * c x - (R : ℂ) * q x) * star (qs x) -
        (c x * star ((v₀ i : ℂ) * deriv cs x - ((R₀ * P₀ ^ 2 : ℝ) : ℂ) * cs x +
          ((R₀ * P₀ : ℝ) : ℂ) * qs x) +
         q x * star (-deriv qs x + ((R₀ * P₀ : ℝ) : ℂ) * cs x - (R₀ : ℂ) * qs x))) = _
    simp only [star_add, star_sub, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  have hrhs_zero : (∫ x in zoneLeft i..zoneRight i,
      (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * (u : TMBComplexSpace).fst x +
          ((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
            star ((w₀ : TMBComplexSpace).fst x)) +
       ((((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).fst x -
          ((R - R₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
            star ((w₀ : TMBComplexSpace).snd x)))) =
      ∫ x in zoneLeft i..zoneRight i,
        (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * c x +
            ((R * P - R₀ * P₀ : ℝ) : ℂ) * q x) * star (cs x)) +
         ((((R * P - R₀ * P₀ : ℝ) : ℂ) * c x -
            ((R - R₀ : ℝ) : ℂ) * q x) * star (qs x))) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hca,
      (ae_restrict_iff' measurableSet_Ioo).1 hqa, (ae_restrict_iff' measurableSet_Ioo).1 hcsa,
      (ae_restrict_iff' measurableSet_Ioo).1 hqsa, volume.ae_ne (zoneRight i)]
      with x p5 p6 p7 p8 hne hxu
    rw [Set.uIoc_of_le hle] at hxu
    have hx : x ∈ Set.Ioo (zoneLeft i) (zoneRight i) := ⟨hxu.1, lt_of_le_of_ne hxu.2 hne⟩
    rw [p5 hx, p6 hx, p7 hx, p8 hx]
  have hint_ibp1 := (hcd_cs.add hc_csd).const_mul (-(v₀ i : ℂ))
  have hint_ibp2 := hqd_qs.add hq_qsd; have hint_vdiff := hcd_cs.const_mul (((v i - v₀ i : ℝ) : ℂ))
  rw [hlhs, hrhs_zero,
    intervalIntegral.integral_add ((hint_ibp1.add hint_ibp2).sub hint_vdiff) hint_rem,
    intervalIntegral.integral_sub (hint_ibp1.add hint_ibp2) hint_vdiff,
    intervalIntegral.integral_add hint_ibp1 hint_ibp2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hcd_cs hc_csd, intervalIntegral.integral_add hqd_qs hq_qsd,
    TauCeti.integral_deriv_mul_star_add_mul_deriv_star hle hc hcs,
    TauCeti.integral_deriv_mul_star_add_mul_deriv_star hle hq hqs]
  change (-(v₀ i : ℂ) * (cTraceRightComplex v uD i * star (cAdjTraceRightComplex v₀ wD i) -
        cTraceLeftComplex v uD i * star (cAdjTraceLeftComplex v₀ wD i)) +
      (qTraceRightComplex v uD i * star (qAdjTraceRightComplex v₀ wD i) -
        qTraceLeftComplex v uD i * star (qAdjTraceLeftComplex v₀ wD i))) - _ + _ = _
  ring

/-- Cross-parameter Green's identity comparing `A(v, R, P) u` against `A*(v₀, R₀, P₀) w₀` across
possibly distinct parameter tuples `(v, R, P)` and `(v₀, R₀, P₀)`. -/
theorem inner_tmbOperatorComplex_sub_inner_adjoint (v v₀ : Fin 4 → ℝ) (R P R₀ P₀ : ℝ)
    (u : (tmbOperatorComplex v R P).domain)
    (w₀ : (tmbAdjointOperatorComplex v₀ R₀ P₀).domain) :
    ⟪(w₀ : TMBComplexSpace), tmbOperatorComplex v R P u⟫_ℂ -
      ⟪tmbAdjointOperatorComplex v₀ R₀ P₀ w₀, (u : TMBComplexSpace)⟫_ℂ =
      -((v 0 - v₀ 0 : ℝ) : ℂ) * cTraceLeftComplex v u 0 * star (cAdjTraceLeftComplex v₀ w₀ 0) +
      ((v 1 - v₀ 1 : ℝ) : ℂ) * cTraceRightComplex v u 1 * star (cAdjTraceRightComplex v₀ w₀ 1) -
      ((v 2 - v₀ 2 : ℝ) : ℂ) * cTraceLeftComplex v u 2 * star (cAdjTraceLeftComplex v₀ w₀ 2) +
      ((v 3 - v₀ 3 : ℝ) : ℂ) * cTraceRightComplex v u 3 * star (cAdjTraceRightComplex v₀ w₀ 3) -
      ∑ i : Fin 4, ((v i - v₀ i : ℝ) : ℂ) * (∫ x in zoneLeft i..zoneRight i,
        deriv (zonePieceComplex (cPieceComplex u) i) x *
          star (zonePieceComplex (cAdjPieceComplex w₀) i x)) +
      ∫ x in Set.Ioo (-2 : ℝ) 2,
        (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * (u : TMBComplexSpace).fst x +
            ((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
              star ((w₀ : TMBComplexSpace).fst x)) +
         ((((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).fst x -
            ((R - R₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
              star ((w₀ : TMBComplexSpace).snd x))) := by
  let uD : tmbDomainComplex v := u; let wD : tmbAdjointDomainComplex v₀ := w₀
  change ⟪(w₀ : TMBComplexSpace), tmbOperatorComplex v R P u⟫_ℂ -
      ⟪tmbAdjointOperatorComplex v₀ R₀ P₀ w₀, (u : TMBComplexSpace)⟫_ℂ =
      -((v 0 - v₀ 0 : ℝ) : ℂ) * cTraceLeftComplex v uD 0 * star (cAdjTraceLeftComplex v₀ wD 0) +
      ((v 1 - v₀ 1 : ℝ) : ℂ) * cTraceRightComplex v uD 1 * star (cAdjTraceRightComplex v₀ wD 1) -
      ((v 2 - v₀ 2 : ℝ) : ℂ) * cTraceLeftComplex v uD 2 * star (cAdjTraceLeftComplex v₀ wD 2) +
      ((v 3 - v₀ 3 : ℝ) : ℂ) * cTraceRightComplex v uD 3 * star (cAdjTraceRightComplex v₀ wD 3) -
      ∑ i : Fin 4, ((v i - v₀ i : ℝ) : ℂ) * (∫ x in zoneLeft i..zoneRight i,
        deriv (zonePieceComplex (cPieceComplex uD) i) x *
          star (zonePieceComplex (cAdjPieceComplex wD) i x)) + _
  have hint1 : IntegrableOn (fun x ↦
      (tmbOperatorComplex v R P u).fst x * star ((w₀ : TMBComplexSpace).fst x) +
      (tmbOperatorComplex v R P u).snd x * star ((w₀ : TMBComplexSpace).snd x))
      (Set.Ioo (-2 : ℝ) 2) volume :=
    (integrableOn_and_integral_bilinear 1 0 0 1 (tmbOperatorComplex v R P u)
      (w₀ : TMBComplexSpace)).1.congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hint2 : IntegrableOn (fun x ↦
      (u : TMBComplexSpace).fst x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).fst x) +
      (u : TMBComplexSpace).snd x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).snd x))
      (Set.Ioo (-2 : ℝ) 2) volume :=
    (integrableOn_and_integral_bilinear 1 0 0 1 (u : TMBComplexSpace)
      (tmbAdjointOperatorComplex v₀ R₀ P₀ w₀)).1.congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hint_zero : IntegrableOn (fun x ↦
      (((-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ) * (u : TMBComplexSpace).fst x +
          ((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
            star ((w₀ : TMBComplexSpace).fst x)) +
       ((((R * P - R₀ * P₀ : ℝ) : ℂ) * (u : TMBComplexSpace).fst x -
          ((R - R₀ : ℝ) : ℂ) * (u : TMBComplexSpace).snd x) *
            star ((w₀ : TMBComplexSpace).snd x)))) (Set.Ioo (-2 : ℝ) 2) volume :=
    (integrableOn_and_integral_bilinear (-((R * P ^ 2 - R₀ * P₀ ^ 2 : ℝ) : ℂ))
      (((R * P - R₀ * P₀ : ℝ) : ℂ)) (((R * P - R₀ * P₀ : ℝ) : ℂ)) (-((R - R₀ : ℝ) : ℂ))
      (u : TMBComplexSpace) (w₀ : TMBComplexSpace)).1.congr
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hint12 : IntegrableOn (fun x ↦
      ((tmbOperatorComplex v R P u).fst x * star ((w₀ : TMBComplexSpace).fst x) +
       (tmbOperatorComplex v R P u).snd x * star ((w₀ : TMBComplexSpace).snd x)) -
      ((u : TMBComplexSpace).fst x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).fst x) +
       (u : TMBComplexSpace).snd x * star ((tmbAdjointOperatorComplex v₀ R₀ P₀ w₀).snd x)))
      (Set.Ioo (-2 : ℝ) 2) volume := hint1.sub hint2
  rw [inner_TMBComplexSpace_eq_integral, inner_TMBComplexSpace_eq_integral,
    ← MeasureTheory.integral_sub hint1 hint2,
    integral_Ioo_eq_sum_zones _ hint12, integral_Ioo_eq_sum_zones _ hint_zero]
  simp_rw [zone_inner_sub_adjoint v v₀ R P R₀ P₀ u w₀]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hq_sum : ∑ i : Fin 4,
      (qTraceRightComplex v uD i * star (qAdjTraceRightComplex v₀ wD i) -
        qTraceLeftComplex v uD i * star (qAdjTraceLeftComplex v₀ wD i)) = 0 := by
    rw [Fin.sum_univ_four, qTraceRightComplex_eq_succ v uD 0, qTraceRightComplex_eq_succ v uD 1,
      qTraceRightComplex_eq_succ v uD 2, qTraceRightComplex_eq_succ v uD 3,
      qAdjTraceRightComplex_eq_succ v₀ wD 0, qAdjTraceRightComplex_eq_succ v₀ wD 1,
      qAdjTraceRightComplex_eq_succ v₀ wD 2, qAdjTraceRightComplex_eq_succ v₀ wD 3]
    simp only [Fin.reduceAdd]; ring
  have hc_sum : ∑ i : Fin 4, (v₀ i : ℂ) *
      (cTraceLeftComplex v uD i * star (cAdjTraceLeftComplex v₀ wD i) -
        cTraceRightComplex v uD i * star (cAdjTraceRightComplex v₀ wD i)) =
      -((v 0 - v₀ 0 : ℝ) : ℂ) * cTraceLeftComplex v uD 0 * star (cAdjTraceLeftComplex v₀ wD 0) +
      ((v 1 - v₀ 1 : ℝ) : ℂ) * cTraceRightComplex v uD 1 * star (cAdjTraceRightComplex v₀ wD 1) -
      ((v 2 - v₀ 2 : ℝ) : ℂ) * cTraceLeftComplex v uD 2 * star (cAdjTraceLeftComplex v₀ wD 2) +
      ((v 3 - v₀ 3 : ℝ) : ℂ) * cTraceRightComplex v uD 3 *
        star (cAdjTraceRightComplex v₀ wD 3) := by
    rw [Fin.sum_univ_four]
    have hv0_adj : (v₀ 0 : ℂ) * star (cAdjTraceRightComplex v₀ wD 0) =
        (v₀ 1 : ℂ) * star (cAdjTraceLeftComplex v₀ wD 1) := by
      simpa [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal] using
        congrArg star (v_zero_mul_cAdjTraceRightComplex_zero v₀ wD)
    have hv2_adj : (v₀ 2 : ℂ) * star (cAdjTraceRightComplex v₀ wD 2) =
        (v₀ 3 : ℂ) * star (cAdjTraceLeftComplex v₀ wD 3) := by
      simpa [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal] using
        congrArg star (v_two_mul_cAdjTraceRightComplex_two v₀ wD)
    push_cast
    linear_combination
      -cTraceLeftComplex v uD 1 * hv0_adj - cTraceLeftComplex v uD 3 * hv2_adj
      - (v₀ 0 : ℂ) * star (cAdjTraceRightComplex v₀ wD 0) * cTraceRightComplex_zero_eq v uD
      - (v₀ 2 : ℂ) * star (cAdjTraceRightComplex v₀ wD 2) * cTraceRightComplex_two_eq v uD
      + star (cAdjTraceLeftComplex v₀ wD 0) * v_zero_mul_cTraceLeftComplex_zero v uD
      + star (cAdjTraceRightComplex v₀ wD 1) * v_two_mul_cTraceLeftComplex_two v uD
      - (v 2 : ℂ) * cTraceLeftComplex v uD 2 * congrArg star (cAdjTraceRightComplex_one_eq v₀ wD)
      - (v 3 : ℂ) * cTraceRightComplex v uD 3 * congrArg star (cAdjTraceRightComplex_three_eq v₀ wD)
  rw [hq_sum, hc_sum, add_zero]

/-- Exact Hilbert-space adjoint identity `⟪A u, w⟫_ℂ = ⟪u, A* w⟫_ℂ` for all `u ∈ D(A)` and
`w ∈ D(A*)`. -/
theorem inner_tmbOperatorComplex_eq_inner_adjoint (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorComplex v R P).domain) (w : (tmbAdjointOperatorComplex v R P).domain) :
    ⟪tmbOperatorComplex v R P u, (w : TMBComplexSpace)⟫_ℂ =
      ⟪(u : TMBComplexSpace), tmbAdjointOperatorComplex v R P w⟫_ℂ := by
  have h := inner_tmbOperatorComplex_sub_inner_adjoint v v R P R P u w
  simp only [sub_self, Complex.ofReal_zero, neg_zero, zero_mul, add_zero, Finset.sum_const_zero,
    integral_zero] at h
  have hconj := congrArg star (sub_eq_zero.mp h)
  simpa only [Complex.star_def, inner_conj_symm] using hconj

/-- Biorthogonality of primal and adjoint eigenfunctions associated with non-conjugate spectral
values: if `A u = λ u` and `A* w = μ̄ w` with `λ ≠ μ`, then `⟪u, w⟫_ℂ = 0`. -/
theorem inner_eigenpair_adjoint_eq_zero_of_ne {v : Fin 4 → ℝ} {R P : ℝ} {lam μ : ℂ}
    {u : (tmbOperatorComplex v R P).domain} {w : (tmbAdjointOperatorComplex v R P).domain}
    (heig : tmbOperatorComplex v R P u = lam • (u : TMBComplexSpace))
    (hadj : tmbAdjointOperatorComplex v R P w = star μ • (w : TMBComplexSpace))
    (hne : lam ≠ μ) :
    ⟪(u : TMBComplexSpace), (w : TMBComplexSpace)⟫_ℂ = 0 := by
  have h := inner_tmbOperatorComplex_eq_inner_adjoint v R P u w
  rw [heig, hadj, inner_smul_left, inner_smul_right] at h
  have hsub : (starRingEnd ℂ lam - star μ) * ⟪(u : TMBComplexSpace), (w : TMBComplexSpace)⟫_ℂ =
      0 := by linear_combination h
  refine (mul_eq_zero.mp hsub).resolve_left fun h0 ↦
    hne ((starRingEnd ℂ).injective (sub_eq_zero.mp (by simpa [Complex.star_def] using h0)))

/-! ### 3. Adjoint Modal Exponents, Eigenfunctions, and `8 × 8` Linear System `M*(λ̄) C* = 0` -/

/-- Auxiliary characteristic trace parameter `α_i(μ) = ((v_i - 1) μ + (v_i - P²) R) / 2`. -/
noncomputable def adjointZoneAlpha (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (i : Fin 4) : ℂ :=
  (((v i - 1 : ℝ) : ℂ) * μ + ((v i - P ^ 2 : ℝ) : ℂ) * (R : ℂ)) / 2
/-- Auxiliary characteristic determinant parameter `β(μ) = μ² + μ R (1 + P²)`. -/
noncomputable def adjointZoneBeta (R P : ℝ) (μ : ℂ) : ℂ :=
  μ ^ 2 + μ * (R : ℂ) * (1 + (P : ℂ) ^ 2)
/-- Spatial characteristic exponent `ν_j^i(μ)` (`j : Fin 2` for `j = 1, 2`) on zone `i` used in
the modal expansion of `A* w = μ w` (with `μ = star lam` for eigenvalue `lam` of `A`). -/
noncomputable def adjointZoneNu (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (i : Fin 4) (j : Fin 2) : ℂ :=
  let a := adjointZoneAlpha v R P μ i / (v i : ℂ)
  let r := Complex.sqrt (a ^ 2 + adjointZoneBeta R P μ / (v i : ℂ))
  Fin.cases (a + r) (fun _ ↦ a - r) j
/-- Liquid-phase modal factor `φ_j^i(μ) = μ + R - ν_j^i(μ)` on zone `i`. -/
noncomputable def adjointZonePhi (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (i : Fin 4) (j : Fin 2) : ℂ :=
  μ + (R : ℂ) - adjointZoneNu v R P μ i j
/-- Zone `i` liquid-phase modal profile `c_i*(μ, x) = ∑_{j=1}^2 C_j^{i,*} φ_j^i(μ) e^{-ν_j^i(μ) x}`
indexed by the `8`-component coefficient vector `coeff : Fin 8 → ℂ` (`2 * i + j`). -/
noncomputable def adjointModalC (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) (x : ℝ) : ℂ :=
  ∑ j : Fin 2, coeff ⟨2 * i.val + j.val, by omega⟩ * adjointZonePhi v R P μ i j *
    Complex.exp (-adjointZoneNu v R P μ i j * (x : ℂ))
/-- Zone `i` solid-phase modal profile `q_i*(μ, x) = ∑_{j=1}^2 C_j^{i,*} R P e^{-ν_j^i(μ) x}`. -/
noncomputable def adjointModalQ (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) (x : ℝ) : ℂ :=
  ∑ j : Fin 2, coeff ⟨2 * i.val + j.val, by omega⟩ * ((R * P : ℝ) : ℂ) *
    Complex.exp (-adjointZoneNu v R P μ i j * (x : ℂ))
private lemma contDiff_adjointModalC (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) : ContDiff ℝ 1 (adjointModalC v R P μ coeff i) :=
  ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
private lemma contDiff_adjointModalQ (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) : ContDiff ℝ 1 (adjointModalQ v R P μ coeff i) :=
  ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
private lemma memLp_of_isInH1 {a b : ℝ} {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval a b f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) := TauCeti.isInL2Interval_iff.mp hf.isInL2Interval

/-- Glued `TMBComplexSpace` state built from the four zonewise adjoint modal profiles
`(adjointModalC, adjointModalQ)`. -/
noncomputable def adjointModalState (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ) :
    TMBComplexSpace :=
  WithLp.toLp 2
    (glueZoneLp ℂ (fun i ↦
        (TauCeti.isInL2Interval_iff.mp (TauCeti.isInH1Interval_of_contDiff
          (ContDiff.sum fun _ _ ↦ contDiff_const.mul (Complex.contDiff_exp.comp
            (contDiff_const.mul Complex.ofRealCLM.contDiff)))).isInL2Interval).toLp
          (adjointModalC v R P μ coeff i)),
     glueZoneLp ℂ (fun i ↦
        (TauCeti.isInL2Interval_iff.mp (TauCeti.isInH1Interval_of_contDiff
          (ContDiff.sum fun _ _ ↦ contDiff_const.mul (Complex.contDiff_exp.comp
            (contDiff_const.mul Complex.ofRealCLM.contDiff)))).isInL2Interval).toLp
          (adjointModalQ v R P μ coeff i)))

/-- The `8 × 8` homogeneous boundary matrix `M*(μ)` governing the adjoint modal coefficients
`C* = (C₁^{1,*}, C₂^{1,*}, C₁^{2,*}, C₂^{2,*}, C₁^{3,*}, C₂^{3,*}, C₁^{4,*}, C₂^{4,*})ᵀ`
via `M*(λ̄) C* = 0`. -/
noncomputable def adjointModalMatrix (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  let ν := adjointZoneNu v R P μ; let φ := adjointZonePhi v R P μ
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => Complex.exp (ν 0 0) | 0, 1 => Complex.exp (ν 0 1)
    | 0, 2 => -Complex.exp (ν 1 0) | 0, 3 => -Complex.exp (ν 1 1)
    | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => -1 | 1, 5 => -1
    | 2, 4 => Complex.exp (-ν 2 0) | 2, 5 => Complex.exp (-ν 2 1)
    | 2, 6 => -Complex.exp (-ν 3 0) | 2, 7 => -Complex.exp (-ν 3 1)
    | 3, 0 => -Complex.exp (2 * ν 0 0) | 3, 1 => -Complex.exp (2 * ν 0 1)
    | 3, 6 => Complex.exp (-2 * ν 3 0) | 3, 7 => Complex.exp (-2 * ν 3 1)
    | 4, 2 => φ 1 0 | 4, 3 => φ 1 1 | 4, 4 => -φ 2 0 | 4, 5 => -φ 2 1
    | 5, 0 => φ 0 0 * Complex.exp (2 * ν 0 0) | 5, 1 => φ 0 1 * Complex.exp (2 * ν 0 1)
    | 5, 6 => -φ 3 0 * Complex.exp (-2 * ν 3 0) | 5, 7 => -φ 3 1 * Complex.exp (-2 * ν 3 1)
    | 6, 0 => (v 0 : ℂ) * φ 0 0 * Complex.exp (ν 0 0)
    | 6, 1 => (v 0 : ℂ) * φ 0 1 * Complex.exp (ν 0 1)
    | 6, 2 => -(v 1 : ℂ) * φ 1 0 * Complex.exp (ν 1 0)
    | 6, 3 => -(v 1 : ℂ) * φ 1 1 * Complex.exp (ν 1 1)
    | 7, 4 => (v 2 : ℂ) * φ 2 0 * Complex.exp (-ν 2 0)
    | 7, 5 => (v 2 : ℂ) * φ 2 1 * Complex.exp (-ν 2 1)
    | 7, 6 => -(v 3 : ℂ) * φ 3 0 * Complex.exp (-ν 3 0)
    | 7, 7 => -(v 3 : ℂ) * φ 3 1 * Complex.exp (-ν 3 1)
    | _, _ => 0

private lemma adjointModalMatrix_mulVec_row (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ) :
    let M := (adjointModalMatrix v R P μ).mulVec coeff
    let ν := adjointZoneNu v R P μ; let φ := adjointZonePhi v R P μ
    M 0 = Complex.exp (ν 0 0) * coeff 0 + Complex.exp (ν 0 1) * coeff 1 -
          Complex.exp (ν 1 0) * coeff 2 - Complex.exp (ν 1 1) * coeff 3 ∧
    M 1 = coeff 2 + coeff 3 - coeff 4 - coeff 5 ∧
    M 2 = Complex.exp (-ν 2 0) * coeff 4 + Complex.exp (-ν 2 1) * coeff 5 -
          Complex.exp (-ν 3 0) * coeff 6 - Complex.exp (-ν 3 1) * coeff 7 ∧
    M 3 = -Complex.exp (2 * ν 0 0) * coeff 0 - Complex.exp (2 * ν 0 1) * coeff 1 +
          Complex.exp (-2 * ν 3 0) * coeff 6 + Complex.exp (-2 * ν 3 1) * coeff 7 ∧
    M 4 = φ 1 0 * coeff 2 + φ 1 1 * coeff 3 - φ 2 0 * coeff 4 - φ 2 1 * coeff 5 ∧
    M 5 = φ 0 0 * Complex.exp (2 * ν 0 0) * coeff 0 + φ 0 1 * Complex.exp (2 * ν 0 1) * coeff 1 -
          φ 3 0 * Complex.exp (-2 * ν 3 0) * coeff 6 -
          φ 3 1 * Complex.exp (-2 * ν 3 1) * coeff 7 ∧
    M 6 = (v 0 : ℂ) * φ 0 0 * Complex.exp (ν 0 0) * coeff 0 +
          (v 0 : ℂ) * φ 0 1 * Complex.exp (ν 0 1) * coeff 1 -
          (v 1 : ℂ) * φ 1 0 * Complex.exp (ν 1 0) * coeff 2 -
          (v 1 : ℂ) * φ 1 1 * Complex.exp (ν 1 1) * coeff 3 ∧
    M 7 = (v 2 : ℂ) * φ 2 0 * Complex.exp (-ν 2 0) * coeff 4 +
          (v 2 : ℂ) * φ 2 1 * Complex.exp (-ν 2 1) * coeff 5 -
          (v 3 : ℂ) * φ 3 0 * Complex.exp (-ν 3 0) * coeff 6 -
          (v 3 : ℂ) * φ 3 1 * Complex.exp (-ν 3 1) * coeff 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, adjointModalMatrix,
      Matrix.of_apply]; ring)

private lemma adjointModalState_fst_ae_zone (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) : ((adjointModalState v R P μ coeff).fst : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] adjointModalC v R P μ coeff i :=
  (glueZoneLp_ae_zone ℂ _ i).trans (MemLp.coeFn_toLp _)
private lemma adjointModalState_snd_ae_zone (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ)
    (i : Fin 4) : ((adjointModalState v R P μ coeff).snd : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] adjointModalQ v R P μ coeff i :=
  (glueZoneLp_ae_zone ℂ _ i).trans (MemLp.coeFn_toLp _)
private lemma adjointModalState_fst_mem (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ) :
    (adjointModalState v R P μ coeff).fst ∈ piecewiseH1SubmoduleComplex := fun i ↦
  ⟨_, TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalC v R P μ coeff i),
    adjointModalState_fst_ae_zone v R P μ coeff i⟩
private lemma adjointModalState_snd_mem (v : Fin 4 → ℝ) (R P : ℝ) (μ : ℂ) (coeff : Fin 8 → ℂ) :
    (adjointModalState v R P μ coeff).snd ∈ piecewiseH1SubmoduleComplex := fun i ↦
  ⟨_, TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalQ v R P μ coeff i),
    adjointModalState_snd_ae_zone v R P μ coeff i⟩

/-- The modal ansatz `adjointModalState v R P (star lam) coeff` belongs to the adjoint domain
`tmbAdjointDomainComplex v` if and only if its coefficient vector satisfies the `8 × 8` linear
system `adjointModalMatrix v R P (star lam) *ᵥ coeff = 0`. -/
theorem mem_tmbAdjointDomainComplex_adjointModalState_iff {v : Fin 4 → ℝ} {R P : ℝ}
    (hR : 0 < R) (hP : 0 < P) (lam : ℂ) (coeff : Fin 8 → ℂ) :
    adjointModalState v R P (star lam) coeff ∈ tmbAdjointDomainComplex v ↔
      (adjointModalMatrix v R P (star lam)).mulVec coeff = 0 := by
  set μ := star lam
  have hc := adjointModalState_fst_mem v R P μ coeff
  have hq := adjointModalState_snd_mem v R P μ coeff
  have hcL : ∀ i, traceLeftComplex ⟨_, hc⟩ i = adjointModalC v R P μ coeff i (zoneLeft i) :=
    fun i ↦ traceLeftComplex_eq_of_isInH1 ⟨_, hc⟩ i
      (TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalC v R P μ coeff i))
      (adjointModalState_fst_ae_zone v R P μ coeff i)
  have hcR : ∀ i, traceRightComplex ⟨_, hc⟩ i = adjointModalC v R P μ coeff i (zoneRight i) :=
    fun i ↦ traceRightComplex_eq_of_isInH1 ⟨_, hc⟩ i
      (TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalC v R P μ coeff i))
      (adjointModalState_fst_ae_zone v R P μ coeff i)
  have hqL : ∀ i, traceLeftComplex ⟨_, hq⟩ i = adjointModalQ v R P μ coeff i (zoneLeft i) :=
    fun i ↦ traceLeftComplex_eq_of_isInH1 ⟨_, hq⟩ i
      (TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalQ v R P μ coeff i))
      (adjointModalState_snd_ae_zone v R P μ coeff i)
  have hqR : ∀ i, traceRightComplex ⟨_, hq⟩ i = adjointModalQ v R P μ coeff i (zoneRight i) :=
    fun i ↦ traceRightComplex_eq_of_isInH1 ⟨_, hq⟩ i
      (TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalQ v R P μ coeff i))
      (adjointModalState_snd_ae_zone v R P μ coeff i)
  have hRP_ne : ((R * P : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hR hP).ne'
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := adjointModalMatrix_mulVec_row v R P μ coeff
  have hexp : ∀ z : ℂ, (-z * (-1 : ℂ) = z) ∧ (-z * (1 : ℂ) = -z) ∧ (-z * (2 : ℂ) = -2 * z) ∧
      (-z * (-2 : ℂ) = 2 * z) := fun _ ↦ ⟨by ring, by ring, by ring, by ring⟩
  have hcm : ∀ (i : Fin 4) (x : ℝ), adjointModalC v R P μ coeff i x =
      coeff ⟨2 * i.val, by omega⟩ * adjointZonePhi v R P μ i 0 *
        Complex.exp (-adjointZoneNu v R P μ i 0 * (x : ℂ)) +
      coeff ⟨2 * i.val + 1, by omega⟩ * adjointZonePhi v R P μ i 1 *
        Complex.exp (-adjointZoneNu v R P μ i 1 * (x : ℂ)) := fun _ _ ↦ by
    simp [adjointModalC, Fin.sum_univ_two]
  have hqm : ∀ (i : Fin 4) (x : ℝ), adjointModalQ v R P μ coeff i x =
      coeff ⟨2 * i.val, by omega⟩ * ((R * P : ℝ) : ℂ) *
        Complex.exp (-adjointZoneNu v R P μ i 0 * (x : ℂ)) +
      coeff ⟨2 * i.val + 1, by omega⟩ * ((R * P : ℝ) : ℂ) *
        Complex.exp (-adjointZoneNu v R P μ i 1 * (x : ℂ)) := fun _ _ ↦ by
    simp [adjointModalQ, Fin.sum_univ_two]
  have hcf : (coeff ⟨2 * (0 : Fin 4).val, by omega⟩ = coeff 0) ∧
      (coeff ⟨2 * (0 : Fin 4).val + 1, by omega⟩ = coeff 1) ∧
      (coeff ⟨2 * (1 : Fin 4).val, by omega⟩ = coeff 2) ∧
      (coeff ⟨2 * (1 : Fin 4).val + 1, by omega⟩ = coeff 3) ∧
      (coeff ⟨2 * (2 : Fin 4).val, by omega⟩ = coeff 4) ∧
      (coeff ⟨2 * (2 : Fin 4).val + 1, by omega⟩ = coeff 5) ∧
      (coeff ⟨2 * (3 : Fin 4).val, by omega⟩ = coeff 6) ∧
      (coeff ⟨2 * (3 : Fin 4).val + 1, by omega⟩ = coeff 7) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdiff_c :
      (traceRightComplex ⟨_, hc⟩ 1 - traceLeftComplex ⟨_, hc⟩ 2 =
        (adjointModalMatrix v R P μ).mulVec coeff 4) ∧
      (traceLeftComplex ⟨_, hc⟩ 0 - traceRightComplex ⟨_, hc⟩ 3 =
        (adjointModalMatrix v R P μ).mulVec coeff 5) ∧
      ((v 0 : ℂ) * traceRightComplex ⟨_, hc⟩ 0 - (v 1 : ℂ) * traceLeftComplex ⟨_, hc⟩ 1 =
        (adjointModalMatrix v R P μ).mulVec coeff 6) ∧
      ((v 2 : ℂ) * traceRightComplex ⟨_, hc⟩ 2 - (v 3 : ℂ) * traceLeftComplex ⟨_, hc⟩ 3 =
        (adjointModalMatrix v R P μ).mulVec coeff 7) := ⟨
    by rw [hcR, hcL, m4, zoneRight_one, zoneLeft_two, hcm, hcm]
       simp only [hcf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring,
    by rw [hcR, hcL, m5, zoneLeft_zero, zoneRight_three, hcm, hcm]
       simp only [hcf, Complex.ofReal_neg, Complex.ofReal_ofNat, (hexp _).2.2.1, (hexp _).2.2.2]
       ring,
    by rw [hcR, hcL, m6, zoneRight_zero, zoneLeft_one, hcm, hcm]
       simp only [hcf, Complex.ofReal_neg, Complex.ofReal_one, (hexp _).1]; ring,
    by rw [hcR, hcL, m7, zoneRight_two, zoneLeft_three, hcm, hcm]
       simp only [hcf, Complex.ofReal_one, (hexp _).2.1]; ring⟩
  have hdiff_q :
      (traceRightComplex ⟨_, hq⟩ 0 - traceLeftComplex ⟨_, hq⟩ 1 =
        ((R * P : ℝ) : ℂ) * (adjointModalMatrix v R P μ).mulVec coeff 0) ∧
      (traceRightComplex ⟨_, hq⟩ 1 - traceLeftComplex ⟨_, hq⟩ 2 =
        ((R * P : ℝ) : ℂ) * (adjointModalMatrix v R P μ).mulVec coeff 1) ∧
      (traceRightComplex ⟨_, hq⟩ 2 - traceLeftComplex ⟨_, hq⟩ 3 =
        ((R * P : ℝ) : ℂ) * (adjointModalMatrix v R P μ).mulVec coeff 2) ∧
      (traceRightComplex ⟨_, hq⟩ 3 - traceLeftComplex ⟨_, hq⟩ 0 =
        ((R * P : ℝ) : ℂ) * (adjointModalMatrix v R P μ).mulVec coeff 3) := ⟨
    by rw [hqR, hqL, m0, zoneRight_zero, zoneLeft_one, hqm, hqm]
       simp only [hcf, Complex.ofReal_neg, Complex.ofReal_one, (hexp _).1]; ring,
    by rw [hqR, hqL, m1, zoneRight_one, zoneLeft_two, hqm, hqm]
       simp only [hcf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring,
    by rw [hqR, hqL, m2, zoneRight_two, zoneLeft_three, hqm, hqm]
       simp only [hcf, Complex.ofReal_one, (hexp _).2.1]; ring,
    by rw [hqR, hqL, m3, zoneRight_three, zoneLeft_zero, hqm, hqm]
       simp only [hcf, Complex.ofReal_neg, Complex.ofReal_ofNat, (hexp _).2.2.1, (hexp _).2.2.2]
       ring⟩
  rw [mem_tmbAdjointDomainComplex_iff]; constructor
  · rintro ⟨_, _, h1, h2, h3, h4, h5⟩
    have hq0 : ∀ (k : Fin 8) (a b : ℂ), a - b = ((R * P : ℝ) : ℂ) *
        (adjointModalMatrix v R P μ).mulVec coeff k → a = b →
        (adjointModalMatrix v R P μ).mulVec coeff k = 0 := fun _ _ _ hd he ↦
      mul_left_cancel₀ hRP_ne (by rw [mul_zero, ← hd, sub_eq_zero.mpr he])
    ext r; fin_cases r
    · exact hq0 0 _ _ hdiff_q.1 (h5 0)
    · exact hq0 1 _ _ hdiff_q.2.1 (h5 1)
    · exact hq0 2 _ _ hdiff_q.2.2.1 (h5 2)
    · exact hq0 3 _ _ hdiff_q.2.2.2 (h5 3)
    · exact hdiff_c.1.symm.trans (sub_eq_zero.mpr h1)
    · exact hdiff_c.2.1.symm.trans (sub_eq_zero.mpr h2.symm)
    · exact hdiff_c.2.2.1.symm.trans (sub_eq_zero.mpr h3)
    · exact hdiff_c.2.2.2.symm.trans (sub_eq_zero.mpr h4)
  · intro hmat
    have hr := fun k : Fin 8 ↦ (congrFun hmat k).trans (Pi.zero_apply k)
    refine ⟨hc, hq, sub_eq_zero.mp (hdiff_c.1.trans (hr 4)),
      (sub_eq_zero.mp (hdiff_c.2.1.trans (hr 5))).symm,
      sub_eq_zero.mp (hdiff_c.2.2.1.trans (hr 6)),
      sub_eq_zero.mp (hdiff_c.2.2.2.trans (hr 7)), fun i ↦ ?_⟩
    fin_cases i
    · exact sub_eq_zero.mp (hdiff_q.1.trans (by rw [hr 0, mul_zero]))
    · exact sub_eq_zero.mp (hdiff_q.2.1.trans (by rw [hr 1, mul_zero]))
    · exact sub_eq_zero.mp (hdiff_q.2.2.1.trans (by rw [hr 2, mul_zero]))
    · exact sub_eq_zero.mp (hdiff_q.2.2.2.trans (by rw [hr 3, mul_zero]))

private lemma adjointZoneNu_quad {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (R P : ℝ) (μ : ℂ)
    (i : Fin 4) (j : Fin 2) :
    let ν := adjointZoneNu v R P μ i j
    (v i : ℂ) * ν ^ 2 - (((v i - 1 : ℝ) : ℂ) * μ + ((v i - P ^ 2 : ℝ) : ℂ) * (R : ℂ)) * ν -
      (μ ^ 2 + μ * (R : ℂ) * (1 + (P : ℂ) ^ 2)) = 0 := by
  intro ν; have hvi : (v i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv i).ne'
  set a := adjointZoneAlpha v R P μ i / (v i : ℂ)
  set r := Complex.sqrt (a ^ 2 + adjointZoneBeta R P μ / (v i : ℂ))
  have hr2 : r ^ 2 = a ^ 2 + adjointZoneBeta R P μ / (v i : ℂ) := Complex.sq_sqrt _
  have hnu_sq : (ν - a) ^ 2 = r ^ 2 := by
    fin_cases j <;> [change (a + r - a) ^ 2 = r ^ 2; change (a - r - a) ^ 2 = r ^ 2] <;> ring
  have h2 : (v i : ℂ) * (ν ^ 2 - 2 * a * ν) = (v i : ℂ) * (adjointZoneBeta R P μ / (v i : ℂ)) := by
    linear_combination (v i : ℂ) * (hnu_sq.trans hr2)
  dsimp only [a, adjointZoneAlpha, adjointZoneBeta] at h2
  field_simp [hvi] at h2; linear_combination h2

private lemma deriv_sum_two_cexp (A α : Fin 2 → ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ ∑ j : Fin 2, A j * Complex.exp (α j * (y : ℂ))) x =
      ∑ j : Fin 2, (A j * α j) * Complex.exp (α j * (x : ℂ)) :=
  (HasDerivAt.fun_sum fun j _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ α j * (y : ℂ)) (α j) x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul _
    simpa [mul_assoc, mul_comm (Complex.exp _)] using hlin.cexp.const_mul (A j)).deriv

/-- Every modal state `w = ⟨adjointModalState v R P (star lam) coeff, hw⟩` satisfying the adjoint
boundary system `M*(λ̄) C* = 0` is an exact eigenfunction of `tmbAdjointOperatorComplex v R P`
with eigenvalue `star lam`. -/
theorem tmbAdjointOperatorComplex_adjointModalState {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (R P : ℝ) (lam : ℂ) (coeff : Fin 8 → ℂ)
    (hw : adjointModalState v R P (star lam) coeff ∈ tmbAdjointDomainComplex v) :
    tmbAdjointOperatorComplex v R P ⟨adjointModalState v R P (star lam) coeff, hw⟩ =
      star lam • adjointModalState v R P (star lam) coeff := by
  set μ := star lam
  let w : (tmbAdjointOperatorComplex v R P).domain := ⟨adjointModalState v R P μ coeff, hw⟩
  let wD : tmbAdjointDomainComplex v := w
  have hzone : ∀ i : Fin 4,
      ((tmbAdjointOperatorComplex v R P w).fst : ℝ → ℂ) =ᵐ[
          volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        ((μ • (w : TMBComplexSpace)).fst : ℝ → ℂ) ∧
      ((tmbAdjointOperatorComplex v R P w).snd : ℝ → ℂ) =ᵐ[
          volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        ((μ • (w : TMBComplexSpace)).snd : ℝ → ℂ) := fun i ↦ by
    have hc_eq := zonePieceComplex_eqOn (cAdjPieceComplex wD) i
      (TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalC v R P μ coeff i))
      (adjointModalState_fst_ae_zone v R P μ coeff i)
    have hq_eq := zonePieceComplex_eqOn (qAdjPieceComplex wD) i
      (TauCeti.isInH1Interval_of_contDiff (contDiff_adjointModalQ v R P μ coeff i))
      (adjointModalState_snd_ae_zone v R P μ coeff i)
    have hderiv_c : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
        deriv (zonePieceComplex (cAdjPieceComplex wD) i) x =
          deriv (adjointModalC v R P μ coeff i) x := fun x hx ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
        fun y hy ↦ hc_eq (Set.Ioo_subset_Icc_self hy))
    have hderiv_q : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
        deriv (zonePieceComplex (qAdjPieceComplex wD) i) x =
          deriv (adjointModalQ v R P μ coeff i) x := fun x hx ↦
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
        fun y hy ↦ hq_eq (Set.Ioo_subset_Icc_self hy))
    refine ⟨?_, ?_⟩
    · filter_upwards [tmbAdjointOperatorComplex_apply_fst_ae_zone v R P w i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_smul μ (w : TMBComplexSpace).fst),
        zonePieceComplex_ae (cAdjPieceComplex wD) i, ae_restrict_mem measurableSet_Ioo]
        with x p1 p2 p3 hx
      have p3' : (w : TMBComplexSpace).fst x = zonePieceComplex (cAdjPieceComplex wD) i x := p3
      rw [p1, WithLp.smul_fst, p2, Pi.smul_apply, smul_eq_mul, p3', hderiv_c x hx,
        hc_eq (Set.Ioo_subset_Icc_self hx), hq_eq (Set.Ioo_subset_Icc_self hx)]
      change (v i : ℂ) * deriv (fun y : ℝ ↦ ∑ j : Fin 2,
            (coeff ⟨2 * i.val + j.val, by omega⟩ * adjointZonePhi v R P μ i j) *
              Complex.exp (-adjointZoneNu v R P μ i j * (y : ℂ))) x -
          ((R * P ^ 2 : ℝ) : ℂ) * adjointModalC v R P μ coeff i x +
          ((R * P : ℝ) : ℂ) * adjointModalQ v R P μ coeff i x =
        μ * adjointModalC v R P μ coeff i x
      rw [deriv_sum_two_cexp, adjointModalC, adjointModalQ]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hq_nu := adjointZoneNu_quad hv R P μ i j
      dsimp only [adjointZonePhi]; push_cast at hq_nu ⊢
      linear_combination coeff ⟨2 * i.val + j.val, by omega⟩ *
        Complex.exp (-adjointZoneNu v R P μ i j * (x : ℂ)) * hq_nu
    · filter_upwards [tmbAdjointOperatorComplex_apply_snd_ae_zone v R P w i,
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (Lp.coeFn_smul μ (w : TMBComplexSpace).snd),
        zonePieceComplex_ae (qAdjPieceComplex wD) i, ae_restrict_mem measurableSet_Ioo]
        with x p1 p2 p3 hx
      have p3' : (w : TMBComplexSpace).snd x = zonePieceComplex (qAdjPieceComplex wD) i x := p3
      rw [p1, WithLp.smul_snd, p2, Pi.smul_apply, smul_eq_mul, p3', hderiv_q x hx,
        hc_eq (Set.Ioo_subset_Icc_self hx), hq_eq (Set.Ioo_subset_Icc_self hx)]
      change -deriv (fun y : ℝ ↦ ∑ j : Fin 2,
            (coeff ⟨2 * i.val + j.val, by omega⟩ * ((R * P : ℝ) : ℂ)) *
              Complex.exp (-adjointZoneNu v R P μ i j * (y : ℂ))) x +
          ((R * P : ℝ) : ℂ) * adjointModalC v R P μ coeff i x -
          (R : ℂ) * adjointModalQ v R P μ coeff i x =
        μ * adjointModalQ v R P μ coeff i x
      rw [deriv_sum_two_cexp, adjointModalC, adjointModalQ]
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [adjointZonePhi]; push_cast; ring
  have hcomp : ∀ (f g : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
      (∀ i : Fin 4, (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] g) →
      f = g := fun f g hfg ↦ by
    apply Lp.ext
    have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (f : ℝ → ℂ) x = g x := fun i ↦
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 (hfg i))
    filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx; exact hx i hi
  exact WithLp.ofLp_injective 2 (Prod.ext (hcomp _ _ fun i ↦ (hzone i).1)
    (hcomp _ _ fun i ↦ (hzone i).2))


end Papers.arxiv_2605_15973
