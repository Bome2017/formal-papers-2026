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

public import Papers.arxiv_2605_15973.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Real Piecewise `H¹` Domain `D(A)` and Operator `A` for the TMB Model

Real piecewise `H¹` space on the four chromatographic zones, boundary trace API, real domain
`tmbDomainReal v`, unbounded operator `tmbOperatorReal v R P`, density of `D(A)` in `TMBRealSpace`,
and equivalence of the solid-phase boundary condition to periodic `H¹(-2, 2; ℝ)` regularity
(`arXiv:2605.15973`, Section 2).

## Main declarations

* `ZoneH1Real`, `piecewiseH1SubmoduleReal`, `zonePieceReal`, `traceLeftReal`, `traceRightReal`,
  `tmbDomainReal`, `tmbOperatorReal`, `dense_tmbDomainReal`, `mem_qBoundaryReal_iff_global_H1`.

## Source correspondence

* Section 2, `\eqref{opA}`, `\eqref{bcn0}`, and the remark on line 320: `tmbDomainReal`,
  `tmbOperatorReal`, `dense_tmbDomainReal`, `mem_qBoundaryReal_iff_global_H1`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Real Piecewise `H¹` Space, Domain `D(A)`, Operator `A`, and Density -/

/-- Canonical real Sobolev space `H¹(I_i)` on zone `i : Fin 4`. -/
abbrev ZoneH1Real (i : Fin 4) : Type := TauCeti.W1p volume (zoneOpen i) 2

/-- Submodule of `L²(-2, 2; ℝ)` consisting of functions whose restriction to every zone
`I_i` belongs to `H¹(I_i; ℝ)`. -/
noncomputable def piecewiseH1SubmoduleReal :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :=
  ⨅ i : Fin 4,
    (LinearMap.range (TauCeti.W1p.valueL (mu := volume) (Omega := zoneOpen i)
      (p := 2) : ZoneH1Real i →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))))).comap
          (zoneRestrictLp ℝ i).toLinearMap

theorem piecewiseH1SubmoduleReal_def :
    piecewiseH1SubmoduleReal =
      ⨅ i : Fin 4,
        (LinearMap.range (TauCeti.W1p.valueL (mu := volume) (Omega := zoneOpen i)
          (p := 2) : ZoneH1Real i →ₗ[ℝ]
            Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))))).comap
              (zoneRestrictLp ℝ i).toLinearMap := rfl

@[simp, grind =]
theorem mem_piecewiseH1SubmoduleReal_iff
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))} :
    f ∈ piecewiseH1SubmoduleReal ↔
      ∀ i : Fin 4, ∃ w : ZoneH1Real i, TauCeti.W1p.value w = zoneRestrictLp ℝ i f := by
  simp only [piecewiseH1SubmoduleReal_def, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_range, ContinuousLinearMap.coe_coe, TauCeti.W1p.valueL_apply]

theorem mem_piecewiseH1SubmoduleReal_iff_ae
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))} :
    f ∈ piecewiseH1SubmoduleReal ↔
      ∀ i : Fin 4, ∃ w : ZoneH1Real i,
        TauCeti.W1p.value w =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] f := by
  rw [mem_piecewiseH1SubmoduleReal_iff]
  refine forall_congr' fun i ↦ exists_congr fun w ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h ▸ zoneRestrictLp_ae ℝ i f
  · exact Lp.ext (h.trans (zoneRestrictLp_ae ℝ i f).symm)

/-- The canonical `H¹(I_i; ℝ)` piece of `f ∈ piecewiseH1SubmoduleReal` on zone `i`. -/
noncomputable def zonePieceReal (f : piecewiseH1SubmoduleReal) (i : Fin 4) : ZoneH1Real i :=
  ((mem_piecewiseH1SubmoduleReal_iff.mp f.2) i).choose

@[simp]
theorem value_zonePieceReal (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    TauCeti.W1p.value (zonePieceReal f i) = zoneRestrictLp ℝ i f :=
  ((mem_piecewiseH1SubmoduleReal_iff.mp f.2) i).choose_spec

theorem zonePieceReal_ae (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    TauCeti.W1p.value (zonePieceReal f i) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      (f : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :=
  (congrArg (fun g : Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) ↦
    (g : ℝ → ℝ)) (value_zonePieceReal f i)).eventuallyEq.trans (zoneRestrictLp_ae ℝ i f)

theorem zonePieceReal_eq_of_value_eq (f : piecewiseH1SubmoduleReal) (i : Fin 4)
    {w : ZoneH1Real i} (hw : TauCeti.W1p.value w = zoneRestrictLp ℝ i f) :
    zonePieceReal f i = w :=
  TauCeti.W1p.ext_value ((value_zonePieceReal f i).trans hw.symm)

@[simp] theorem zonePieceReal_zero (i : Fin 4) : zonePieceReal 0 i = 0 :=
  zonePieceReal_eq_of_value_eq 0 i (by
    rw [← TauCeti.W1p.valueL_apply, map_zero, Submodule.coe_zero, map_zero])

@[simp] theorem zonePieceReal_add (f g : piecewiseH1SubmoduleReal) (i : Fin 4) :
    zonePieceReal (f + g) i = zonePieceReal f i + zonePieceReal g i :=
  zonePieceReal_eq_of_value_eq (f + g) i (by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      value_zonePieceReal, value_zonePieceReal, Submodule.coe_add, map_add])

@[simp] theorem zonePieceReal_neg (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    zonePieceReal (-f) i = -zonePieceReal f i :=
  zonePieceReal_eq_of_value_eq (-f) i (by
    rw [← TauCeti.W1p.valueL_apply, map_neg, TauCeti.W1p.valueL_apply, value_zonePieceReal,
      Submodule.coe_neg, map_neg])

@[simp] theorem zonePieceReal_sub (f g : piecewiseH1SubmoduleReal) (i : Fin 4) :
    zonePieceReal (f - g) i = zonePieceReal f i - zonePieceReal g i :=
  zonePieceReal_eq_of_value_eq (f - g) i (by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      value_zonePieceReal, value_zonePieceReal, Submodule.coe_sub, map_sub])

@[simp] theorem zonePieceReal_smul (r : ℝ) (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    zonePieceReal (r • f) i = r • zonePieceReal f i :=
  zonePieceReal_eq_of_value_eq (r • f) i (by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, value_zonePieceReal,
      SetLike.val_smul, map_smul])

theorem glueZoneLp_mem_piecewiseH1SubmoduleReal (w : ∀ i : Fin 4, ZoneH1Real i) :
    glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (w i)) ∈ piecewiseH1SubmoduleReal :=
  mem_piecewiseH1SubmoduleReal_iff.mpr fun i ↦
    ⟨w i, (zoneRestrictLp_glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (w j)) i).symm⟩

@[simp]
theorem zonePieceReal_glueZoneLp (w : ∀ i : Fin 4, ZoneH1Real i) (i : Fin 4) :
    zonePieceReal ⟨glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (w j)),
      glueZoneLp_mem_piecewiseH1SubmoduleReal w⟩ i = w i :=
  zonePieceReal_eq_of_value_eq _ i
    (zoneRestrictLp_glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (w j)) i).symm

/-- Left endpoint trace of `f ∈ piecewiseH1SubmoduleReal` on zone `i`. -/
noncomputable def traceLeftReal (f : piecewiseH1SubmoduleReal) (i : Fin 4) : ℝ :=
  (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) (zonePieceReal f i)).1

/-- Right endpoint trace of `f ∈ piecewiseH1SubmoduleReal` on zone `i`. -/
noncomputable def traceRightReal (f : piecewiseH1SubmoduleReal) (i : Fin 4) : ℝ :=
  (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) (zonePieceReal f i)).2

theorem traceLeftReal_def (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceLeftReal f i =
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) (zonePieceReal f i)).1 := rfl

theorem traceRightReal_def (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceRightReal f i =
      (TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) (zonePieceReal f i)).2 := rfl

@[simp] theorem traceLeftReal_zero (i : Fin 4) : traceLeftReal 0 i = 0 := by
  simp [traceLeftReal_def]
@[simp] theorem traceRightReal_zero (i : Fin 4) : traceRightReal 0 i = 0 := by
  simp [traceRightReal_def]
@[simp] theorem traceLeftReal_add (f g : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceLeftReal (f + g) i = traceLeftReal f i + traceLeftReal g i := by
  simp [traceLeftReal_def]
@[simp] theorem traceRightReal_add (f g : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceRightReal (f + g) i = traceRightReal f i + traceRightReal g i := by
  simp [traceRightReal_def]
@[simp] theorem traceLeftReal_neg (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceLeftReal (-f) i = -traceLeftReal f i := by simp [traceLeftReal_def]
@[simp] theorem traceRightReal_neg (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceRightReal (-f) i = -traceRightReal f i := by simp [traceRightReal_def]
@[simp] theorem traceLeftReal_sub (f g : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceLeftReal (f - g) i = traceLeftReal f i - traceLeftReal g i := by simp [traceLeftReal_def]
@[simp] theorem traceRightReal_sub (f g : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceRightReal (f - g) i = traceRightReal f i - traceRightReal g i := by
  simp [traceRightReal_def]
@[simp] theorem traceLeftReal_smul (r : ℝ) (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceLeftReal (r • f) i = r * traceLeftReal f i := by simp [traceLeftReal_def]
@[simp] theorem traceRightReal_smul (r : ℝ) (f : piecewiseH1SubmoduleReal) (i : Fin 4) :
    traceRightReal (r • f) i = r * traceRightReal f i := by simp [traceRightReal_def]

theorem traceLeftReal_eq_zero_of_w1p0 (w : ∀ i : Fin 4, TauCeti.W1p0 volume (zoneOpen i) 2)
    (i : Fin 4) :
    traceLeftReal ⟨glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (w j : ZoneH1Real j)),
      glueZoneLp_mem_piecewiseH1SubmoduleReal (fun j ↦ (w j : ZoneH1Real j))⟩ i = 0 := by
  rw [traceLeftReal_def, zonePieceReal_glueZoneLp,
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule (zoneLeft_lt_zoneRight i) (w i).2]
  rfl

theorem traceRightReal_eq_zero_of_w1p0 (w : ∀ i : Fin 4, TauCeti.W1p0 volume (zoneOpen i) 2)
    (i : Fin 4) :
    traceRightReal ⟨glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value (w j : ZoneH1Real j)),
      glueZoneLp_mem_piecewiseH1SubmoduleReal (fun j ↦ (w j : ZoneH1Real j))⟩ i = 0 := by
  rw [traceRightReal_def, zonePieceReal_glueZoneLp,
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule (zoneLeft_lt_zoneRight i) (w i).2]
  rfl

theorem traceLeftReal_intervalLiftL (z : Fin 4 → ℝ × ℝ) (i : Fin 4) :
    traceLeftReal ⟨glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value
      (TauCeti.W1p.intervalLiftL (zoneLeft j) (zoneRight j) (z j) : ZoneH1Real j)),
      glueZoneLp_mem_piecewiseH1SubmoduleReal _⟩ i = (z i).1 := by
  rw [traceLeftReal_def, zonePieceReal_glueZoneLp,
    TauCeti.W1p.intervalTraceL_intervalLiftL (zoneLeft_lt_zoneRight i)]

theorem traceRightReal_intervalLiftL (z : Fin 4 → ℝ × ℝ) (i : Fin 4) :
    traceRightReal ⟨glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value
      (TauCeti.W1p.intervalLiftL (zoneLeft j) (zoneRight j) (z j) : ZoneH1Real j)),
      glueZoneLp_mem_piecewiseH1SubmoduleReal _⟩ i = (z i).2 := by
  rw [traceRightReal_def, zonePieceReal_glueZoneLp,
    TauCeti.W1p.intervalTraceL_intervalLiftL (zoneLeft_lt_zoneRight i)]

/-- Real domain `D(A) ⊆ TMBRealSpace` defined by piecewise `H¹` regularity and the homogeneous
port continuity and flux-balance boundary conditions for velocity profile `v`. -/
noncomputable def tmbDomainReal (v : Fin 4 → ℝ) : Submodule ℝ TMBRealSpace where
  carrier := {u | ∃ (hc : u.fst ∈ piecewiseH1SubmoduleReal)
    (hq : u.snd ∈ piecewiseH1SubmoduleReal),
    traceRightReal ⟨u.fst, hc⟩ 0 = traceLeftReal ⟨u.fst, hc⟩ 1 ∧
    traceRightReal ⟨u.fst, hc⟩ 2 = traceLeftReal ⟨u.fst, hc⟩ 3 ∧
    v 0 * traceLeftReal ⟨u.fst, hc⟩ 0 = v 3 * traceRightReal ⟨u.fst, hc⟩ 3 ∧
    v 2 * traceLeftReal ⟨u.fst, hc⟩ 2 = v 1 * traceRightReal ⟨u.fst, hc⟩ 1 ∧
    ∀ i : Fin 4, traceRightReal ⟨u.snd, hq⟩ i = traceLeftReal ⟨u.snd, hq⟩ (i + 1)}
  zero_mem' := ⟨piecewiseH1SubmoduleReal.zero_mem, piecewiseH1SubmoduleReal.zero_mem,
    by change traceRightReal 0 0 = traceLeftReal 0 1; simp,
    by change traceRightReal 0 2 = traceLeftReal 0 3; simp,
    by change v 0 * traceLeftReal 0 0 = v 3 * traceRightReal 0 3; simp,
    by change v 2 * traceLeftReal 0 2 = v 1 * traceRightReal 0 1; simp,
    fun i ↦ by change traceRightReal 0 i = traceLeftReal 0 (i + 1); simp⟩
  add_mem' := by
    rintro u w ⟨hcu, hqu, h1, h2, h3, h4, h5⟩ ⟨hcw, hqw, k1, k2, k3, k4, k5⟩
    refine ⟨piecewiseH1SubmoduleReal.add_mem hcu hcw,
      piecewiseH1SubmoduleReal.add_mem hqu hqw, ?_, ?_, ?_, ?_, ?_⟩
    · change traceRightReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 0 =
        traceLeftReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 1
      simp only [traceRightReal_add, traceLeftReal_add, h1, k1]
    · change traceRightReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 2 =
        traceLeftReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 3
      simp only [traceRightReal_add, traceLeftReal_add, h2, k2]
    · change v 0 * traceLeftReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 0 =
        v 3 * traceRightReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 3
      simp only [traceLeftReal_add, traceRightReal_add]; linarith
    · change v 2 * traceLeftReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 2 =
        v 1 * traceRightReal (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 1
      simp only [traceLeftReal_add, traceRightReal_add]; linarith
    · intro i
      change traceRightReal (⟨u.snd, hqu⟩ + ⟨w.snd, hqw⟩) i =
        traceLeftReal (⟨u.snd, hqu⟩ + ⟨w.snd, hqw⟩) (i + 1)
      simp only [traceRightReal_add, traceLeftReal_add, h5 i, k5 i]
  smul_mem' := by
    rintro r u ⟨hc, hq, h1, h2, h3, h4, h5⟩
    refine ⟨piecewiseH1SubmoduleReal.smul_mem r hc,
      piecewiseH1SubmoduleReal.smul_mem r hq, ?_, ?_, ?_, ?_, ?_⟩
    · change traceRightReal (r • ⟨u.fst, hc⟩) 0 = traceLeftReal (r • ⟨u.fst, hc⟩) 1
      simp only [traceRightReal_smul, traceLeftReal_smul, h1]
    · change traceRightReal (r • ⟨u.fst, hc⟩) 2 = traceLeftReal (r • ⟨u.fst, hc⟩) 3
      simp only [traceRightReal_smul, traceLeftReal_smul, h2]
    · change v 0 * traceLeftReal (r • ⟨u.fst, hc⟩) 0 =
        v 3 * traceRightReal (r • ⟨u.fst, hc⟩) 3
      simp only [traceLeftReal_smul, traceRightReal_smul]; linear_combination r * h3
    · change v 2 * traceLeftReal (r • ⟨u.fst, hc⟩) 2 =
        v 1 * traceRightReal (r • ⟨u.fst, hc⟩) 1
      simp only [traceLeftReal_smul, traceRightReal_smul]; linear_combination r * h4
    · intro i
      change traceRightReal (r • ⟨u.snd, hq⟩) i = traceLeftReal (r • ⟨u.snd, hq⟩) (i + 1)
      simp only [traceRightReal_smul, traceLeftReal_smul, h5 i]

theorem tmbDomainReal_def (v : Fin 4 → ℝ) :
    (tmbDomainReal v : Set TMBRealSpace) =
      {u | ∃ (hc : u.fst ∈ piecewiseH1SubmoduleReal)
        (hq : u.snd ∈ piecewiseH1SubmoduleReal),
        traceRightReal ⟨u.fst, hc⟩ 0 = traceLeftReal ⟨u.fst, hc⟩ 1 ∧
        traceRightReal ⟨u.fst, hc⟩ 2 = traceLeftReal ⟨u.fst, hc⟩ 3 ∧
        v 0 * traceLeftReal ⟨u.fst, hc⟩ 0 = v 3 * traceRightReal ⟨u.fst, hc⟩ 3 ∧
        v 2 * traceLeftReal ⟨u.fst, hc⟩ 2 = v 1 * traceRightReal ⟨u.fst, hc⟩ 1 ∧
        ∀ i : Fin 4, traceRightReal ⟨u.snd, hq⟩ i = traceLeftReal ⟨u.snd, hq⟩ (i + 1)} := rfl

@[simp, grind =]
theorem mem_tmbDomainReal_iff {v : Fin 4 → ℝ} {u : TMBRealSpace} :
    u ∈ tmbDomainReal v ↔
      ∃ (hc : u.fst ∈ piecewiseH1SubmoduleReal) (hq : u.snd ∈ piecewiseH1SubmoduleReal),
        traceRightReal ⟨u.fst, hc⟩ 0 = traceLeftReal ⟨u.fst, hc⟩ 1 ∧
        traceRightReal ⟨u.fst, hc⟩ 2 = traceLeftReal ⟨u.fst, hc⟩ 3 ∧
        v 0 * traceLeftReal ⟨u.fst, hc⟩ 0 = v 3 * traceRightReal ⟨u.fst, hc⟩ 3 ∧
        v 2 * traceLeftReal ⟨u.fst, hc⟩ 2 = v 1 * traceRightReal ⟨u.fst, hc⟩ 1 ∧
        ∀ i : Fin 4, traceRightReal ⟨u.snd, hq⟩ i = traceLeftReal ⟨u.snd, hq⟩ (i + 1) := Iff.rfl

/-- Piecewise `H¹(ℝ)` liquid-phase component `c` of a real domain element. -/
def cPieceReal {v : Fin 4 → ℝ} (u : tmbDomainReal v) : piecewiseH1SubmoduleReal :=
  ⟨u.val.fst, (mem_tmbDomainReal_iff.mp u.2).1⟩

@[simp] theorem cPieceReal_coe {v : Fin 4 → ℝ} (u : tmbDomainReal v) :
    (cPieceReal u : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) = (u : TMBRealSpace).fst := rfl

/-- Piecewise `H¹(ℝ)` solid-phase component `q` of a real domain element. -/
def qPieceReal {v : Fin 4 → ℝ} (u : tmbDomainReal v) : piecewiseH1SubmoduleReal :=
  ⟨u.val.snd, (mem_tmbDomainReal_iff.mp u.2).2.1⟩

@[simp] theorem qPieceReal_coe {v : Fin 4 → ℝ} (u : tmbDomainReal v) :
    (qPieceReal u : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) = (u : TMBRealSpace).snd := rfl

/-- Left endpoint trace of `c` on zone `i` for `u ∈ tmbDomainReal v`. -/
noncomputable def cTraceLeftReal (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) : ℝ :=
  traceLeftReal (cPieceReal u) i

theorem cTraceLeftReal_def (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) :
    cTraceLeftReal v u i = traceLeftReal (cPieceReal u) i := rfl

/-- Right endpoint trace of `c` on zone `i` for `u ∈ tmbDomainReal v`. -/
noncomputable def cTraceRightReal (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) : ℝ :=
  traceRightReal (cPieceReal u) i

theorem cTraceRightReal_def (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) :
    cTraceRightReal v u i = traceRightReal (cPieceReal u) i := rfl

/-- Left endpoint trace of `q` on zone `i` for `u ∈ tmbDomainReal v`. -/
noncomputable def qTraceLeftReal (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) : ℝ :=
  traceLeftReal (qPieceReal u) i

theorem qTraceLeftReal_def (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) :
    qTraceLeftReal v u i = traceLeftReal (qPieceReal u) i := rfl

/-- Right endpoint trace of `q` on zone `i` for `u ∈ tmbDomainReal v`. -/
noncomputable def qTraceRightReal (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) : ℝ :=
  traceRightReal (qPieceReal u) i

theorem qTraceRightReal_def (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) :
    qTraceRightReal v u i = traceRightReal (qPieceReal u) i := rfl

theorem cTraceRightReal_zero_eq (v : Fin 4 → ℝ) (u : tmbDomainReal v) :
    cTraceRightReal v u 0 = cTraceLeftReal v u 1 := (mem_tmbDomainReal_iff.mp u.2).2.2.1

theorem cTraceRightReal_two_eq (v : Fin 4 → ℝ) (u : tmbDomainReal v) :
    cTraceRightReal v u 2 = cTraceLeftReal v u 3 := (mem_tmbDomainReal_iff.mp u.2).2.2.2.1

theorem v_zero_mul_cTraceLeftReal_zero (v : Fin 4 → ℝ) (u : tmbDomainReal v) :
    v 0 * cTraceLeftReal v u 0 = v 3 * cTraceRightReal v u 3 :=
  (mem_tmbDomainReal_iff.mp u.2).2.2.2.2.1

theorem v_two_mul_cTraceLeftReal_two (v : Fin 4 → ℝ) (u : tmbDomainReal v) :
    v 2 * cTraceLeftReal v u 2 = v 1 * cTraceRightReal v u 1 :=
  (mem_tmbDomainReal_iff.mp u.2).2.2.2.2.2.1

theorem qTraceRightReal_eq_succ (v : Fin 4 → ℝ) (u : tmbDomainReal v) (i : Fin 4) :
    qTraceRightReal v u i = qTraceLeftReal v u (i + 1) :=
  (mem_tmbDomainReal_iff.mp u.2).2.2.2.2.2.2 i

/-- The real TMB differential operator `A : D(A) ⊂ TMBRealSpace → TMBRealSpace`. -/
noncomputable def tmbOperatorReal (v : Fin 4 → ℝ) (R P : ℝ) :
    TMBRealSpace →ₗ.[ℝ] TMBRealSpace where
  domain := tmbDomainReal v
  toFun :=
    { toFun := fun u ↦ WithLp.toLp 2
        (glueZoneLp ℝ (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i)) -
          (R * P ^ 2) • u.val.fst + (R * P) • u.val.snd,
         glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) i)) +
          (R * P) • u.val.fst - R • u.val.snd)
      map_add' := fun u w ↦ by
        have hcd : cPieceReal (u + w) = cPieceReal u + cPieceReal w := rfl
        have hqd : qPieceReal (u + w) = qPieceReal u + qPieceReal w := rfl
        apply WithLp.ofLp_injective 2
        ext1
        · have hg : glueZoneLp ℝ (fun i ↦ (-v i) •
              TauCeti.W1p.gradient (zonePieceReal (cPieceReal (u + w)) i)) =
              glueZoneLp ℝ (fun i ↦ (-v i) •
                TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i)) +
              glueZoneLp ℝ (fun i ↦ (-v i) •
                TauCeti.W1p.gradient (zonePieceReal (cPieceReal w) i)) := by
            rw [← map_add]; congr 1; ext1 i
            rw [hcd, zonePieceReal_add, TauCeti.W1p.gradient_add, smul_add]; rfl
          simp only [WithLp.ofLp_add, Prod.fst_add, hg,
            Submodule.coe_add, WithLp.add_fst, WithLp.add_snd]; module
        · have hg : glueZoneLp ℝ (fun i ↦
              TauCeti.W1p.gradient (zonePieceReal (qPieceReal (u + w)) i)) =
              glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) i)) +
              glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal w) i)) := by
            rw [← map_add]; congr 1; ext1 i
            rw [hqd, zonePieceReal_add, TauCeti.W1p.gradient_add]; rfl
          simp only [WithLp.ofLp_add, Prod.snd_add, hg,
            Submodule.coe_add, WithLp.add_fst, WithLp.add_snd]; module
      map_smul' := fun r u ↦ by
        have hcd : cPieceReal (r • u) = r • cPieceReal u := rfl
        have hqd : qPieceReal (r • u) = r • qPieceReal u := rfl
        apply WithLp.ofLp_injective 2
        ext1
        · have hg : glueZoneLp ℝ (fun i ↦ (-v i) •
              TauCeti.W1p.gradient (zonePieceReal (cPieceReal (r • u)) i)) =
              r • glueZoneLp ℝ (fun i ↦ (-v i) •
                TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i)) := by
            rw [← map_smul]; congr 1; ext1 i
            rw [hcd, zonePieceReal_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
              TauCeti.W1p.gradientL_apply, smul_comm]; rfl
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, hg,
            SetLike.val_smul, WithLp.smul_fst, WithLp.smul_snd]; module
        · have hg : glueZoneLp ℝ (fun i ↦
              TauCeti.W1p.gradient (zonePieceReal (qPieceReal (r • u)) i)) =
              r • glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) i)) := by
            rw [← map_smul]; congr 1; ext1 i
            rw [hqd, zonePieceReal_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
              TauCeti.W1p.gradientL_apply]; rfl
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_snd, hg,
            SetLike.val_smul, WithLp.smul_fst, WithLp.smul_snd]; module }

@[simp]
theorem tmbOperatorReal_domain (v : Fin 4 → ℝ) (R P : ℝ) :
    (tmbOperatorReal v R P).domain = tmbDomainReal v := rfl

theorem tmbOperatorReal_apply_fst (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) :
    (tmbOperatorReal v R P u).fst =
      glueZoneLp ℝ (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i)) -
        (R * P ^ 2) • (u : TMBRealSpace).fst + (R * P) • (u : TMBRealSpace).snd := rfl

theorem tmbOperatorReal_apply_snd (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) :
    (tmbOperatorReal v R P u).snd =
      glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) i)) +
        (R * P) • (u : TMBRealSpace).fst - R • (u : TMBRealSpace).snd := rfl

theorem tmbOperatorReal_apply_fst_ae_zone (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) (i : Fin 4) :
    ((tmbOperatorReal v R P u).fst : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ -v i * TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i) x -
        R * P ^ 2 * (u : TMBRealSpace).fst x + R * P * (u : TMBRealSpace).snd x := by
  rw [tmbOperatorReal_apply_fst]
  have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_add (glueZoneLp ℝ (fun j ↦ (-v j) • TauCeti.W1p.gradient
      (zonePieceReal (cPieceReal u) j)) - (R * P ^ 2) • (u : TMBRealSpace).fst)
      ((R * P) • (u : TMBRealSpace).snd))
  have h2 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_sub (glueZoneLp ℝ (fun j ↦ (-v j) • TauCeti.W1p.gradient
      (zonePieceReal (cPieceReal u) j))) ((R * P ^ 2) • (u : TMBRealSpace).fst))
  have h3 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_smul (R * P ^ 2) (u : TMBRealSpace).fst)
  have h4 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_smul (R * P) (u : TMBRealSpace).snd)
  have hg := glueZoneLp_ae_zone ℝ
    (fun j ↦ (-v j) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) j)) i
  have hs := Lp.coeFn_smul (-v i) (TauCeti.W1p.gradient (zonePieceReal (cPieceReal u) i))
  filter_upwards [h1, h2, h3, h4, hg, hs] with x hx1 hx2 hx3 hx4 hxg hxs
  rw [hx1, Pi.add_apply, hx2, Pi.sub_apply, hx3, hx4, hxg, hxs]
  simp [Pi.smul_apply, smul_eq_mul]

theorem tmbOperatorReal_apply_snd_ae_zone (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) (i : Fin 4) :
    ((tmbOperatorReal v R P u).snd : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) i) x +
        R * P * (u : TMBRealSpace).fst x - R * (u : TMBRealSpace).snd x := by
  rw [tmbOperatorReal_apply_snd]
  have h1 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_sub (glueZoneLp ℝ (fun j ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) j)) +
      (R * P) • (u : TMBRealSpace).fst) (R • (u : TMBRealSpace).snd))
  have h2 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_add (glueZoneLp ℝ (fun j ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) j)))
      ((R * P) • (u : TMBRealSpace).fst))
  have h3 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_smul (R * P) (u : TMBRealSpace).fst)
  have h4 := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
    (Lp.coeFn_smul R (u : TMBRealSpace).snd)
  have hg := glueZoneLp_ae_zone ℝ
    (fun j ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal u) j)) i
  filter_upwards [h1, h2, h3, h4, hg] with x hx1 hx2 hx3 hx4 hxg
  rw [hx1, Pi.sub_apply, hx2, Pi.add_apply, hx3, hx4, hxg]
  simp [Pi.smul_apply, smul_eq_mul]

theorem glueZoneLp_w1p0_mem_tmbDomainReal (v : Fin 4 → ℝ)
    (wc wq : ∀ i : Fin 4, TauCeti.W1p0 volume (zoneOpen i) 2) :
    WithLp.toLp 2
      (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i : ZoneH1Real i)),
       glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i : ZoneH1Real i))) ∈ tmbDomainReal v := by
  refine ⟨glueZoneLp_mem_piecewiseH1SubmoduleReal _,
    glueZoneLp_mem_piecewiseH1SubmoduleReal _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [traceRightReal_eq_zero_of_w1p0, traceLeftReal_eq_zero_of_w1p0]
  · simp [traceRightReal_eq_zero_of_w1p0, traceLeftReal_eq_zero_of_w1p0]
  · simp [traceRightReal_eq_zero_of_w1p0, traceLeftReal_eq_zero_of_w1p0]
  · simp [traceRightReal_eq_zero_of_w1p0, traceLeftReal_eq_zero_of_w1p0]
  · intro i; simp [traceRightReal_eq_zero_of_w1p0, traceLeftReal_eq_zero_of_w1p0]

/-- `tmbDomainReal v` is dense in `TMBRealSpace`. -/
theorem dense_tmbDomainReal_submodule (v : Fin 4 → ℝ) :
    Dense (tmbDomainReal v : Set TMBRealSpace) := by
  rw [Metric.dense_iff]
  intro u ε hε
  have hε10 : 0 < ε / 10 := by linarith
  have hdense : ∀ (i : Fin 4) (g : Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))),
      ∃ w : TauCeti.W1p0 volume (zoneOpen i) 2, ‖TauCeti.W1p.value (w : ZoneH1Real i) - g‖ <
        ε / 10 := fun i g ↦ by
    have hdr := TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := zoneOpen i)
    obtain ⟨w, hw⟩ := Metric.mem_closure_range_iff.mp (hdr.closure_range ▸ Set.mem_univ g)
      (ε / 10) hε10
    rw [dist_eq_norm, norm_sub_rev, TauCeti.W1p0.valueL_apply] at hw
    exact ⟨w, hw⟩
  choose wc hwc using fun i ↦ hdense i (zoneRestrictLp ℝ i u.fst)
  choose wq hwq using fun i ↦ hdense i (zoneRestrictLp ℝ i u.snd)
  refine ⟨WithLp.toLp 2
    (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i : ZoneH1Real i)),
     glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i : ZoneH1Real i))), ?_, ?_⟩
  · have hbound : ∀ (f : ∀ i : Fin 4, Lp ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))))
        (g : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
        (∀ i, ‖f i - zoneRestrictLp ℝ i g‖ < ε / 10) → ‖glueZoneLp ℝ f - g‖ < 4 * (ε / 10) := by
      intro f g hfg
      refine (norm_glueZoneLp_sub_le ℝ f g).trans_lt ?_
      calc ∑ i : Fin 4, ‖f i - zoneRestrictLp ℝ i g‖
          < ∑ _i : Fin 4, (ε / 10) :=
            Finset.sum_lt_sum (fun i _ ↦ (hfg i).le) ⟨0, Finset.mem_univ 0, hfg 0⟩
        _ = 4 * (ε / 10) := by norm_num
    have hsum1 := hbound (fun i ↦ TauCeti.W1p.value (wc i : ZoneH1Real i)) u.fst hwc
    have hsum2 := hbound (fun i ↦ TauCeti.W1p.value (wq i : ZoneH1Real i)) u.snd hwq
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit : WithLp.toLp 2
          (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i : ZoneH1Real i)),
           glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i : ZoneH1Real i))) - u =
        WithLp.toLp 2
          (glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wc i : ZoneH1Real i)) - u.fst, 0) +
        WithLp.toLp 2
          (0, glueZoneLp ℝ (fun i ↦ TauCeti.W1p.value (wq i : ZoneH1Real i)) - u.snd) := by
      apply WithLp.ofLp_injective 2; ext <;> simp
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]; linarith
  · exact glueZoneLp_w1p0_mem_tmbDomainReal v wc wq

/-- The domain of `tmbOperatorReal v R P` is dense in `TMBRealSpace`. -/
theorem dense_tmbDomainReal (v : Fin 4 → ℝ) (R P : ℝ) :
    Dense ((tmbOperatorReal v R P).domain : Set TMBRealSpace) :=
  dense_tmbDomainReal_submodule v

/-- Equivalence between the piecewise `H¹` periodic continuity conditions on `q` across all four
zone interfaces and global `H¹(-2, 2; ℝ)` regularity with `q(-2) = q(2)`. -/
theorem mem_qBoundaryReal_iff_global_H1
    (q : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    (∃ hq : q ∈ piecewiseH1SubmoduleReal,
      ∀ i : Fin 4, traceRightReal ⟨q, hq⟩ i = traceLeftReal ⟨q, hq⟩ (i + 1)) ↔
    ∃ Q : TauCeti.W1p volume ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value Q = q ∧
      (TauCeti.W1p.intervalTraceL (by norm_num : (-2 : ℝ) < 2) Q).1 =
        (TauCeti.W1p.intervalTraceL (by norm_num : (-2 : ℝ) < 2) Q).2 := by
  have h2 : (-2 : ℝ) < 2 := by norm_num
  constructor
  · rintro ⟨hq, hmatch⟩
    let G : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
      glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨q, hq⟩ i))
    have hGi : IntegrableOn (G : ℝ → ℝ) (Set.Ioo (-2 : ℝ) 2) volume := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
      exact (Lp.memLp G).integrable one_le_two
    have hGint : IntervalIntegrable (G : ℝ → ℝ) volume (-2) 2 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h2.le).2 hGi
    let F : ℝ → ℝ := fun t ↦ traceLeftReal ⟨q, hq⟩ 0 + ∫ s in (-2 : ℝ)..t, G s
    have hweakF : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ F G 1 := by
      have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
        (Ω := ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩) (v := 1) (traceLeftReal ⟨q, hq⟩ 0)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hGi)
      exact h0.congr_ae_deriv (Filter.EventuallyEq.of_eq (zero_add (G : ℝ → ℝ)))
    have hint_zone : ∀ (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (zoneLeft i) (zoneRight i)),
        ∫ s in (zoneLeft i)..t, (G : ℝ → ℝ) s =
          TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal ⟨q, hq⟩ i) ⟨t, ht⟩ - traceLeftReal ⟨q, hq⟩ i := fun i t ht ↦ by
      have hL : traceLeftReal ⟨q, hq⟩ i =
          TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal ⟨q, hq⟩ i)
            ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ := by
        rw [traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
      rw [hL, ← TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
        (zoneLeft_lt_zoneRight i) (zonePieceReal ⟨q, hq⟩ i)
        ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ ⟨t, ht⟩]
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : Set.uIoc (zoneLeft i) t ⊆
          Set.Ioo (zoneLeft i) (zoneRight i) ∪ {zoneLeft i, t} := by
        intro s hs; rw [Set.uIoc_of_le ht.1] at hs
        rcases eq_or_lt_of_le hs.2 with rfl | hst
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨hs.1, hst.trans_le ht.2⟩
      have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
          (G : ℝ → ℝ) s = TauCeti.W1p.gradient (zonePieceReal ⟨q, hq⟩ i) s :=
        (ae_restrict_iff' measurableSet_Ioo).1 (glueZoneLp_ae_zone ℝ _ i)
      have hne : ∀ᵐ s ∂volume, s ∉ ({zoneLeft i, t} : Set ℝ) :=
        compl_mem_ae_iff.mpr ((Set.Countable.insert _ (Set.countable_singleton _)).measure_zero
          volume)
      filter_upwards [hae, hne] with s hs hsne hsu
      rcases hsub hsu with hin | hpt
      · exact hs hin
      · exact (hsne hpt).elim
    have hsplit : ∀ (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (zoneLeft i) (zoneRight i)),
        F t = F (zoneLeft i) + ∫ s in (zoneLeft i)..t, (G : ℝ → ℝ) s := fun i t ht ↦ by
      dsimp only [F]
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hGint.mono_set (uIcc_subset_uIcc (by norm_num)
          (Set.Icc_subset_uIcc ⟨zoneLeft_ge_neg_two i, (zoneLeft_lt_zoneRight i).le.trans
            (zoneRight_le_two i)⟩)))
        (hGint.mono_set (uIcc_subset_uIcc
          (Set.Icc_subset_uIcc ⟨zoneLeft_ge_neg_two i, (zoneLeft_lt_zoneRight i).le.trans
            (zoneRight_le_two i)⟩)
          (Set.Icc_subset_uIcc ⟨(zoneLeft_ge_neg_two i).trans ht.1,
            ht.2.trans (zoneRight_le_two i)⟩)))]
    have hbase0 : F (zoneLeft 0) = traceLeftReal ⟨q, hq⟩ 0 := by simp [F]
    have hstep : ∀ (i : Fin 4), F (zoneLeft i) = traceLeftReal ⟨q, hq⟩ i →
        ∀ {t : ℝ} (ht : t ∈ Set.Icc (zoneLeft i) (zoneRight i)),
          F t = TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
            (zonePieceReal ⟨q, hq⟩ i) ⟨t, ht⟩ := fun i hLi t ht ↦ by
      rw [hsplit i ht, hLi, hint_zone i ht, add_sub_cancel]
    have hstep_next : ∀ (i : Fin 4), F (zoneLeft i) = traceLeftReal ⟨q, hq⟩ i →
        F (zoneRight i) = traceLeftReal ⟨q, hq⟩ (i + 1) := fun i hLi ↦ by
      have hR := hstep i hLi (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)
      have hRe : TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
          (zonePieceReal ⟨q, hq⟩ i)
          ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩ =
          traceRightReal ⟨q, hq⟩ i := by
        rw [traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
      exact hR.trans (hRe.trans (hmatch i))
    have hbase1 : F (zoneLeft 1) = traceLeftReal ⟨q, hq⟩ 1 := by
      simpa using hstep_next 0 hbase0
    have hbase2 : F (zoneLeft 2) = traceLeftReal ⟨q, hq⟩ 2 := by
      simpa using hstep_next 1 hbase1
    have hbase3 : F (zoneLeft 3) = traceLeftReal ⟨q, hq⟩ 3 := by
      simpa using hstep_next 2 hbase2
    have hF_zone : ∀ (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (zoneLeft i) (zoneRight i)),
        F t = TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
          (zonePieceReal ⟨q, hq⟩ i) ⟨t, ht⟩ := by
      intro i t ht
      fin_cases i
      · exact hstep 0 hbase0 ht
      · exact hstep 1 hbase1 ht
      · exact hstep 2 hbase2 ht
      · exact hstep 3 hbase3 ht
    have hFq : F =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] q := by
      have hzones : ∀ i : Fin 4, ∀ᵐ t ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
          t ∈ Set.Ioo (zoneLeft i) (zoneRight i) → F t = q t := fun i ↦ by
        have hval := (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zoneLeft_lt_zoneRight i)
          (zonePieceReal ⟨q, hq⟩ i)).symm.trans (zonePieceReal_ae ⟨q, hq⟩ i)
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hval
        refine ae_restrict_of_ae ?_
        filter_upwards [hval] with t ht hti
        have ht' := ht hti
        rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight i).le (Set.Ioo_subset_Icc_self hti)] at ht'
        rw [hF_zone i (Set.Ioo_subset_Icc_self hti), ht']
      filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with t ⟨i, hi⟩ ht
      exact ht i hi
    have hweakQ : TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ F
        (fun x ↦ innerSL ℝ (G x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]; intro d
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hweakF.smul_direction d
    have hGm : MemLp (fun x ↦ innerSL ℝ (G x)) 2
        (volume.restrict ((⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
      (Lp.memLp G).of_le
        ((innerSL ℝ).continuous.comp_aestronglyMeasurable (Lp.memLp G).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by simp)
    obtain ⟨Q, hQv, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      ((Lp.memLp q).ae_eq hFq.symm) hGm hweakQ
    have hrep : ∀ t (ht : t ∈ Set.Icc (-2 : ℝ) 2),
        TauCeti.W1p.intervalRepresentativeL h2 Q ⟨t, ht⟩ = F t := fun t ht ↦ by
      have hcontF : ContinuousOn F (Set.Icc (-2 : ℝ) 2) :=
        continuousOn_const.add (by
          simpa [Set.uIcc_of_le h2.le] using
            intervalIntegral.continuousOn_primitive_interval' hGint left_mem_uIcc)
      let W : C(Set.Icc (-2 : ℝ) 2, ℝ) := ⟨fun s ↦ F s.1, hcontF.domRestrict⟩
      have hW : TauCeti.W1p.intervalRepresentativeL h2 Q = W := by
        apply (TauCeti.W1p.intervalRepresentativeL_eq_iff h2 Q W).2
        filter_upwards [hQv, ae_restrict_mem measurableSet_Ioo] with s hs hsm
        rw [Set.projIcc_of_mem h2.le (Set.Ioo_subset_Icc_self hsm)]; exact hs
      exact congrArg (fun g : C(Set.Icc (-2 : ℝ) 2, ℝ) ↦ g ⟨t, ht⟩) hW
    refine ⟨Q, Lp.ext (hQv.trans hFq), ?_⟩
    rw [TauCeti.W1p.intervalTraceL_apply]
    dsimp only
    have hL0 : TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight 0)
        (zonePieceReal ⟨q, hq⟩ 0)
        ⟨zoneLeft 0, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight 0).le⟩ =
        traceLeftReal ⟨q, hq⟩ 0 := by
      rw [traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
    have hR3 : TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight 3)
        (zonePieceReal ⟨q, hq⟩ 3)
        ⟨zoneRight 3, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight 3).le⟩ =
        traceRightReal ⟨q, hq⟩ 3 := by
      rw [traceRightReal_def, TauCeti.W1p.intervalTraceL_apply]
    rw [hrep (-2) (Set.left_mem_Icc.mpr h2.le), hrep 2 (Set.right_mem_Icc.mpr h2.le),
      show (-2 : ℝ) = zoneLeft 0 from zoneLeft_zero.symm,
      show (2 : ℝ) = zoneRight 3 from zoneRight_three.symm,
      hF_zone 0 (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight 0).le),
      hF_zone 3 (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight 3).le), hL0, hR3]
    simpa using (hmatch 3).symm
  · rintro ⟨Q, rfl, hper⟩
    have hq : TauCeti.W1p.value Q ∈ piecewiseH1SubmoduleReal := by
      rw [mem_piecewiseH1SubmoduleReal_iff_ae]
      exact fun i ↦ ⟨TauCeti.W1p.restrictL (Ioo_zone_subset_Ioo i) Q,
        TauCeti.W1p.value_restrictL_ae (Ioo_zone_subset_Ioo i) Q⟩
    refine ⟨hq, fun i ↦ ?_⟩
    have hrep_i : ∀ (j : Fin 4) (t : ℝ) (ht : t ∈ Set.Icc (zoneLeft j) (zoneRight j)),
        TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight j)
          (zonePieceReal ⟨TauCeti.W1p.value Q, hq⟩ j) ⟨t, ht⟩ =
          TauCeti.W1p.intervalRepresentativeL h2 Q
            ⟨t, (zoneLeft_ge_neg_two j).trans ht.1, ht.2.trans (zoneRight_le_two j)⟩ := by
      intro j t ht
      let W : C(Set.Icc (zoneLeft j) (zoneRight j), ℝ) :=
        ⟨fun s ↦ TauCeti.W1p.intervalRepresentativeL h2 Q
          ⟨s.1, (zoneLeft_ge_neg_two j).trans s.2.1, s.2.2.trans (zoneRight_le_two j)⟩,
          (TauCeti.W1p.intervalRepresentativeL h2 Q).continuous.comp
            (Continuous.subtype_mk continuous_subtype_val _)⟩
      have heq : TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight j)
          (zonePieceReal ⟨TauCeti.W1p.value Q, hq⟩ j) = W := by
        apply (TauCeti.W1p.intervalRepresentativeL_eq_iff (zoneLeft_lt_zoneRight j) _ W).2
        have h1 := zonePieceReal_ae ⟨TauCeti.W1p.value Q, hq⟩ j
        have h2ae := ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo j)
          (TauCeti.W1p.value_ae_eq_intervalRepresentativeL h2 Q)
        filter_upwards [h1, h2ae, ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsm
        rw [Set.projIcc_of_mem (zoneLeft_lt_zoneRight j).le (Set.Ioo_subset_Icc_self hsm)]
        rw [Set.projIcc_of_mem h2.le (Set.Ioo_subset_Icc_self (Ioo_zone_subset_Ioo j hsm))] at hs2
        exact hs1.trans hs2
      exact congrArg (fun g : C(Set.Icc (zoneLeft j) (zoneRight j), ℝ) ↦ g ⟨t, ht⟩) heq
    rw [traceRightReal_def, TauCeti.W1p.intervalTraceL_apply,
      traceLeftReal_def, TauCeti.W1p.intervalTraceL_apply]
    dsimp only
    rw [hrep_i i (zoneRight i) (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le),
      hrep_i (i + 1) (zoneLeft (i + 1)) (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight (i + 1)).le)]
    fin_cases i
    · congr 1; ext; norm_num
    · congr 1; ext; norm_num
    · congr 1; ext; norm_num
    · simpa [TauCeti.W1p.intervalTraceL_apply] using hper.symm

end Papers.arxiv_2605_15973
