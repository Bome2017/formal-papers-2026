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

public import Papers.arxiv_2605_15973.RealOperator
public import PaperLib.Analysis.Sobolev.IntervalComplex

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Complex Domain `D(A)`, Operator `A`, and Real–Complex Bridge for the TMB Model

Complex piecewise `H¹` space on the four chromatographic zones via `TauCeti.IsInH1Interval`,
complex domain `tmbDomainComplex v`, differential operator `tmbOperatorComplex v R P`,
real-to-complex compatibility (`ofRealDomain`, `tmbOperatorComplex_ofRealDomain`), density in
`TMBComplexSpace`, and global periodic `H¹(-2, 2; ℂ)` characterization of `q` (`arXiv:2605.15973`,
Section 2).

## Main declarations

* `piecewiseH1SubmoduleComplex`, `zonePieceComplex`, `traceLeftComplex`, `traceRightComplex`,
  `zoneGradComplex`, `tmbDomainComplex`, `tmbOperatorComplex`, `mem_tmbDomainComplex_iff_re_im`,
  `ofRealDomain`, `tmbOperatorComplex_ofRealDomain`, `dense_tmbDomainComplex`,
  `mem_qBoundaryComplex_iff_global_H1`.

## Source correspondence

* Section 2, `\eqref{opA}`, `\eqref{bcn0}`, and the remark on line 320: `tmbDomainComplex`,
  `tmbOperatorComplex`, `dense_tmbDomainComplex`, `mem_qBoundaryComplex_iff_global_H1`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Complex Piecewise `H¹` Space, Domain `D(A)`, Operator `A`, and Real–Complex Bridge -/

private lemma eqOn_Icc_of_isInH1Interval_ae_eq {a b : ℝ} (hab : a < b) {w₁ w₂ : ℝ → ℂ}
    (h₁ : TauCeti.IsInH1Interval a b w₁) (h₂ : TauCeti.IsInH1Interval a b w₂)
    (hae : w₁ =ᵐ[volume.restrict (Set.Ioo a b)] w₂) : Set.EqOn w₁ w₂ (Set.Icc a b) := by
  have hcc : w₁ =ᵐ[volume.restrict (Set.Icc a b)] w₂ := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne hcc h₁.continuousOn h₂.continuousOn

/-- Submodule of `L²(-2, 2; ℂ)` consisting of functions whose restriction to every zone
`I_i` has a representative in `TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i)`. -/
noncomputable def piecewiseH1SubmoduleComplex :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) where
  carrier := {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) |
    ∀ i : Fin 4, ∃ w : ℝ → ℂ, TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w ∧
    (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w}
  zero_mem' i := ⟨0, TauCeti.isInH1Interval_zero _ _,
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _)⟩
  add_mem' {f g} hf hg i := by
    obtain ⟨wf, hwf, hfa⟩ := hf i
    obtain ⟨wg, hwg, hga⟩ := hg i
    exact ⟨wf + wg, hwf.add hwg, Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_add f g))
      (hfa.add hga)⟩
  smul_mem' c {f} hf i := by
    obtain ⟨w, hw, hfa⟩ := hf i
    exact ⟨c • w, hw.const_smul c, Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul c f))
      (hfa.const_smul c)⟩

theorem piecewiseH1SubmoduleComplex_def :
    (piecewiseH1SubmoduleComplex : Set (Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))) =
      {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) | ∀ i : Fin 4, ∃ w : ℝ → ℂ,
        TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w ∧
        (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w} := rfl

@[simp, grind =]
theorem mem_piecewiseH1SubmoduleComplex_iff
    {f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))} :
    f ∈ piecewiseH1SubmoduleComplex ↔
      ∀ i : Fin 4, ∃ w : ℝ → ℂ,
        TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w ∧
        (f : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w := Iff.rfl

/-- Canonical `H¹(I_i; ℂ)` representative of `f ∈ piecewiseH1SubmoduleComplex` on zone `i`. -/
noncomputable def zonePieceComplex (f : piecewiseH1SubmoduleComplex) (i : Fin 4) : ℝ → ℂ :=
  ((mem_piecewiseH1SubmoduleComplex_iff.mp f.2) i).choose

theorem zonePieceComplex_isInH1 (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) (zonePieceComplex f i) :=
  ((mem_piecewiseH1SubmoduleComplex_iff.mp f.2) i).choose_spec.1

theorem zonePieceComplex_ae (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    ((f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] zonePieceComplex f i :=
  ((mem_piecewiseH1SubmoduleComplex_iff.mp f.2) i).choose_spec.2

theorem zonePieceComplex_eqOn (f : piecewiseH1SubmoduleComplex) (i : Fin 4) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w)
    (hae : ((f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w) :
    Set.EqOn (zonePieceComplex f i) w (Set.Icc (zoneLeft i) (zoneRight i)) :=
  eqOn_Icc_of_isInH1Interval_ae_eq (zoneLeft_lt_zoneRight i) (zonePieceComplex_isInH1 f i) hw
    ((zonePieceComplex_ae f i).symm.trans hae)

/-- Left endpoint trace of `f ∈ piecewiseH1SubmoduleComplex` on zone `i`. -/
noncomputable def traceLeftComplex (f : piecewiseH1SubmoduleComplex) (i : Fin 4) : ℂ :=
  zonePieceComplex f i (zoneLeft i)

/-- Right endpoint trace of `f ∈ piecewiseH1SubmoduleComplex` on zone `i`. -/
noncomputable def traceRightComplex (f : piecewiseH1SubmoduleComplex) (i : Fin 4) : ℂ :=
  zonePieceComplex f i (zoneRight i)

theorem traceLeftComplex_def (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceLeftComplex f i = zonePieceComplex f i (zoneLeft i) := rfl

theorem traceRightComplex_def (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceRightComplex f i = zonePieceComplex f i (zoneRight i) := rfl

theorem traceLeftComplex_eq_of_isInH1 (f : piecewiseH1SubmoduleComplex) (i : Fin 4) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w)
    (hae : ((f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w) :
    traceLeftComplex f i = w (zoneLeft i) :=
  zonePieceComplex_eqOn f i hw hae (Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)

theorem traceRightComplex_eq_of_isInH1 (f : piecewiseH1SubmoduleComplex) (i : Fin 4) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w)
    (hae : ((f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w) :
    traceRightComplex f i = w (zoneRight i) :=
  zonePieceComplex_eqOn f i hw hae (Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le)

@[simp] theorem traceLeftComplex_zero (i : Fin 4) : traceLeftComplex 0 i = 0 :=
  traceLeftComplex_eq_of_isInH1 0 i (TauCeti.isInH1Interval_zero _ _)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _))

@[simp] theorem traceRightComplex_zero (i : Fin 4) : traceRightComplex 0 i = 0 :=
  traceRightComplex_eq_of_isInH1 0 i (TauCeti.isInH1Interval_zero _ _)
    (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_zero ℂ 2 _))

@[simp] theorem traceLeftComplex_add (f g : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceLeftComplex (f + g) i = traceLeftComplex f i + traceLeftComplex g i :=
  traceLeftComplex_eq_of_isInH1 (f + g) i
    ((zonePieceComplex_isInH1 f i).add (zonePieceComplex_isInH1 g i))
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_add f.1 g.1))
      ((zonePieceComplex_ae f i).add (zonePieceComplex_ae g i)))

@[simp] theorem traceRightComplex_add (f g : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceRightComplex (f + g) i = traceRightComplex f i + traceRightComplex g i :=
  traceRightComplex_eq_of_isInH1 (f + g) i
    ((zonePieceComplex_isInH1 f i).add (zonePieceComplex_isInH1 g i))
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_add f.1 g.1))
      ((zonePieceComplex_ae f i).add (zonePieceComplex_ae g i)))

@[simp] theorem traceLeftComplex_smul (c : ℂ) (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceLeftComplex (c • f) i = c * traceLeftComplex f i :=
  traceLeftComplex_eq_of_isInH1 (c • f) i ((zonePieceComplex_isInH1 f i).const_smul c)
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul c f.1))
      ((zonePieceComplex_ae f i).const_smul c))

@[simp] theorem traceRightComplex_smul (c : ℂ) (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    traceRightComplex (c • f) i = c * traceRightComplex f i :=
  traceRightComplex_eq_of_isInH1 (c • f) i ((zonePieceComplex_isInH1 f i).const_smul c)
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul c f.1))
      ((zonePieceComplex_ae f i).const_smul c))

/-- Zone `i` weak derivative of `f ∈ piecewiseH1SubmoduleComplex` in `L²(I_i; ℂ)`. -/
noncomputable def zoneGradComplex (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    Lp ℂ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) :=
  (zonePieceComplex_isInH1 f i).memLp_deriv.toLp (deriv (zonePieceComplex f i))

theorem zoneGradComplex_ae (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    (zoneGradComplex f i : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      deriv (zonePieceComplex f i) :=
  MemLp.coeFn_toLp _

theorem zoneGradComplex_eq_of_isInH1 (f : piecewiseH1SubmoduleComplex) (i : Fin 4) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval (zoneLeft i) (zoneRight i) w)
    (hae : ((f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))] w) :
    zoneGradComplex f i = hw.memLp_deriv.toLp (deriv w) := by
  apply Lp.ext
  have heq := zonePieceComplex_eqOn f i hw hae
  have hderiv : ∀ x ∈ Set.Ioo (zoneLeft i) (zoneRight i),
      deriv (zonePieceComplex f i) x = deriv w x := fun x hx ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
      fun y hy ↦ heq (Set.Ioo_subset_Icc_self hy))
  filter_upwards [zoneGradComplex_ae f i, hw.memLp_deriv.coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxi
  rw [hx1, hx2, hderiv x hxi]

@[simp] theorem zoneGradComplex_add (f g : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    zoneGradComplex (f + g) i = zoneGradComplex f i + zoneGradComplex g i := by
  have hwf := zonePieceComplex_isInH1 f i
  have hwg := zonePieceComplex_isInH1 g i
  have heq := zoneGradComplex_eq_of_isInH1 (f + g) i (hwf.add hwg)
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_add f.1 g.1))
      ((zonePieceComplex_ae f i).add (zonePieceComplex_ae g i)))
  rw [heq]; apply Lp.ext
  have hd : ∀ᵐ x ∂volume, x ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
      deriv (zonePieceComplex f i + zonePieceComplex g i) x =
        deriv (zonePieceComplex f i) x + deriv (zonePieceComplex g i) x := by
    filter_upwards [hwf.ae_hasDerivAt (zoneLeft_lt_zoneRight i).le,
      hwg.ae_hasDerivAt (zoneLeft_lt_zoneRight i).le] with x h1 h2 hx
    have hx' : x ∈ Set.uIoc (zoneLeft i) (zoneRight i) := by
      rw [Set.uIoc_of_le (zoneLeft_lt_zoneRight i).le]; exact Set.Ioo_subset_Ioc_self hx
    exact ((h1 hx').add (h2 hx')).deriv
  filter_upwards [(hwf.add hwg).memLp_deriv.coeFn_toLp,
    Lp.coeFn_add (zoneGradComplex f i) (zoneGradComplex g i),
    zoneGradComplex_ae f i, zoneGradComplex_ae g i,
    (ae_restrict_iff' measurableSet_Ioo).mpr hd] with x p1 p2 p3 p4 p5
  rw [p1, p2, Pi.add_apply, p3, p4, p5]

@[simp] theorem zoneGradComplex_smul (c : ℂ) (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    zoneGradComplex (c • f) i = c • zoneGradComplex f i := by
  have hwf := zonePieceComplex_isInH1 f i
  have heq := zoneGradComplex_eq_of_isInH1 (c • f) i (hwf.const_smul c)
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (Lp.coeFn_smul c f.1))
      ((zonePieceComplex_ae f i).const_smul c))
  rw [heq]; apply Lp.ext
  have hd : ∀ᵐ x ∂volume, x ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
      deriv (c • zonePieceComplex f i) x = c * deriv (zonePieceComplex f i) x := by
    filter_upwards [hwf.ae_hasDerivAt (zoneLeft_lt_zoneRight i).le] with x h1 hx
    have hx' : x ∈ Set.uIoc (zoneLeft i) (zoneRight i) := by
      rw [Set.uIoc_of_le (zoneLeft_lt_zoneRight i).le]; exact Set.Ioo_subset_Ioc_self hx
    exact ((h1 hx').const_smul c).deriv
  filter_upwards [(hwf.const_smul c).memLp_deriv.coeFn_toLp, Lp.coeFn_smul c (zoneGradComplex f i),
    zoneGradComplex_ae f i, (ae_restrict_iff' measurableSet_Ioo).mpr hd] with x p1 p2 p3 p4
  rw [p1, p2, Pi.smul_apply, smul_eq_mul, p3, p4]

/-- Complex domain `D(A) ⊆ TMBComplexSpace` defined by `TauCeti.IsInH1Interval` on each zone
and the homogeneous port continuity and flux-balance boundary conditions for `v`. -/
noncomputable def tmbDomainComplex (v : Fin 4 → ℝ) : Submodule ℂ TMBComplexSpace where
  carrier := {u | ∃ (hc : u.fst ∈ piecewiseH1SubmoduleComplex)
    (hq : u.snd ∈ piecewiseH1SubmoduleComplex),
    traceRightComplex ⟨u.fst, hc⟩ 0 = traceLeftComplex ⟨u.fst, hc⟩ 1 ∧
    traceRightComplex ⟨u.fst, hc⟩ 2 = traceLeftComplex ⟨u.fst, hc⟩ 3 ∧
    (v 0 : ℂ) * traceLeftComplex ⟨u.fst, hc⟩ 0 = (v 3 : ℂ) * traceRightComplex ⟨u.fst, hc⟩ 3 ∧
    (v 2 : ℂ) * traceLeftComplex ⟨u.fst, hc⟩ 2 = (v 1 : ℂ) * traceRightComplex ⟨u.fst, hc⟩ 1 ∧
    ∀ i : Fin 4, traceRightComplex ⟨u.snd, hq⟩ i = traceLeftComplex ⟨u.snd, hq⟩ (i + 1)}
  zero_mem' := ⟨piecewiseH1SubmoduleComplex.zero_mem, piecewiseH1SubmoduleComplex.zero_mem,
    by change traceRightComplex 0 0 = traceLeftComplex 0 1; simp,
    by change traceRightComplex 0 2 = traceLeftComplex 0 3; simp,
    by change (v 0 : ℂ) * traceLeftComplex 0 0 = (v 3 : ℂ) * traceRightComplex 0 3; simp,
    by change (v 2 : ℂ) * traceLeftComplex 0 2 = (v 1 : ℂ) * traceRightComplex 0 1; simp,
    fun i ↦ by change traceRightComplex 0 i = traceLeftComplex 0 (i + 1); simp⟩
  add_mem' := by
    rintro u w ⟨hcu, hqu, h1, h2, h3, h4, h5⟩ ⟨hcw, hqw, k1, k2, k3, k4, k5⟩
    refine ⟨piecewiseH1SubmoduleComplex.add_mem hcu hcw,
      piecewiseH1SubmoduleComplex.add_mem hqu hqw, ?_, ?_, ?_, ?_, ?_⟩
    · change traceRightComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 0 =
        traceLeftComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 1
      simp only [traceRightComplex_add, traceLeftComplex_add, h1, k1]
    · change traceRightComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 2 =
        traceLeftComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 3
      simp only [traceRightComplex_add, traceLeftComplex_add, h2, k2]
    · change (v 0 : ℂ) * traceLeftComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 0 =
        (v 3 : ℂ) * traceRightComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 3
      simp only [traceLeftComplex_add, traceRightComplex_add]; linear_combination h3 + k3
    · change (v 2 : ℂ) * traceLeftComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 2 =
        (v 1 : ℂ) * traceRightComplex (⟨u.fst, hcu⟩ + ⟨w.fst, hcw⟩) 1
      simp only [traceLeftComplex_add, traceRightComplex_add]; linear_combination h4 + k4
    · intro i
      change traceRightComplex (⟨u.snd, hqu⟩ + ⟨w.snd, hqw⟩) i =
        traceLeftComplex (⟨u.snd, hqu⟩ + ⟨w.snd, hqw⟩) (i + 1)
      simp only [traceRightComplex_add, traceLeftComplex_add, h5 i, k5 i]
  smul_mem' := by
    rintro c u ⟨hc, hq, h1, h2, h3, h4, h5⟩
    refine ⟨piecewiseH1SubmoduleComplex.smul_mem c hc,
      piecewiseH1SubmoduleComplex.smul_mem c hq, ?_, ?_, ?_, ?_, ?_⟩
    · change traceRightComplex (c • ⟨u.fst, hc⟩) 0 = traceLeftComplex (c • ⟨u.fst, hc⟩) 1
      simp only [traceRightComplex_smul, traceLeftComplex_smul, h1]
    · change traceRightComplex (c • ⟨u.fst, hc⟩) 2 = traceLeftComplex (c • ⟨u.fst, hc⟩) 3
      simp only [traceRightComplex_smul, traceLeftComplex_smul, h2]
    · change (v 0 : ℂ) * traceLeftComplex (c • ⟨u.fst, hc⟩) 0 =
        (v 3 : ℂ) * traceRightComplex (c • ⟨u.fst, hc⟩) 3
      simp only [traceLeftComplex_smul, traceRightComplex_smul]; linear_combination c * h3
    · change (v 2 : ℂ) * traceLeftComplex (c • ⟨u.fst, hc⟩) 2 =
        (v 1 : ℂ) * traceRightComplex (c • ⟨u.fst, hc⟩) 1
      simp only [traceLeftComplex_smul, traceRightComplex_smul]; linear_combination c * h4
    · intro i
      change traceRightComplex (c • ⟨u.snd, hq⟩) i = traceLeftComplex (c • ⟨u.snd, hq⟩) (i + 1)
      simp only [traceRightComplex_smul, traceLeftComplex_smul, h5 i]

theorem tmbDomainComplex_def (v : Fin 4 → ℝ) :
    (tmbDomainComplex v : Set TMBComplexSpace) =
      {u | ∃ (hc : u.fst ∈ piecewiseH1SubmoduleComplex)
        (hq : u.snd ∈ piecewiseH1SubmoduleComplex),
        traceRightComplex ⟨u.fst, hc⟩ 0 = traceLeftComplex ⟨u.fst, hc⟩ 1 ∧
        traceRightComplex ⟨u.fst, hc⟩ 2 = traceLeftComplex ⟨u.fst, hc⟩ 3 ∧
        (v 0 : ℂ) * traceLeftComplex ⟨u.fst, hc⟩ 0 =
          (v 3 : ℂ) * traceRightComplex ⟨u.fst, hc⟩ 3 ∧
        (v 2 : ℂ) * traceLeftComplex ⟨u.fst, hc⟩ 2 =
          (v 1 : ℂ) * traceRightComplex ⟨u.fst, hc⟩ 1 ∧
        ∀ i : Fin 4, traceRightComplex ⟨u.snd, hq⟩ i = traceLeftComplex ⟨u.snd, hq⟩ (i + 1)} := rfl

@[simp, grind =]
theorem mem_tmbDomainComplex_iff {v : Fin 4 → ℝ} {u : TMBComplexSpace} :
    u ∈ tmbDomainComplex v ↔
      ∃ (hc : u.fst ∈ piecewiseH1SubmoduleComplex) (hq : u.snd ∈ piecewiseH1SubmoduleComplex),
        traceRightComplex ⟨u.fst, hc⟩ 0 = traceLeftComplex ⟨u.fst, hc⟩ 1 ∧
        traceRightComplex ⟨u.fst, hc⟩ 2 = traceLeftComplex ⟨u.fst, hc⟩ 3 ∧
        (v 0 : ℂ) * traceLeftComplex ⟨u.fst, hc⟩ 0 =
          (v 3 : ℂ) * traceRightComplex ⟨u.fst, hc⟩ 3 ∧
        (v 2 : ℂ) * traceLeftComplex ⟨u.fst, hc⟩ 2 =
          (v 1 : ℂ) * traceRightComplex ⟨u.fst, hc⟩ 1 ∧
        ∀ i : Fin 4, traceRightComplex ⟨u.snd, hq⟩ i = traceLeftComplex ⟨u.snd, hq⟩ (i + 1) :=
  Iff.rfl

/-- Piecewise `H¹(ℂ)` liquid-phase component `c` of a complex domain element. -/
def cPieceComplex {v : Fin 4 → ℝ} (u : tmbDomainComplex v) : piecewiseH1SubmoduleComplex :=
  ⟨u.val.fst, (mem_tmbDomainComplex_iff.mp u.2).1⟩

@[simp] theorem cPieceComplex_coe {v : Fin 4 → ℝ} (u : tmbDomainComplex v) :
    (cPieceComplex u : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) =
      (u : TMBComplexSpace).fst := rfl

/-- Piecewise `H¹(ℂ)` solid-phase component `q` of a complex domain element. -/
def qPieceComplex {v : Fin 4 → ℝ} (u : tmbDomainComplex v) : piecewiseH1SubmoduleComplex :=
  ⟨u.val.snd, (mem_tmbDomainComplex_iff.mp u.2).2.1⟩

@[simp] theorem qPieceComplex_coe {v : Fin 4 → ℝ} (u : tmbDomainComplex v) :
    (qPieceComplex u : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) =
      (u : TMBComplexSpace).snd := rfl

/-- Left endpoint trace of `c` on zone `i` for `u ∈ tmbDomainComplex v`. -/
noncomputable def cTraceLeftComplex (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) : ℂ :=
  traceLeftComplex (cPieceComplex u) i

theorem cTraceLeftComplex_def (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) :
    cTraceLeftComplex v u i = traceLeftComplex (cPieceComplex u) i := rfl

/-- Right endpoint trace of `c` on zone `i` for `u ∈ tmbDomainComplex v`. -/
noncomputable def cTraceRightComplex (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) : ℂ :=
  traceRightComplex (cPieceComplex u) i

theorem cTraceRightComplex_def (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) :
    cTraceRightComplex v u i = traceRightComplex (cPieceComplex u) i := rfl

/-- Left endpoint trace of `q` on zone `i` for `u ∈ tmbDomainComplex v`. -/
noncomputable def qTraceLeftComplex (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) : ℂ :=
  traceLeftComplex (qPieceComplex u) i

theorem qTraceLeftComplex_def (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) :
    qTraceLeftComplex v u i = traceLeftComplex (qPieceComplex u) i := rfl

/-- Right endpoint trace of `q` on zone `i` for `u ∈ tmbDomainComplex v`. -/
noncomputable def qTraceRightComplex (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) : ℂ :=
  traceRightComplex (qPieceComplex u) i

theorem qTraceRightComplex_def (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) :
    qTraceRightComplex v u i = traceRightComplex (qPieceComplex u) i := rfl

theorem cTraceRightComplex_zero_eq (v : Fin 4 → ℝ) (u : tmbDomainComplex v) :
    cTraceRightComplex v u 0 = cTraceLeftComplex v u 1 := (mem_tmbDomainComplex_iff.mp u.2).2.2.1

theorem cTraceRightComplex_two_eq (v : Fin 4 → ℝ) (u : tmbDomainComplex v) :
    cTraceRightComplex v u 2 = cTraceLeftComplex v u 3 := (mem_tmbDomainComplex_iff.mp u.2).2.2.2.1

theorem v_zero_mul_cTraceLeftComplex_zero (v : Fin 4 → ℝ) (u : tmbDomainComplex v) :
    (v 0 : ℂ) * cTraceLeftComplex v u 0 = (v 3 : ℂ) * cTraceRightComplex v u 3 :=
  (mem_tmbDomainComplex_iff.mp u.2).2.2.2.2.1

theorem v_two_mul_cTraceLeftComplex_two (v : Fin 4 → ℝ) (u : tmbDomainComplex v) :
    (v 2 : ℂ) * cTraceLeftComplex v u 2 = (v 1 : ℂ) * cTraceRightComplex v u 1 :=
  (mem_tmbDomainComplex_iff.mp u.2).2.2.2.2.2.1

theorem qTraceRightComplex_eq_succ (v : Fin 4 → ℝ) (u : tmbDomainComplex v) (i : Fin 4) :
    qTraceRightComplex v u i = qTraceLeftComplex v u (i + 1) :=
  (mem_tmbDomainComplex_iff.mp u.2).2.2.2.2.2.2 i

/-- The complex TMB differential operator `A : D(A) ⊂ TMBComplexSpace → TMBComplexSpace`. -/
noncomputable def tmbOperatorComplex (v : Fin 4 → ℝ) (R P : ℝ) :
    TMBComplexSpace →ₗ.[ℂ] TMBComplexSpace where
  domain := tmbDomainComplex v
  toFun :=
    { toFun := fun u ↦ WithLp.toLp 2
        (glueZoneLp ℂ (fun i ↦ (-(v i : ℂ)) • zoneGradComplex (cPieceComplex u) i) -
          ((R * P ^ 2 : ℝ) : ℂ) • u.val.fst + ((R * P : ℝ) : ℂ) • u.val.snd,
         glueZoneLp ℂ (fun i ↦ zoneGradComplex (qPieceComplex u) i) +
          ((R * P : ℝ) : ℂ) • u.val.fst - (R : ℂ) • u.val.snd)
      map_add' := fun u w ↦ by
        have hcd : cPieceComplex (u + w) = cPieceComplex u + cPieceComplex w := rfl
        have hqd : qPieceComplex (u + w) = qPieceComplex u + qPieceComplex w := rfl
        apply WithLp.ofLp_injective 2
        ext1
        · have hg : glueZoneLp ℂ (fun i ↦
              (-(v i : ℂ)) • zoneGradComplex (cPieceComplex (u + w)) i) =
              glueZoneLp ℂ (fun i ↦ (-(v i : ℂ)) • zoneGradComplex (cPieceComplex u) i) +
              glueZoneLp ℂ (fun i ↦ (-(v i : ℂ)) • zoneGradComplex (cPieceComplex w) i) := by
            rw [← map_add]; congr 1; ext1 i
            rw [hcd, zoneGradComplex_add, smul_add]; rfl
          simp only [WithLp.ofLp_add, Prod.fst_add, hg,
            Submodule.coe_add, WithLp.add_fst, WithLp.add_snd]; module
        · have hg : glueZoneLp ℂ (fun i ↦ zoneGradComplex (qPieceComplex (u + w)) i) =
              glueZoneLp ℂ (fun i ↦ zoneGradComplex (qPieceComplex u) i) +
              glueZoneLp ℂ (fun i ↦ zoneGradComplex (qPieceComplex w) i) := by
            rw [← map_add]; congr 1; ext1 i
            rw [hqd, zoneGradComplex_add]; rfl
          simp only [WithLp.ofLp_add, Prod.snd_add, hg,
            Submodule.coe_add, WithLp.add_fst, WithLp.add_snd]; module
      map_smul' := fun c u ↦ by
        have hcd : cPieceComplex (c • u) = c • cPieceComplex u := rfl
        have hqd : qPieceComplex (c • u) = c • qPieceComplex u := rfl
        apply WithLp.ofLp_injective 2
        ext1
        · have hg : glueZoneLp ℂ (fun i ↦
              (-(v i : ℂ)) • zoneGradComplex (cPieceComplex (c • u)) i) =
              c • glueZoneLp ℂ (fun i ↦ (-(v i : ℂ)) • zoneGradComplex (cPieceComplex u) i) := by
            rw [← map_smul]; congr 1; ext1 i
            rw [hcd, zoneGradComplex_smul, smul_comm]; rfl
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, hg,
            SetLike.val_smul, WithLp.smul_fst, WithLp.smul_snd]; module
        · have hg : glueZoneLp ℂ (fun i ↦ zoneGradComplex (qPieceComplex (c • u)) i) =
              c • glueZoneLp ℂ (fun i ↦ zoneGradComplex (qPieceComplex u) i) := by
            rw [← map_smul]; congr 1; ext1 i
            rw [hqd, zoneGradComplex_smul]; rfl
          simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_snd, hg,
            SetLike.val_smul, WithLp.smul_fst, WithLp.smul_snd]; module }

@[simp]
theorem tmbOperatorComplex_domain (v : Fin 4 → ℝ) (R P : ℝ) :
    (tmbOperatorComplex v R P).domain = tmbDomainComplex v := rfl

theorem tmbOperatorComplex_apply_fst_ae_zone (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorComplex v R P).domain) (i : Fin 4) :
    ((tmbOperatorComplex v R P u).fst : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex u) i) x -
        ((R * P ^ 2 : ℝ) : ℂ) * zonePieceComplex (cPieceComplex u) i x +
        ((R * P : ℝ) : ℂ) * zonePieceComplex (qPieceComplex u) i x := by
  have h0 : (tmbOperatorComplex v R P u).fst =
      glueZoneLp ℂ (fun j ↦ (-(v j : ℂ)) • zoneGradComplex (cPieceComplex u) j) -
        ((R * P ^ 2 : ℝ) : ℂ) • (u : TMBComplexSpace).fst +
        ((R * P : ℝ) : ℂ) • (u : TMBComplexSpace).snd := rfl
  rw [h0]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_add (glueZoneLp ℂ (fun j ↦ (-(v j : ℂ)) • zoneGradComplex (cPieceComplex u) j) -
        ((R * P ^ 2 : ℝ) : ℂ) • (u : TMBComplexSpace).fst)
        (((R * P : ℝ) : ℂ) • (u : TMBComplexSpace).snd)),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_sub (glueZoneLp ℂ (fun j ↦ (-(v j : ℂ)) • zoneGradComplex (cPieceComplex u) j))
        (((R * P ^ 2 : ℝ) : ℂ) • (u : TMBComplexSpace).fst)),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul ((R * P ^ 2 : ℝ) : ℂ) (u : TMBComplexSpace).fst),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul ((R * P : ℝ) : ℂ) (u : TMBComplexSpace).snd),
    glueZoneLp_ae_zone ℂ (fun j ↦ (-(v j : ℂ)) • zoneGradComplex (cPieceComplex u) j) i,
    Lp.coeFn_smul (-(v i : ℂ)) (zoneGradComplex (cPieceComplex u) i),
    zoneGradComplex_ae (cPieceComplex u) i,
    zonePieceComplex_ae (cPieceComplex u) i, zonePieceComplex_ae (qPieceComplex u) i]
    with x hx1 hx2 hx3 hx4 hxg hxs hgd hca hqa
  rw [hx1, Pi.add_apply, hx2, Pi.sub_apply, hx3, hx4, hxg, hxs]
  simp only [Pi.smul_apply, smul_eq_mul, hgd]
  exact congrArg₂ (fun a b ↦ -(v i : ℂ) * deriv (zonePieceComplex (cPieceComplex u) i) x -
    ((R * P ^ 2 : ℝ) : ℂ) * a + ((R * P : ℝ) : ℂ) * b) hca hqa

theorem tmbOperatorComplex_apply_snd_ae_zone (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorComplex v R P).domain) (i : Fin 4) :
    ((tmbOperatorComplex v R P u).snd : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ deriv (zonePieceComplex (qPieceComplex u) i) x +
        ((R * P : ℝ) : ℂ) * zonePieceComplex (cPieceComplex u) i x -
        (R : ℂ) * zonePieceComplex (qPieceComplex u) i x := by
  have h0 : (tmbOperatorComplex v R P u).snd =
      glueZoneLp ℂ (fun j ↦ zoneGradComplex (qPieceComplex u) j) +
        ((R * P : ℝ) : ℂ) • (u : TMBComplexSpace).fst -
        (R : ℂ) • (u : TMBComplexSpace).snd := rfl
  rw [h0]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_sub (glueZoneLp ℂ (fun j ↦ zoneGradComplex (qPieceComplex u) j) +
        ((R * P : ℝ) : ℂ) • (u : TMBComplexSpace).fst)
        ((R : ℂ) • (u : TMBComplexSpace).snd)),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_add (glueZoneLp ℂ (fun j ↦ zoneGradComplex (qPieceComplex u) j))
        (((R * P : ℝ) : ℂ) • (u : TMBComplexSpace).fst)),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul ((R * P : ℝ) : ℂ) (u : TMBComplexSpace).fst),
    ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (Lp.coeFn_smul (R : ℂ) (u : TMBComplexSpace).snd),
    glueZoneLp_ae_zone ℂ (fun j ↦ zoneGradComplex (qPieceComplex u) j) i,
    zoneGradComplex_ae (qPieceComplex u) i,
    zonePieceComplex_ae (cPieceComplex u) i, zonePieceComplex_ae (qPieceComplex u) i]
    with x hx1 hx2 hx3 hx4 hxg hgd hca hqa
  rw [hx1, Pi.sub_apply, hx2, Pi.add_apply, hx3, hx4, hxg]
  simp only [Pi.smul_apply, smul_eq_mul, hgd]
  exact congrArg₂ (fun a b ↦ deriv (zonePieceComplex (qPieceComplex u) i) x +
    ((R * P : ℝ) : ℂ) * a - (R : ℂ) * b) hca hqa

private lemma zoneH1_real_to_complex {a b : ℝ} (hab : a < b)
    (u : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) :
    let w : ℝ → ℂ := fun t ↦
      ((TauCeti.W1p.intervalRepresentativeL hab u (Set.projIcc a b hab.le t) : ℝ) : ℂ)
    TauCeti.IsInH1Interval a b w ∧
      (Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b))
        (TauCeti.W1p.value u) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)] w ∧
      deriv w =ᵐ[volume.restrict (Set.Ioo a b)]
        fun t ↦ (TauCeti.W1p.gradient u t : ℂ) := by
  intro w
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    (Complex.continuous_ofReal.comp ((TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp
      continuous_projIcc)).continuousOn
  let g : ℝ → ℂ := fun t ↦ (TauCeti.W1p.gradient u t : ℂ)
  have hgm : MemLp g 2 (volume.restrict (Set.Ioo a b)) := by
    simpa [g] using (Lp.memLp (TauCeti.W1p.gradient u)).continuousLinearMap_comp Complex.ofRealCLM
  have hftc : ∀ t ∈ Set.Ioo a b, ∫ s in a..t, g s = w t - w a := fun t ht ↦ by
    have hgi : IntervalIntegrable (TauCeti.W1p.gradient u : ℝ → ℝ) volume a t := by
      have hint : IntegrableOn (TauCeti.W1p.gradient u : ℝ → ℝ) (Set.Ioo a b) volume :=
        have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
        (Lp.memLp _).integrable one_le_two
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hint).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht)))
    have hcomm : (∫ s in a..t, g s) = Complex.ofRealCLM (∫ s in a..t, TauCeti.W1p.gradient u s) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hgi
    rw [hcomm, TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, Set.left_mem_Icc.mpr hab.le⟩ ⟨t, Set.Ioo_subset_Icc_self ht⟩]
    simp only [w, Set.projIcc_of_mem hab.le (Set.left_mem_Icc.mpr hab.le),
      Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self ht), Complex.ofRealCLM_apply,
      Complex.ofReal_sub]
  have hwH1 : TauCeti.IsInH1Interval a b w :=
    TauCeti.isInH1Interval_of_integral_eq_sub hw_cont hgm hftc
  refine ⟨hwH1, ?_, ?_⟩
  · have hae : (Complex.ofRealCLM.compLpL 2 (volume.restrict (Set.Ioo a b))
        (TauCeti.W1p.value u) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
        fun t ↦ (TauCeti.W1p.value u t : ℂ) :=
      Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value u)
    filter_upwards [hae, TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u] with t h1 h2
    rw [h1]; exact congrArg Complex.ofReal h2
  · have hgi : IntegrableOn g (Set.Ioo a b) volume :=
      have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
      hgm.integrable one_le_two
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ w g 1 := by
      have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
        (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) (v := 1) (w a)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hgi)
      refine (h0.congr_ae ?_).congr_ae_deriv (Filter.EventuallyEq.of_eq (zero_add g))
      change ((fun _ ↦ w a) + fun t ↦ ∫ s in a..t, g s) =ᵐ[volume.restrict (Set.Ioo a b)] w
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [hftc t ht]
    exact (hwH1.ae_eq_deriv hweak).symm

private lemma zoneH1_complex_to_real {a b : ℝ} (hab : a < b) {w : ℝ → ℂ}
    (hw : TauCeti.IsInH1Interval a b w) :
    (∃ uRe : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value uRe : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] (fun t ↦ (w t).re) ∧
      TauCeti.W1p.intervalTraceL hab uRe = ((w a).re, (w b).re)) ∧
    (∃ uIm : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value uIm : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] (fun t ↦ (w t).im) ∧
      TauCeti.W1p.intervalTraceL hab uIm = ((w a).im, (w b).im)) := by
  have mk_proj : ∀ (L : ℂ →L[ℝ] ℝ),
      ∃ u : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2,
        (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] (fun t ↦ L (w t)) ∧
        TauCeti.W1p.intervalTraceL hab u = (L (w a), L (w b)) := fun L ↦ by
    let f : ℝ → ℝ := fun t ↦ L (w t)
    let g : ℝ → ℝ := fun t ↦ L (deriv w t)
    have hgm : MemLp g 2 (volume.restrict (Set.Ioo a b)) :=
      hw.memLp_deriv.continuousLinearMap_comp L
    have hgi : IntegrableOn g (Set.Ioo a b) volume :=
      have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
      hgm.integrable one_le_two
    have hftc : ∀ t ∈ Set.Icc a b, ∫ s in a..t, g s = f t - f a := fun t ht ↦ by
      rw [L.intervalIntegral_comp_comm ((hw.intervalIntegrable_deriv hab.le).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Set.Icc_subset_uIcc ht))),
        hw.integral_deriv_eq_sub (Set.left_mem_Icc.mpr hab.le) ht, map_sub]
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ f g 1 := by
      have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
        (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) (v := 1) (f a)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hgi)
      refine (h0.congr_ae ?_).congr_ae_deriv (Filter.EventuallyEq.of_eq (zero_add g))
      change ((fun _ ↦ f a) + fun t ↦ ∫ s in a..t, g s) =ᵐ[volume.restrict (Set.Ioo a b)] f
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun t ht ↦ by simp [hftc t (Set.Ioo_subset_Icc_self ht)]
    have hweakF : TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ f
        (fun x ↦ innerSL ℝ (g x)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]; intro d
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hweak.smul_direction d
    have hvc : ContinuousOn f (Set.Icc a b) := L.continuous.comp_continuousOn hw.continuousOn
    have hvm : MemLp f 2 (volume.restrict (Set.Ioo a b)) :=
      (memLp_two_iff_integrable_sq_norm
        ((hvc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
        (((hvc.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    have hgm' : MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (Set.Ioo a b)) :=
      hgm.of_le ((innerSL ℝ).continuous.comp_aestronglyMeasurable hgm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by simp)
    obtain ⟨u, huv, -⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hvm hgm' hweakF
    let W : C(Set.Icc a b, ℝ) := ⟨fun s ↦ f s.1, hvc.domRestrict⟩
    have hW : TauCeti.W1p.intervalRepresentativeL hab u = W := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab u W).2
      filter_upwards [huv, ae_restrict_mem measurableSet_Ioo] with s hs hsm
      rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hsm)]; exact hs
    exact ⟨u, huv, by rw [TauCeti.W1p.intervalTraceL_apply, hW]; rfl⟩
  exact ⟨mk_proj Complex.reCLM, mk_proj Complex.imCLM⟩

/-- Characterization of `piecewiseH1SubmoduleComplex` via real and imaginary parts. -/
theorem mem_piecewiseH1SubmoduleComplex_iff_re_im
    (f : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    f ∈ piecewiseH1SubmoduleComplex ↔
      reLpCLM f ∈ piecewiseH1SubmoduleReal ∧ imLpCLM f ∈ piecewiseH1SubmoduleReal := by
  constructor
  · intro hf
    rw [mem_piecewiseH1SubmoduleComplex_iff] at hf
    refine ⟨mem_piecewiseH1SubmoduleReal_iff_ae.mpr fun i ↦ ?_,
      mem_piecewiseH1SubmoduleReal_iff_ae.mpr fun i ↦ ?_⟩
    · obtain ⟨w, hw, hfw⟩ := hf i
      obtain ⟨⟨uRe, huRe_ae, -⟩, -⟩ := zoneH1_complex_to_real (zoneLeft_lt_zoneRight i) hw
      refine ⟨uRe, ?_⟩
      filter_upwards [huRe_ae, ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (reLpCLM_ae f), hfw] with t h1 h2 h3
      rw [h1, h2, h3]
    · obtain ⟨w, hw, hfw⟩ := hf i
      obtain ⟨-, ⟨uIm, huIm_ae, -⟩⟩ := zoneH1_complex_to_real (zoneLeft_lt_zoneRight i) hw
      refine ⟨uIm, ?_⟩
      filter_upwards [huIm_ae, ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (imLpCLM_ae f), hfw] with t h1 h2 h3
      rw [h1, h2, h3]
  · rintro ⟨hre, him⟩
    rw [mem_piecewiseH1SubmoduleComplex_iff]
    intro i
    let uRe := zonePieceReal ⟨reLpCLM f, hre⟩ i
    let uIm := zonePieceReal ⟨imLpCLM f, him⟩ i
    have h1 := zoneH1_real_to_complex (zoneLeft_lt_zoneRight i) uRe
    have h2 := zoneH1_real_to_complex (zoneLeft_lt_zoneRight i) uIm
    refine ⟨_, h1.1.add (h2.1.const_smul Complex.I), ?_⟩
    filter_upwards [h1.2.1, h2.2.1,
      Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value uRe),
      Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value uIm),
      (zonePieceReal_ae ⟨reLpCLM f, hre⟩ i).trans
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (reLpCLM_ae f)),
      (zonePieceReal_ae ⟨imLpCLM f, him⟩ i).trans
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (imLpCLM_ae f))]
      with t p1 p2 q1 q2 hr hi
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [Opens.coe_mk] at q1 q2
    rw [← p1, ← p2, q1, q2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, hr, hi, mul_comm]
    exact (Complex.re_add_im (f t)).symm

/-- Real and imaginary parts of complex endpoint traces agree with the real endpoint traces. -/
theorem trace_complex_re_im (f : piecewiseH1SubmoduleComplex) (i : Fin 4) :
    let hre := (mem_piecewiseH1SubmoduleComplex_iff_re_im f.1).mp f.2 |>.1
    let him := (mem_piecewiseH1SubmoduleComplex_iff_re_im f.1).mp f.2 |>.2
    (traceLeftComplex f i).re = traceLeftReal ⟨reLpCLM f.1, hre⟩ i ∧
    (traceLeftComplex f i).im = traceLeftReal ⟨imLpCLM f.1, him⟩ i ∧
    (traceRightComplex f i).re = traceRightReal ⟨reLpCLM f.1, hre⟩ i ∧
    (traceRightComplex f i).im = traceRightReal ⟨imLpCLM f.1, him⟩ i := by
  intro hre him
  obtain ⟨⟨uRe, huRe_ae, huRe_tr⟩, ⟨uIm, huIm_ae, huIm_tr⟩⟩ :=
    zoneH1_complex_to_real (zoneLeft_lt_zoneRight i) (zonePieceComplex_isInH1 f i)
  have huRe_eq : zonePieceReal ⟨reLpCLM f.1, hre⟩ i = uRe := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [zonePieceReal_ae ⟨reLpCLM f.1, hre⟩ i, huRe_ae,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (reLpCLM_ae f.1),
      zonePieceComplex_ae f i] with t p1 p2 p3 p4
    rw [p1, p3, p4, p2]
  have huIm_eq : zonePieceReal ⟨imLpCLM f.1, him⟩ i = uIm := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [zonePieceReal_ae ⟨imLpCLM f.1, him⟩ i, huIm_ae,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (imLpCLM_ae f.1),
      zonePieceComplex_ae f i] with t p1 p2 p3 p4
    rw [p1, p3, p4, p2]
  rw [traceLeftReal_def, traceRightReal_def, traceLeftReal_def, traceRightReal_def,
    huRe_eq, huIm_eq, huRe_tr, huIm_tr]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `u ∈ tmbDomainComplex v` iff both real and imaginary parts of `tmbComplexifyEquiv.symm u`
belong to `tmbDomainReal v`. -/
theorem mem_tmbDomainComplex_iff_re_im (v : Fin 4 → ℝ) (u : TMBComplexSpace) :
    u ∈ tmbDomainComplex v ↔
      (tmbComplexifyEquiv.symm u).ofLp.re ∈ tmbDomainReal v ∧
      (tmbComplexifyEquiv.symm u).ofLp.im ∈ tmbDomainReal v := by
  constructor
  · rintro ⟨hc, hq, h1, h2, h3, h4, h5⟩
    have hc' := (mem_piecewiseH1SubmoduleComplex_iff_re_im u.fst).mp hc
    have hq' := (mem_piecewiseH1SubmoduleComplex_iff_re_im u.snd).mp hq
    have htc := fun i ↦ trace_complex_re_im ⟨u.fst, hc⟩ i
    have htq := fun i ↦ trace_complex_re_im ⟨u.snd, hq⟩ i
    refine ⟨⟨hc'.1, hq'.1, ?_, ?_, ?_, ?_, ?_⟩, ⟨hc'.2, hq'.2, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have := congrArg Complex.re h1; rwa [(htc 0).2.2.1, (htc 1).1] at this
    · have := congrArg Complex.re h2; rwa [(htc 2).2.2.1, (htc 3).1] at this
    · have := congrArg Complex.re h3; simpa [(htc 0).1, (htc 3).2.2.1] using this
    · have := congrArg Complex.re h4; simpa [(htc 2).1, (htc 1).2.2.1] using this
    · intro i; have := congrArg Complex.re (h5 i); rwa [(htq i).2.2.1, (htq (i + 1)).1] at this
    · have := congrArg Complex.im h1; rwa [(htc 0).2.2.2, (htc 1).2.1] at this
    · have := congrArg Complex.im h2; rwa [(htc 2).2.2.2, (htc 3).2.1] at this
    · have := congrArg Complex.im h3; simpa [(htc 0).2.1, (htc 3).2.2.2] using this
    · have := congrArg Complex.im h4; simpa [(htc 2).2.1, (htc 1).2.2.2] using this
    · intro i; have := congrArg Complex.im (h5 i); rwa [(htq i).2.2.2, (htq (i + 1)).2.1] at this
  · rintro ⟨⟨hcre, hqre, h1r, h2r, h3r, h4r, h5r⟩, ⟨hcim, hqim, h1i, h2i, h3i, h4i, h5i⟩⟩
    have hc := (mem_piecewiseH1SubmoduleComplex_iff_re_im u.fst).mpr ⟨hcre, hcim⟩
    have hq := (mem_piecewiseH1SubmoduleComplex_iff_re_im u.snd).mpr ⟨hqre, hqim⟩
    have htc := fun i ↦ trace_complex_re_im ⟨u.fst, hc⟩ i
    have htq := fun i ↦ trace_complex_re_im ⟨u.snd, hq⟩ i
    refine ⟨hc, hq, ?_, ?_, ?_, ?_, ?_⟩
    · exact Complex.ext (by rw [(htc 0).2.2.1, (htc 1).1]; exact h1r)
        (by rw [(htc 0).2.2.2, (htc 1).2.1]; exact h1i)
    · exact Complex.ext (by rw [(htc 2).2.2.1, (htc 3).1]; exact h2r)
        (by rw [(htc 2).2.2.2, (htc 3).2.1]; exact h2i)
    · exact Complex.ext (by simpa [(htc 0).1, (htc 3).2.2.1] using h3r)
        (by simpa [(htc 0).2.1, (htc 3).2.2.2] using h3i)
    · exact Complex.ext (by simpa [(htc 2).1, (htc 1).2.2.1] using h4r)
        (by simpa [(htc 2).2.1, (htc 1).2.2.2] using h4i)
    · intro i
      exact Complex.ext (by rw [(htq i).2.2.1, (htq (i + 1)).1]; exact h5r i)
        (by rw [(htq i).2.2.2, (htq (i + 1)).2.1]; exact h5i i)

/-- Real-to-complex embedding of domains `tmbDomainReal v →ₗ[ℝ] tmbDomainComplex v`. -/
noncomputable def ofRealDomain (v : Fin 4 → ℝ) :
    tmbDomainReal v →ₗ[ℝ] tmbDomainComplex v where
  toFun u :=
    ⟨WithLp.toLp 2 (ofRealLpCLM u.val.fst, ofRealLpCLM u.val.snd),
      (mem_tmbDomainComplex_iff_re_im v _).mpr ⟨by
        have hre : (tmbComplexifyEquiv.symm (WithLp.toLp 2
            (ofRealLpCLM u.val.fst, ofRealLpCLM u.val.snd))).ofLp.re = u.val := by
          apply WithLp.ofLp_injective 2; ext1
          · simpa using reLpCLM_ofReal_add_I_smul u.val.fst 0
          · simpa using reLpCLM_ofReal_add_I_smul u.val.snd 0
        rw [hre]; exact u.2, by
        have him : (tmbComplexifyEquiv.symm (WithLp.toLp 2
            (ofRealLpCLM u.val.fst, ofRealLpCLM u.val.snd))).ofLp.im = 0 := by
          apply WithLp.ofLp_injective 2; ext1
          · simpa using imLpCLM_ofReal_add_I_smul u.val.fst 0
          · simpa using imLpCLM_ofReal_add_I_smul u.val.snd 0
        rw [him]; exact (tmbDomainReal v).zero_mem⟩⟩
  map_add' u w := Subtype.ext (WithLp.ofLp_injective 2 (by ext1 <;> simp [map_add]))
  map_smul' r u := Subtype.ext (WithLp.ofLp_injective 2 (by ext1 <;> simp [map_smul]))

@[simp]
theorem ofRealDomain_apply_coe (v : Fin 4 → ℝ) (u : tmbDomainReal v) :
    (ofRealDomain v u : TMBComplexSpace) =
      WithLp.toLp 2 (ofRealLpCLM (u : TMBRealSpace).fst, ofRealLpCLM (u : TMBRealSpace).snd) :=
  rfl

private lemma ofReal_zonePieceComplex_ae_and_deriv
    (f : piecewiseH1SubmoduleReal) (g : piecewiseH1SubmoduleComplex)
    (hfg : g.1 = ofRealLpCLM f.1) (i : Fin 4) :
    (zonePieceComplex g i =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ ((f.1 : ℝ → ℝ) x : ℂ)) ∧
    (deriv (zonePieceComplex g i) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun x ↦ (TauCeti.W1p.gradient (zonePieceReal f i) x : ℂ)) := by
  have h1 := zoneH1_real_to_complex (zoneLeft_lt_zoneRight i) (zonePieceReal f i)
  have hae_val : (g.1 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
      fun t ↦ ((TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i) (zonePieceReal f i)
        (Set.projIcc (zoneLeft i) (zoneRight i) (zoneLeft_lt_zoneRight i).le t) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
      (ofRealLpCLM_ae f.1), zonePieceReal_ae f i,
      Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value (zonePieceReal f i)), h1.2.1]
      with t p1 p2 p3 p4
    dsimp only [Opens.coe_mk] at p3
    rw [hfg, p1, ← p2]
    exact (p3.symm.trans p4)
  have heq_on := zonePieceComplex_eqOn g i h1.1 hae_val
  refine ⟨?_, ?_⟩
  · filter_upwards [(zonePieceComplex_ae g i).symm,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (ofRealLpCLM_ae f.1)]
      with x hx1 hx2
    rw [hx1, hfg, hx2]
  · filter_upwards [h1.2.2, ae_restrict_mem measurableSet_Ioo] with x hx hxi
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hxi.1 hxi.2)
      fun y hy ↦ heq_on (Set.Ioo_subset_Icc_self hy)), hx]

/-- `tmbOperatorComplex` extends `tmbOperatorReal` along `ofRealDomain`. -/
theorem tmbOperatorComplex_ofRealDomain (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) :
    tmbOperatorComplex v R P (ofRealDomain v u) = tmbComplexifyEquiv
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal (tmbOperatorReal v R P u))) := by
  have hc := fun i ↦ ofReal_zonePieceComplex_ae_and_deriv (cPieceReal u)
    (cPieceComplex (ofRealDomain v u)) rfl i
  have hq := fun i ↦ ofReal_zonePieceComplex_ae_and_deriv (qPieceReal u)
    (qPieceComplex (ofRealDomain v u)) rfl i
  have hfull : ∀ (gC : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)))
      (gR : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
      (∀ i : Fin 4, (gC : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        fun x ↦ ((gR : ℝ → ℝ) x : ℂ)) →
      gC = ofRealLpCLM gR := fun gC gR hgi ↦ by
    apply Lp.ext
    have hzones : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        x ∈ Set.Ioo (zoneLeft i) (zoneRight i) →
          (gC : ℝ → ℂ) x = (ofRealLpCLM gR : ℝ → ℂ) x := fun i ↦ by
      have hi := (hgi i).trans (Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) (ofRealLpCLM_ae gR)))
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hi
      exact ae_restrict_of_ae hi
    filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzones] with x ⟨i, hi⟩ hx
    exact hx i hi
  let uC : (tmbOperatorComplex v R P).domain := ofRealDomain v u
  have h1 : (tmbOperatorComplex v R P uC).fst =
      ofRealLpCLM (tmbOperatorReal v R P u).fst := by
    refine hfull _ (tmbOperatorReal v R P u).fst fun i ↦ ?_
    filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P uC i,
      tmbOperatorReal_apply_fst_ae_zone v R P u i, (hc i).1, (hq i).1, (hc i).2]
      with x pC pR pc pq pd
    rw [pC, pR, pd, pc, pq]; push_cast; rfl
  have h2 : (tmbOperatorComplex v R P uC).snd =
      ofRealLpCLM (tmbOperatorReal v R P u).snd := by
    refine hfull _ (tmbOperatorReal v R P u).snd fun i ↦ ?_
    filter_upwards [tmbOperatorComplex_apply_snd_ae_zone v R P uC i,
      tmbOperatorReal_apply_snd_ae_zone v R P u i, (hc i).1, (hq i).1, (hq i).2]
      with x pC pR pc pq pd
    rw [pC, pR, pd, pc, pq]; push_cast; rfl
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · exact h1.trans
      (by simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im])
  · exact h2.trans
      (by simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im])

/-- Complex domain `D(A)` is dense in `TMBComplexSpace`. -/
theorem dense_tmbDomainComplex (v : Fin 4 → ℝ) (R P : ℝ) :
    Dense ((tmbOperatorComplex v R P).domain : Set TMBComplexSpace) := by
  have him : (tmbComplexifyEquiv.symm ⁻¹' (Submodule.complexifyL2 (tmbDomainReal v) :
      Set (WithLp 2 (TauCeti.Complexification TMBRealSpace)))) =
      (tmbDomainComplex v : Set TMBComplexSpace) := by
    ext u
    simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_complexifyL2,
      mem_tmbDomainComplex_iff_re_im]
  have hd : Dense (Submodule.complexifyL2 (tmbDomainReal v) :
      Set (WithLp 2 (TauCeti.Complexification TMBRealSpace))) :=
    (Submodule.dense_complexifyL2_iff (tmbDomainReal v)).mpr (dense_tmbDomainReal_submodule v)
  rw [tmbOperatorComplex_domain, ← him]
  exact tmbComplexifyEquiv.symm.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr hd

/-- Equivalence between the piecewise `H¹` periodic continuity conditions on `q` and global
`H¹(-2, 2; ℂ)` regularity with `q(-2) = q(2)`. -/
theorem mem_qBoundaryComplex_iff_global_H1
    (q : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    (∃ hq : q ∈ piecewiseH1SubmoduleComplex,
      ∀ i : Fin 4, traceRightComplex ⟨q, hq⟩ i = traceLeftComplex ⟨q, hq⟩ (i + 1)) ↔
    ∃ Q : ℝ → ℂ, TauCeti.IsInH1Interval (-2) 2 Q ∧ Q (-2) = Q 2 ∧
      (q : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] Q := by
  have h2 : (-2 : ℝ) < 2 := by norm_num
  constructor
  · rintro ⟨hq, hmatch⟩
    have hq_ri := (mem_piecewiseH1SubmoduleComplex_iff_re_im q).mp hq
    have htq := fun i ↦ trace_complex_re_im ⟨q, hq⟩ i
    obtain ⟨Qre, hQre_val, hQre_per⟩ := (mem_qBoundaryReal_iff_global_H1 (reLpCLM q)).mp
      ⟨hq_ri.1, fun i ↦ by
        have := congrArg Complex.re (hmatch i); rwa [(htq i).2.2.1, (htq (i + 1)).1] at this⟩
    obtain ⟨Qim, hQim_val, hQim_per⟩ := (mem_qBoundaryReal_iff_global_H1 (imLpCLM q)).mp
      ⟨hq_ri.2, fun i ↦ by
        have := congrArg Complex.im (hmatch i); rwa [(htq i).2.2.2, (htq (i + 1)).2.1] at this⟩
    have h1 := zoneH1_real_to_complex h2 Qre
    have h2' := zoneH1_real_to_complex h2 Qim
    refine ⟨_, h1.1.add (h2'.1.const_smul Complex.I), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Set.projIcc_of_mem h2.le (Set.left_mem_Icc.mpr h2.le),
        Set.projIcc_of_mem h2.le (Set.right_mem_Icc.mpr h2.le)]
      have hre_eq : TauCeti.W1p.intervalRepresentativeL h2 Qre ⟨-2, Set.left_mem_Icc.mpr h2.le⟩ =
          TauCeti.W1p.intervalRepresentativeL h2 Qre ⟨2, Set.right_mem_Icc.mpr h2.le⟩ := by
        simpa [TauCeti.W1p.intervalTraceL_apply] using hQre_per
      have him_eq : TauCeti.W1p.intervalRepresentativeL h2 Qim ⟨-2, Set.left_mem_Icc.mpr h2.le⟩ =
          TauCeti.W1p.intervalRepresentativeL h2 Qim ⟨2, Set.right_mem_Icc.mpr h2.le⟩ := by
        simpa [TauCeti.W1p.intervalTraceL_apply] using hQim_per
      rw [hre_eq, him_eq]
    · filter_upwards [h1.2.1, h2'.2.1,
        Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value Qre),
        Complex.ofRealCLM.coeFn_compLpL (TauCeti.W1p.value Qim),
        reLpCLM_ae q, imLpCLM_ae q] with t p1 p2 q1 q2 hr hi
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [Opens.coe_mk] at q1 q2
      rw [← p1, ← p2, q1, q2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
        hQre_val, hQim_val, hr, hi, mul_comm]
      exact (Complex.re_add_im (q t)).symm
  · rintro ⟨Q, hQ, hQper, hqQ⟩
    have hQi : ∀ j : Fin 4, TauCeti.IsInH1Interval (zoneLeft j) (zoneRight j) Q := fun j ↦
      TauCeti.isInH1Interval_of_integral_eq_sub
        (hQ.continuousOn.mono (Set.Icc_subset_Icc (zoneLeft_ge_neg_two j) (zoneRight_le_two j)))
        (hQ.memLp_deriv.mono_measure (Measure.restrict_mono (Ioo_zone_subset_Ioo j) le_rfl))
        (fun t ht ↦ hQ.integral_deriv_eq_sub
          ⟨zoneLeft_ge_neg_two j, (zoneLeft_lt_zoneRight j).le.trans (zoneRight_le_two j)⟩
          (Set.Ioo_subset_Icc_self (Ioo_zone_subset_Ioo j ht)))
    have hq : q ∈ piecewiseH1SubmoduleComplex :=
      mem_piecewiseH1SubmoduleComplex_iff.mpr fun j ↦
        ⟨Q, hQi j, ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo j) hqQ⟩
    refine ⟨hq, fun i ↦ ?_⟩
    rw [traceRightComplex_eq_of_isInH1 ⟨q, hq⟩ i (hQi i)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hqQ),
      traceLeftComplex_eq_of_isInH1 ⟨q, hq⟩ (i + 1) (hQi (i + 1))
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo (i + 1)) hqQ)]
    fin_cases i <;> simp [hQper.symm]

end Papers.arxiv_2605_15973
