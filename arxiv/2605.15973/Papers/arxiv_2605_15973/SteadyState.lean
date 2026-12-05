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

public import Papers.arxiv_2605_15973.MainTheorem

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Positivity

/-!
# Inhomogeneous Steady State, Perturbation Decay, and Omeprazole Case Study

Bijectivity of `tmbOperatorReal v R P` in the strictly port-dissipative regime (`0 ∉ σ(A)`),
existence and uniqueness of the stationary solution `(c_ss, q_ss)` of the inhomogeneous TMB system
`\eqref{eqn0t}`–`\eqref{bcn0t}` with feed inflow `f₀` at `x = 0`, reduction of perturbations
`u(t) - u_ss` to the homogeneous contraction semigroup with optimal exponential decay rate `λ₀`,
and joint realization of the complete analytical program on the omeprazole enantiomer separation
case study (`arXiv:2605.15973`, Sections 1.1, 1.2, and 7).

## Main declarations

* `bijective_tmbOperatorReal`: bijectivity of `tmbOperatorReal v R P` under
  `IsAnyStrictDissipative v`.
* `IsInhomogeneousSteadyState`, `existsUnique_inhomogeneousSteadyState`: stationary solutions of
  `\eqref{eqn0t}`–`\eqref{bcn0t}` with inflow `f₀` and their existence and uniqueness.
* `inhomogeneous_perturbation_decay`: exponential convergence `u(t) - u_ss → 0` at rate `e^{t λ₀}`
  for bounded initial data.
* `caseStudy_complete_program`: Section 7 omeprazole enantiomer separation case study (`f₀ = 1`).

## Source correspondence

* Section 1.1 (`\eqref{eqn0t}`–`\eqref{bcn0t}`, lines 171–206) & Remark on line 266:
  `bijective_tmbOperatorReal`, `IsInhomogeneousSteadyState`,
  `existsUnique_inhomogeneousSteadyState`, `inhomogeneous_perturbation_decay`.
* Section 7 (`\label{case}`, lines 1448–1500): `caseStudy_complete_program`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-- In the strictly port-dissipative regime `IsAnyStrictDissipative v`, the TMB operator
`tmbOperatorReal v R P : D(A) → TMBRealSpace` is bijective (`0 ∉ σ(A)`). -/
theorem bijective_tmbOperatorReal {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v) :
    Function.Bijective (tmbOperatorReal v R P) := by
  have hv := hsd.isNonStrictDissipative
  constructor
  · intro u₁ u₂ heq
    by_contra hne
    have hdiff_ne : ((u₁ - u₂ : (tmbOperatorReal v R P).domain) : TMBRealSpace) ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
    have h0_eig : tmbOperatorReal v R P (u₁ - u₂) =
        (0 : ℝ) • ((u₁ - u₂ : (tmbOperatorReal v R P).domain) : TMBRealSpace) := by
      rw [LinearPMap.map_sub, heq, sub_self, zero_smul]
    exact lt_irrefl (0 : ℝ) (real_eigenvalue_lt_zero hv_pos hR hsd hdiff_ne h0_eig)
  · intro rhs
    obtain ⟨lam₀, _, _, _, _, _, hlam₀_neg, hres, _⟩ := exists_dominant_eigenpair hv_pos hR hP hsd
    let R1 := LinearPMap.resolvent (tmbOperatorReal v R P) 1
    have hgr_lt : gelfandRadius R1 < 1 := by
      rw [hres 1 zero_lt_one]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    obtain ⟨B, _, hRB, _⟩ := ContinuousLinearMap.exists_positive_resolvent_of_gelfandRadius_lt
      isTotalCone_tmbNonnegCone.isProperConvexCone
      (mapsTo_resolvent_tmbNonnegCone hv_pos hR hP hv zero_lt_one) hgr_lt
    have hmem := mem_resolventSet_tmbOperatorReal (P := P) hv_pos hR hv zero_lt_one
    let y : TMBRealSpace := -B (R1 rhs)
    have h1y : y - R1 y = -R1 rhs := by
      dsimp only [y]
      have happ := congrArg (fun L : TMBRealSpace →L[ℝ] TMBRealSpace ↦ L (R1 rhs)) hRB
      rw [one_smul] at happ
      change (1 - R1) (B (R1 rhs)) = R1 rhs at happ
      have hneg : ((1 : TMBRealSpace →L[ℝ] TMBRealSpace) - R1) (-B (R1 rhs)) = -R1 rhs := by
        rw [map_neg, happ]
      exact hneg
    have hy_eq : y = R1 (y - rhs) := by
      rw [map_sub]
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at h1y; abel_nf at h1y ⊢; exact h1y)
    let u : (tmbOperatorReal v R P).domain :=
      ⟨R1 (y - rhs), LinearPMap.resolvent_mem_domain hmem _⟩
    refine ⟨u, ?_⟩
    have hsol := LinearPMap.smul_sub_apply_resolvent hmem (y - rhs)
    change (1 : ℝ) • (u : TMBRealSpace) - tmbOperatorReal v R P u = y - rhs at hsol
    have hu_y : (u : TMBRealSpace) = y := hy_eq.symm
    rw [one_smul, hu_y] at hsol
    have h0 : (y - rhs) - (y - tmbOperatorReal v R P u) = 0 := by rw [hsol, sub_self]
    rw [sub_sub_sub_cancel_left] at h0
    exact sub_eq_zero.mp h0

/-- Stationary solution `(c_ss, q_ss) ∈ TMBRealSpace` of the dimensionless TMB system
`\eqref{eqn0t}`–`\eqref{bcn0t}` with dimensionless feed inflow `f₀` at `x = 0`. -/
def IsInhomogeneousSteadyState (v : Fin 4 → ℝ) (R P f₀ : ℝ) (u_ss : TMBRealSpace) : Prop :=
  ∃ (hc : u_ss.fst ∈ piecewiseH1SubmoduleReal) (hq : u_ss.snd ∈ piecewiseH1SubmoduleReal),
    traceRightReal ⟨u_ss.fst, hc⟩ 0 = traceLeftReal ⟨u_ss.fst, hc⟩ 1 ∧
    traceRightReal ⟨u_ss.fst, hc⟩ 2 = traceLeftReal ⟨u_ss.fst, hc⟩ 3 ∧
    v 0 * traceLeftReal ⟨u_ss.fst, hc⟩ 0 = v 3 * traceRightReal ⟨u_ss.fst, hc⟩ 3 ∧
    f₀ + v 1 * traceRightReal ⟨u_ss.fst, hc⟩ 1 = v 2 * traceLeftReal ⟨u_ss.fst, hc⟩ 2 ∧
    (∀ i : Fin 4, traceRightReal ⟨u_ss.snd, hq⟩ i = traceLeftReal ⟨u_ss.snd, hq⟩ (i + 1)) ∧
    glueZoneLp ℝ (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.fst, hc⟩ i)) -
      (R * P ^ 2) • u_ss.fst + (R * P) • u_ss.snd = 0 ∧
    glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.snd, hq⟩ i)) +
      (R * P) • u_ss.fst - R • u_ss.snd = 0

theorem isInhomogeneousSteadyState_def (v : Fin 4 → ℝ) (R P f₀ : ℝ) (u_ss : TMBRealSpace) :
    IsInhomogeneousSteadyState v R P f₀ u_ss =
      (∃ (hc : u_ss.fst ∈ piecewiseH1SubmoduleReal) (hq : u_ss.snd ∈ piecewiseH1SubmoduleReal),
        traceRightReal ⟨u_ss.fst, hc⟩ 0 = traceLeftReal ⟨u_ss.fst, hc⟩ 1 ∧
        traceRightReal ⟨u_ss.fst, hc⟩ 2 = traceLeftReal ⟨u_ss.fst, hc⟩ 3 ∧
        v 0 * traceLeftReal ⟨u_ss.fst, hc⟩ 0 = v 3 * traceRightReal ⟨u_ss.fst, hc⟩ 3 ∧
        f₀ + v 1 * traceRightReal ⟨u_ss.fst, hc⟩ 1 = v 2 * traceLeftReal ⟨u_ss.fst, hc⟩ 2 ∧
        (∀ i : Fin 4, traceRightReal ⟨u_ss.snd, hq⟩ i = traceLeftReal ⟨u_ss.snd, hq⟩ (i + 1)) ∧
        glueZoneLp ℝ (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.fst, hc⟩ i)) -
          (R * P ^ 2) • u_ss.fst + (R * P) • u_ss.snd = 0 ∧
        glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.snd, hq⟩ i)) +
          (R * P) • u_ss.fst - R • u_ss.snd = 0) := rfl

@[simp, grind =]
theorem isInhomogeneousSteadyState_iff {v : Fin 4 → ℝ} {R P f₀ : ℝ} {u_ss : TMBRealSpace} :
    IsInhomogeneousSteadyState v R P f₀ u_ss ↔
      ∃ (hc : u_ss.fst ∈ piecewiseH1SubmoduleReal) (hq : u_ss.snd ∈ piecewiseH1SubmoduleReal),
        traceRightReal ⟨u_ss.fst, hc⟩ 0 = traceLeftReal ⟨u_ss.fst, hc⟩ 1 ∧
        traceRightReal ⟨u_ss.fst, hc⟩ 2 = traceLeftReal ⟨u_ss.fst, hc⟩ 3 ∧
        v 0 * traceLeftReal ⟨u_ss.fst, hc⟩ 0 = v 3 * traceRightReal ⟨u_ss.fst, hc⟩ 3 ∧
        f₀ + v 1 * traceRightReal ⟨u_ss.fst, hc⟩ 1 = v 2 * traceLeftReal ⟨u_ss.fst, hc⟩ 2 ∧
        (∀ i : Fin 4, traceRightReal ⟨u_ss.snd, hq⟩ i = traceLeftReal ⟨u_ss.snd, hq⟩ (i + 1)) ∧
        glueZoneLp ℝ (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.fst, hc⟩ i)) -
          (R * P ^ 2) • u_ss.fst + (R * P) • u_ss.snd = 0 ∧
        glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.snd, hq⟩ i)) +
          (R * P) • u_ss.fst - R • u_ss.snd = 0 := Iff.rfl

/-- **Existence and uniqueness of the inhomogeneous steady state**
(`\eqref{eqn0t}`–`\eqref{bcn0t}`): in the strictly port-dissipative regime
`IsAnyStrictDissipative v`, for every feed inflow `f₀ : ℝ` there exists a unique steady state
`u_ss : TMBRealSpace` of `\eqref{eqn0t}`–`\eqref{bcn0t}` (with `u_ss ≠ 0` whenever `f₀ ≠ 0`). -/
theorem existsUnique_inhomogeneousSteadyState {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v)
    (f₀ : ℝ) :
    (∃! u_ss : TMBRealSpace, IsInhomogeneousSteadyState v R P f₀ u_ss) ∧
    ∀ u_ss : TMBRealSpace, IsInhomogeneousSteadyState v R P f₀ u_ss → f₀ ≠ 0 → u_ss ≠ 0 := by
  have hbij := bijective_tmbOperatorReal hv_pos hR hP hsd
  let z : Fin 4 → ℝ × ℝ := fun i ↦ if i = 2 then (f₀ / v 2, 0) else (0, 0)
  let c_lift : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
    glueZoneLp ℝ (fun j ↦ TauCeti.W1p.value
      (TauCeti.W1p.intervalLiftL (zoneLeft j) (zoneRight j) (z j) : ZoneH1Real j))
  have hc_lift : c_lift ∈ piecewiseH1SubmoduleReal := glueZoneLp_mem_piecewiseH1SubmoduleReal _
  let u_lift : TMBRealSpace := WithLp.toLp 2 (c_lift, 0)
  let rhs_lift : TMBRealSpace := WithLp.toLp 2
    (glueZoneLp ℝ (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨c_lift, hc_lift⟩ i)) -
      (R * P ^ 2) • c_lift,
     (R * P) • c_lift)
  obtain ⟨w, hw_eq⟩ := hbij.2 (-rhs_lift)
  let u_ss : TMBRealSpace := u_lift + (w : TMBRealSpace)
  have hu_ss : IsInhomogeneousSteadyState v R P f₀ u_ss := by
    obtain ⟨hcw, hqw, k1, k2, k3, k4, k5⟩ := mem_tmbDomainReal_iff.mp w.2
    have hcs : u_ss.fst ∈ piecewiseH1SubmoduleReal :=
      piecewiseH1SubmoduleReal.add_mem hc_lift hcw
    have hqs : u_ss.snd ∈ piecewiseH1SubmoduleReal := by
      change (0 + (w : TMBRealSpace).snd) ∈ piecewiseH1SubmoduleReal
      rw [zero_add]; exact hqw
    have htrL : ∀ i : Fin 4, traceLeftReal ⟨c_lift, hc_lift⟩ i = (z i).1 :=
      traceLeftReal_intervalLiftL z
    have htrR : ∀ i : Fin 4, traceRightReal ⟨c_lift, hc_lift⟩ i = (z i).2 :=
      traceRightReal_intervalLiftL z
    have hcf_eq : (⟨u_ss.fst, hcs⟩ : piecewiseH1SubmoduleReal) =
        ⟨c_lift, hc_lift⟩ + ⟨(w : TMBRealSpace).fst, hcw⟩ := rfl
    have hqf_eq : (⟨u_ss.snd, hqs⟩ : piecewiseH1SubmoduleReal) =
        ⟨(w : TMBRealSpace).snd, hqw⟩ := Subtype.ext (zero_add _)
    refine ⟨hcs, hqs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcf_eq, traceRightReal_add, traceLeftReal_add, htrR 0, htrL 1, k1]
      simp [z]
    · rw [hcf_eq, traceRightReal_add, traceLeftReal_add, htrR 2, htrL 3, k2]
      simp [z]
    · rw [hcf_eq, traceLeftReal_add, traceRightReal_add, htrL 0, htrR 3]
      simp only [z, show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte,
        show (3 : Fin 4) ≠ 2 by decide, zero_add]
      exact k3
    · rw [hcf_eq, traceRightReal_add, traceLeftReal_add, htrR 1, htrL 2]
      simp only [z, Fin.isValue, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, zero_add]
      have hv2 : v 2 * (f₀ / v 2) = f₀ := mul_div_cancel₀ f₀ (hv_pos 2).ne'
      linarith [k4, hv2]
    · intro i; rw [hqf_eq]; exact k5 i
    · let wR : tmbDomainReal v := w
      have hw1 := congrArg WithLp.fst hw_eq
      rw [tmbOperatorReal_apply_fst] at hw1
      set GL_c := glueZoneLp ℝ
        (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨c_lift, hc_lift⟩ i))
      set GL_w := glueZoneLp ℝ
        (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal wR) i))
      have hg : glueZoneLp ℝ
          (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.fst, hcs⟩ i)) =
          GL_c + GL_w := by
        dsimp only [GL_c, GL_w]
        rw [← map_add]; congr 1; ext1 i
        rw [hcf_eq, zonePieceReal_add, TauCeti.W1p.gradient_add, smul_add]; rfl
      change _ - (R * P ^ 2) • (c_lift + (w : TMBRealSpace).fst) +
        (R * P) • (0 + (w : TMBRealSpace).snd) = 0
      rw [hg, zero_add, smul_add]
      have hw1' : GL_w - (R * P ^ 2) • (w : TMBRealSpace).fst +
          (R * P) • (w : TMBRealSpace).snd = -(GL_c - (R * P ^ 2) • c_lift) := hw1
      have hsplit : (GL_c + GL_w) -
          ((R * P ^ 2) • c_lift + (R * P ^ 2) • (w : TMBRealSpace).fst) +
          (R * P) • (w : TMBRealSpace).snd =
          (GL_c - (R * P ^ 2) • c_lift) +
            (GL_w - (R * P ^ 2) • (w : TMBRealSpace).fst +
              (R * P) • (w : TMBRealSpace).snd) := by abel
      rw [hsplit, hw1', add_neg_cancel]
    · let wR : tmbDomainReal v := w
      have hw2 := congrArg WithLp.snd hw_eq
      rw [tmbOperatorReal_apply_snd] at hw2
      set GL_q := glueZoneLp ℝ
        (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal wR) i))
      have hg : glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨u_ss.snd, hqs⟩ i)) =
          GL_q := by
        dsimp only [GL_q]; congr 1; ext1 i; rw [hqf_eq]; rfl
      change _ + (R * P) • (c_lift + (w : TMBRealSpace).fst) - R • (0 + (w : TMBRealSpace).snd) = 0
      rw [hg, zero_add, smul_add]
      have hw2' : GL_q + (R * P) • (w : TMBRealSpace).fst - R • (w : TMBRealSpace).snd =
          -((R * P) • c_lift) := hw2
      have hsplit : GL_q + ((R * P) • c_lift + (R * P) • (w : TMBRealSpace).fst) -
          R • (w : TMBRealSpace).snd =
          (R * P) • c_lift +
            (GL_q + (R * P) • (w : TMBRealSpace).fst - R • (w : TMBRealSpace).snd) := by abel
      rw [hsplit, hw2', add_neg_cancel]
  have huniq : ∀ u₁ u₂ : TMBRealSpace,
      IsInhomogeneousSteadyState v R P f₀ u₁ → IsInhomogeneousSteadyState v R P f₀ u₂ →
      u₁ = u₂ := by
    rintro u₁ u₂ ⟨hc1, hq1, a1, a2, a3, a4, a5, eq1_1, eq2_1⟩
      ⟨hc2, hq2, b1, b2, b3, b4, b5, eq1_2, eq2_2⟩
    let d := u₁ - u₂
    have hcd : d.fst ∈ piecewiseH1SubmoduleReal := piecewiseH1SubmoduleReal.sub_mem hc1 hc2
    have hqd : d.snd ∈ piecewiseH1SubmoduleReal := piecewiseH1SubmoduleReal.sub_mem hq1 hq2
    have hcf : (⟨d.fst, hcd⟩ : piecewiseH1SubmoduleReal) = ⟨u₁.fst, hc1⟩ - ⟨u₂.fst, hc2⟩ := rfl
    have hqf : (⟨d.snd, hqd⟩ : piecewiseH1SubmoduleReal) = ⟨u₁.snd, hq1⟩ - ⟨u₂.snd, hq2⟩ := rfl
    have hd_dom : d ∈ (tmbOperatorReal v R P).domain := by
      rw [tmbOperatorReal_domain, mem_tmbDomainReal_iff]
      refine ⟨hcd, hqd, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcf, traceRightReal_sub, traceLeftReal_sub, a1, b1]
      · rw [hcf, traceRightReal_sub, traceLeftReal_sub, a2, b2]
      · rw [hcf, traceLeftReal_sub, traceRightReal_sub]; linarith
      · rw [hcf, traceLeftReal_sub, traceRightReal_sub]; linarith
      · intro i; rw [hqf, traceRightReal_sub, traceLeftReal_sub, a5 i, b5 i]
    have hAd : tmbOperatorReal v R P ⟨d, hd_dom⟩ = 0 := by
      let dR : tmbDomainReal v := ⟨d, hd_dom⟩
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (tmbOperatorReal v R P ⟨d, hd_dom⟩).fst = 0
        rw [tmbOperatorReal_apply_fst]
        set GL1 := glueZoneLp ℝ
          (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨u₁.fst, hc1⟩ i))
        set GL2 := glueZoneLp ℝ
          (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨u₂.fst, hc2⟩ i))
        have hg : glueZoneLp ℝ
            (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal dR) i)) =
            GL1 - GL2 := by
          dsimp only [GL1, GL2]
          rw [← map_sub]; congr 1; ext1 i
          change (-v i) • TauCeti.W1p.gradient (zonePieceReal ⟨d.fst, hcd⟩ i) = _
          rw [hcf, zonePieceReal_sub, TauCeti.W1p.gradient_sub, smul_sub]; rfl
        change glueZoneLp ℝ
            (fun i ↦ (-v i) • TauCeti.W1p.gradient (zonePieceReal (cPieceReal dR) i)) -
            (R * P ^ 2) • (u₁.fst - u₂.fst) + (R * P) • (u₁.snd - u₂.snd) = 0
        rw [hg, smul_sub, smul_sub]
        have hsplit : (GL1 - GL2) - ((R * P ^ 2) • u₁.fst - (R * P ^ 2) • u₂.fst) +
            ((R * P) • u₁.snd - (R * P) • u₂.snd) =
            (GL1 - (R * P ^ 2) • u₁.fst + (R * P) • u₁.snd) -
              (GL2 - (R * P ^ 2) • u₂.fst + (R * P) • u₂.snd) := by abel
        rw [hsplit, eq1_1, eq1_2, sub_zero]
      · change (tmbOperatorReal v R P ⟨d, hd_dom⟩).snd = 0
        rw [tmbOperatorReal_apply_snd]
        set GL1 := glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨u₁.snd, hq1⟩ i))
        set GL2 := glueZoneLp ℝ (fun i ↦ TauCeti.W1p.gradient (zonePieceReal ⟨u₂.snd, hq2⟩ i))
        have hg : glueZoneLp ℝ
            (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal dR) i)) = GL1 - GL2 := by
          dsimp only [GL1, GL2]
          rw [← map_sub]; congr 1; ext1 i
          change TauCeti.W1p.gradient (zonePieceReal ⟨d.snd, hqd⟩ i) = _
          rw [hqf, zonePieceReal_sub, TauCeti.W1p.gradient_sub]; rfl
        change glueZoneLp ℝ
            (fun i ↦ TauCeti.W1p.gradient (zonePieceReal (qPieceReal dR) i)) +
            (R * P) • (u₁.fst - u₂.fst) - R • (u₁.snd - u₂.snd) = 0
        rw [hg, smul_sub, smul_sub]
        have hsplit : (GL1 - GL2) + ((R * P) • u₁.fst - (R * P) • u₂.fst) -
            (R • u₁.snd - R • u₂.snd) =
            (GL1 + (R * P) • u₁.fst - R • u₁.snd) -
              (GL2 + (R * P) • u₂.fst - R • u₂.snd) := by abel
        rw [hsplit, eq2_1, eq2_2, sub_zero]
    have hd0 : (⟨d, hd_dom⟩ : (tmbOperatorReal v R P).domain) = 0 :=
      hbij.1 (hAd.trans (LinearPMap.map_zero _).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hd0)
  refine ⟨⟨u_ss, hu_ss, fun y hy ↦ huniq y u_ss hy hu_ss⟩, fun y hy hf₀ hy0 ↦ hf₀ ?_⟩
  subst hy0
  obtain ⟨hc0, _, _, _, _, hf_eq, _, _, _⟩ := hy
  have hc_zero : (⟨(0 : TMBRealSpace).fst, hc0⟩ : piecewiseH1SubmoduleReal) = 0 := Subtype.ext rfl
  rw [hc_zero, traceRightReal_zero, traceLeftReal_zero, mul_zero, mul_zero, add_zero] at hf_eq
  exact hf_eq

/-- **Perturbation reduction and exponential convergence to the inhomogeneous steady state
(`MenachoPellicerSolaM_submission.tex`, lines 203–206 & 266)**: if `u_ss` is the steady state for
inflow `f₀` and `u : ℝ → TMBRealSpace` is any trajectory whose perturbation `t ↦ u t - u_ss` is a
mild solution of the homogeneous problem `w' = A w`, then for every `t : ℝ≥0`,
`u t - u_ss = e^{tA}(u 0 - u_ss)` and when `u 0` is a.e. bounded, `u t - u_ss` converges to `0` at
the dominant exponential rate `e^{t λ₀}`. -/
theorem inhomogeneous_perturbation_decay {v : Fin 4 → ℝ} {R P f₀ : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hP : 0 < P) (hsd : IsAnyStrictDissipative v)
    {u_ss : TMBRealSpace} (hss : IsInhomogeneousSteadyState v R P f₀ u_ss)
    {u : ℝ → TMBRealSpace}
    (hmild : TauCeti.Semigroups.IsMildSolution (tmbOperatorReal v R P) (u 0 - u_ss)
      (fun t ↦ u t - u_ss))
    (hu0_bdd : MemLp (u 0).fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp (u 0).snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2))) :
    ∃ (lam₀ : ℝ) (u₀ : (tmbOperatorReal v R P).domain) (K : ℝ),
      IsDominantEigenvalue v R P lam₀ ∧
      -M₀ v R P ≤ lam₀ ∧ lam₀ < 0 ∧ 0 < K ∧
      (∀ t : ℝ≥0,
        u (t : ℝ) - u_ss =
          tmbSemigroup v R P hv_pos hR hsd.isNonStrictDissipative t (u 0 - u_ss)) ∧
      ∀ t : ℝ≥0,
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
          |(u (t : ℝ)).fst x - u_ss.fst x| ≤
            K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).fst x|) ∧
        (∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
          |(u (t : ℝ)).snd x - u_ss.snd x| ≤
            K * Real.exp ((t : ℝ) * lam₀) * |(u₀ : TMBRealSpace).snd x|) := by
  have hv := hsd.isNonStrictDissipative
  obtain ⟨_, _, lam₀, u₀, hdom, _, _, _, hM0le, hneg, _, hcone, _, heig, _, hmin⟩ :=
    large_time_behavior_part_i hv_pos hR hP hsd
  have hss_bdd : MemLp u_ss.fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp u_ss.snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
    ⟨memLp_top_of_piecewiseH1SubmoduleReal hss.1,
     memLp_top_of_piecewiseH1SubmoduleReal hss.2.1⟩
  have hdiff_bdd : MemLp (u 0 - u_ss).fst ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) ∧
      MemLp (u 0 - u_ss).snd ∞ (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := by
    obtain ⟨B₁, h1a, h1b⟩ := (memLp_top_pair_iff_exists_ae_abs_le (u 0)).mp hu0_bdd
    obtain ⟨B₂, h2a, h2b⟩ := (memLp_top_pair_iff_exists_ae_abs_le u_ss).mp hss_bdd
    refine (memLp_top_pair_iff_exists_ae_abs_le (u 0 - u_ss)).mpr ⟨B₁ + B₂, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_sub (u 0).fst u_ss.fst, h1a, h2a] with x hx b1 b2
      change |((u 0).fst - u_ss.fst) x| ≤ B₁ + B₂
      rw [hx, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add b1 b2)
    · filter_upwards [Lp.coeFn_sub (u 0).snd u_ss.snd, h1b, h2b] with x hx b1 b2
      change |((u 0).snd - u_ss.snd) x| ≤ B₁ + B₂
      rw [hx, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add b1 b2)
  obtain ⟨_, _, _, K, hK_pos, hK_bd⟩ :=
    large_time_behavior_part_ii hv_pos hR hP hv hcone heig hmin hdiff_bdd
  have horb : ∀ t : ℝ≥0, u (t : ℝ) - u_ss = tmbSemigroup v R P hv_pos hR hv t (u 0 - u_ss) := by
    intro t
    have h := eq_tmbSemigroup_of_isMildSolution hv_pos hR hv hmild t.coe_nonneg
    rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe] at h
  refine ⟨lam₀, u₀, K, hdom, hM0le, hneg, hK_pos, horb, fun t ↦ ?_⟩
  have hf_eq : (tmbSemigroup v R P hv_pos hR hv t (u 0 - u_ss)).fst =
      (u (t : ℝ)).fst - u_ss.fst := (congrArg WithLp.fst (horb t)).symm
  have hs_eq : (tmbSemigroup v R P hv_pos hR hv t (u 0 - u_ss)).snd =
      (u (t : ℝ)).snd - u_ss.snd := (congrArg WithLp.snd (horb t)).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub (u (t : ℝ)).fst u_ss.fst, (hK_bd t).1] with x hx hb
    rw [hf_eq, hx, Pi.sub_apply] at hb
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
  · filter_upwards [Lp.coeFn_sub (u (t : ℝ)).snd u_ss.snd, (hK_bd t).2] with x hx hb
    rw [hs_eq, hx, Pi.sub_apply] at hb
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2⟩

/-- **Section 7 Case Study (`\label{case}`, omeprazole enantiomer separation)**: joint realization
of the complete analytical program on the realistic physical parameters
`v = (1.53, 1.12, 1.43, 1.02)` (`caseStudyV`), `R = 18` (`caseStudyR`), `P = 1.03` (`caseStudyP`),
and inflow `f₀ = 1` — strict port dissipativity, unique nonzero steady state for `f₀ = 1`, unique
dominant eigenvalue `λ₀` with `-caseStudyR < -M₀ < λ₀ < 0` solving `charDeltaReal = 0`, strictly
positive dominant eigenfunction `(c₀, q₀)`, and optimal exponential decay rate `λ₀`. -/
theorem caseStudy_complete_program :
    (∀ i, 0 < caseStudyV i) ∧
    0 < caseStudyR ∧
    0 < caseStudyP ∧
    IsStrictDissipative caseStudyV ∧
    (∃! u_ss : TMBRealSpace,
      IsInhomogeneousSteadyState caseStudyV caseStudyR caseStudyP 1 u_ss) ∧
    (∀ u_ss : TMBRealSpace,
      IsInhomogeneousSteadyState caseStudyV caseStudyR caseStudyP 1 u_ss → u_ss ≠ 0) ∧
    ∃ (lam₀ : ℝ) (u₀ : (tmbOperatorReal caseStudyV caseStudyR caseStudyP).domain),
      IsDominantEigenvalue caseStudyV caseStudyR caseStudyP lam₀ ∧
      IsGreatest {μ : ℝ | charDeltaReal caseStudyV caseStudyR caseStudyP μ = 0} lam₀ ∧
      -caseStudyR < -M₀ caseStudyV caseStudyR caseStudyP ∧
      -M₀ caseStudyV caseStudyR caseStudyP < lam₀ ∧
      lam₀ < 0 ∧
      (u₀ : TMBRealSpace) ≠ 0 ∧
      tmbOperatorReal caseStudyV caseStudyR caseStudyP u₀ = lam₀ • (u₀ : TMBRealSpace) ∧
      (let uR : tmbDomainReal caseStudyV := u₀
       ∀ (i : Fin 4) (y : Set.Icc (zoneLeft i) (zoneRight i)),
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (cPieceReal uR) i) y ∧
         0 < TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i)
               (zonePieceReal (qPieceReal uR) i) y) := by
  obtain ⟨hss_uniq, hss_nz⟩ := existsUnique_inhomogeneousSteadyState caseStudyV_pos caseStudyR_pos
    caseStudyP_pos isAnyStrictDissipative_caseStudyV 1
  obtain ⟨lam₀, u₀, _, hchar, hRM0, hM0lt, hneg, _, hdom, _, hne, heig, hpos, _⟩ :=
    exists_dominant_eigenpair caseStudyV_pos caseStudyR_pos caseStudyP_pos
      isAnyStrictDissipative_caseStudyV
  exact ⟨caseStudyV_pos, caseStudyR_pos, caseStudyP_pos, isStrictDissipative_caseStudyV,
    hss_uniq, fun u_ss hss ↦ hss_nz u_ss hss one_ne_zero,
    lam₀, u₀, ⟨⟨u₀, hne, heig⟩, hdom⟩, hchar, hRM0, hM0lt, hneg, hne, heig, hpos⟩

end Papers.arxiv_2605_15973
