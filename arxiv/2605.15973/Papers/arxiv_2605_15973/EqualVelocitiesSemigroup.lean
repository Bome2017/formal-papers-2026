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

public import Papers.arxiv_2605_15973.Characteristic
public import Papers.arxiv_2605_15973.EqualVelocitiesProperties
public import Papers.arxiv_2605_15973.Semigroup

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Sequences

/-!
# Equal-Velocity Domain, Mass Conservation, Semigroup Non-Compactness, and Splitting Step

Global `4`-periodic `H¹(-2, 2)` domain characterization in the equal-velocity limit, total solute
mass conservation along classical and mild semigroup trajectories, identification of the point
spectrum of `tmbOperatorComplex` with `{λ_k^± | k ∈ ℤ}`, constant equilibrium/anti-equilibrium
eigenpairs, eigenmode semigroup evolution, non-compactness (and non-eventual compactness) of
`e^{tA}`, and the interphase mass-transfer step matrix exponential (`arXiv:2605.15973`, Sections 1,
6, and Appendix C).

## Main declarations

* **Domain characterization and total solute mass conservation**:
  `mem_tmbDomainReal_equalVelocity_iff`, `mem_tmbDomainComplex_equalVelocity_iff`,
  `totalSoluteMass`, `totalSoluteMass_tmbOperatorReal`,
  `hasDerivWithinAt_totalSoluteMass_of_isClassicalSolution`,
  `totalSoluteMass_tmbSemigroup_equalVelocity`.
* **Operator spectrum, eigenmode evolution, and non-compactness of `e^{tA}`**:
  `equalVelCharDelta_eq_charDelta`, `hasEigenvalue_equalVelocity_iff`,
  `constant_eigenpair_zero_equalVelocity`, `constant_eigenpair_neg_equalVelocity`,
  `tmbSemigroup_apply_of_eigenvalue`, `tmbSemigroupComplex_apply_of_eigenvalue`,
  `not_isCompactOperator_tmbSemigroupComplex_equalVelocity`,
  `not_isCompactOperator_tmbSemigroup_equalVelocity`.
* **Interphase mass-transfer step matrix**: `massTransferMatrix`, `massTransferStepMatrix`,
  `exp_smul_massTransferMatrix`, `exists_printed_massTransfer_entry_ne`.

## Source correspondence

* Section 1.1, Remark on line 200: `mem_tmbDomainReal_equalVelocity_iff`,
  `mem_tmbDomainComplex_equalVelocity_iff`.
* Section 6, line 1065: `totalSoluteMass`, `totalSoluteMass_tmbOperatorReal`,
  `hasDerivWithinAt_totalSoluteMass_of_isClassicalSolution`,
  `totalSoluteMass_tmbSemigroup_equalVelocity`.
* Section 6, `\label{rem:limcase}`, `\label{rem:compact}`:
  `equalVelCharDelta_eq_charDelta`, `hasEigenvalue_equalVelocity_iff`,
  `constant_eigenpair_zero_equalVelocity`, `constant_eigenpair_neg_equalVelocity`,
  `not_isCompactOperator_tmbSemigroupComplex_equalVelocity`,
  `not_isCompactOperator_tmbSemigroup_equalVelocity`.
* Appendix C, lines 1946–1959: `massTransferMatrix`, `massTransferStepMatrix`,
  `exp_smul_massTransferMatrix`.

## Formalization notes

* Appendix C, line 1956 (`arXiv:2605.15973v1`) prints `P(1 + e^{-R(P²+1)Δt})` instead of
  `P(1 - e^{-R(P²+1)Δt})` in the `(1, 2)` entry of the mass-transfer step matrix; refuted by
  `exists_printed_massTransfer_entry_ne`.
-/

@[expose] public section

namespace Papers.arxiv_2605_15973

open Asymptotics Complex Filter MeasureTheory NormedSpace Real Set Topology intervalIntegral
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator NNReal

/-! ### 2. Equal-Velocity Global Periodic `H¹` Domain and Total Solute Mass Conservation -/

/-- In the equal-velocity limit `v = fun _ ↦ v₀` (`0 < v₀`), membership `u ∈ tmbDomainReal`
is equivalent to global `4`-periodic `H¹(-2, 2; ℝ)` regularity of both `c` and `q` (Remark on
line 200). -/
theorem mem_tmbDomainReal_equalVelocity_iff {v₀ : ℝ} (hv₀ : 0 < v₀) (u : TMBRealSpace) :
    u ∈ tmbDomainReal (fun _ : Fin 4 ↦ v₀) ↔
      (∃ C : TauCeti.W1p volume ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ 2,
        TauCeti.W1p.value C = u.fst ∧
        (TauCeti.W1p.intervalTraceL (by norm_num : (-2 : ℝ) < 2) C).1 =
          (TauCeti.W1p.intervalTraceL (by norm_num : (-2 : ℝ) < 2) C).2) ∧
      (∃ Q : TauCeti.W1p volume ⟨Set.Ioo (-2 : ℝ) 2, isOpen_Ioo⟩ 2,
        TauCeti.W1p.value Q = u.snd ∧
        (TauCeti.W1p.intervalTraceL (by norm_num : (-2 : ℝ) < 2) Q).1 =
          (TauCeti.W1p.intervalTraceL (by norm_num : (-2 : ℝ) < 2) Q).2) := by
  rw [← mem_qBoundaryReal_iff_global_H1 u.fst, ← mem_qBoundaryReal_iff_global_H1 u.snd,
    mem_tmbDomainReal_iff]
  constructor
  · rintro ⟨hc, hq, h01, h23, h03, h21, hq_per⟩
    refine ⟨⟨hc, fun i ↦ ?_⟩, ⟨hq, hq_per⟩⟩
    fin_cases i
    · exact h01
    · exact (mul_left_cancel₀ hv₀.ne' h21).symm
    · exact h23
    · exact (mul_left_cancel₀ hv₀.ne' h03).symm
  · rintro ⟨⟨hc, hc_per⟩, ⟨hq, hq_per⟩⟩
    refine ⟨hc, hq, hc_per 0, hc_per 2, ?_, ?_, hq_per⟩
    · simpa using congrArg (v₀ * ·) (hc_per 3).symm
    · simpa using congrArg (v₀ * ·) (hc_per 1).symm

/-- Complex counterpart of the equal-velocity global `4`-periodic `H¹(-2, 2; ℂ)` domain
characterization (`v = fun _ ↦ v₀` with `0 < v₀`). -/
theorem mem_tmbDomainComplex_equalVelocity_iff {v₀ : ℝ} (hv₀ : 0 < v₀) (u : TMBComplexSpace) :
    u ∈ tmbDomainComplex (fun _ : Fin 4 ↦ v₀) ↔
      (∃ C : ℝ → ℂ, TauCeti.IsInH1Interval (-2) 2 C ∧ C (-2) = C 2 ∧
        (u.fst : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] C) ∧
      (∃ Q : ℝ → ℂ, TauCeti.IsInH1Interval (-2) 2 Q ∧ Q (-2) = Q 2 ∧
        (u.snd : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] Q) := by
  have hv₀C : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀.ne'
  rw [← mem_qBoundaryComplex_iff_global_H1 u.fst, ← mem_qBoundaryComplex_iff_global_H1 u.snd,
    mem_tmbDomainComplex_iff]
  constructor
  · rintro ⟨hc, hq, h01, h23, h03, h21, hq_per⟩
    refine ⟨⟨hc, fun i ↦ ?_⟩, ⟨hq, hq_per⟩⟩
    fin_cases i
    · exact h01
    · exact (mul_left_cancel₀ hv₀C h21).symm
    · exact h23
    · exact (mul_left_cancel₀ hv₀C h03).symm
  · rintro ⟨⟨hc, hc_per⟩, ⟨hq, hq_per⟩⟩
    refine ⟨hc, hq, hc_per 0, hc_per 2, ?_, ?_, hq_per⟩
    · simpa using congrArg ((v₀ : ℂ) * ·) (hc_per 3).symm
    · simpa using congrArg ((v₀ : ℂ) * ·) (hc_per 1).symm

/-- Total dimensionless solute mass `Q_tot(u) = ∫_{-2}^2 (c(x) + P q(x)) dx` across liquid and
solid phases (Section 6, line 1065). -/
noncomputable def totalSoluteMass (P : ℝ) (u : TMBRealSpace) : ℝ :=
  ∫ x in Set.Ioo (-2 : ℝ) 2, (u.fst x + P * u.snd x)

theorem totalSoluteMass_def (P : ℝ) (u : TMBRealSpace) :
    totalSoluteMass P u = ∫ x in Set.Ioo (-2 : ℝ) 2, (u.fst x + P * u.snd x) := rfl

private noncomputable def constEquilibriumReal (P : ℝ) : TMBRealSpace :=
  WithLp.toLp 2
    ((memLp_const (1 : ℝ)).toLp (fun _ ↦ 1),
     (memLp_const P).toLp (fun _ ↦ P))

private lemma totalSoluteMass_eq_inner (P : ℝ) (u : TMBRealSpace) :
    totalSoluteMass P u = ⟪constEquilibriumReal P, u⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
  rw [totalSoluteMass_def, WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    ← MeasureTheory.integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [
    MemLp.coeFn_toLp (memLp_const (1 : ℝ) (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))),
    MemLp.coeFn_toLp (memLp_const P (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))]
    with x hx1 hxP
  change u.fst x + P * u.snd x =
    ⟪(constEquilibriumReal P).fst x, u.fst x⟫_ℝ + ⟪(constEquilibriumReal P).snd x, u.snd x⟫_ℝ
  simp only [constEquilibriumReal, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply,
    conj_trivial]
  rw [hx1, hxP]; ring

/-- Rate of change of total solute mass under `tmbOperatorReal v R P`:
`∫_{-2}^2 ((A u)_1 + P (A u)_2) dx = (v₂ - v₁) c(-1) + (v₄ - v₃) c(1)`
(`(v 1 - v 0) * cTraceRightReal v u 0 + (v 3 - v 2) * cTraceRightReal v u 2` in `0`-indexed
zones). -/
theorem totalSoluteMass_tmbOperatorReal (v : Fin 4 → ℝ) (R P : ℝ)
    (u : (tmbOperatorReal v R P).domain) :
    let uR : tmbDomainReal v := u
    totalSoluteMass P (tmbOperatorReal v R P u) =
      (v 1 - v 0) * cTraceRightReal v uR 0 + (v 3 - v 2) * cTraceRightReal v uR 2 := by
  intro uR
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
  let Au := tmbOperatorReal v R P u
  have hint : IntegrableOn (fun x ↦ Au.fst x + P * Au.snd x) (Set.Ioo (-2 : ℝ) 2) volume :=
    ((Lp.memLp Au.fst).integrable one_le_two).add
      (((Lp.memLp Au.snd).integrable one_le_two).const_mul P)
  rw [totalSoluteMass_def, integral_Ioo_eq_sum_zones _ hint]
  have hzone : ∀ i : Fin 4,
      (∫ x in zoneLeft i..zoneRight i, (Au.fst x + P * Au.snd x)) =
        -v i * (cTraceRightReal v uR i - cTraceLeftReal v uR i) +
          P * (qTraceRightReal v uR i - qTraceLeftReal v uR i) := fun i ↦ by
    have hgrad_c : (∫ x in zoneLeft i..zoneRight i,
        TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) x) =
        cTraceRightReal v uR i - cTraceLeftReal v uR i := by
      rw [TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (zoneLeft_lt_zoneRight i)
        (zonePieceReal (cPieceReal uR) i)
        ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩
        ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩,
        cTraceRightReal_def, cTraceLeftReal_def, traceRightReal_def, traceLeftReal_def,
        TauCeti.W1p.intervalTraceL_apply]
    have hgrad_q : (∫ x in zoneLeft i..zoneRight i,
        TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) x) =
        qTraceRightReal v uR i - qTraceLeftReal v uR i := by
      rw [TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (zoneLeft_lt_zoneRight i)
        (zonePieceReal (qPieceReal uR) i)
        ⟨zoneLeft i, Set.left_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩
        ⟨zoneRight i, Set.right_mem_Icc.mpr (zoneLeft_lt_zoneRight i).le⟩,
        qTraceRightReal_def, qTraceLeftReal_def, traceRightReal_def, traceLeftReal_def,
        TauCeti.W1p.intervalTraceL_apply]
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (zoneLeft i) (zoneRight i) →
        Au.fst x + P * Au.snd x =
          -v i * TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) x +
            P * TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) x := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
          (tmbOperatorReal_apply_fst_ae_zone v R P u i),
        (ae_restrict_iff' measurableSet_Ioo).mp
          (tmbOperatorReal_apply_snd_ae_zone v R P u i),
        volume.ae_ne (zoneRight i)] with x h1 h2 hne hmem
      rw [Set.uIoc_of_le (zoneLeft_lt_zoneRight i).le] at hmem
      have hxi : x ∈ Set.Ioo (zoneLeft i) (zoneRight i) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      change (tmbOperatorReal v R P u).fst x + P * (tmbOperatorReal v R P u).snd x = _
      rw [h1 hxi, h2 hxi]; ring
    have hic : IntervalIntegrable
        (fun x ↦ -v i * TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) x)
        volume (zoneLeft i) (zoneRight i) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) := ⟨by simp⟩
      have hgi : IntegrableOn
          (TauCeti.W1p.gradient (zonePieceReal (cPieceReal uR) i) : ℝ → ℝ)
          (Set.Ioo (zoneLeft i) (zoneRight i)) volume := (Lp.memLp _).integrable one_le_two
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (zoneLeft_lt_zoneRight i).le).mpr
        hgi).const_mul (-v i)
    have hiq : IntervalIntegrable
        (fun x ↦ P * TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) x)
        volume (zoneLeft i) (zoneRight i) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))) := ⟨by simp⟩
      have hgi : IntegrableOn
          (TauCeti.W1p.gradient (zonePieceReal (qPieceReal uR) i) : ℝ → ℝ)
          (Set.Ioo (zoneLeft i) (zoneRight i)) volume := (Lp.memLp _).integrable one_le_two
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (zoneLeft_lt_zoneRight i).le).mpr
        hgi).const_mul P
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_add hic hiq,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hgrad_c, hgrad_q]
  simp only [Fin.sum_univ_four, hzone]
  have hc0 := cTraceRightReal_zero_eq v uR
  have hc2 := cTraceRightReal_two_eq v uR
  have hv03 := v_zero_mul_cTraceLeftReal_zero v uR
  have hv21 := v_two_mul_cTraceLeftReal_two v uR
  have hq0 := qTraceRightReal_eq_succ v uR 0
  have hq1 := qTraceRightReal_eq_succ v uR 1
  have hq2 := qTraceRightReal_eq_succ v uR 2
  have hq3 := qTraceRightReal_eq_succ v uR 3
  have hq30 : qTraceLeftReal v uR (3 + 1) = qTraceLeftReal v uR 0 := rfl
  have hq01 : qTraceLeftReal v uR (0 + 1) = qTraceLeftReal v uR 1 := rfl
  have hq12 : qTraceLeftReal v uR (1 + 1) = qTraceLeftReal v uR 2 := rfl
  have hq23 : qTraceLeftReal v uR (2 + 1) = qTraceLeftReal v uR 3 := rfl
  rw [hq0, hq1, hq2, hq3, hq30, hq01, hq12, hq23, ← hc0, ← hc2]
  linear_combination hv03 + hv21

/-- Time derivative of the total solute mass `Q(t) = ∫_{-2}^2 (c(x,t) + P q(x,t)) dx` along any
classical solution `u` of `u' = A u` on `[0, ∞)` (Section 6, line 1065). -/
theorem hasDerivWithinAt_totalSoluteMass_of_isClassicalSolution {v : Fin 4 → ℝ} {R P : ℝ}
    {u₀ : TMBRealSpace} {u : ℝ → TMBRealSpace}
    (hu : TauCeti.Semigroups.IsClassicalSolution (tmbOperatorReal v R P) u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ totalSoluteMass P (u s))
      ((v 1 - v 0) * cTraceRightReal v ⟨u t, hu.mem_domain ht⟩ 0 +
        (v 3 - v 2) * cTraceRightReal v ⟨u t, hu.mem_domain ht⟩ 2)
      (Set.Ici 0) t := by
  have hd := (innerSL ℝ (constEquilibriumReal P)).hasFDerivAt.comp_hasDerivWithinAt t
    (hu.hasDerivWithinAt ht)
  change HasDerivWithinAt (fun s ↦ ⟪constEquilibriumReal P, u s⟫_ℝ)
    ⟪constEquilibriumReal P, tmbOperatorReal v R P ⟨u t, hu.mem_domain ht⟩⟫_ℝ (Set.Ici 0) t at hd
  rw [← totalSoluteMass_eq_inner P (tmbOperatorReal v R P ⟨u t, hu.mem_domain ht⟩),
    totalSoluteMass_tmbOperatorReal] at hd
  exact hd.congr (fun s _ ↦ totalSoluteMass_eq_inner P (u s)) (totalSoluteMass_eq_inner P (u t))

/-- Exact conservation of total solute mass `∫_{-2}^2 (c + P q) dx` along every semigroup trajectory
`tmbSemigroup` in the equal-velocity limit `v = fun _ ↦ v₀` (`0 < v₀`), valid for all mild initial
states `u₀ : TMBRealSpace` and all `t : ℝ≥0`. -/
theorem totalSoluteMass_tmbSemigroup_equalVelocity {v₀ R P : ℝ} (hv₀ : 0 < v₀) (hR : 0 < R)
    (t : ℝ≥0) (u₀ : TMBRealSpace) :
    let hv : IsNonStrictDissipative (fun _ : Fin 4 ↦ v₀) := by simp [isNonStrictDissipative_iff]
    totalSoluteMass P (tmbSemigroup (fun _ : Fin 4 ↦ v₀) R P (fun _ ↦ hv₀) hR hv t u₀) =
      totalSoluteMass P u₀ := by
  intro hv
  let v := fun _ : Fin 4 ↦ v₀
  let S := tmbSemigroup v R P (fun _ ↦ hv₀) hR hv
  have hc_mass : Continuous (totalSoluteMass P) := by
    have heq : totalSoluteMass P = ⇑(innerSL ℝ (constEquilibriumReal P)) :=
      funext (totalSoluteMass_eq_inner P)
    rw [heq]
    exact (innerSL ℝ (constEquilibriumReal P)).continuous
  have hdom_eq : ∀ w : tmbDomainReal v, totalSoluteMass P (S t w.1) = totalSoluteMass P w.1 := by
    intro w
    have hcl := isClassicalSolution_tmbSemigroup (R := R) (P := P) (fun _ ↦ hv₀) hR hv w
    let g : ℝ → ℝ := fun s ↦
      totalSoluteMass P (S.toStronglyContinuousSemigroup.realOperator s w.1)
    have hg_cont : ContinuousOn g (Set.Icc 0 (t : ℝ)) :=
      hc_mass.comp_continuousOn (hcl.continuousOn.mono Set.Icc_subset_Ici_self)
    have hg_der : ∀ s ∈ interior (Set.Icc 0 (t : ℝ)),
        HasDerivWithinAt g 0 (interior (Set.Icc 0 (t : ℝ))) s := by
      intro s hs
      have hs0 : 0 ≤ s := (interior_subset hs).1
      have hd := hasDerivWithinAt_totalSoluteMass_of_isClassicalSolution hcl hs0
      have h0 : ((fun _ : Fin 4 ↦ v₀) 1 - (fun _ : Fin 4 ↦ v₀) 0) *
          cTraceRightReal v ⟨_, hcl.mem_domain hs0⟩ 0 +
          ((fun _ : Fin 4 ↦ v₀) 3 - (fun _ : Fin 4 ↦ v₀) 2) *
          cTraceRightReal v ⟨_, hcl.mem_domain hs0⟩ 2 = 0 := by ring
      rw [h0] at hd
      exact hd.mono (interior_subset.trans Set.Icc_subset_Ici_self)
    have hanti : AntitoneOn g (Set.Icc 0 (t : ℝ)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (t : ℝ)) hg_cont hg_der
        (fun _ _ ↦ le_rfl)
    have hmono : MonotoneOn g (Set.Icc 0 (t : ℝ)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (t : ℝ)) hg_cont hg_der
        (fun _ _ ↦ le_rfl)
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (t : ℝ) := ⟨le_rfl, t.coe_nonneg⟩
    have ht_mem : (t : ℝ) ∈ Set.Icc 0 (t : ℝ) := ⟨t.coe_nonneg, le_rfl⟩
    have heq : g (t : ℝ) = g 0 :=
      le_antisymm (hanti h0_mem ht_mem t.coe_nonneg) (hmono h0_mem ht_mem t.coe_nonneg)
    have hg0 : g 0 = totalSoluteMass P w.1 := by
      dsimp only [g]; rw [hcl.apply_zero]
    have hgt : g (t : ℝ) = totalSoluteMass P (S t w.1) := by
      dsimp only [g]
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe]
      rfl
    linarith
  have hclosed : IsClosed {z : TMBRealSpace | totalSoluteMass P (S t z) = totalSoluteMass P z} :=
    isClosed_eq (hc_mass.comp (S t).continuous) hc_mass
  have hsub : (tmbDomainReal v : Set TMBRealSpace) ⊆
      {z : TMBRealSpace | totalSoluteMass P (S t z) = totalSoluteMass P z} :=
    fun z hz ↦ hdom_eq ⟨z, hz⟩
  have huniv := (dense_tmbDomainReal_submodule v).closure_eq ▸ hclosed.closure_subset_iff.mpr hsub
  exact huniv (Set.mem_univ u₀)

/-! ### 3. Equal-Velocity Point Spectrum, Eigenmodes, and Non-Compactness of `e^{tA}` -/

/-- Agreement between the general Poincaré characteristic determinant `charDelta` and the closed
equal-velocity formula `equalVelCharDelta` when `v = fun _ ↦ v₀` (`0 < v₀`). -/
theorem equalVelCharDelta_eq_charDelta {v₀ : ℝ} (hv₀ : 0 < v₀) (R P : ℝ) (lam : ℂ) :
    equalVelCharDelta v₀ R P lam = charDelta (fun _ : Fin 4 ↦ v₀) R P lam := by
  let v := fun _ : Fin 4 ↦ v₀
  have hvC : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀.ne'
  have hF : ∀ i : Fin 4, zoneMatrix v R P i lam = equalVelMatrix v₀ R P lam := fun i ↦ by
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [zoneMatrix_def, equalVelMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Fin.zero_eta, Fin.isValue, v]; push_cast; ring
    · simp only [zoneMatrix_def, equalVelMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, v]; push_cast; ring
    · simp only [zoneMatrix_def, equalVelMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]; push_cast; ring
    · simp only [zoneMatrix_def, equalVelMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
  have hJ : ∀ i j : Fin 4, portJumpMatrix v i j = 1 := fun i j ↦ by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [v, div_self hvC]
  have hM : ∀ i : Fin 4, fundamentalMatrix v R P i lam =
      NormedSpace.exp (equalVelMatrix v₀ R P lam) := fun i ↦ by
    rw [fundamentalMatrix_def, hF i]
  let F := equalVelMatrix v₀ R P lam
  have hexp_add : ∀ a b : ℂ,
      NormedSpace.exp (a • F) * NormedSpace.exp (b • F) = NormedSpace.exp ((a + b) • F) :=
    fun a b ↦ by
      rw [add_smul]
      exact (Matrix.exp_add_of_commute (a • F) (b • F)
        (((Commute.refl F).smul_left a).smul_right b)).symm
  have hret : returnMatrix v R P lam = NormedSpace.exp ((4 : ℂ) • F) := by
    rw [returnMatrix_def, hM 0, hM 1, hM 2, hM 3, hJ 3 0, hJ 1 2, Matrix.mul_one, Matrix.mul_one]
    have h1 : NormedSpace.exp F = NormedSpace.exp ((1 : ℂ) • F) := by rw [one_smul]
    rw [h1, hexp_add 1 1, hexp_add (1 + 1) 1, hexp_add (1 + 1 + 1) 1]
    norm_num
  rw [charDelta_def, hret, equalVelCharDelta_eq_trace_sub_det_sub_one hv₀.ne']

/-- Exact identification of the point spectrum of `tmbOperatorComplex (fun _ ↦ v₀) R P` (`0 < v₀`)
with the family `{λ_k^± | k ∈ ℤ}`. -/
theorem hasEigenvalue_equalVelocity_iff {v₀ : ℝ} (hv₀ : 0 < v₀) (R P : ℝ) (lam : ℂ) :
    (∃ u : (tmbOperatorComplex (fun _ : Fin 4 ↦ v₀) R P).domain,
      (u : TMBComplexSpace) ≠ 0 ∧
        tmbOperatorComplex (fun _ : Fin 4 ↦ v₀) R P u = lam • (u : TMBComplexSpace)) ↔
      ∃ k : ℤ, lam = lambdaPlus v₀ R P k ∨ lam = lambdaMinus v₀ R P k := by
  rw [hasEigenvalue_iff_charDelta_eq_zero (fun _ ↦ hv₀), ← equalVelCharDelta_eq_charDelta hv₀,
    equalVelCharDelta_eq_zero_iff_lambdaPlus_or_lambdaMinus hv₀.ne']

private noncomputable def constPairReal (a b : ℝ) : TMBRealSpace :=
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
  WithLp.toLp 2
    ((memLp_const a).toLp (fun _ ↦ a),
     (memLp_const b).toLp (fun _ ↦ b))

private lemma constPairReal_mem_domain_and_apply (v₀ R P a b : ℝ) :
    ∃ hmem : constPairReal a b ∈ tmbDomainReal (fun _ : Fin 4 ↦ v₀),
      tmbOperatorReal (fun _ : Fin 4 ↦ v₀) R P ⟨constPairReal a b, hmem⟩ =
        constPairReal (-R * P ^ 2 * a + R * P * b) (R * P * a - R * b) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
  let v := fun _ : Fin 4 ↦ v₀
  have hconst_w1p : ∀ (c : ℝ) (i : Fin 4),
      ∃ w : ZoneH1Real i,
        TauCeti.W1p.value w = zoneRestrictLp ℝ i ((memLp_const c).toLp (fun _ ↦ c)) ∧
        TauCeti.W1p.gradient w = 0 ∧
        TauCeti.W1p.intervalTraceL (zoneLeft_lt_zoneRight i) w = (c, c) := fun c i ↦ by
    have : IsFiniteMeasure (volume.restrict (zoneOpen i : Set ℝ)) := by
      change IsFiniteMeasure (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)))
      exact ⟨by simp⟩
    let w : ZoneH1Real i := TauCeti.W1p.const c
    have hc_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i)),
        TauCeti.W1p.value w x = c := by
      have h0 := Lp.coeFn_const 2 (volume.restrict (zoneOpen i : Set ℝ)) c
      rw [← TauCeti.W1p.value_const (mu := volume) (Omega := zoneOpen i) (p := 2) c] at h0
      exact h0.mono fun _ hx ↦ hx
    have hval : TauCeti.W1p.value w = zoneRestrictLp ℝ i ((memLp_const c).toLp (fun _ ↦ c)) := by
      apply Lp.ext
      filter_upwards [hc_ae, zoneRestrictLp_ae ℝ i ((memLp_const c).toLp (fun _ ↦ c)),
        ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
          (MemLp.coeFn_toLp (memLp_const c))] with x h1 h2 h3
      rw [h1, h2, h3]
    have hgrad : TauCeti.W1p.gradient w = 0 := TauCeti.W1p.gradient_const c
    let W : C(Set.Icc (zoneLeft i) (zoneRight i), ℝ) := ⟨fun _ ↦ c, continuous_const⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL (zoneLeft_lt_zoneRight i) w = W := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff (zoneLeft_lt_zoneRight i) w W).2
      exact hc_ae.mono fun _ hx ↦ hx
    exact ⟨w, hval, hgrad, by rw [TauCeti.W1p.intervalTraceL_apply, hrep]; rfl⟩
  have hc_mem : (constPairReal a b).fst ∈ piecewiseH1SubmoduleReal :=
    mem_piecewiseH1SubmoduleReal_iff.mpr fun i ↦ ⟨(hconst_w1p a i).choose,
      (hconst_w1p a i).choose_spec.1⟩
  have hq_mem : (constPairReal a b).snd ∈ piecewiseH1SubmoduleReal :=
    mem_piecewiseH1SubmoduleReal_iff.mpr fun i ↦ ⟨(hconst_w1p b i).choose,
      (hconst_w1p b i).choose_spec.1⟩
  have hc_piece : ∀ i, zonePieceReal ⟨(constPairReal a b).fst, hc_mem⟩ i =
      (hconst_w1p a i).choose := fun i ↦
    zonePieceReal_eq_of_value_eq _ i (hconst_w1p a i).choose_spec.1
  have hq_piece : ∀ i, zonePieceReal ⟨(constPairReal a b).snd, hq_mem⟩ i =
      (hconst_w1p b i).choose := fun i ↦
    zonePieceReal_eq_of_value_eq _ i (hconst_w1p b i).choose_spec.1
  have htrL_c : ∀ i, traceLeftReal ⟨(constPairReal a b).fst, hc_mem⟩ i = a := fun i ↦ by
    rw [traceLeftReal_def, hc_piece i, (hconst_w1p a i).choose_spec.2.2]
  have htrR_c : ∀ i, traceRightReal ⟨(constPairReal a b).fst, hc_mem⟩ i = a := fun i ↦ by
    rw [traceRightReal_def, hc_piece i, (hconst_w1p a i).choose_spec.2.2]
  have htrL_q : ∀ i, traceLeftReal ⟨(constPairReal a b).snd, hq_mem⟩ i = b := fun i ↦ by
    rw [traceLeftReal_def, hq_piece i, (hconst_w1p b i).choose_spec.2.2]
  have htrR_q : ∀ i, traceRightReal ⟨(constPairReal a b).snd, hq_mem⟩ i = b := fun i ↦ by
    rw [traceRightReal_def, hq_piece i, (hconst_w1p b i).choose_spec.2.2]
  have hdom : constPairReal a b ∈ tmbDomainReal v := by
    refine ⟨hc_mem, hq_mem, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
    · rw [htrR_c, htrL_c]
    · rw [htrR_c, htrL_c]
    · rw [htrL_c, htrR_c]
    · rw [htrL_c, htrR_c]
    · rw [htrR_q, htrL_q]
  refine ⟨hdom, ?_⟩
  let uD : (tmbOperatorReal v R P).domain := ⟨constPairReal a b, hdom⟩
  have hgc : ∀ i, TauCeti.W1p.gradient (zonePieceReal (cPieceReal uD) i) = 0 := fun i ↦ by
    have hp : zonePieceReal (cPieceReal uD) i = (hconst_w1p a i).choose :=
      zonePieceReal_eq_of_value_eq _ i (hconst_w1p a i).choose_spec.1
    rw [hp, (hconst_w1p a i).choose_spec.2.1]
  have hgq : ∀ i, TauCeti.W1p.gradient (zonePieceReal (qPieceReal uD) i) = 0 := fun i ↦ by
    have hp : zonePieceReal (qPieceReal uD) i = (hconst_w1p b i).choose :=
      zonePieceReal_eq_of_value_eq _ i (hconst_w1p b i).choose_spec.1
    rw [hp, (hconst_w1p b i).choose_spec.2.1]
  have hzone_eq : ∀ (g1 g2 : Lp ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
      (∀ i : Fin 4, (g1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
        (g2 : ℝ → ℝ)) → g1 = g2 := fun g1 g2 hz ↦ by
    apply Lp.ext
    have hzs : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
        x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (g1 : ℝ → ℝ) x = (g2 : ℝ → ℝ) x :=
      fun i ↦ ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp (hz i))
    filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzs] with x ⟨i, hi⟩ hx
    exact hx i hi
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · change (tmbOperatorReal v R P uD).fst =
      (constPairReal (-R * P ^ 2 * a + R * P * b) (R * P * a - R * b)).fst
    refine hzone_eq _ _ fun i ↦ ?_
    filter_upwards [tmbOperatorReal_apply_fst_ae_zone v R P uD i,
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))) |>.and <|
      Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (MemLp.coeFn_toLp (memLp_const a (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (MemLp.coeFn_toLp (memLp_const b (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (MemLp.coeFn_toLp (memLp_const (-R * P ^ 2 * a + R * P * b)
          (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))))]
      with x hA ⟨_, hz0⟩ ha hb hab
    have hu_fst : (uD : TMBRealSpace).fst = (memLp_const a).toLp (fun _ ↦ a) := rfl
    have hu_snd : (uD : TMBRealSpace).snd = (memLp_const b).toLp (fun _ ↦ b) := rfl
    have hrhs : (constPairReal (-R * P ^ 2 * a + R * P * b) (R * P * a - R * b)).fst =
        (memLp_const (-R * P ^ 2 * a + R * P * b)).toLp _ := rfl
    rw [hA, hgc i, hz0, Pi.zero_apply, mul_zero, zero_sub, hu_fst, hu_snd, ha, hb, hrhs, hab]
    ring
  · change (tmbOperatorReal v R P uD).snd =
      (constPairReal (-R * P ^ 2 * a + R * P * b) (R * P * a - R * b)).snd
    refine hzone_eq _ _ fun i ↦ ?_
    filter_upwards [tmbOperatorReal_apply_snd_ae_zone v R P uD i,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (MemLp.coeFn_toLp (memLp_const a (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (MemLp.coeFn_toLp (memLp_const b (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))),
      ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
        (MemLp.coeFn_toLp (memLp_const (R * P * a - R * b)
          (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))))]
      with x hA hz0 ha hb hab
    have hu_fst : (uD : TMBRealSpace).fst = (memLp_const a).toLp (fun _ ↦ a) := rfl
    have hu_snd : (uD : TMBRealSpace).snd = (memLp_const b).toLp (fun _ ↦ b) := rfl
    have hrhs : (constPairReal (-R * P ^ 2 * a + R * P * b) (R * P * a - R * b)).snd =
        (memLp_const (R * P * a - R * b)).toLp _ := rfl
    rw [hA, hgq i, hz0, Pi.zero_apply, zero_add, hu_fst, hu_snd, ha, hb, hrhs, hab]

/-- Phase-equilibrium constant eigenpair `(c, q) ≡ (1, P)` at `λ = λ_0^+ = 0` in the
equal-velocity limit (`\label{rem:limcase}`). -/
theorem constant_eigenpair_zero_equalVelocity (v₀ R P : ℝ) :
    ∃ u : (tmbOperatorReal (fun _ : Fin 4 ↦ v₀) R P).domain,
      (u : TMBRealSpace) ≠ 0 ∧
      ((u : TMBRealSpace).fst : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] (fun _ ↦ 1) ∧
      ((u : TMBRealSpace).snd : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] (fun _ ↦ P) ∧
      tmbOperatorReal (fun _ : Fin 4 ↦ v₀) R P u = 0 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
  obtain ⟨hmem, happ⟩ := constPairReal_mem_domain_and_apply v₀ R P 1 P
  refine ⟨⟨constPairReal 1 P, hmem⟩, ?_,
    MemLp.coeFn_toLp (memLp_const 1), MemLp.coeFn_toLp (memLp_const P), ?_⟩
  · intro h0
    change constPairReal 1 P = 0 at h0
    have he : (1 / 2 : ℝ) *
        (∫ x in Set.Ioo (-2 : ℝ) 2,
          ((constPairReal 1 P).fst x ^ 2 + (constPairReal 1 P).snd x ^ 2)) = 0 := by
      rw [← tmbEnergyReal_eq_integral, tmbEnergyReal_def, h0]; simp
    have hae : (fun x ↦ (constPairReal 1 P).fst x ^ 2 + (constPairReal 1 P).snd x ^ 2)
        =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] fun _ ↦ 1 + P ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
        MemLp.coeFn_toLp (memLp_const P)] with x hx1 hxP
      simp only [constPairReal, WithLp.toLp_fst, WithLp.toLp_snd]; rw [hx1, hxP]; ring
    rw [MeasureTheory.integral_congr_ae hae, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by norm_num)] at he
    nlinarith [sq_nonneg P]
  · rw [happ, show -R * P ^ 2 * 1 + R * P * P = 0 by ring, show R * P * 1 - R * P = 0 by ring]
    apply WithLp.ofLp_injective 2; apply Prod.ext <;>
      exact Lp.ext ((MemLp.coeFn_toLp (memLp_const (0 : ℝ))).trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- Constant anti-equilibrium eigenpair `(c, q) ≡ (-P, 1)` at `λ = λ_0^- = -R(1 + P²)` in the
equal-velocity limit (`\label{rem:limcase}`). -/
theorem constant_eigenpair_neg_equalVelocity (v₀ R P : ℝ) :
    ∃ u : (tmbOperatorReal (fun _ : Fin 4 ↦ v₀) R P).domain,
      (u : TMBRealSpace) ≠ 0 ∧
      ((u : TMBRealSpace).fst : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] (fun _ ↦ -P) ∧
      ((u : TMBRealSpace).snd : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] (fun _ ↦ 1) ∧
      tmbOperatorReal (fun _ : Fin 4 ↦ v₀) R P u =
        (-R * (1 + P ^ 2)) • (u : TMBRealSpace) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-2 : ℝ) 2)) := ⟨by simp⟩
  obtain ⟨hmem, happ⟩ := constPairReal_mem_domain_and_apply v₀ R P (-P) 1
  refine ⟨⟨constPairReal (-P) 1, hmem⟩, ?_,
    MemLp.coeFn_toLp (memLp_const (-P)), MemLp.coeFn_toLp (memLp_const 1), ?_⟩
  · intro h0
    change constPairReal (-P) 1 = 0 at h0
    have he : (1 / 2 : ℝ) *
        (∫ x in Set.Ioo (-2 : ℝ) 2,
          ((constPairReal (-P) 1).fst x ^ 2 + (constPairReal (-P) 1).snd x ^ 2)) = 0 := by
      rw [← tmbEnergyReal_eq_integral, tmbEnergyReal_def, h0]; simp
    have hae : (fun x ↦ (constPairReal (-P) 1).fst x ^ 2 + (constPairReal (-P) 1).snd x ^ 2)
        =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)] fun _ ↦ P ^ 2 + 1 := by
      filter_upwards [MemLp.coeFn_toLp (memLp_const (-P)),
        MemLp.coeFn_toLp (memLp_const (1 : ℝ))] with x hxP hx1
      simp only [constPairReal, WithLp.toLp_fst, WithLp.toLp_snd]; rw [hxP, hx1]; ring
    rw [MeasureTheory.integral_congr_ae hae, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by norm_num)] at he
    nlinarith [sq_nonneg P]
  · rw [happ]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change (constPairReal (-R * P ^ 2 * -P + R * P * 1) (R * P * -P - R * 1)).fst =
        ((-R * (1 + P ^ 2)) • constPairReal (-P) 1).fst
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_const (-R * P ^ 2 * -P + R * P * 1)
          (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))),
        Lp.coeFn_smul (-R * (1 + P ^ 2)) (constPairReal (-P) 1).fst,
        MemLp.coeFn_toLp (memLp_const (-P) (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))]
        with x h1 h2 h3
      rw [WithLp.smul_fst, h2, Pi.smul_apply, smul_eq_mul]
      simp only [constPairReal, WithLp.toLp_fst] at h3 ⊢
      rw [h1, h3]; ring
    · change (constPairReal (-R * P ^ 2 * -P + R * P * 1) (R * P * -P - R * 1)).snd =
        ((-R * (1 + P ^ 2)) • constPairReal (-P) 1).snd
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (memLp_const (R * P * -P - R * 1)
          (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2))),
        Lp.coeFn_smul (-R * (1 + P ^ 2)) (constPairReal (-P) 1).snd,
        MemLp.coeFn_toLp (memLp_const (1 : ℝ) (μ := volume.restrict (Set.Ioo (-2 : ℝ) 2)))]
        with x h1 h2 h3
      rw [WithLp.smul_snd, h2, Pi.smul_apply, smul_eq_mul]
      simp only [constPairReal, WithLp.toLp_snd] at h3 ⊢
      rw [h1, h3]; ring

/-- Action of `tmbSemigroup` on any real eigenfunction: if `A u = μ • u`, then
`e^{tA} u = e^{t μ} • u` for all `t : ℝ≥0`. -/
theorem tmbSemigroup_apply_of_eigenvalue {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {μ : ℝ} {u : (tmbOperatorReal v R P).domain}
    (heig : tmbOperatorReal v R P u = μ • (u : TMBRealSpace)) (t : ℝ≥0) :
    tmbSemigroup v R P hv_pos hR hv t (u : TMBRealSpace) =
      Real.exp ((t : ℝ) * μ) • (u : TMBRealSpace) := by
  let orb : ℝ → TMBRealSpace := fun s ↦ Real.exp (s * μ) • (u : TMBRealSpace)
  have hcl : TauCeti.Semigroups.IsClassicalSolution (tmbOperatorReal v R P) (u : TMBRealSpace)
      orb := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [orb], fun s ↦ (Real.exp (s * μ) * μ) • (u : TMBRealSpace), ?_, fun s _ ↦ ?_⟩
    · exact (((Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
        continuous_const).smul continuous_const).continuousOn
    · have hdom : orb s ∈ (tmbOperatorReal v R P).domain :=
        (tmbOperatorReal v R P).domain.smul_mem (Real.exp (s * μ)) u.2
      refine ⟨hdom, ?_, ?_⟩
      · have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ * μ)) (Real.exp (s * μ) * μ) s := by
          simpa using ((hasDerivAt_id s).mul_const μ).exp
        exact (hd.smul_const (u : TMBRealSpace)).hasDerivWithinAt
      · change (Real.exp (s * μ) * μ) • (u : TMBRealSpace) =
          tmbOperatorReal v R P (Real.exp (s * μ) • u)
        rw [LinearPMap.map_smul, heig, smul_smul]
  have heq := eq_tmbSemigroup_of_isClassicalSolution hv_pos hR hv hcl t.coe_nonneg
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe] at heq
  exact heq.symm

/-- Action of `tmbSemigroupComplex` on any complex eigenfunction: if `A w = λ • w`, then
`e^{tA} w = exp(t λ) • w` for all `t : ℝ≥0`. -/
theorem tmbSemigroupComplex_apply_of_eigenvalue {v : Fin 4 → ℝ} {R P : ℝ}
    (hv_pos : ∀ i, 0 < v i) (hR : 0 < R) (hv : IsNonStrictDissipative v)
    {lam : ℂ} {w : (tmbOperatorComplex v R P).domain}
    (heig : tmbOperatorComplex v R P w = lam • (w : TMBComplexSpace)) (t : ℝ≥0) :
    tmbSemigroupComplex v R P hv_pos hR hv t (w : TMBComplexSpace) =
      Complex.exp ((t : ℂ) * lam) • (w : TMBComplexSpace) := by
  obtain ⟨hre_dom, him_dom⟩ := (mem_tmbDomainComplex_iff_re_im v (w : TMBComplexSpace)).mp w.2
  let uRe : (tmbOperatorReal v R P).domain :=
    ⟨(tmbComplexifyEquiv.symm (w : TMBComplexSpace)).ofLp.re, hre_dom⟩
  let uIm : (tmbOperatorReal v R P).domain :=
    ⟨(tmbComplexifyEquiv.symm (w : TMBComplexSpace)).ofLp.im, him_dom⟩
  let uReR : tmbDomainReal v := uRe
  let uImR : tmbDomainReal v := uIm
  let wReD : (tmbOperatorComplex v R P).domain := ofRealDomain v uReR
  let wImD : (tmbOperatorComplex v R P).domain := ofRealDomain v uImR
  have hw_decomp : w = wReD + Complex.I • wImD :=
    Subtype.ext (tmbComplexifyEquiv.apply_symm_apply (w : TMBComplexSpace)).symm
  have hAw : tmbOperatorComplex v R P w =
      tmbComplexifyEquiv
        (WithLp.toLp 2 ⟨tmbOperatorReal v R P uRe, tmbOperatorReal v R P uIm⟩) := by
    rw [hw_decomp, LinearPMap.map_add, LinearPMap.map_smul]
    change tmbOperatorComplex v R P (ofRealDomain v uRe) +
        Complex.I • tmbOperatorComplex v R P (ofRealDomain v uIm) = _
    rw [tmbOperatorComplex_ofRealDomain, tmbOperatorComplex_ofRealDomain,
      ← tmbComplexifyEquiv.map_smul, ← tmbComplexifyEquiv.map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;>
      simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
  have hlam_w : lam • (w : TMBComplexSpace) = tmbComplexifyEquiv (WithLp.toLp 2
      ⟨lam.re • (uRe : TMBRealSpace) - lam.im • (uIm : TMBRealSpace),
       lam.im • (uRe : TMBRealSpace) + lam.re • (uIm : TMBRealSpace)⟩) := by
    nth_rw 1 [← tmbComplexifyEquiv.apply_symm_apply (w : TMBComplexSpace)]
    rw [← tmbComplexifyEquiv.map_smul]
    apply congrArg tmbComplexifyEquiv
    apply WithLp.ofLp_injective 2
    apply TauCeti.Complexification.ext <;> simp [uRe, uIm]
  have hpair : (⟨tmbOperatorReal v R P uRe, tmbOperatorReal v R P uIm⟩ :
      TauCeti.Complexification TMBRealSpace) =
      ⟨lam.re • (uRe : TMBRealSpace) - lam.im • (uIm : TMBRealSpace),
       lam.im • (uRe : TMBRealSpace) + lam.re • (uIm : TMBRealSpace)⟩ :=
    congrArg WithLp.ofLp (tmbComplexifyEquiv.injective (hAw.symm.trans (heig.trans hlam_w)))
  have hA_re : tmbOperatorReal v R P uRe =
      lam.re • (uRe : TMBRealSpace) - lam.im • (uIm : TMBRealSpace) :=
    congrArg TauCeti.Complexification.re hpair
  have hA_im : tmbOperatorReal v R P uIm =
      lam.im • (uRe : TMBRealSpace) + lam.re • (uIm : TMBRealSpace) :=
    congrArg TauCeti.Complexification.im hpair
  set α := lam.re
  set β := lam.im
  let U : ℝ → TMBRealSpace := fun s ↦
    Real.exp (s * α) • (Real.cos (s * β) • (uRe : TMBRealSpace) -
      Real.sin (s * β) • (uIm : TMBRealSpace))
  let V : ℝ → TMBRealSpace := fun s ↦
    Real.exp (s * α) • (Real.sin (s * β) • (uRe : TMBRealSpace) +
      Real.cos (s * β) • (uIm : TMBRealSpace))
  have hlin_a : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ * α) α s := fun s ↦ by
    have h := (hasDerivAt_id s).mul_const α
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_mul _)
  have hlin_b : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ τ * β) β s := fun s ↦ by
    have h := (hasDerivAt_id s).mul_const β
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_mul _)
  have hU_cl : TauCeti.Semigroups.IsClassicalSolution (tmbOperatorReal v R P)
      (uRe : TMBRealSpace) U := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    let U' : ℝ → TMBRealSpace := fun s ↦
      (Real.exp (s * α) * (α * Real.cos (s * β) - β * Real.sin (s * β))) • (uRe : TMBRealSpace) -
      (Real.exp (s * α) * (α * Real.sin (s * β) + β * Real.cos (s * β))) • (uIm : TMBRealSpace)
    refine ⟨by simp [U], U', ?_, fun s _ ↦ ?_⟩
    · dsimp only [U']; fun_prop
    · let uDom : (tmbOperatorReal v R P).domain :=
        Real.exp (s * α) • (Real.cos (s * β) • uRe - Real.sin (s * β) • uIm)
      refine ⟨uDom.2, ?_, ?_⟩
      · have hf1 := (hlin_a s).exp.mul (hlin_b s).cos
        have hf2 := (hlin_a s).exp.mul (hlin_b s).sin
        have hd := (hf1.smul_const (uRe : TMBRealSpace)).sub (hf2.smul_const (uIm : TMBRealSpace))
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
          |>.hasDerivWithinAt
        · simp [U, smul_sub, smul_smul]
        · dsimp only [U']
          rw [show Real.exp (s * α) * α * Real.cos (s * β) +
                Real.exp (s * α) * (-Real.sin (s * β) * β) =
              Real.exp (s * α) * (α * Real.cos (s * β) - β * Real.sin (s * β)) by ring,
            show Real.exp (s * α) * α * Real.sin (s * β) +
                Real.exp (s * α) * (Real.cos (s * β) * β) =
              Real.exp (s * α) * (α * Real.sin (s * β) + β * Real.cos (s * β)) by ring]
      · change U' s = tmbOperatorReal v R P uDom
        dsimp only [uDom, U']
        rw [LinearPMap.map_smul, LinearPMap.map_sub, LinearPMap.map_smul, LinearPMap.map_smul,
          hA_re, hA_im]
        module
  have hV_cl : TauCeti.Semigroups.IsClassicalSolution (tmbOperatorReal v R P)
      (uIm : TMBRealSpace) V := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    let V' : ℝ → TMBRealSpace := fun s ↦
      (Real.exp (s * α) * (α * Real.sin (s * β) + β * Real.cos (s * β))) • (uRe : TMBRealSpace) +
      (Real.exp (s * α) * (α * Real.cos (s * β) - β * Real.sin (s * β))) • (uIm : TMBRealSpace)
    refine ⟨by simp [V], V', ?_, fun s _ ↦ ?_⟩
    · dsimp only [V']; fun_prop
    · let vDom : (tmbOperatorReal v R P).domain :=
        Real.exp (s * α) • (Real.sin (s * β) • uRe + Real.cos (s * β) • uIm)
      refine ⟨vDom.2, ?_, ?_⟩
      · have hf1 := (hlin_a s).exp.mul (hlin_b s).sin
        have hf2 := (hlin_a s).exp.mul (hlin_b s).cos
        have hd := (hf1.smul_const (uRe : TMBRealSpace)).add (hf2.smul_const (uIm : TMBRealSpace))
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
          |>.hasDerivWithinAt
        · simp [V, smul_add, smul_smul]
        · dsimp only [V']
          rw [show Real.exp (s * α) * α * Real.sin (s * β) +
                Real.exp (s * α) * (Real.cos (s * β) * β) =
              Real.exp (s * α) * (α * Real.sin (s * β) + β * Real.cos (s * β)) by ring,
            show Real.exp (s * α) * α * Real.cos (s * β) +
                Real.exp (s * α) * (-Real.sin (s * β) * β) =
              Real.exp (s * α) * (α * Real.cos (s * β) - β * Real.sin (s * β)) by ring]
      · change V' s = tmbOperatorReal v R P vDom
        dsimp only [vDom, V']
        rw [LinearPMap.map_smul, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
          hA_re, hA_im]
        module
  have hS_re : tmbSemigroup v R P hv_pos hR hv t (uRe : TMBRealSpace) = U (t : ℝ) := by
    have h := eq_tmbSemigroup_of_isClassicalSolution hv_pos hR hv hU_cl t.coe_nonneg
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe] at h
    exact h.symm
  have hS_im : tmbSemigroup v R P hv_pos hR hv t (uIm : TMBRealSpace) = V (t : ℝ) := by
    have h := eq_tmbSemigroup_of_isClassicalSolution hv_pos hR hv hV_cl t.coe_nonneg
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe] at h
    exact h.symm
  obtain ⟨hc_re, hc_im⟩ := tmbSemigroupComplex_re_im (P := P) hv_pos hR hv t (w : TMBComplexSpace)
  have hexp_re : (Complex.exp ((t : ℂ) * lam)).re =
      Real.exp ((t : ℝ) * α) * Real.cos ((t : ℝ) * β) := by
    have htl : (t : ℂ) * lam = (((t : ℝ) * α : ℝ) : ℂ) + (((t : ℝ) * β : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [α, β]
    rw [htl, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  have hexp_im : (Complex.exp ((t : ℂ) * lam)).im =
      Real.exp ((t : ℝ) * α) * Real.sin ((t : ℝ) * β) := by
    have htl : (t : ℂ) * lam = (((t : ℝ) * α : ℝ) : ℂ) + (((t : ℝ) * β : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [α, β]
    rw [htl, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add, zero_mul]
  apply tmbComplexifyEquiv.symm.injective
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext
  · rw [hc_re]
    change tmbSemigroup v R P hv_pos hR hv t (uRe : TMBRealSpace) =
      (tmbComplexifyEquiv.symm (Complex.exp ((t : ℂ) * lam) • (w : TMBComplexSpace))).ofLp.re
    rw [hS_re, LinearIsometryEquiv.map_smul]
    simp only [WithLp.ofLp_smul, TauCeti.Complexification.smul_re, hexp_re, hexp_im, U, uRe, uIm,
      smul_sub, smul_smul]
  · rw [hc_im]
    change tmbSemigroup v R P hv_pos hR hv t (uIm : TMBRealSpace) =
      (tmbComplexifyEquiv.symm (Complex.exp ((t : ℂ) * lam) • (w : TMBComplexSpace))).ofLp.im
    rw [hS_im, LinearIsometryEquiv.map_smul]
    simp only [WithLp.ofLp_smul, TauCeti.Complexification.smul_im, hexp_re, hexp_im, V, uRe, uIm,
      smul_add, smul_smul]

private lemma exists_unit_kernel_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : Matrix.det M = 0) :
    ∃ ξ : Fin 2 → ℂ, ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 = 1 ∧ M *ᵥ ξ = 0 := by
  have hex : ∃ v : Fin 2 → ℂ, (v 0 ≠ 0 ∨ v 1 ≠ 0) ∧ M *ᵥ v = 0 := by
    by_cases h0 : M 0 0 = 0 ∧ M 0 1 = 0
    · by_cases h1 : M 1 0 = 0 ∧ M 1 1 = 0
      · refine ⟨![1, 0], Or.inl one_ne_zero, ?_⟩
        ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, h0.1, h0.2, h1.1, h1.2]
      · refine ⟨![-M 1 1, M 1 0], ?_, ?_⟩
        · by_contra hall; push Not at hall
          exact h1 ⟨hall.2, neg_eq_zero.mp hall.1⟩
        · ext r; fin_cases r
          · simp [Matrix.mulVec, dotProduct, h0.1, h0.2]
          · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]; ring
    · refine ⟨![-M 0 1, M 0 0], ?_, ?_⟩
      · by_contra hall; push Not at hall
        exact h0 ⟨hall.2, neg_eq_zero.mp hall.1⟩
      · ext r; fin_cases r
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]; ring
        · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
          rw [Matrix.det_fin_two] at hdet; linear_combination hdet
  obtain ⟨v, hv_nz, hv0⟩ := hex
  have hnsq_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rcases hv_nz with h | h
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) 2) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h) 2)
  set r := Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnsq_pos
  let ξ : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
  refine ⟨ξ, ?_, ?_⟩
  · simp only [ξ, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr_pos), mul_pow]
    rw [← mul_add, inv_pow, Real.sq_sqrt hnsq_pos.le, inv_mul_cancel₀ hnsq_pos.ne']
  · rw [Matrix.mulVec_smul, hv0, smul_zero]

private lemma fourier_integral_Ioo_eq_four_or_zero (m n : ℕ) :
    (∫ x in Set.Ioo (-2 : ℝ) 2,
      Complex.exp (((Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ))) =
      if m = n then 4 else 0 := by
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    norm_num
  · set d : ℤ := (n : ℤ) - (m : ℤ)
    have hd : d ≠ 0 := by dsimp only [d]; omega
    set ω : ℝ := Real.pi * (d : ℝ) / 2
    have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hd))
      two_ne_zero
    have hωI : (ω : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
    let F : ℝ → ℂ := fun x ↦ Complex.exp ((ω : ℂ) * I * (x : ℂ)) / ((ω : ℂ) * I)
    have hder : ∀ x ∈ Set.uIcc (-2 : ℝ) 2,
        HasDerivAt F (Complex.exp ((ω : ℂ) * I * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ (ω : ℂ) * I * (y : ℂ)) ((ω : ℂ) * I) x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul
          ((ω : ℂ) * I)
      exact (hlin.cexp.div_const ((ω : ℂ) * I)).congr_deriv (mul_div_cancel_right₀ _ hωI)
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp ((ω : ℂ) * I * (x : ℂ))) volume
        (-2) 2 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
        (-2) 2
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    change (∫ x in (-2 : ℝ)..2, Complex.exp ((ω : ℂ) * I * (x : ℂ))) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    dsimp only [F]
    have hexp_eq : Complex.exp ((ω : ℂ) * I * ((2 : ℝ) : ℂ)) =
        Complex.exp ((ω : ℂ) * I * ((-2 : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨d, ?_⟩
      dsimp only [ω]; push_cast; ring
    rw [hexp_eq, sub_self]

private lemma not_isCompactOperator_of_unit_separated {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} (w : ℕ → E) (hw_norm : ∀ n, ‖w n‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ m n, m ≠ n → δ ≤ ‖T (w m) - T (w n)‖) :
    ¬ IsCompactOperator T := by
  intro hcpt
  have hK : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hcpt.isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, T (w n) ∈ closure (T '' Metric.closedBall 0 1) := fun n ↦
    subset_closure ⟨w n, by simpa using hw_norm n, rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hmem
  have hcauchy := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hlt
  dsimp only [Function.comp_apply] at hlt
  have hge := hsep (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N)).ne
  linarith

/-- Non-compactness of `tmbSemigroupComplex` in the equal-velocity limit for ALL `t : ℝ≥0`
(so `e^{tA}` is neither compact nor eventually compact; `\label{rem:compact}`). -/
theorem not_isCompactOperator_tmbSemigroupComplex_equalVelocity {v₀ R P : ℝ}
    (hv₀ : 0 < v₀) (hR : 0 < R) (t : ℝ≥0) :
    let hv : IsNonStrictDissipative (fun _ : Fin 4 ↦ v₀) := by simp [isNonStrictDissipative_iff]
    ¬ IsCompactOperator (tmbSemigroupComplex (fun _ : Fin 4 ↦ v₀) R P (fun _ ↦ hv₀) hR hv t) := by
  intro hv
  let v := fun _ : Fin 4 ↦ v₀
  let S := tmbSemigroupComplex v R P (fun _ ↦ hv₀) hR hv t
  have hmode : ∀ n : ℕ,
      ∃ w : (tmbOperatorComplex v R P).domain,
        tmbOperatorComplex v R P w = lambdaPlus v₀ R P ((n : ℤ) + 1) • (w : TMBComplexSpace) ∧
        ∃ ξ : Fin 2 → ℂ, ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 = 1 ∧
          ((w : TMBComplexSpace).fst : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)]
            (fun x ↦ (1 / 2 : ℂ) * ξ 0 *
              Complex.exp (((Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ))) ∧
          ((w : TMBComplexSpace).snd : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-2 : ℝ) 2)]
            (fun x ↦ (1 / 2 : ℂ) * ξ 1 *
              Complex.exp (((Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ))) := by
    intro n
    let k : ℤ := (n : ℤ) + 1
    let lam := lambdaPlus v₀ R P k
    let μ : ℂ := ((Real.pi * (k : ℝ) / 2 : ℝ) : ℂ) * I
    have hdet : Matrix.det (equalVelMatrix v₀ R P lam - μ • 1) = 0 :=
      (det_equalVelMatrix_sub_imag_eq_zero_iff hv₀.ne' R P lam k).mpr
        (lambdaPlus_quadratic v₀ R P k)
    obtain ⟨ξ, hξ_unit, hξ_ker⟩ := exists_unit_kernel_fin2 hdet
    have hFξ : equalVelMatrix v₀ R P lam *ᵥ ξ = μ • ξ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hξ_ker
      exact hξ_ker
    let f0 : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * ξ 0 * Complex.exp (μ * (x : ℂ))
    let f1 : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * ξ 1 * Complex.exp (μ * (x : ℂ))
    have hf0_c1 : ContDiff ℝ 1 f0 := by
      dsimp only [f0]
      exact (contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)))
    have hf1_c1 : ContDiff ℝ 1 f1 := by
      dsimp only [f1]
      exact (contDiff_const.mul (Complex.contDiff_exp.comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)))
    have hper_exp : Complex.exp (μ * ((-2 : ℝ) : ℂ)) = Complex.exp (μ * ((2 : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-k, by dsimp only [μ]; push_cast; ring⟩
    have hf0_m : MemLp f0 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
      (TauCeti.isInL2Interval_iff.mp
        (TauCeti.isInH1Interval_of_contDiff hf0_c1 (a := -2) (b := 2)).isInL2Interval)
    have hf1_m : MemLp f1 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2)) :=
      (TauCeti.isInL2Interval_iff.mp
        (TauCeti.isInH1Interval_of_contDiff hf1_c1 (a := -2) (b := 2)).isInL2Interval)
    let w0 : TMBComplexSpace := WithLp.toLp 2 (hf0_m.toLp f0, hf1_m.toLp f1)
    have hw0_dom : w0 ∈ tmbDomainComplex v := by
      rw [mem_tmbDomainComplex_equalVelocity_iff hv₀]
      exact ⟨⟨f0, TauCeti.isInH1Interval_of_contDiff hf0_c1,
        by dsimp only [f0]; rw [hper_exp], hf0_m.coeFn_toLp⟩,
        ⟨f1, TauCeti.isInH1Interval_of_contDiff hf1_c1,
        by dsimp only [f1]; rw [hper_exp], hf1_m.coeFn_toLp⟩⟩
    let wD : (tmbOperatorComplex v R P).domain := ⟨w0, hw0_dom⟩
    have heq_f0 : ∀ i : Fin 4, Set.EqOn (zonePieceComplex (cPieceComplex wD) i) f0
        (Set.Icc (zoneLeft i) (zoneRight i)) := fun i ↦
      zonePieceComplex_eqOn (cPieceComplex wD) i (TauCeti.isInH1Interval_of_contDiff hf0_c1)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hf0_m.coeFn_toLp)
    have heq_f1 : ∀ i : Fin 4, Set.EqOn (zonePieceComplex (qPieceComplex wD) i) f1
        (Set.Icc (zoneLeft i) (zoneRight i)) := fun i ↦
      zonePieceComplex_eqOn (qPieceComplex wD) i (TauCeti.isInH1Interval_of_contDiff hf1_c1)
        (ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hf1_m.coeFn_toLp)
    have hder_f0 : ∀ x : ℝ, deriv f0 x = μ * f0 x := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ μ * (y : ℂ)) μ x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul μ
      exact ((hlin.cexp.const_mul ((1 / 2 : ℂ) * ξ 0)).congr_deriv (by dsimp only [f0]; ring)).deriv
    have hder_f1 : ∀ x : ℝ, deriv f1 x = μ * f1 x := fun x ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ μ * (y : ℂ)) μ x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul μ
      exact ((hlin.cexp.const_mul ((1 / 2 : ℂ) * ξ 1)).congr_deriv (by dsimp only [f1]; ring)).deriv
    have hrow0 := congrFun hFξ 0
    have hrow1 := congrFun hFξ 1
    simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two, equalVelMatrix_def,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow0 hrow1
    have hvC : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀.ne'
    have heig_w : tmbOperatorComplex v R P wD = lam • (wD : TMBComplexSpace) := by
      have hzone_eq : ∀ (g1 g2 : Lp ℂ 2 (volume.restrict (Set.Ioo (-2 : ℝ) 2))),
          (∀ i : Fin 4, (g1 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (zoneLeft i) (zoneRight i))]
            (g2 : ℝ → ℂ)) → g1 = g2 := fun g1 g2 hz ↦ by
        apply Lp.ext
        have hzs : ∀ i : Fin 4, ∀ᵐ x ∂volume.restrict (Set.Ioo (-2 : ℝ) 2),
            x ∈ Set.Ioo (zoneLeft i) (zoneRight i) → (g1 : ℝ → ℂ) x = (g2 : ℝ → ℂ) x :=
          fun i ↦ ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).mp (hz i))
        filter_upwards [ae_mem_iUnion_zone_Ioo, ae_all_iff.mpr hzs] with x ⟨i, hi⟩ hx
        exact hx i hi
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change (tmbOperatorComplex v R P wD).fst = (lam • (wD : TMBComplexSpace)).fst
        refine hzone_eq _ _ fun i ↦ ?_
        filter_upwards [tmbOperatorComplex_apply_fst_ae_zone v R P wD i,
          ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
            (Lp.coeFn_smul lam w0.fst),
          ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hf0_m.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hA hsl hf0x hxi
        have hd0 : deriv (zonePieceComplex (cPieceComplex wD) i) x = μ * f0 x := by
          rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hxi.1 hxi.2)
            fun y hy ↦ heq_f0 i (Set.Ioo_subset_Icc_self hy)), hder_f0 x]
        change (tmbOperatorComplex v R P wD).fst x = (lam • w0).fst x
        rw [hA, hd0, heq_f0 i (Set.Ioo_subset_Icc_self hxi),
          heq_f1 i (Set.Ioo_subset_Icc_self hxi), WithLp.smul_fst, hsl, Pi.smul_apply,
          smul_eq_mul, show w0.fst = hf0_m.toLp f0 from rfl, hf0x]
        dsimp only [v, f0, f1]
        have hr0 : -(v₀ : ℂ) * (μ * ξ 0) - ((R * P ^ 2 : ℝ) : ℂ) * ξ 0 +
            ((R * P : ℝ) : ℂ) * ξ 1 = lam * ξ 0 := by
          field_simp [hvC] at hrow0; push_cast at hrow0 ⊢; linear_combination hrow0
        linear_combination (1 / 2 : ℂ) * Complex.exp (μ * (x : ℂ)) * hr0
      · change (tmbOperatorComplex v R P wD).snd = (lam • (wD : TMBComplexSpace)).snd
        refine hzone_eq _ _ fun i ↦ ?_
        filter_upwards [tmbOperatorComplex_apply_snd_ae_zone v R P wD i,
          ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i)
            (Lp.coeFn_smul lam w0.snd),
          ae_restrict_of_ae_restrict_of_subset (Ioo_zone_subset_Ioo i) hf1_m.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hA hsl hf1x hxi
        have hd1 : deriv (zonePieceComplex (qPieceComplex wD) i) x = μ * f1 x := by
          rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds hxi.1 hxi.2)
            fun y hy ↦ heq_f1 i (Set.Ioo_subset_Icc_self hy)), hder_f1 x]
        change (tmbOperatorComplex v R P wD).snd x = (lam • w0).snd x
        rw [hA, hd1, heq_f0 i (Set.Ioo_subset_Icc_self hxi),
          heq_f1 i (Set.Ioo_subset_Icc_self hxi), WithLp.smul_snd, hsl, Pi.smul_apply,
          smul_eq_mul, show w0.snd = hf1_m.toLp f1 from rfl, hf1x]
        dsimp only [f0, f1]
        have hr1 : μ * ξ 1 + ((R * P : ℝ) : ℂ) * ξ 0 - (R : ℂ) * ξ 1 = lam * ξ 1 := by
          push_cast at hrow1 ⊢; linear_combination -hrow1
        linear_combination (1 / 2 : ℂ) * Complex.exp (μ * (x : ℂ)) * hr1
    exact ⟨wD, heig_w, ξ, hξ_unit, hf0_m.coeFn_toLp, hf1_m.coeFn_toLp⟩
  choose w hw_eig ξ hξ_unit hw_fst hw_snd using hmode
  have hortho : ∀ m n : ℕ,
      ⟪(w m : TMBComplexSpace), (w n : TMBComplexSpace)⟫_ℂ =
        if m = n then 1 else 0 := by
    intro m n
    rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
      ← MeasureTheory.integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    have hae : (fun x : ℝ ↦
        ⟪(w m : TMBComplexSpace).fst x, (w n : TMBComplexSpace).fst x⟫_ℂ +
        ⟪(w m : TMBComplexSpace).snd x, (w n : TMBComplexSpace).snd x⟫_ℂ) =ᵐ[
        volume.restrict (Set.Ioo (-2 : ℝ) 2)]
        fun x ↦ ((1 / 4 : ℂ) * (star (ξ m 0) * ξ n 0 + star (ξ m 1) * ξ n 1)) *
          Complex.exp (((Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ)) := by
      filter_upwards [hw_fst m, hw_snd m, hw_fst n, hw_snd n] with x hm0 hm1 hn0 hn1
      rw [hm0, hm1, hn0, hn1]
      simp only [RCLike.inner_apply]
      have hexp_conj : star (Complex.exp
          (((Real.pi * (((m : ℤ) + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ))) *
          Complex.exp (((Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ)) =
          Complex.exp (((Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ)) := by
        have hconj : star (Complex.exp
            (((Real.pi * (((m : ℤ) + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ))) =
            Complex.exp (-(((Real.pi * (((m : ℤ) + 1 : ℤ) : ℝ) / 2 : ℝ) : ℂ) * I * (x : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [hconj, ← Complex.exp_add]
        congr 1; push_cast; ring
      have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num [Complex.ext_iff]
      simp only [star_mul', ← Complex.star_def, h12]
      linear_combination ((1 / 4 : ℂ) * (star (ξ m 0) * ξ n 0 + star (ξ m 1) * ξ n 1)) * hexp_conj
    change (∫ x in Set.Ioo (-2 : ℝ) 2,
      (⟪(w m : TMBComplexSpace).fst x, (w n : TMBComplexSpace).fst x⟫_ℂ +
        ⟪(w m : TMBComplexSpace).snd x, (w n : TMBComplexSpace).snd x⟫_ℂ)) =
      if m = n then 1 else 0
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul,
      fourier_integral_Ioo_eq_four_or_zero m n]
    split_ifs with hmn
    · subst hmn
      have hstar : star (ξ m 0) * ξ m 0 + star (ξ m 1) * ξ m 1 = (1 : ℂ) := by
        have h0 : star (ξ m 0) * ξ m 0 = ((‖ξ m 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        have h1 : star (ξ m 1) * ξ m 1 = ((‖ξ m 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        rw [h0, h1, ← Complex.ofReal_add, hξ_unit m, Complex.ofReal_one]
      rw [hstar]; ring
    · simp
  have hw_sq : ∀ n : ℕ, ‖(w n : TMBComplexSpace)‖ ^ 2 = 1 := fun n ↦ by
    have h := congrArg RCLike.re (hortho n n)
    rw [inner_self_eq_norm_sq] at h
    simpa using h
  have hw_norm : ∀ n : ℕ, ‖(w n : TMBComplexSpace)‖ ≤ 1 := fun n ↦ by
    nlinarith [hw_sq n, norm_nonneg (w n : TMBComplexSpace)]
  set r_min : ℝ := Real.exp (-(t : ℝ) * (R * (1 + P ^ 2)))
  have hr_pos : 0 < r_min := Real.exp_pos _
  refine not_isCompactOperator_of_unit_separated (fun n ↦ (w n : TMBComplexSpace)) hw_norm hr_pos ?_
  intro m n hmn
  have hSm : S (w m : TMBComplexSpace) =
      Complex.exp ((t : ℂ) * lambdaPlus v₀ R P ((m : ℤ) + 1)) • (w m : TMBComplexSpace) :=
    tmbSemigroupComplex_apply_of_eigenvalue (fun _ ↦ hv₀) hR hv (hw_eig m) t
  have hSn : S (w n : TMBComplexSpace) =
      Complex.exp ((t : ℂ) * lambdaPlus v₀ R P ((n : ℤ) + 1)) • (w n : TMBComplexSpace) :=
    tmbSemigroupComplex_apply_of_eigenvalue (fun _ ↦ hv₀) hR hv (hw_eig n) t
  rw [hSm, hSn]
  set cm := Complex.exp ((t : ℂ) * lambdaPlus v₀ R P ((m : ℤ) + 1))
  set cn := Complex.exp ((t : ℂ) * lambdaPlus v₀ R P ((n : ℤ) + 1))
  have hinner0 : ⟪cm • (w m : TMBComplexSpace), cn • (w n : TMBComplexSpace)⟫_ℂ = 0 := by
    simp [inner_smul_left, inner_smul_right, hortho m n, hmn]
  have hpyth : ‖cm • (w m : TMBComplexSpace) - cn • (w n : TMBComplexSpace)‖ ^ 2 =
      ‖cm‖ ^ 2 + ‖cn‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner0, map_zero, mul_zero, sub_zero, norm_smul, norm_smul,
      mul_pow, mul_pow, hw_sq m, hw_sq n, mul_one, mul_one]
  have hcm_ge : r_min ≤ ‖cm‖ := by
    dsimp only [cm, r_min]
    rw [Complex.norm_exp]
    have hre_eq : ((t : ℂ) * lambdaPlus v₀ R P ((m : ℤ) + 1)).re =
        (t : ℝ) * (lambdaPlus v₀ R P ((m : ℤ) + 1)).re := by simp
    rw [hre_eq]
    apply Real.exp_le_exp.mpr
    have hb := re_lambda_chain v₀ hR.le P ((m : ℤ) + 1)
    have hre_ge : -R * (1 + P ^ 2) ≤ (lambdaPlus v₀ R P ((m : ℤ) + 1)).re :=
      hb.2.2.1.trans hb.2.2.2.1
    nlinarith [t.coe_nonneg]
  have hsq_ge : r_min ^ 2 ≤ ‖cm • (w m : TMBComplexSpace) - cn • (w n : TMBComplexSpace)‖ ^ 2 := by
    rw [hpyth]
    have := pow_le_pow_left₀ hr_pos.le hcm_ge 2
    linarith [sq_nonneg ‖cn‖]
  nlinarith [norm_nonneg (cm • (w m : TMBComplexSpace) - cn • (w n : TMBComplexSpace))]

/-- Non-compactness of the real contraction semigroup `tmbSemigroup` in the equal-velocity limit
for ALL `t : ℝ≥0` (`\label{rem:compact}`). -/
theorem not_isCompactOperator_tmbSemigroup_equalVelocity {v₀ R P : ℝ}
    (hv₀ : 0 < v₀) (hR : 0 < R) (t : ℝ≥0) :
    let hv : IsNonStrictDissipative (fun _ : Fin 4 ↦ v₀) := by simp [isNonStrictDissipative_iff]
    ¬ IsCompactOperator (tmbSemigroup (fun _ : Fin 4 ↦ v₀) R P (fun _ ↦ hv₀) hR hv t) := by
  intro hv hcpt
  let v := fun _ : Fin 4 ↦ v₀
  let T := tmbSemigroup v R P (fun _ ↦ hv₀) hR hv t
  let E1_to : WithLp 2 (TauCeti.Complexification TMBRealSpace) →L[ℝ] TMBComplexSpace :=
    tmbComplexifyEquiv.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let E1_inv : TMBComplexSpace →L[ℝ] WithLp 2 (TauCeti.Complexification TMBRealSpace) :=
    tmbComplexifyEquiv.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  let E2 := (WithLp.complexificationEquivProd TMBRealSpace).toContinuousLinearEquiv
  let E3 := WithLp.prodContinuousLinearEquiv 2 ℝ TMBRealSpace TMBRealSpace
  let reProj : TMBComplexSpace →L[ℝ] TMBRealSpace :=
    (ContinuousLinearMap.fst ℝ TMBRealSpace TMBRealSpace).comp
      (E3.toContinuousLinearMap.comp (E2.toContinuousLinearMap.comp E1_inv))
  let imProj : TMBComplexSpace →L[ℝ] TMBRealSpace :=
    (ContinuousLinearMap.snd ℝ TMBRealSpace TMBRealSpace).comp
      (E3.toContinuousLinearMap.comp (E2.toContinuousLinearMap.comp E1_inv))
  let embedRe : TMBRealSpace →L[ℝ] TMBComplexSpace :=
    E1_to.comp (E2.symm.toContinuousLinearMap.comp
      (E3.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ TMBRealSpace TMBRealSpace)))
  let embedIm : TMBRealSpace →L[ℝ] TMBComplexSpace :=
    E1_to.comp (E2.symm.toContinuousLinearMap.comp
      (E3.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ TMBRealSpace TMBRealSpace)))
  have hc1 : IsCompactOperator (embedRe ∘ T ∘ reProj) :=
    (hcpt.comp_clm reProj).clm_comp embedRe
  have hc2 : IsCompactOperator (embedIm ∘ T ∘ imProj) :=
    (hcpt.comp_clm imProj).clm_comp embedIm
  have hsum : (tmbSemigroupComplex v R P (fun _ ↦ hv₀) hR hv t :
      TMBComplexSpace → TMBComplexSpace) =
      (embedRe ∘ T ∘ reProj) + (embedIm ∘ T ∘ imProj) := by
    have hem_re : ∀ z, (tmbComplexifyEquiv.symm (embedRe z)).ofLp = ⟨z, 0⟩ := fun z ↦ by
      simp [embedRe, E1_to, E2, E3]
    have hem_im : ∀ z, (tmbComplexifyEquiv.symm (embedIm z)).ofLp = ⟨0, z⟩ := fun z ↦ by
      simp [embedIm, E1_to, E2, E3]
    have hreProj : ∀ w, reProj w = (tmbComplexifyEquiv.symm w).ofLp.re := fun w ↦ by
      simp [reProj, E1_inv, E2, E3]
    have himProj : ∀ w, imProj w = (tmbComplexifyEquiv.symm w).ofLp.im := fun w ↦ by
      simp [imProj, E1_inv, E2, E3]
    ext1 w
    obtain ⟨hre, him⟩ := tmbSemigroupComplex_re_im (P := P) (fun _ ↦ hv₀) hR hv t w
    apply tmbComplexifyCLE.symm.injective
    apply TauCeti.Complexification.ext
    · rw [tmbComplexifyCLE_symm_apply, hre, Pi.add_apply, map_add, tmbComplexifyCLE_symm_apply,
        tmbComplexifyCLE_symm_apply]
      change T (tmbComplexifyEquiv.symm w).ofLp.re =
        (tmbComplexifyEquiv.symm (embedRe (T (reProj w)))).ofLp.re +
          (tmbComplexifyEquiv.symm (embedIm (T (imProj w)))).ofLp.re
      rw [hem_re, hem_im, hreProj]
      exact (add_zero _).symm
    · rw [tmbComplexifyCLE_symm_apply, him, Pi.add_apply, map_add, tmbComplexifyCLE_symm_apply,
        tmbComplexifyCLE_symm_apply]
      change T (tmbComplexifyEquiv.symm w).ofLp.im =
        (tmbComplexifyEquiv.symm (embedRe (T (reProj w)))).ofLp.im +
          (tmbComplexifyEquiv.symm (embedIm (T (imProj w)))).ofLp.im
      rw [hem_re, hem_im, himProj]
      exact (zero_add _).symm
  have hcpt_C : IsCompactOperator (tmbSemigroupComplex v R P (fun _ ↦ hv₀) hR hv t) := by
    change IsCompactOperator (tmbSemigroupComplex v R P (fun _ ↦ hv₀) hR hv t :
      TMBComplexSpace → TMBComplexSpace)
    rw [hsum]
    exact hc1.add hc2
  exact not_isCompactOperator_tmbSemigroupComplex_equalVelocity hv₀ hR t hcpt_C

/-! ### 4. Appendix C: Exact Interphase Mass-Transfer Splitting Step Matrix -/

/-- Generator matrix `M_mt = [[-R P², R P], [R P, -R]]` of the interphase mass-transfer ODE
`c_t = -R P (P c - q)`, `q_t = R (P c - q)` in Appendix C (lines 1946–1951). -/
def massTransferMatrix (R P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-R * P ^ 2, R * P], ![R * P, -R] ]

theorem massTransferMatrix_def (R P : ℝ) :
    massTransferMatrix R P = Matrix.of ![![-R * P ^ 2, R * P], ![R * P, -R] ] := rfl

/-- Exact closed-form propagator `(1 / (1 + P²)) [[1 + P² e^{-R(P²+1)Δt}, P(1 - e^{-R(P²+1)Δt})],
[P(1 - e^{-R(P²+1)Δt}), P² + e^{-R(P²+1)Δt}]]` for the interphase mass-transfer step. -/
noncomputable def massTransferStepMatrix (R P dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 + P ^ 2)) •
    Matrix.of
      ![![1 + P ^ 2 * Real.exp (-R * (P ^ 2 + 1) * dt),
          P * (1 - Real.exp (-R * (P ^ 2 + 1) * dt))],
        ![P * (1 - Real.exp (-R * (P ^ 2 + 1) * dt)),
          P ^ 2 + Real.exp (-R * (P ^ 2 + 1) * dt)] ]

theorem massTransferStepMatrix_def (R P dt : ℝ) :
    massTransferStepMatrix R P dt =
      (1 / (1 + P ^ 2)) •
        Matrix.of
          ![![1 + P ^ 2 * Real.exp (-R * (P ^ 2 + 1) * dt),
              P * (1 - Real.exp (-R * (P ^ 2 + 1) * dt))],
            ![P * (1 - Real.exp (-R * (P ^ 2 + 1) * dt)),
              P ^ 2 + Real.exp (-R * (P ^ 2 + 1) * dt)] ] := rfl

/-- Exact matrix exponential identity `exp (dt • massTransferMatrix R P) =
massTransferStepMatrix R P dt` for all `R P dt : ℝ`. -/
theorem exp_smul_massTransferMatrix (R P dt : ℝ) :
    NormedSpace.exp (dt • massTransferMatrix R P) = massTransferStepMatrix R P dt := by
  let M := massTransferMatrix R P
  let S := massTransferStepMatrix R P
  have hP_ne : 1 + P ^ 2 ≠ 0 := by positivity
  have hS_der : ∀ (r c : Fin 2) (t : ℝ),
      HasDerivAt (fun τ ↦ S τ r c) ((M * S t) r c) t := fun r c t ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -R * (P ^ 2 + 1) * τ) (-R * (P ^ 2 + 1)) t := by
      have h := (hasDerivAt_id t).const_mul (-R * (P ^ 2 + 1))
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (mul_one _)
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-R * (P ^ 2 + 1) * τ))
        (Real.exp (-R * (P ^ 2 + 1) * t) * (-R * (P ^ 2 + 1))) t := hlin.exp
    fin_cases r <;> fin_cases c
    · have hd := ((hexp.const_mul (P ^ 2)).const_add 1).const_mul (1 / (1 + P ^ 2))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
      · simp [S, massTransferStepMatrix_def]
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, M,
          massTransferMatrix_def, S, massTransferStepMatrix_def, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hP_ne]; ring
    · have hd := ((hexp.const_sub 1).const_mul P).const_mul (1 / (1 + P ^ 2))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
      · simp [S, massTransferStepMatrix_def]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, M,
          massTransferMatrix_def, S, massTransferStepMatrix_def, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hP_ne]; ring
    · have hd := ((hexp.const_sub 1).const_mul P).const_mul (1 / (1 + P ^ 2))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
      · simp [S, massTransferStepMatrix_def]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, M,
          massTransferMatrix_def, S, massTransferStepMatrix_def, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hP_ne]; ring
    · have hd := (hexp.const_add (P ^ 2)).const_mul (1 / (1 + P ^ 2))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
      · simp [S, massTransferStepMatrix_def]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, M,
          massTransferMatrix_def, S, massTransferStepMatrix_def, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hP_ne]; ring
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp ((-t) • M) * S t
  have hE_der : ∀ (r c : Fin 2) (t : ℝ), HasDerivAt (fun τ ↦ E τ r c) 0 t := fun r c t ↦ by
    let entryL : ∀ i j : Fin 2, Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := fun i j ↦
      LinearMap.mkContinuous
        { toFun := fun B ↦ B i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        fun B ↦ by change ‖B i j‖ ≤ 1 * ‖B‖; simpa using Matrix.norm_apply_le_linfty_opNorm B i j
    have hexp_der : ∀ i j : Fin 2,
        HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • M) i j)
          (-(NormedSpace.exp ((-t) • M) * M) i j) t := fun i j ↦ by
      have hd0 := ((entryL i j).hasFDerivAt.comp_hasDerivAt (-t)
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) M (-t))).scomp t (hasDerivAt_id t).neg
      exact (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [neg_smul, one_smul]; rfl)
    have hp0 := (hexp_der r 0).mul (hS_der 0 c t)
    have hp1 := (hexp_der r 1).mul (hS_der 1 c t)
    refine ((hp0.add hp1).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hE_const : E dt = E 0 := by
    ext r c
    exact is_const_of_deriv_eq_zero (fun t ↦ (hE_der r c t).differentiableAt)
      (fun t ↦ (hE_der r c t).deriv) dt 0
  have hS0 : S 0 = 1 := by
    ext r c
    fin_cases r <;> fin_cases c
    · simp only [S, massTransferStepMatrix_def, mul_zero, Real.exp_zero, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        Matrix.cons_val_zero]
      rw [mul_one]; exact one_div_mul_cancel hP_ne
    · simp only [S, massTransferStepMatrix_def, mul_zero, Real.exp_zero, sub_self,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, zero_ne_one, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simp only [S, massTransferStepMatrix_def, mul_zero, Real.exp_zero, sub_self,
        Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · simp only [S, massTransferStepMatrix_def, mul_zero, Real.exp_zero, Matrix.smul_apply,
        Matrix.of_apply, Matrix.one_apply, smul_eq_mul, Fin.mk_one, Fin.isValue, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm (P ^ 2) 1]; exact one_div_mul_cancel hP_ne
  have hE0 : E 0 = 1 := by simp [E, hS0]
  have hexp_inv : NormedSpace.exp (dt • M) * NormedSpace.exp ((-dt) • M) = 1 := by
    rw [← Matrix.exp_add_of_commute (dt • M) ((-dt) • M)
      (((Commute.refl M).smul_left dt).smul_right (-dt)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp (dt • M)
      = NormedSpace.exp (dt • M) * E dt := by rw [hE_const, hE0, Matrix.mul_one]
    _ = (NormedSpace.exp (dt • M) * NormedSpace.exp ((-dt) • M)) * S dt :=
        (Matrix.mul_assoc _ _ _).symm
    _ = S dt := by rw [hexp_inv, Matrix.one_mul]

/-- Refutation of the printed `+` sign in the `(1, 2)` entry `(1 / (1 + P²)) P (1 + e^{-R(P²+1)Δt})`
of the mass-transfer step matrix in Appendix C (line 1956): at `R = 1`, `P = 1`, `Δt = 1`, the true
propagator entry is `(1 - e⁻²) / 2 < 1 / 2` whereas the printed formula gives `(1 + e⁻²) / 2 >
1 / 2`. -/
theorem exists_printed_massTransfer_entry_ne :
    ∃ R P dt : ℝ, 0 < R ∧ 0 < P ∧ 0 < dt ∧
      NormedSpace.exp (dt • massTransferMatrix R P) 0 1 ≠
        (1 / (1 + P ^ 2)) * (P * (1 + Real.exp (-R * (P ^ 2 + 1) * dt))) := by
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
  rw [exp_smul_massTransferMatrix]
  simp only [massTransferStepMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hexp : 0 < Real.exp (-1 * (1 ^ 2 + 1) * 1) := Real.exp_pos _
  intro h
  norm_num at h hexp
  linarith

end Papers.arxiv_2605_15973
